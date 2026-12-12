"""Scan a contributor PR diff (read-only; executes nothing from the PR).

Usage: python3 contrib_scan.py HEAD_REPO_DIR BASE_SHA HEAD_SHA [--enforce-paths]

HEAD_REPO_DIR is a git checkout containing both commits. The script itself must be run from the
trusted base branch. It
  * (with --enforce-paths) fails if a changed path is protected or is not a `.lean` file under
    `DISFact/`;
  * fails on forbidden tokens on added lines of `.lean` files (comments and strings ignored).
Exit status 1 on any violation; a Markdown report goes to stdout.
"""
import re, subprocess, sys

PROTECTED = [
    r"^DISFact/Main\.lean$", r"^DISFact/Regions/Hypotheses\.lean$", r"^docs/", r"^NOTES/",
    r"^CLAUDE\.md$", r"^CONTRIBUTING[^/]*\.md$", r"^CONTRIBUTORS\.md$", r"^\.github/", r"^scripts/",
    r"^lakefile", r"^lean-toolchain$", r"^lake-manifest\.json$", r"^PROGRESS\.md$",
]
FORBIDDEN = [
    r"sorry", r"axiom", r"admit", r"native_decide", r"implemented_by", r"#eval", r"run_cmd",
    r"initialize", r"macro", r"macro_rules", r"syntax", r"elab", r"elab_rules", r"notation",
    r"infix", r"infixl", r"infixr", r"prefix", r"postfix", r"unsafe", r"extern", r"meta",
    r"#exit", r"declare_syntax_cat", r"builtin_initialize", r"opaque",
]
FORBIDDEN_RE = re.compile(r"(?<![\w.'])(" + "|".join(FORBIDDEN) + r")(?![\w'])|#eval|#exit")
ATTR_RE = re.compile(r"@\[[^\]]*\b(command_elab|term_elab|tactic|macro|builtin_\w+|extern|"
                     r"implemented_by|export|csimp|init|builtin_init)\b")
SETOPT_RE = re.compile(r"\bset_option\s+([\w.]+)")
IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+([\w.]+)", re.M)
ALLOWED_OPTS = ("maxHeartbeats", "maxRecDepth", "synthInstance.", "linter.")


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True,
                          text=True).stdout


def strip(text):
    """Blank out comments and string literals, keeping newlines (and offsets)."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append(" "); i += 1
                out.append("\n" if text[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


def added_lines(repo, base, head, path):
    diff = git(repo, "diff", "--no-ext-diff", "--no-textconv", "-U0", base, head, "--", path)
    lines = set()
    for m in re.finditer(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", diff, re.M):
        start, cnt = int(m.group(1)), int(m.group(2) or 1)
        lines.update(range(start, start + cnt))
    return lines


def main():
    repo, base, head = sys.argv[1:4]
    enforce = "--enforce-paths" in sys.argv
    status = git(repo, "diff", "--no-ext-diff", "--no-textconv", "--name-status", "-M0", base, head)
    problems = []
    for line in status.splitlines():
        parts = line.split("\t")
        paths = parts[1:]
        for p in paths:
            if enforce:
                if any(re.search(r, p) for r in PROTECTED):
                    problems.append(f"protected path touched: `{p}`")
                elif not (p.startswith("DISFact/") and p.endswith(".lean")):
                    problems.append(f"path not allowed (only `DISFact/**/*.lean`): `{p}`")
        if parts[0].startswith("D") and enforce:
            problems.append(f"file deleted: `{paths[0]}`")
        if not parts[0].startswith("D"):
            p = paths[-1]
            if p.endswith(".lean"):
                text = git(repo, "show", f"{head}:{p}")
                code = strip(text)
                added = added_lines(repo, base, head, p)
                for ln, l in enumerate(code.split("\n"), 1):
                    if ln not in added:
                        continue
                    for m in FORBIDDEN_RE.finditer(l):
                        problems.append(f"`{p}:{ln}` forbidden token `{m.group(0)}`")
                    if ATTR_RE.search(l):
                        problems.append(f"`{p}:{ln}` forbidden attribute")
                    for m in SETOPT_RE.finditer(l):
                        if not m.group(1).startswith(ALLOWED_OPTS):
                            problems.append(f"`{p}:{ln}` forbidden `set_option {m.group(1)}`")
                    for m in IMPORT_RE.finditer(l):
                        mod = m.group(1)
                        if not (mod.split(".")[0] in ("Mathlib", "DISFact")):
                            problems.append(f"`{p}:{ln}` import outside Mathlib/DISFact: `{mod}`")
    print("## Contributor scan")
    if problems:
        print(f"{len(problems)} problem(s):")
        for pr in problems:
            print(f"- {pr}")
        sys.exit(1)
    print("No violations.")


main()
