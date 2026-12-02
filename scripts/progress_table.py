"""List every blueprint-tagged declaration as a Markdown table row (ID, Lean name, file, status).

Status: `def` for definitions/structures without sorry, `TODO-def` for definitions with a sorry
body, `sorry` for theorems still proved by sorry, `proved` otherwise.
Run: python3 scripts/progress_table.py
"""
import re, pathlib

rows = []
for path in sorted(pathlib.Path("DISFact").rglob("*.lean")):
    text = path.read_text()
    ns_stack = []
    for m in re.finditer(r"/--\s*\*\*\[([^\]]+)\]([^*]*)\*\*(.*?)-/\s*(?:omit[^\n]*\n\s*)?"
                         r"((?:noncomputable |private )*(?:def|theorem|lemma|structure|abbrev|instance|inductive))"
                         r"\s+([^\s(:{\[]*)", text, re.S):
        ident, title, _, kind, name = m.groups()
        # body: up to next docstring
        rest = text[m.end():]
        nxt = rest.find("/--")
        body = rest if nxt < 0 else rest[:nxt]
        has_sorry = re.search(r"\bsorry\b", body) is not None
        kind = kind.split()[-1]
        if kind in ("theorem", "lemma"):
            status = "sorry" if has_sorry else "proved"
        else:
            status = "TODO-def" if has_sorry else "def"
        # namespace
        before = text[:m.start()]
        nss = re.findall(r"^(namespace|end) ?([\w.]*)", before, re.M)
        stack = []
        for k, n in nss:
            if k == "namespace":
                stack.append(n)
            elif stack and (n == "" or stack[-1] == n or stack[-1].endswith("." + n)):
                stack.pop()
        full = ".".join(stack + [name]) if name else "(instance)"
        rows.append((ident, full, str(path), kind, status, " ".join(title.split()).strip(" .:")))

print("| ID | Lean name | File | Kind | Status | Notes |")
print("|---|---|---|---|---|---|")
for ident, full, path, kind, status, title in rows:
    print(f"| {ident} | `{full}` | `{path}` | {kind} | {status} | {title} |")
