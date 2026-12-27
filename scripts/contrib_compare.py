"""Compare `scripts/print_signatures.lean` output of base and head of a contributor PR.

Usage: python3 contrib_compare.py BASE.txt HEAD.txt [--approved]
Fails (exit 1) if
  * a declaration of the base is removed, or has a different type or (for definitions) value on
    the head, unless --approved (label `statement-change-approved`), which only lists them;
  * a declaration present on both gained `sorryAx` or any non-standard axiom;
  * a new declaration depends on an axiom other than the standard ones or `sorryAx`.
Reports (does not fail) new declarations that use `sorryAx`.
"""
import sys

STD = {"propext", "Classical.choice", "Quot.sound"}


def load(path):
    sig, ax = {}, {}
    for line in open(path, encoding="utf-8"):
        f = line.rstrip("\n").split("\t")
        if f[0] == "SIG" and len(f) >= 5:
            sig[f[1]] = (f[2], f[3], f[4])
        elif f[0] == "AX" and len(f) >= 2:
            ax[f[1]] = set(a for a in (f[2].split(",") if len(f) > 2 else []) if a)
    return sig, ax


def main():
    bs, ba = load(sys.argv[1])
    hs, ha = load(sys.argv[2])
    approved = "--approved" in sys.argv
    fails, notes = [], []
    for n, (th, vh, ty) in bs.items():
        if n not in hs:
            (notes if approved else fails).append(f"declaration removed: `{n}`")
            continue
        h = hs[n]
        if h[0] != th:
            msg = f"statement changed: `{n}`\n  - base: `{ty}`\n  - head: `{h[2]}`"
            (notes if approved else fails).append(msg)
        elif h[1] != vh:
            msg = f"definition body changed: `{n}`"
            (notes if approved else fails).append(msg)
    for n in hs:
        if n in bs:
            extra = ha.get(n, set()) - ba.get(n, set())
            if n in ba and extra:
                fails.append(f"`{n}` gained axioms {sorted(extra)}")
        else:
            bad = ha.get(n, set()) - STD - {"sorryAx"}
            if bad:
                fails.append(f"new declaration `{n}` uses axioms {sorted(bad)}")
            if "sorryAx" in ha.get(n, set()):
                notes.append(f"new declaration depends on `sorryAx`: `{n}`")
    fixed = [n for n in bs if "sorryAx" in ba.get(n, set()) and n in ha and "sorryAx" not in ha[n]]
    print("## Statement freeze and axioms")
    print(f"{len(bs)} declarations on base, {len(hs)} on head, {len(set(hs) - set(bs))} new.")
    print(f"Declarations whose `sorryAx` dependency disappeared: {len(fixed)}")
    for n in fixed[:30]:
        print(f"- `{n}`")
    if notes:
        print("\nNotes:")
        for x in notes:
            print(f"- {x}")
    if fails:
        print("\nFAILURES:")
        for x in fails:
            print(f"- {x}")
        sys.exit(1)
    print("\nproof-only: no statement, definition or axiom regression.")


main()
