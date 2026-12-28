"""#345. Source screening only. Run from repository root with python3 -I."""
from collections import defaultdict
from pathlib import Path
import re
import sys

# Same grammar as decl_index.py. Importing that script rewrites the indexes.
KINDS = r"(?:def|theorem|lemma|structure|class|abbrev|instance|inductive|opaque)"
DOC = re.compile(r"/--\s*\*\*\[([^\]]+)\](.*?)-/", re.S)
DECL = re.compile(r"\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe|nonrec)\s+)*"
                  rf"({KINDS})\s*([^\s(:{{\[]*)")

ledger = Path('NOTES/prep-270-h15.md').read_text()
indexed = {}
for index in Path('DISFact').glob('*/INDEX.md'):
    for line in index.read_text().splitlines():
        fields = line.split(' | ', 3)
        if len(fields) == 4 and '.lean:' in fields[2]:
            indexed[index.parent.name + '/' + fields[2]] = fields[1]

full = {}
rows = {}
names = defaultdict(set)
roots = set()
partners = set()
for path in sorted(Path('DISFact').rglob('*.lean')):
    src = path.read_text()
    docs = list(DOC.finditer(src))
    for j, doc in enumerate(docs):
        decl = DECL.match(src, doc.end())
        if not decl:
            continue
        tag = doc[1].strip()
        name = decl[2].split('.')[-1]
        start = src.count('\n', 0, doc.start()) + 1
        stop = docs[j+1].start() if j+1 < len(docs) else len(src)
        body = src[decl.end():stop].rstrip()
        end = src.count('\n', 0, decl.end()+len(body)) + 1
        key = (str(path.relative_to('DISFact')), start)
        line = src.count('\n', 0, decl.start(1)) + 1
        full[key] = indexed.get(f'{key[0]}:{line}', name)
        names[name].add(key)
        code = re.sub(r'/-.*?-/|--[^\n]*', '', body, flags=re.S)
        rows[key] = tag, end, set(re.findall(r"[\w']+", code)), decl[1]
        if (tag in {'P5.1','P5.V','R.15c','P0b'} or
                name in {'dis_factorization_oneLoop','radialDimReg_wilsonAxioms'} or
                (len(name) > 7 and name in ledger) or 'Witness' in path.stem):
            roots.add(key)
        if name in {'ctHandbag_partner_sum_eq_zero', 'ctHandbag_partner_sum_eq_zero_anti'}:
            partners.add(key)

deps = {}
users = defaultdict(set)
for k, (_, _, tokens, _) in rows.items():
    deps[k] = {v for t in tokens for v in names.get(t, ()) if v != k}
    for v in deps[k]:
        users[v].add(k)


def closure(seed):
    found = set(seed)
    todo = list(found)
    while todo:
        for v in deps[todo.pop()] - found:
            found.add(v)
            todo.append(v)
    return found


reached = closure(roots)
exclusive = closure(partners) - reached
shared = {k for k in exclusive if users[k] - exclusive}
exclusive -= closure(shared)
assert len(partners) == 2
assert partners <= exclusive, "Reassess the partner roots before updating the inventory"


def audit_signatures(path):
    sigs = {}
    for line in path.read_text().splitlines():
        if line.startswith('SIG\t'):
            _, name, _, _, ty = line.split('\t', 4)
            sigs[name] = ty
    family = {full[k] for k in exclusive}
    missing = family - sigs.keys()
    print(f'CI types checked: {len(sigs)}, family names found: {len(family)-len(missing)}/{len(family)}',
          file=sys.stderr)
    if missing:
        print('Unmatched names', sorted(missing), file=sys.stderr)
        raise ValueError('Incomplete signature coverage')
    for name, ty in sigs.items():
        if name in family:
            continue
        for ref in re.findall(r"DISFact[.][\w.']+", ty):
            if ref in family:
                raise ValueError(f'External type reference from {name} to {ref}')


if len(sys.argv) > 1:
    audit_signatures(Path(sys.argv[1]))



def classify(k):
    file, _ = k
    tag, _, _, kind = rows[k]
    if k in partners:
        return 'leftover candidate', f'{tag}, lead decision pending'
    if k in exclusive:
        return 'leftover candidate', 'only partner-family references found'
    if tag.startswith(('P0a.4','H.B1','P0.M2')) or 'LebesgueProof' in file:
        return 'check', 'independent normalization or measure check'
    if 'GluonPDF' in file:
        return 'work', 'gluon channel #288'
    if tag.startswith(('P4.h','P5.V','R.15c')) or 'Wilson' in file:
        return 'work', 'matching, witness or Wilson work'
    if file.startswith('Graphs/TwoLoop'):
        return 'work', 'higher-order vertex rules #292'
    if file.startswith(('Graphs/PartonicPDFScaleless', 'Graphs/Boost')):
        return 'check', 'PDF scaling and boost identities'
    if file.startswith(('Graphs/Model/', 'Graphs/LegSymmetry', 'Graphs/OneGluonColor')):
        return 'check', 'model, permutation or colour consistency'
    if file.startswith('Assembly/UV'):
        return 'check', 'UV cancellations and their supporting identities'
    if tag.startswith(('P0.G','P0.H','P0.FP')) or file.startswith('DimReg/Split'):
        return 'check', 'dimensional continuation and split integrals'
    if kind in ('theorem','lemma') and not users[k]:
        return 'review', 'no explicit caller, check attributes and downstream use'
    return 'review', 'no root path found, may be implicit or shared'


print('# One-loop cleanup inventory (#345)\n')
print('Run `python3 -I scripts/unused_inventory.py` on the Lean tree of 661f6e6. '
      'Optionally pass the CI head-sigs.txt path to check for explicit references in printed types. '
      'This does not inspect proof bodies.')
print('The proposed review starts with `ctHandbag_partner_sum_eq_zero` and its `_anti` partner. '
      'Keep all entries pending Lean dependency verification and lead approval.\n')
print('Roots include P5.1, P5.V, witness files, R.15c, P0b and names found in the P4.h15 ledger. '
      'Edges match short names in tagged source blocks. Overloads can hide candidates. '
      'Implicit arguments, tactics, generated names and missing ledger aliases can add false positives. '
      'Ranges run from docstring to the next tagged block and may include comments or scope endings. '
      'The review used Lean declaration bodies, so its 64,513 lines are a separate estimate.\n')
print('The [readability review](review-2026-12-28-readability.md) assigns 3,576 exclusive lines to the two '
      'partner results. Preserve shared PartnerIdentity helpers. Check both roots and their exclusive '
      'dependencies together before deciding whether to retire the proofs.\n')
groups = defaultdict(list)
for key in sorted(rows.keys()-reached):
    groups[(*classify(key), key[0])].append(key)
print(f'{len(rows)-len(reached)} of {len(rows)} indexed blocks flagged. '
      f'{len(exclusive)} blocks in the tentative exclusive partner set.\n')
for category in ('check', 'work', 'leftover candidate', 'review'):
    selected = [k for (c, _, _), keys in groups.items() if c == category for k in keys]
    print(f'- {category} covers {len(selected)} blocks in {len({k[0] for k in selected})} files')
print()
print('| File under DISFact | Lines | Class | Reason |')
print('|---|---|---|---|')
for (category, reason, file), keys in sorted(groups.items()):
    spans = ', '.join(f'{k[1]}–{rows[k][1]}' for k in keys)
    print(f'| {file} | {spans} | {category} | {reason} |')
