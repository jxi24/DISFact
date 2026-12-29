"""#344. Format compiled project edges as a Markdown report.

After a build run the capped wrapper with env lean --run
scripts/DependencyReport.lean > edges.jsonl. Then run
python3 -I scripts/dependency_report.py edges.jsonl from the checkout root.
"""
import json
import re
import sys
from pathlib import Path

MAIN = 'DISFact.dis_factorization_oneLoop'
OTHER = {'oneLoop_hypotheses_nonvacuous', 'dimRegContinuity_oneLoop',
         'radialDimReg_wilsonAxioms'}


def closure(graph, roots):
    seen = set(roots)
    todo = list(seen)
    while todo:
        for ref in graph[todo.pop()]:
            if ref not in seen:
                seen.add(ref)
                todo.append(ref)
    return seen


def listing(title, items):
    print(f'\n### {title} ({len(items)})\n')
    for item in sorted(items):
        print(f'- `{item}`')
    if not items:
        print('None.')


def report(stream):
    axioms, imports = json.loads(next(stream))
    definitions = {}
    module, types, deps, holes = {}, {}, {}, set()
    for line in stream:
        n, mod, ty, refs, hole, theorem = json.loads(line)
        module[n], types[n], deps[n] = mod, ty, refs
        definitions[n] = ty if theorem else refs
        if hole:
            holes.add(n)
    if MAIN not in module:
        raise ValueError(f'Missing {MAIN}')
    source = {'DISFact.' + str(p.relative_to('DISFact').with_suffix('')).replace('/', '.')
              for p in Path('DISFact').rglob('*.lean')}
    compiled = set(imports) - {"DISFact"}
    missing = source - compiled
    ledger = Path('NOTES/prep-270-h15.md')
    words = set(re.findall(r"[\w']+", ledger.read_text())) if ledger.exists() else set()
    roots = {n for n in deps if n.split('.')[-1] in OTHER}
    ledger_roots = {n for n in deps if len(n.split('.')[-1]) > 7 and n.split('.')[-1] in words}
    main = closure(deps, {MAIN})
    # Follow statement dependencies through definitions, excluding proof of MAIN.
    statement = closure(definitions, types[MAIN])
    all_targets = closure(deps, {MAIN} | roots | ledger_roots)
    used = {module[n] for n in all_targets}
    print('# One-loop dependencies\n')
    if missing or not ledger.exists():
        print(f'**Incomplete source coverage.** {len(missing)} source modules absent from imports. '
              'Check the ledger and rebuild before interpreting counts.\n')
    print(f'{len(deps)} compiled project constants including generated helpers. '
          f'{len(main)} reached by the theorem in {len({module[n] for n in main})} modules. '
          f'{len(statement)} reached from the statement via definitions and their dependencies.\n')
    print('Additional roots include the witness, dimensional continuity, Wilson axioms '
          f'and {len(ledger_roots)} approximate ledger name matches. '
          'Modules outside these paths may serve other goals.')
    print('\nStatement reachability expands definitions and theorem types. Proof reachability also '
          'expands theorem bodies. Counts include generated helpers.\n')
    partner = {'DISFact.ctHandbag_partner_sum_eq_zero', 'DISFact.ctHandbag_partner_sum_eq_zero_anti'}
    if partner <= deps.keys():
        candidates = closure(deps, partner) - all_targets
        external = {r for n, refs in deps.items() if n not in candidates for r in refs if r in candidates}
        exclusive = candidates - closure(deps, external)
        print(f'Partner proof review (#345) found {len(partner & exclusive)} of two roots '
              f'with no outside dependency and {len(exclusive)} exclusive constants '
              f'in {len({module[n] for n in exclusive})} modules. Verify other consumers before removal.')
    listing('Axioms of the theorem', axioms)
    listing('Direct sorryAx users on the proof path', holes & main)
    listing('Direct references in the statement', set(types[MAIN]))
    listing('Additional named roots found', roots)
    listing('Compiled modules outside all selected paths', compiled - used)
    listing('Statement dependency closure', statement)


if __name__ == '__main__':
    with Path(sys.argv[1]).open() as stream:
        report(stream)
