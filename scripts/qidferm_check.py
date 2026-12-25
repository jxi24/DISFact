"""Q-IDFERM: sign of a cut graph with open quark chains between target slots (run: python3 -B -I).

Exact sign = (Grassmann reordering of prod_chains psibar(end) psi(start) into reverse slot order, right-side
slots leftmost, the field order of G.29 for one pair) * (-1)^(cut quark lines whose fermion flow runs right to
left: a path-ordered contraction there is -pslash_phys, while the evaluators use +pslash_phys, GE.E10a).
Claims: exact = (-1)^(crossings + returns), returns = min(#LR, #RL) side changes per chain;
closed loops: exact = -1 (Wick) * (-1)^(right-to-left cut lines) = (-1)^(1 if uncut else RL - 1) (Q-CUTSIGN, GE.E12b);
crossings alone is odd under the exchange of two neighbouring slots of one species and side (G.29g)."""
import itertools, random
random.seed(1)

def perm_sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))

def crossings(ch):
    iv = [tuple(sorted(c)) for c in ch]
    return sum(a[0] < b[0] < a[1] < b[1] or b[0] < a[0] < b[1] < a[1] for a, b in itertools.combinations(iv, 2))

def returns(p):
    s = [int(x) for x in p]                       # 1 = left of the cut
    d = [b - a for a, b in zip(s, s[1:])]
    return min(d.count(-1), d.count(1)), d.count(1)   # second: right -> left cuts

n_exact = n_swap = 0
minus_returns = 0
for _ in range(60000):
    n = random.randint(1, 4)
    qs, qb, paths = [], [], []
    for _c in range(n):
        p = [random.randint(0, 1) for _ in range(random.randint(1, 5))]
        paths.append(p); qs.append((1 - p[0], 0, random.randint(0, 1))); qb.append((1 - p[-1], 1, None))
    legs = [(q[0], q[1], random.random(), ('s', i)) for i, q in enumerate(qs)] + \
           [(q[0], q[1], random.random(), ('e', i)) for i, q in enumerate(qb)]
    legs.sort()                                   # GE.E11: left first, then quark before antiquark; ties free
    pos = {l[3]: j for j, l in enumerate(legs)}
    ch = [(pos['s', i], pos['e', i]) for i in range(n)]
    order = [x for s, e in ch for x in (e, s)]    # psibar(end) psi(start)
    exact = perm_sign([-x for x in order]) * (-1) ** sum(returns(p)[1] for p in paths)
    r = sum(returns(p)[0] for p in paths)
    assert exact == (-1) ** (crossings(ch) + r), (legs, ch, paths)
    minus_returns += r % 2; n_exact += 1
    for j in range(2 * n - 1):
        if legs[j][:2] == legs[j + 1][:2]:
            f = {j: j + 1, j + 1: j}
            sw = [(f.get(s, s), f.get(e, e)) for s, e in ch]
            assert (crossings(sw) - crossings(ch)) % 2 == 1; n_swap += 1
print(f"exact = (-1)^(crossings + returns): {n_exact} cases, {minus_returns} with an odd number of returns")
print(f"crossing sign flips under exchange of identical neighbours: {n_swap} cases")
# Bhabha interference: chain 1 (slots q=0, qbar=1, both left) runs L R L; chain 2 (2, 3, both right) stays right
print("Bhabha s-t interference: crossings", crossings([(0, 1), (2, 3)]), "returns", returns([1, 0, 1])[0], "-> sign -1")
# closed loops: sides of the vertices around the loop; every cut loop crosses equally often in both directions
n_loop = n_odd = 0
for n in range(1, 13):
    for p in itertools.product([0, 1], repeat=n):
        d = [b - a for a, b in zip(p, p[1:] + p[:1])]
        rl, lr = d.count(1), d.count(-1)          # right -> left, left -> right
        assert rl == lr
        exponent = 1 if rl == 0 else rl - 1       # uncutFermionLoops + loopReturns
        assert -1 * (-1) ** rl == (-1) ** exponent
        n_loop += 1; n_odd += rl > 0 and (rl - 1) % 2
print(f"closed loops: exact = (-1)^(1 if uncut else RL - 1): {n_loop} loops, {n_odd} cut loops with sign -1")
