#!/usr/bin/env python3
"""B184. Probe same-side q and antiquark slots in the N0 bare evaluator.

Run python3 scripts/gluon_pdf_target_order.py. No support restriction or
factorial weight is applied. The only permutation swaps the two target ports.
"""
import numpy as np

from gluon_pdf_check_d import C, D, L, make, sample


def swap_target(t, a, b):
    """Transport both ends of each line and its momentum with the labels."""
    p = list(range(t.nH))
    p[a], p[b] = b, a
    return D.Term(t.kind, t.side, [t.vtx[i] for i in p], [t.field[i] for i in p],
                  [p[t.pair[i]] for i in p], [t.mom[i] for i in p], t.K,
                  lsq=t.lsq, extra=t.extra, eta=t.eta, den=t.den)


def pre(t, mask, *, legacy=False):
    hs = t.hList(t.verts('T')[0])
    assert len({t.side[t.vtx[t.pair[h]]] for h in hs}) == 1
    assert sorted(t.field[h][0] for h in hs) == ['Q', 'q']
    # B184 uses species order for same-side pairs. Keep the original
    # enumeration as a negative control for the previous definition.
    if not legacy:
        hs.sort(key=lambda h: t.field[h][0] != 'q')
    # Colour delta and a symmetric spin projector, independent of momentum.
    # The mask supports only the descriptor list starting with a quark.
    on = not mask or t.field[hs[0]][0] == 'q'
    return D.gluonOpPre(t, (np.eye(3), np.diag([int(on), 0, 0, 0])), 4., hs)


def main():
    count = 0
    for g, _ in L.enumerate_gluon(2, contacts=False):
        if L.legs(g) not in ('qq~/-', '-/qq~'):
            continue
        # Reverse the sample momenta to give positive operator plus momentum.
        fx = {n: tuple(-x for x in p)
              for n, p in sample(g, 4, np.random.default_rng(9)).items()}
        t, legs = make(g, fx, eta=.1)
        u = swap_target(t, *legs)
        assert C.support_zero(g) and t.K > 0
        control = pre(t, False)
        np.testing.assert_allclose(control, pre(u, False), rtol=1e-11, atol=1e-11)
        before, after = pre(t, True, legacy=True), pre(u, True, legacy=True)
        assert abs(control) > 1 and abs(before - after) > 1
        current = pre(t, True), pre(u, True)
        np.testing.assert_allclose(current, control, rtol=1e-11, atol=1e-11)
        print(L.legs(g), 'old difference', abs(before - after),
              'B184 difference', abs(current[0] - current[1]))
        count += 1
    assert count == 4


if __name__ == '__main__':
    main()
