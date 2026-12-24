- **Q-TIMELIKE — target legs with `p² > 0` at k = 2: the ladder value is 0, and [P4] looks false for such targets. DECIDED (A), on the total momentum (project lead, 2026-12-24).**
  Labels: [D] read off the definitions, [P] paper argument, [S] short numerical integral (one kinematic point), nothing in Lean. No statement was changed.

  **What happens**
  - Ladder: target leg `p`, cut gluon `l`, rung quark `k = p − l`, `l² = 0`. Both rung propagators carry `k`, one on each side of the cut: `1/(k⁴ + η²)`.
  - With `y = l⁺/p⁺`, `κ = l_T − y p_T`: `k² = (1−y) p² − κ²/y`. It vanishes at `κ² = y(1−y) p²`, so only for `p² > 0`: the leg decays into two massless partons.
  - The numerator there is `∝ k⁺ p·k = k⁺ p²/2 ≠ 0`. So the `κ` integral grows like `π/η`. [S] at `y = 0.4`, `η = 1e-2, 1e-3, 1e-4`: −607, −6035, −60322 for
    `p² = 1`; −3.656 (constant) for `p² = −1`.
  - This is a pinch (poles on both sides of the real axis). The contour deformation of B15 (b′) is for single poles and does not remove it.
  - The `η → 0` limit then does not exist for `Re ε < 0`, and `limCont` [P0.d41] gives `0` [D].

  **Which targets.** H3 (`CollinearScaling`) restricts `p⁺`, decay and Hölder continuity, not the sign of `p²`. Affected at given `x`: targets whose quark or
  antiquark pair amplitude is nonzero for `p² > 0`, `p⁺ > xP⁺`, unless its weighted integral over that region cancels. `gaussQuarkTarget` (H3.1) has such legs (B17).
  Not affected: `spacelikeQuarkTarget`, the P5.V witness (B17), and orders `k ≤ 1`, which have no rung.

  **Values for an affected target** [P]
  - `0`: the exact ladder graph, its region term `{T,x,y}`, and the PDF ladder. The matching [P4.h11.c] still holds, as `0 = 0`.
  - Not `0`: the region term `{T}` of the ladder. It uses an on-shell leg `p̂² = 0`, and has the pole of the `1 − z` part of the splitting function.
  - Single propagators (`{T,x}`, vertex graphs) give `1/(k² ± iη)`, whose limit exists. The other order-two values are not all 0.

  **Consequences** [P]
  - The PDF at order two has the pole of `2z/(1−z)₊` without `1 − z`. With the MS-bar `Z` of QCD, `pdf_finite` fails, so `FiniteFor T 2` fails.
  - `Valid` does not fix `Z`; only finiteness does. A `Z` without the `1 − z` part is `Valid`, and `FiniteFor T 2` can then hold. The region sum keeps the pole
    `(1−z)/ε ⊗ f⁰` of the `{T}` term, so the limit in **[P4] `tendsto_sum_regionTermValue` does not exist at `k = 2`: the statement looks false for this `Z` and `T`**.
    Not checked: that the remaining clauses (`dis_finite`) hold for this `Z` and `T`. If they fail, [P4] is empty for `T`, not false.
  - **Main theorem at one loop [P5.1]: not false, but empty for affected targets.** H5 `integrable` asks for an integrable 4-d ladder integrand, and `1/k⁴` is not
    integrable across `k² = 0`. I found no cut of the same forward graph that cancels it. So H5 fails for them, and P5.1 says nothing.
  - Unaffected targets: nothing changes, [P4] and [P5.1] have content.

  **Physics.** A stable target has no such legs. With a spectator system of mass `M_X ≥ M` (the target cannot decay into a massless parton and `X`),
  `p² = ξM² − (ξ M_X² + p_T²)/(1−ξ) ≤ −ξ²M²/(1−ξ) < 0`, `ξ = p⁺/P⁺`.

  **Options**
  - **(A)** Add to H3: a nonzero amplitude has `k² ≤ 0` on every quark and antiquark leg. One clause, physical for a stable target. H3 is an approved statement; the
    targets it removes are those for which P5.1 is empty now. The H3.1 witness `gaussQuarkTarget` would be replaced by `spacelikeQuarkTarget`, which has its H3 proof.
  - **(B)** Leave H3; add the same condition as a hypothesis to [P4] (and the k = 2 lemmas). P5.1 then needs a way to get it from H5, or the hypothesis as well.
  - **(C)** Leave everything and add H5 to [P4]. No new physics input, but the k = 2 proofs must derive "no pinch" from the failure of integrability.

  **Recommendation: (A).** It matches the physics, and it also removes the ring singularities of B15 on target legs. Not checked: gluon legs, and rungs at `k > 2`.

  **Lead decision (2026-12-24): option (A), on the total momentum.** New clause of H3 `CollinearScaling`: if the amplitude is nonzero, the total momentum
  leaving `T` on the left of the cut (the sum over the legs with `(legs.get j).2 = true`, as in `support` and `conservation`) has square `≤ 0`. Not leg by leg:
  with several target legs a single leg may be timelike even for a stable target. For two-leg amplitudes, quark, antiquark or gluon, the two forms agree by
  `conservation`. Physical reason: a stable target with spectator mass `M_X ≥ M`. The H3.1 witness `gaussQuarkTarget` is replaced by `spacelikeQuarkTarget`.

  **Implemented 2026-12-24** (branch `claude-h3-spacelike`): clause `spacelike` of [H3]; [H3.b1] `CollinearScalingBase` has the other clauses, for the Gaussian targets.
