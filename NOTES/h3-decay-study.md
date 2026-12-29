# H3 `decay` at large x: study for issue #366

**Update 2026-12-29:** adopted with `1/2 < η` and implemented in Lean (#374, `Q-H3-LARGEX.md`). The study below describes the clause before the change.

Tags: **[L]** read off from the Lean source, **[P]** paper argument, **[N]** numerical (`scripts/h3_decay_check.py`, 40 s).
**No Lean was compiled.** Nothing here changes H3; section 5 is a proposal for the project lead. FR = `DISFact/Graphs/FeynmanRules.lean`, other files are in `DISFact/Assembly/`.
Notation: `ξ` = total plus fraction leaving `T` on the left, `M` target mass, `S = 1 + (|k²| + k_T²)/m²`, `w_N = ∏ S_j^(−N)`.

## Result
- **Recommendation (A):** split `decay` in two parts with one `η`:
  (1) every `N`, constant `C(δ, N)`, for `ξ ≤ 1 − δ`; (2) one power `N₀ > 3/2` with a constant uniform up to `ξ = 1`.
- The Hölder clauses need no change: their constants already depend on the margin [L].
- The present clause implies the new one (take `N₀ = 2`), so H3 gets weaker, the main theorems cover more targets, and every existing witness stays valid [P].
- With a mass gap the new clause allows `f⁰ ~ (1−ξ)^b` for every `b > 2`, so also `b = 3` [P, N].

## 1. Uses of the clauses
For a two-leg amplitude at `(k, k)` power `N` gives `S^(−2N)`. "Total" is this power of `S`. The columns "Lean power" and "statement" are [L].
"Need" is my judgement [P]: the smallest total for which the same integral converges.

**(a) Constant uniform up to `ξ = 1`**

| Place | Lemma | Lean power | Need (total) |
|---|---|---|---|
| `TreePdfHolder:111` | [P4.h14.b8] `exists_holderDensity_amp`, bound on `[δ, 1]` | N = 2, total 4 | > 2 |
| `PartnerIdentityIntegrable:226`, `:530` | [R.15a.3.p2j.h114], [p2m.h83], one-cut handbag | N = 3/2, total 3 | > 2; total 3 is given by (2) |
| `BornHandbagLimit:95` | [H.B1.h20] `BornAmp.bound`, `k⁺ ≥ A₀` | N = 3; bound used has total 4 | > 2 |
| `OrderTwoLadderAmp:68` | [P4.h11.c3.g.h17] fills `LadderAmp.decay` (`∀ N`, all `p⁺ > X`) | every N | see the next two rows |
| `HardKernelRealTopLimit:160` | [P4.h13.reg.c.u.c] `hB.decay 5` | total 5 = 4 + 1 | > 2 + \|Re ε\| |
| `OrderTwoLadderFubini:49-52` | [P4.h11.c3.g.h15] `decay 6` | total 6 = 4 + 2 | > 3 + \|Re ε\| |
| `BornCatEarsLimit:528` (`DecayAt`) | [H.B1.h54], tree cat's ears, 4 legs | N = 4 per leg | N > 1 per leg, using both legs of a pair [P, N] |
| `UVCatEarsCtFGHintMeas:211` | [R.15a.3.E.h2w74], 4 legs, two loops | N = 4 per leg | same |

The convolutions at fixed x and all integrals over `k⁺` up to `P⁺` are in (a). The ladder sets the threshold: its numerator has one more power
of the virtuality (`B₂ ·` mass in `ladA2`) and `mass^(−ε)`; so `2N₀ > 3`, and `|ε|` must be below `2N₀ − 3`.

**(b) A margin `1 − ξ ≥ δ` is enough**

| Place | Lemma | Lean power | Why |
|---|---|---|---|
| `WitnessDimReg:1437` | [P5.V.d1] | 2 | fixed `A < P⁺` in the statement [L] |
| `OrderOneWardH3:415` | [P4.h8.w.h18] | 4 | total fixed at `A`; both callers have `A < P⁺` [L]. The gluon leg alone runs up to `±P⁺` |
| `PartnerIdentityProjectedDecay:203`, `PartnerIdentityAntiProjectedHi:58` | [p2j.h249], [p2m.h137] | 2 | fixed `A`; all nine callers have `A < P⁺` (one as `A < 1` for the witness) [L] |
| `WilsonOneVertexKernel:206`, `:303`, `:484`, `WilsonOneVertexForm:240` | `LegAmp`, fixed `X < P⁺` | N+2, 5, every N | [L] |
| `OrderTwoLadderExchange:206` | [P4.h11.c3.g.h7] `mixedMass` | N+2, every N | fixed `p⁺ ≠ P⁺` [L] |
| `Regions/SpacelikeWitness:80` | [H3.3.c] `interior_amp_le` | every N | `InteriorConserving δ` [L] |

**(c) Pass the clause on:** `OrderTwoLadderExchange:48` (finite sums), `OrderTwoAntiRegion:105` (conjugate target), `Regions/Hypotheses:755, 766, 885`,
`Regions/SpacelikeWitness:137` (weighted targets). They work for any clause of this shape [P].

**(d) Hölder clauses** [L]: `holder` at N = 2 (`TreePdfHolder:110`), N = 0 (`PartnerIdentityIntegrable:75`, continuity, about 9 callers);
`holder_gluon` through `holder_gluon_single` (FR:382) at N = 4 in `OrderOneWardH3:294, 550`, and in `WilsonPole:350`; the rest pass it on. All are at a margin δ.
So "every `N`" stays harmless there: for `ξ ≤ 1 − δ` a mass gap forces nothing.

So the powers fall into two groups: every `N` is needed only at fixed `k⁺`, and near `ξ = 1` a small fixed power is enough.

## 2. Forms compared
| | Form near `ξ = 1` | With a mass gap | Verdict |
|---|---|---|---|
| present | every `N`, uniform | `f⁰` below every power of `1−ξ` | too strong |
| **A** | `C w_{N₀}`, one `N₀ > 3/2` | `f⁰ ≤ C(1−ξ)^(2N₀−1)`: `b > 2` | **recommended** |
| A′ | `C w_2` (N₀ fixed at 2) | `b ≥ 3` | one constant fewer; the total-4 lemmas stay; loses fits with b = 2.7, 2.8 |
| B | `C (1−ξ)^β ∏(1 + ((1−ξ)\|k²\| + k_T²)/m²)^(−N)`, every `N`, `β > 1` | `f⁰ ≤ C(1−ξ)^(β−1)`: `b > 0` | natural scale, but see below |
| C | (1) with `C(δ) = C_N δ^(−M_N)`, no part (2) | any `b` | alone it does not bound `f⁰` near 1, so B10 is open again |

- **Why `1−ξ` in B:** with a gap `(1−ξ)|k²| ≥ ξ²M²` and it does not blow up. For the target of section 3 this weight works for N = 6 and β = 2, 4 [N].
- **Against B:** the prefactor is needed (without it `f⁰ ≲ 1/(1−ξ)`), it forces `f⁰(1) = 0`, and the present clause does not imply it: the witnesses, whose density is
  not 0 at `k⁺ = P⁺` (B135 item 2), would have to be rebuilt. The majorants would depend on `ξ`, so all proofs in (a) change more. B is the fallback if `b ≤ 2` must be covered.
- **A and B10:** `∫dk⁻d²k_T S^(−2N₀) < ∞` needs `2N₀ > 2`. So the tree PDF is finite and bounded on `[δ, 1]`. A value `f⁰(1) = 0` is allowed, not forced. [P]
- **The margin is on the total `ξ`, not on each leg.** Reason: `OrderOneWardH3` lets the gluon leg run to `±P⁺` at fixed total, and the mass gap constrains only the total momentum.
  I know of no kinematic reason for a problem when a single leg reaches `P⁺` at `ξ ≤ 1 − δ`; not studied further. [P]
- **Order of the quantifiers:** `N₀` is chosen before legs, spins and colours, so finite sums share it.
- **PR #306** (`gluon_zero`, branch `claude-b161-h3clause`): compatible as far as I can read it. Its size bound (every `N`, with the `K` and `ρ` factors) and its Hölder bound have constants that depend
  on the margin `δ₀` of the total fraction, the same idea as part (1). It does not touch `decay`. Textual conflicts are possible in FR, `Regions/Hypotheses`, `SpacelikeWitness`, `OrderTwoAntiRegion`.

**Fitted sets** (exponents from `NOTES/pdf-sets.md`, u_v at Q0): CT18 3.1, NNPDF4.0 3.6, MMHT/MSHT 2.8/2.7: all pass `b > 2`. NNPDF replicas range from 0.7 to 3.9, so some fail.
Other flavours and the gluon were not checked against `b > 2`.

## 3. Explicit target
`T.amp = A(k) γ⁻ δ_cc'` on one quark pair `[(quark f, true), (antiquark f, false)]` at equal momenta, 0 on all other leg lists, with `s = (P − k)²` and

    A(k) = ξ^(−1/2) (1−ξ)^4 h(s/M²) exp(−k_T²/M²),   0 < ξ < 1,   h a smooth bump on [1.5, 4].

- `s > M²`, so `spacelike` and the mass gap hold. `η = 3/4`. Support, conservation and the gluon clauses hold trivially. [P]
- `ds = −2P⁺(1−ξ)dk⁻` gives `f⁰(ξ) ∝ ξ^(−1/2)(1−ξ)³`. [P]; direct integration over `k⁻, k_T`: exponent 3.002 [N].
- Part (2) with `N₀ = 2` (and 1.75): `sup |A| S^(2N₀)` stays bounded for `1−ξ` from 1e-2 to 1e-6 [N].
- Part (1): finite for N = 3, 6, 10 at each δ, growing like `δ^(−(2N−4))` [P, N].
- The present clause fails: the supremum grows like `(1−ξ)^(−2)` at N = 3 and `(1−ξ)^(−8)` at N = 6 [N].
- `holder` with `α = 1`, N = 6, δ = 0.05: quotient stable for steps 1e-3 to 1e-5 (random sample) [N].
- **Controls that must fail, and do:** `(1−ξ)²` in place of `(1−ξ)^4` (`f⁰ ~ 1−ξ`) violates part (2) already at `N₀ = 3/2`; the ladder integral diverges for `N₀ = 3/2`, `|ε| = 0.05`.

Not shown: H1 and H4/H5 (or their replacement) for this target.

## 4. Does a mass gap rescue H5 `integrable` (B103)?
For two legs with `s ≥ M²`: `k⁻ = [M² − (s + k_T²)/(1−ξ)]/(2P⁺) ≤ −ξM²/(2(1−ξ)P⁺)` [P, N].

- **Shown [P]:** at fixed `ξ > 0` a two-leg amplitude is zero near `k⁻ = 0`. The `1/|k⁻|` found in B103 for the vertex graph (case "p2", where the cut quark fixes `k⁺`) is then bounded.
  This removes that one obstruction. It does not prove H5 for these graphs: their other regions were not studied here.
- **`ξ → 0`, two legs:** `∫dk⁻d²k_T |A|/|k⁻|` stays bounded if the spectrum in `s` is a bounded density down to `M²` (3.88 at ξ = 1e-8, 3.74 at 1e-2), and grows like `log(1/ξ)` for a line at
  `s = M²` [N]. Times a growth `ξ^(−2(1−η))` this is integrable in `ξ` only for `η > 1/2`. For the vertex graph `ξ ≥ x`, so the limit is not reached. [P]
- **More legs: no help.** The gap constrains the total momentum `K`, not each leg. In the cat's-ears vertex N1 of B103 the amplitude has four quark legs and the singularities are at `k⁻ = 0` or `p⁻ = 0` of single
  legs; `K⁻ < 0` allows both. So a gap clause does **not** make H5 `integrable` true for N1. [P]
- **Conclusion:** a mass-gap clause alone does not make H5 satisfiable for a general stable proton, and this study gives no reason to add one. The weaker hypothesis in #342, #343 stays the way forward.

## 5. PROPOSAL for the project lead (not implemented)
Old (FR:340; the same text in `CollinearScalingBase`, `Regions/Hypotheses.lean:727`):

    decay : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ legs spins colors, ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤
        C * T.decayWeight N ks

New (not compiled):

    decay : ∃ η N₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧ ∀ legs spins colors,
      (∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
        (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ →
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤
          C * T.decayWeight N ks) ∧
      ∃ C : ℝ, ∀ ks, (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤
        C * T.decayWeight N₀ ks

`holder`, `holder_gluon` (or `gluon_zero` of #306), `spacelike` and the other clauses: unchanged. The docstring sentence "falls off faster than any power … uniformly" becomes
"faster than any power at a fixed distance from `ξ = 1`, and with one power `N₀ > 3/2` uniformly up to `ξ = 1`". This revises part of the B10 decision, so it needs the project lead.

**Cost [P], by inspection only.** No main-theorem text changes, only the meaning of H3.
1. *New helpers:* old clause ⇒ new clause (keeps the witness proofs); integrable majorant for `(1 + |k⁻| + k_T²)^(−s)`, `s > 2`, in place of the fixed total 4.
2. *Read the clause differently, small:* all of (b) and (c). [p2j.h249] and [p2m.h137] get the hypothesis `A < P⁺`; [P4.h8.w.h18] too.
3. *`LadderAmp`:* `decay` becomes two fields (every `N` for `p⁺ ≤ P₁ < P⁺`; total `s₀ > 3` for all `p⁺ > X`). Definition used in 7 files, about 35 places.
4. *Reprove the bound with a general exponent:* `exists_wilPhi_bound`, `exists_ladPhi_bound`, `treeDom` and [P4.h14.b4], `BornAmp.bound` with [H.B1.h10] and the lemmas after it.
   The 3/2 lemmas in `PartnerIdentityIntegrable` need only `w_{N₀} ≤ w_{3/2}`.
5. *ε range:* `exists_ladPhi_bound` and `integrable_ladPhi` hold for `‖ε‖ < min(1, 2N₀ − 3)` instead of `‖ε‖ < 1`. The ladder sums are stated for ε near 0 (`𝓝[≠] 0`) [L];
   whether every lemma in between can take the smaller range was not checked.
6. *Largest piece:* the 4-leg majorants (`loopW`/`legW` at N = 4, `chainU`, `legB`). They now use one leg of each pair; at `N₀` near 3/2 both are needed. For `N = 1.6` the pair integral still
   falls like `(y⁻)^(−0.48)` (N = 4: −0.51) [N].

**Decision needed:** (A) with `N₀ > 3/2` (recommended); (A′) `N₀ = 2`; (B) if exponents `b ≤ 2` must be covered; or (0) leave H3 as it is and state in the paper that large x is outside the scope
of `T`. (0) needs no work now and does not block a later change.

## Not checked
- No Lean elaboration of the new clause, no proof redone; "need" and the cost list are by reading.
- Lemmas between `exists_ladPhi_bound` and the ladder sums: not read.
- Targets with three or more legs near `ξ = 1`: only the kinematics of the total, and one pair integral (`y_T = 0`, `η = 1/2`).
- Order two beyond the listed uses, the two-loop programme, and unmerged branches other than #306.
- Collins: a text search found nothing on the behaviour at `ξ → 1` that settles the clause; the search was short.
