# Study B: the `C¹ ⊗ f⁰` half of [P4] at k = 2 and the final assembly (2026-12-26)

**Summary**
1. **[P4] is false as stated at k = 2** (paper argument): `Valid` + `FiniteFor T` do not fix `Z⁽¹⁾`, but `coeff` depends on it. Two counterexample schemes in §1. H2 needs one more clause. Decision needed.
2. **[P4] is stated for every `k ≤ K`.** Its `sorry` covers all `k ≥ 2`, so a proof at k = 2 leaves it. The only user has `k ≤ 2`. Split off a `k ≤ 2` theorem (§2).
3. The region evaluator, transliterated with an H3-type amplitude, reproduces `w · C¹ kernel ⊗ f⁰` with absolute normalization: real cuts to 2e-7 or better, the vertex to the `η → 0` rate (§3).
4. The change of variables is two linear substitutions and two Fubini swaps. H3 is enough at `Re ε < 0`; the continuation to `ε = 0` needs `holder` (§3).
5. All counterterms cancel for `δ₁ = δ₂`: `2δ₁ − δ₂ − δ₂ = 0` on each side separately. This is why `quarkKernel` has none (§4).
6. `F₁` is cheap: `K₁ = ½ K₂ − L_ε`, with `L_ε` regular and without a pole (§5). The gluon channel needs only `f⁰_g = 0` (§5).
7. The pole × O(ε) product needs no rate beyond H3, because `pdfBare T 0` does not depend on `ε` (§6).
8. The three `sorry` definitions are not reached at `k ≤ 2`, only present. Fixes in §7.

Labels: [L] proved in Lean, [D] definition, [P] paper, [S1] `scripts/study_b_region_kernel.py`, [S2] `scripts/study_b_checks.py`, [E] `scripts/p4_k2_end_to_end.py` (not redone).
Notation: `B_a` = Born value `e_f² (½ | 1)`, `w = i.weight x`, `ρ = μf/μr`, `S = msbarFactor ε`, `δ₁, δ₂` = `ct (ctCurrent f 1)`, `ct (ctQuark f 1)`.

## 1. Obstruction: `Z⁽¹⁾` is not pinned
[D] `coeff ren 1` is chosen from the limit of `F̂ − C⁰ ⊗ (ρ^{−2ε} Z⁽¹⁾ ⊗ φ)` for all smooth `φ` ([A.1e], [A.1f]; `Coefficient.lean:67, 77`). If there is no regular limit it is `0` ([A.1g]).
[D] `Valid.Z_msbar` asks for a pure pole at each fixed `z`; the neighbourhood of `ε = 0` may shrink with `z`. `pdf_finite` constrains only `Σ_b Z_ab ⊗ f⁰_b` for the one target `T`.

| Scheme | Allowed because | `coeff ren 1` | Effect |
|---|---|---|---|
| (a) `Z_qq.reg = standard + S·b_ε`, `b_ε = 1/‖ε‖` on `(z₀ − ‖ε‖, z₀)`, else 0 | at fixed `z`, `b_ε(z) = 0` near `ε = 0` | limit has the extra term `−B φ(x/z₀)/z₀`, an atom at `z₀`: no `CoeffFn`, so `0` | `pdf` at k = 2 stays finite, shifted by `f⁰(x/z₀)/z₀` |
| (b) `Z_uu = standard + D`, `Z_ud = −D`, `D = S/ε · δ(1−z)`, target with `f⁰_u = f⁰_d` | the pdf change is `D f⁰_u − D f⁰_d = 0` | pairing for `u` gets `−B_u S/ε φ`: no limit, so `0` | `pdf` unchanged |

- [S2] part 3: (a) `b_ε ⊗ f (x)` = 0.110764, 0.126821, 0.128105, 0.128230 for `ε = 10⁻¹…10⁻⁴`, against `f(x/z₀)/z₀` = 0.128244. (b) pdf change 0; pairing change −0.79, −6.7, −66 for `ε = 10⁻¹, 10⁻², 10⁻³`.
- In both cases the left side of [P4] keeps `C¹ ⊗ f⁰` and the right side has lost it. In (a) with `x > z₀` the shift vanishes too, so nothing compensates.
- Condition of the argument [P]: some H3 target obeys `FiniteFor T 2` with the standard `Z`, with `C¹ ⊗ f⁰ ≠ 0` at some `x` (for (b): and `f⁰_u = f⁰_d`). This is what [P5.V] is meant to supply; it is not proved.
- **[P5.1] itself is not refuted.** Its `C` is existential and may depend on `ren`. For (b) the textbook `C¹` works. For (a) a bump of width `→ 0` in `μr/Q` could work. I did not settle (a). [P5.1a] fails with [P4], since it uses `coeff`.

**Fixes** (each changes H2 or [P4], so the project lead decides):
- **(A), recommended:** new clause in `MSbarScheme.Valid`, in the style of `ct_ward`:

      Z_one : ∀ a b : Parton th.nf, a ≠ .gluon → b ≠ .gluon →
        ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.Z 1 a b ε = if a = b then FR.expectedZ1qq ε else 0

  This is Q-H3's decided value, with one neighbourhood for all `z`. Consistent with `Z_msbar`. `Splitting.lean` imports only `FeynmanHelpers`. [H2.v14] `oneLoop c P` is then valid only for this `P`, so `Vacuity.lean:128` changes.
- (B) the same as a hypothesis of [P4], [P5.1a], [P5.1]. The main theorem gets longer.
- (C) only make `Z_msbar` uniform in `z`. Not enough: (b) survives.
- (D) replace `coeff ren 1` in [P5.1] by the explicit textbook function. Then the charge-weighted sum follows from `dis_finite` [P], but (a) stays open and `coeff` leaves the theorem.

With (A) nothing has to be derived from `pdf_finite`. The sentence "`Z¹` is not free" in `design-p4-k2-kernel.md` §1 is too strong.

## 2. Obstruction: the range of k in [P4]
[D] `Factorize.lean:641`: `{K} (hfin : FiniteFor T K) {k} (hk : k ≤ K)`; the last branch (line 665) is every `k ≥ 2`. For `k ≥ 3`, [P4.d1.2] is not available (`k ≤ 2`) and for even `k ≥ 4` `coeff` has a `sorry` body.
Fix without changing a statement: new theorem **[P4.le2]** with the extra hypothesis `k ≤ 2`, used in `oneLoop_bound_of_R15_P4_P3` (which has `hk : k ≤ 2`). [P4] then stays TODO, off the one-loop path. About 20 lines.

## 3. [P4.h13 region]: `T_{T}Γ` = weight × kernel ⊗ `f⁰`
### Statement, per graph `Γ₀` ∈ {`ladder`, `outer m (!m)`, `struck none`, vertices}, summed over labellings
For `Q > 0` there is `r > 0` with, for all `0 < ‖ε‖ < r`:
`Σ_Γ evalD radialDimReg (regionTermExpr … {T}) ε = w · conv (Σ_Γ disOneLoop th radialDimReg ct (.quark f) Γ i Q μr ε) (ren.pdfBare T 0 (.quark f) μr ε) x`.
For `ctCurrent`, `ctStruck` the shape is `.tree`: no hard loop, no `limCont`, the Born computation times `ct` or `−½ ct` ([GE.15r]); valid at every `ε`.

### Real cuts, `Re ε < 0`
With `q̂ = (−xP⁺, q⁻)`, `q⁻ = Q²/(2xP⁺)`, `t = l_T²`, `l⁻ = t/(2l⁺)` [D]:
`(2π)^{−8+2ε} μ^{2ε} (4π)²/(4π) ∫dk⁻d²k_T ∫dl⁺ ∫d^{2−2ε}l_T (π/l⁺)(π θ/(q⁻ − l⁻)) H(k̂⁺, l) ρ(k̂⁺, k⁻, k_T)`, `k̂⁺ = l⁺ + xP⁺ + t/(2(q⁻ − l⁻))`, `ρ` = `T.treeQuarkDensity f`.
1. `TwoCut.termEvalDBlobAt_eq` [L] (`TwoCutValue.lean:218`) gives this form. It is stated for any graph; here the hard cut momentum contains `l`, so a variant is needed (its factor is `π/q⁻`; now `π/(q⁻ − l⁻)`).
2. `splitDR` = Lebesgue integral in `(v, ρ)`: at fixed `l⁺ > 0` the integrand has compact support in `t`, and `−2ε` has positive real part [P]. **Correction (section 11, B136):** this also needs every radial slice to be `RadialAdmissible`; [H3] does not give that.
3. `η → 0`: every propagator is spacelike or timelike off its zero, `|1/(D ± iη)| ≤ 1/|D|`, so the `η = 0` integrand dominates [P]. Do it after the trace: single terms are worse than the sum (`1/u²` cancels).
4. Fubini: move `∫dk⁻d²k_T` inside. Majorant: `|H| ×` `treeDom T x` (`TreePdfHolder.lean:20`), integrable by `integrable_treeDom` [L]. Since `ξ ≥ x`, H3 `decay` suffices. Result `(2π)⁴ f⁰(k̂⁺/P⁺)`.
5. At fixed `l⁺`: `t = 2l⁺q⁻u`, `0 < u < 1`. Then `k̂⁺ = xP⁺ + l⁺/(1−u)`. Swap. At fixed `u`: `l⁺ = (1−u)(ξ−x)P⁺`. Both maps are linear; no two-dimensional change of variables.
6. In `(ξ, u)`, `z = x/ξ`: the majorant is `(1−z)^{−1−Re ε} (u(1−u))^{−Re ε}(1/u + 1)` times a bounded function. Integrable for `Re ε < 0`.
7. The `u` integral is `yInt` of `HardKernelRealPair.lean`; the traces are those of the partonic side with `p = ξP⁺`: ratio 1 (`F₁`), `ξ` (`F₂`), exact [E part 2].

### Virtual vertices
The outer integral separates: `k̂⁺ = xP⁺`, no H3 bound is needed beyond the one for `f⁰`. After the `l⁻` residue, `X = l⁺/k̂⁺ ∈ (0,1)`, `Δ = X(1−X)Q²`, the `l_T` integral gives
`[n₁(−iη)^{−ε} − n₂(Δ − iη)^{−ε}]/Δ`. Uniform bound with `σ = −Re ε ∈ (0, 1)`: `|(Δ+a)^σ − a^σ| ≤ CΔ^σ`, so the `X` integrand is `≤ C X^{σ−1}(1−X)^{σ−1}` [P]. Split the scaleless part off only after this bound: alone it diverges at `X → 0, 1`.
`endpointDR` is not used on the region side (Lebesgue `l⁺`, [GE.E29n]) but is used on the partonic side; for `Re ε < 0` `EndpointFamily` lemmas (`Endpoint.lean:436`) identify them.

### Continuation
`limCont` needs a `G` with `MeromorphicNFOn` on a ball. Take `conv (closed CoeffFn) f⁰ x`, made normal-form; for `Re ε < 0` it equals `∫_x^1 dz/z R(z) f⁰(x/z)`.
Analyticity of `ε ↦ ∫_x^1 (1−z)^{−1−ε} z^{k+ε} (f⁰(x/z)/z − f⁰(x)) dz` holds for `Re ε < α`: this uses H3 `holder` through `exists_treePdf_holderAt` [L]. Without Hölder continuity there is no continuation in general and `limCont` would be `0`.
At `ε = 0` each graph has a pole, so `limCont` is `0` there; irrelevant under `𝓝[≠]`.

### Numerical check [S1]
`x = 0.3`, `Q = 2`, `P⁺ = 1.7`, `m = 0.8`; `ρ = ξ^{1/2}(1−ξ)³ min(1, max(0, −k⁻)) e^{−(|k²|+k_T²)/m²}` (spacelike support, not a product in `ξ, k⁻, k_T`).

| Quantity | `ε = −0.3` | `ε = −0.45` |
|---|---|---|
| Born term / (`w B f⁰(x)`), anchor | 1 to 1e-12 | — |
| `ladder`, `F₁`, 24/40/56 nodes | 0.99998543, 1.00000211, 0.99999984 | 0.99999566, 0.99999976, 0.99999998 |
| `outer` (both), `F₁` | 1.00000011, 0.99999998, 1.00000001 | 1.00000005, 1, 1 |
| `struck none`, `F₁` | 0.99999451, 1.00000077, 0.99999996 | 1.00000107, 1.00000004, 1.00000001 |
| vertex, `|V(η)/F_V − 1|`, `η = 10⁻³, 10⁻⁶, 10⁻⁹, 10⁻¹²` | 0.36, 0.076, 0.013, 0.0022 | 0.15, 0.012, 7.8e-4, 4.6e-5 |

- `F₂` agrees equally well. The vertex approaches like `η^{−Re ε} ln(1/η)`; the quadrature error is below 1e-8. This is agreement in the limit, not at finite `η`.
- Controls: `k̂⁺` without `t/2(q⁻−l⁻)` gives ratio 9.3. At `Re ε = +0.2` the vertex grows (245, 2.4e3, 1.6e4): only the continuation exists.
- Not covered: enumeration, labelling and colour factors (set by hand), finite `η` for the real cuts, complex `ε`, antiquarks.
- **Nested terms** `T_A T_{T}Γ` [P], not run: on `k̂ = (k̂⁺, 0, 0)` the only scale is `η`. The `l_T` integral is `c (ηl⁺/k̂⁺)^{−ε}` for the real cuts, and the extra `(l⁺)^{−ε}` makes `dl⁺/l⁺` integrable, so the value is 0 as `η → 0` for `Re ε < 0`. For `Re ε < 0` the `l_T` integral is itself a `splitDR` continuation (UV divergent), so step 2 above does not apply; use the propagator closed forms.

## 4. [P4.h13] δ sum
Values from Lean: `ctCurrent` `ct · e_f²` per side (`HardKernelCt.lean:631, 713`), cut-line `ctQuark` `½(ct · (−e_f²))` per side (`:874, :1050`), residue `−δ₂ B`, vertices `2 e_f² F_V` (`sum_oneCut_noCt`), real `e_f² realC2Coeff` (`realEmission_oneLoop`).

| Side | counterterm coefficient of `B δ(1−z)` | total for `δ₁ = δ₂` |
|---|---|---|
| partonic DIS | `2δ₁ − δ₂` (graphs) `− δ₂` (residue [G.37.E22]) | 0 |
| partonic PDF, `q` in `q` | `−δ₂` (residue) `+ δ₂` (`pdfFieldCt`) | 0 |
| region terms | `2δ₁ − δ₂` | `δ₂` |
| `B · pdfBare₂` | graph sum `+ δ₂` | the same `δ₂` |

So step 4 of the old plan is `ct_ward` on the partonic side alone. The `+δ₂` left on the region side is the `pdfFieldCt` term of `pdfBare_two`. (`design-p4-k2-kernel.md` §1 writes `K_ε` with `2δ₁ − δ₂` and `pdfBare₂` without its `δ₂`: the older bookkeeping.)
[S2] part 2: `R + V` and the full `δ` coefficient vanish to 1e-13 at `ε = 1/7, −1/9, 1/50`; without the residue −9.1, +7.2, −52.
- **y20–y36**: transport as `VertexData.disOneLoop_relabel`. The number of labellings is `nV! nH!`: a quark line through the unique target is rigid (`card_labellings_of_rigid_legs` [L]).
- **Gap:** `realEmission_oneLoop` is a pairing at `Re ε < 0`. `coeff` needs the pairing on a full punctured neighbourhood. Use the `CoeffFn` identity instead: `disOneLoop_plus_relabel` [L] (`HardKernelRelabelValue.lean`) gives `delta = endpointRegAny plus 1` and `plus` for all `0 < ‖ε‖ < 1`; add linearity of `endpointRegAny` on `IsPoly` (`isPoly_real` [L]).

## 5. [P4.h14.e]
**`F₁`.** Per graph `F₁ = F₂/(2z) − (P̂P̂ trace)/P̂_t²`, exact in `d` from [GE.E23b]. Only the ladder has a `P̂P̂` trace: `8(1−ε) z (1−u)` with density `p̸/2` ([S2] part 1: ratios 1, 0, 0 at three rational points). Hence

    K₁(ε) = ⟨½ δ(K₂), ½ plus(K₂), −L_ε⟩,   L_ε(z) = C_F S μr^{2ε} (Q²)^{−ε} ((1−z)/z)^{−ε} · 4(1−ε) z · Γ(2−ε)Γ(1−ε)/Γ(3−2ε),   L_0 = 2 C_F z.

[S2]: closed form = difference of the profiles to 12 digits at 4 points; vertex ratio `F₁/F₂ = ½`. The limit `C₁ = (C₂ − 4C_F z)/2` is Collins (9.47) [E].
Majorant: `‖L_ε‖ ≤ M (z(1−z))^{−s}` for `‖ε‖ ≤ s ≤ ½`, integrable on `[x, 1]`. It enters `tendsto_conv_of_dominated` as `br`. No new analysis.
**But** all of [P4.h13.v–z] is proved for `.F2` only. Prove [P4.h14.e0] first: `disOneLoop … .F1 = ½ disOneLoop … .F2 − ⟨0-part⟩`, from `photonSplit` and linearity of `disTwoBody` in `(a, b)`; then the `.momenta` trace vanishes for every graph except the ladder.
**Gluon.** `coeff ren 1 i .gluon` is a nonzero function (fusion), but [P4] pairs it with `pdf ren T 0 .gluon`. That is `0` in the present evaluator: gluon-operator terms have value 0 ([GE.15] docstring). Needed: `pdfBare T 0 .gluon = 0` (as `pdfPreIntegrandD_eq_zero_of_gluonic`, `OrderOnePdf.lean:21`) and `conv C 0 x = 0`. `C⁰_g = 0` [L] removes the gluon PDF at k = 2, and the region side is 0 by scope (`evalD_gluonTarget` [L]). No gluon kernel is needed. This makes the gluon channel vacuous (B94 item 7); the paper should say so.
**Antiquarks.** `disOneLoop (.antiquark f)` on the reversed graphs is the reversed trace [P]. No Lean lemma. A reversal lemma `disOneLoop (.antiquark f) Γᵃ = disOneLoop (.quark f) Γ` would save repeating h13; otherwise the classification is done twice. The scripts cover quarks only.
**Antiquarks, status 2026-12-28 (#268).** Proved in Lean for every order-two DIS graph, `F₁` and `F₂`, Feynman gauge (`HardKernelAnti*.lean`): `GE.disOneLoop_rev`, `partonicDISOrderTwo_antiquark`, `eventually_pair_antiquarkKernel`. `Γ.rev` has dual fields and the same pairing; no extra sign.
Numerics: `scripts/antiquark_reversal.py` (7 s; integrands and their data, not the integrals). The region side for antiquarks is not covered.
**[P4.h14.f] `coeff` against Hölder `f` (missing so far).** [A.1f] tests smooth `φ` only; `f⁰` is Hölder. For regular `C, C'` with the same smooth pairings: `C.plus + C.reg = C'.plus + C'.reg` a.e. on `(0,1)`, `conv C 1 x = conv C' 1 x`, and
`conv C f x = f(x) conv C 1 x + ∫_x^1 (plus + reg)(z)(f(x/z) − f(x))/z dz`.
So `conv C f = conv C' f` whenever the last integral converges absolutely for one of them; it does for the textbook kernel. [S2] part 4: both sides −1.7530026 (Hölder ½); without the first term −6.75. This avoids the generic pairing refuted by #85.

**Status 2026-12-27.** In Lean: `K₁` and its limit (`HardKernelF1.lean`, `hardKernel i`, `hardLimit i`), the four real-emission graphs for `F₁` (`HardKernelF1Value.lean`,
[P4.h14.e0]), [P4.h14.f] (`HolderPairing.lean`, `conv_chooseCoeff_eq`; tree PDF: `conv_chooseCoeff_hardLimit_treePdf`).
**Status 2026-12-28.** Quark target complete for `F₁` and `F₂`: the order-two partonic sum for all `0 < ‖ε‖ < 1` (`partonicDISOrderTwo_parts`, `HardKernelCoeffOne.lean`)
and [P4.h14.g] (`isCoeffLimit_coeff_one`, `conv_coeff_one_treePdf_scales`). Antiquark target: `isCoeffLimit_coeff_one_antiquark`, `conv_coeff_one_antiquark_treePdf_scales`. The one-cut lemmas `*_all` take `i : StructFn`; the factor ½ is `bornFactor`.
The subtraction (`eventually_coeffEpsPairing_one`) also covers an antiquark target. Antiquark graph values: #304. Open: the region side of `F₁` (#264–#266).

## 6. [P4.h15], [P4.h16]
**[P4.h15]** (with fix (A)): for `Q > 0`, `∀ᶠ ε in 𝓝[≠] 0`,

    ∑ Γ ∈ disGraphs th.nf 2, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε =
      (i.weight x : ℂ) * (∑ a, (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) * ren.pdfRenEps T 2 a μf μr ε x
        + ∑ p : Fin th.nf × Bool, (th.charge p.1 : ℂ) ^ 2 *
            conv (hardKernel i μr μf (Q ^ 2) ε) (ren.pdfBare T 0 (if p.2 then .antiquark p.1 else .quark p.1) μr ε) x)

`hardKernel .F2 = quarkKernel`, `hardKernel .F1 = K₁`. Inputs:
1. `sum_regionTermValue_two_eq` ([P4.d1.2]) and the class sum [P4.h10.s] [L].
2. h11, h12, h10.c (not in this study): the terms with `A ≠ ∅` give `w Σ_a B_a Σ_{Γ ∈ pdfGraphs a 2} pdfGraphValue`; nested terms 0.
3. h13 region: `w Σ e_f² [conv(R + V) f⁰ + (2δ₁ − δ₂)(½|1) f⁰(x)]`.
4. `hren.ct_ward` and `pdfBare_two`: the `δ₂` terms. `pdfRenEps_two_eq_bare_add_ct` ([P4.h6], `AssemblyBorn.lean`) [L].
5. `Z_one`, `pdfBare T 0 .gluon = 0`: `Σ_b conv (Z 1 a b) f⁰_b = conv (expectedZ1qq) f⁰_a`; then subtraction of two `conv` (integrability from Hölder continuity).

**[P4.h16]** The first term tends to `Σ_a conv (coeff ren 0 i a) (pdf T 2 a)` by `AssemblyBorn.lean:115` [L] with `FiniteFor`; the second by `tendsto_conv_quarkKernel_treePdf` [L] and its `F₁` form. Then `coeff ren 1 i a (μr/Q) (μf/Q)`:
[A.1e] at `Q = 1` equals `B`-weighted `conv (hardKernel i (μr/Q) (μf/Q) 1 ε) φ` near `ε = 0` ([P4.h14.g]: §4, `fermionPDFOneLoop_scaleless` [L], `couplingPow` diagonal, `Z_one` in the columns `Z_{ba}`), then h14.f. `quarkLimit` depends on `log(Q²/μf²)` only, so the two scale choices agree.
**Pole × O(ε).** `pdfBare_zero_eq_collins` [L] (`BornCheckAssembly.lean:150`) holds at every `ε`: `f⁰(ε) = f⁰`, there is no O(ε) term. `ρ^{−2ε}` against the pole of `Z¹` is inside `quarkKernel`; its majorant uses `‖ε‖ ≤ α/2`, which H3 `holder` gives. `FiniteFor` is used only for the existence of `pdf T 2`. No rate is missing. Without `Z_one` there is a gap: example (a) is a pole-free contribution that does not vanish.

## 7. The three `sorry` definitions

| Branch | Reached at `k ≤ 2`? | Smallest honest fix | #226 | Decision |
|---|---|---|---|---|
| `partonicDISValue`, `gPower ∉ {0, 2}` | no: [P5.1] uses orders `2j`, `j ≤ 1` (`oneLoopCoeff`) | `else 0`, docstring "orders above two: outside the scope, value 0, as [GE.15]" | no | yes: turns "undefined" into a junk value |
| `partonicPDFValue`, the same | no | the same | no | yes, the same |
| `partonicPDFValue`, gluon in gluon, `gPower = 2` | evaluated in [A.1e] for `a = b = g`, multiplied by `C⁰_g = 0` | `| .gluon => 0`, "every order-two graph of a massless on-shell gluon target is scaleless" | kernels only (`GluonPDF*.lean`); `PartonicValues.lean` is unchanged there | yes; B44 (a) wanted the extended basis |
| `couplingPow`, `1 ≤ j < m` | no: `pdfRenEps_two` [L] | take #226: `CouplingExpansion.scalePower (couplingZa ε) (ρ^{−2ε}) j m` | **yes**, with `Coupling*.lean` (10 files) | already taken (Q-H2d5-off, 2026-12-21, on that branch) |

- All these `sorry`s sit in definition bodies, so `#print axioms dis_factorization_oneLoop` shows `sorryAx` until every one is replaced.
- **Gluon in gluon** [P]: at fixed `z` the only variable is `l_T²`. Boost invariance and dimension give `c(z)/l_T²` for each real cut and a pure power for each loop, so the value is 0 for each graph, the missing contact graphs included. The order-two sum is then only the residue `−δ₃`, and `+δ₃` with the bare gluon operator (open point of B120). So `0` is the derived value, not a placeholder. No script; [G.38.E21] is the Lean model.
- `couplingPow 1 2` = `z₁ r(1−r)` [L in #226]. [P]: from `a_f(1 + z₁a_f) = r a_r(1 + z₁a_r)`. [S2] part 5, `z₁ = −b₀S/ε`: 9.52, 9.198 at `ε = 10⁻², 10⁻⁴` → `−b₀ ln ρ²` = 9.195, the usual running.
- #226 was last merged with main at 43bef56 and has the B120 conflict in `PartonicPDFReduction.lean`. The coupling part does not use the gluon part: port `Coupling*.lean` and the `Hypotheses.lean` hunk alone.
- Alternative to `else 0`: a separate one-loop `coeff` without these branches. Cleaner in principle, but it changes [A.1] and all its lemmas.

**Implemented (2026-12-27, #260, branch `lead/fill-sorry-branches`).** The branches in the table are filled as proposed; no proof had to change.

- `couplingPow`: only the coupling part of #226 was ported (`Coupling*.lean`, the `Hypotheses.lean` part, Q-H2d5-off with the decision of 2026-12-21). Nothing about gluon PDFs.
- `#print axioms` [L]: `partonicDISValue`, `partonicPDFValue`, `MSbarScheme.couplingPow` use only `propext`, `Classical.choice`, `Quot.sound`. `dis_factorization_oneLoop` still shows `sorryAx`.
- Walk over all constants in the types and values reachable from `dis_factorization_oneLoop` (80957 constants) [L]: the only one that itself contains `sorryAx` is `DISFact.tendsto_sum_regionTermValue` [P4], in `Assembly/Factorize.lean`.
- That `sorry` is the branch `k ≥ 2` of [P4], not only `k = 2`. [P5.1a] uses it at `k ≤ 2`; [P4.le2] (#261) separates the two.
- **Side effect on [P4] at even `k ≥ 4`** [not proved, not checked numerically]: `coeff` at `j ≥ 2` now uses the value 0 for the partonic graphs of order above two. Before, this was an unspecified `sorry` value. The left side of [P4] uses the evaluator, which has no such cut in order, so [P4] is probably false there. `k = 2` and `k = 3` are not affected (`j ≤ 1`). Same for any later all-order use of `coeff`. The statement of [P4] is unchanged here. Decision (project lead, 2026-12-27): restrict [P4] to `k ≤ 2` in #261.

## 8. Lemma plan
Sizes are estimates from the length of the neighbouring files (one run ≈ 60 tool calls).

| ID | Content | Reuse | Lines | Runs | Needs | Parallel |
|---|---|---|---|---|---|---|
| H2.z1 | clause `Z_one`, witness | `Vacuity.lean:128`, `Splitting.lean:24` | 60 | 0.5 | decision §1 | yes |
| P4.le2 | `k ≤ 2` theorem, rewire [P5.1a] | §2 | 20 | 0.2 | — | yes |
| def.fix | three definitions (§7) | #226 | 100 + port | 1 | decision §7 | yes |
| P4.h13.y20–y36 | labellings of the four counterterm graphs | draft on `claude-p4k2-hard` | 500 | 1–2 | — | yes |
| P4.h13.δ | classification and sum; `CoeffFn` form, all small `ε` | `sum_oneCut_noCt`, `isPoly_real` | 350 | 1 | y20–y36 | — |
| P4.h14.e0 | partonic `F₁` from `F₂` | `photonSplit`, §5 | 300 | 1 | — | yes |
| P4.h14.e1 | `K₁`: limit, majorant, [A.1f], limit on `f⁰` | `HardKernelQuark.lean:365–580` | 180 | 0.5 | — | yes |
| P4.h13.anti | reversal lemma for antiquark targets | `RelabelChainMat.lean` | 500 | 1–2 | — | yes |
| P4.h14.f | `coeff` against Hölder `f` | `HardKernelLimit.lean:61` | 250 | 1 | — | yes |
| P4.h14.g | [A.1e] at `j = 1` = kernel pairing | `fermionPDFOneLoop_scaleless` | 250 | 1 | δ, H2.z1, e0 | — |
| P4.h13.reg.a | general two-cut value with `l` in the hard cut | `TwoCutValue.lean` | 300 | 1 | — | yes |
| P4.h13.reg.b | steps 2–6 for abstract `H`, `ρ` with a `treeDom` bound | `integrable_treeDom` | 400 | 1–2 | — | yes |
| P4.h13.reg.c | traces and labellings of the four real graphs | `HardKernelRealNum/Relabel` | 600 | 2 | a, b | per graph |
| P4.h13.reg.d | `IsLimCont` for `conv(IsPoly kernel) f⁰` | `LimitCont.lean:32`, `TreePdfHolder.lean` | 300 | 1 | — | yes |
| P4.h13.reg.e | vertices: residue, `η` bound of §3 | `HardKernelVertex*.lean`, `ThreeLineLoop*.lean` | 700 | 2–3 | — | yes |
| P4.h13.reg.f | `ctCurrent`, `ctStruck` region terms (`.tree`) | [R.15a.3.p2j.h110–h129], `UVStruckCt*.lean` | 250 | 1 | — | yes |
| P4.h13.reg.g | nested terms 0 | [G.38.E21], §3 | 400 | 1–2 | — | yes |
| P4.g0 | `pdfBare T 0 .gluon = 0` — **done**, `Assembly/GluonTreePdf.lean`, every `ε` and `T` | `OrderOnePdf.lean:21` | 60 | 0.3 | — | yes |
| P4.h15 | identity of §6 | §6 | 200 | 1 | all of h11–h13, H2.z1 | — |
| P4.h16 | limit, assembly | `AssemblyBorn.lean:115` | 150 | 0.5 | h14.f, h14.g, h15 | — |

Order: decisions; then `reg.b`, `reg.d`, `reg.e`, h14.e, h14.f, y20–y36 in parallel. Riskiest: `reg.e` (uniformity in `η`) and `reg.g`. Total 17–23 runs for this half; h10.c, h11, h12 are extra.

## 9. Not done
- Nested terms and antiquarks have no numerical check. The labelling sums were not enumerated again.
- Whether [P5.1] is false for scheme (a), and whether (D) can be completed, is open.
- That H4 and H5 are independent of `ren.Z` was checked by grep only (no `ren.Z` in `Regions/`, `Subtraction/`; in `Assembly/` only in `pdfCtMap` and [P4.h6]).

## 10. Vertex: status and next lemmas (2026-12-26)
**Proved** (`HardKernelVertexEtaPow.lean`, `HardKernelVertexEta.lean`, `HardKernelVertexEtaPerp.lean`): [P4.h13.reg.e1–e8]. With `a = −iη` left and `a = +iη` right of the cut, `Δ = X(1−X)Q²`:
- Integrand `π^{1−ε}Γ(ε) [n₁ a^{−ε} − n₂ (Δ+a)^{−ε}]/Δ`, `n₁ = −Q²(1−X)² + εa(1−X)`, `n₂ = n₁ + (1−X+ε)Δ` (`vertexEta`). `n₁` depends on `η` through the term `εa(1−X)`, which §3 does not show. It is harmless.
- The bound needs `n₁` bounded and `n₁ − n₂ = O(Δ)` uniformly in `η`, not only `n₁ = n₂` at `Δ = 0` for `η = 0`. Both hold.
- `tendsto_vertexFormFactor_parallel`: `∫₀¹ dX D[∫ dl⁻ vertexM]`, times the constants of [G.37.V6], tends to `−8πi_s Q²(1−ε) F_V` for `Re ε < 0`, `‖ε‖ < 1`, `r ≥ 1` physical transverse dimensions ([GE.E29n] has `r = 2`). `integral_radialDimReg_vertexM_support` replaces `(0,1)` by `ℝ`.
- Numbers: the formula agrees with `virtual` of `study_b_region_kernel.py` to 2e-14 at `ε = −0.3, −0.45`, `η = 1, 0.1, 10⁻³, 10⁻⁹`, `F₁` and `F₂`.

**Graph side** (`HardKernelVertexRegion{,Kin,Num,Pre,Value,Limit}.lean`). Representative: `CtGraphs.vertexLeft f` (loop left of the cut), a labelling of `vertexG`; its chain, routing and colour facts are already proved for B62. The earlier proposals reg.e9–e14 were not compiled; the statements below replace them.

| ID | Statement | Lean | Status |
|---|---|---|---|
| reg.e9 | one hard cut line: value [GE.E29l] as an `l⁻` integral | `OneCutLoop.termEvalDBlobAt_eq_minusValue`, `…_eq` | proved |
| reg.e10 | routing and region momenta | `exists_vertexRoute`, `VertexRoute.moms`, `vertexKinAt_of` | proved |
| reg.e11 | projected trace; pre-integrand = density × `vertexM` | `trace_crossMat`, `trace_crossMatP`, `VertexRoute.preIntegrandD_eq` | proved |
| reg.e12 | `hardValueOne` = constant × density × `∫dX D[∫dm vertexM]` | `VertexRoute.hardValueOne_eq` | proved |
| reg.e13 | outer integral, `η → 0⁺`, continued limit, bare value | `VertexRoute.limCont_hardValueOne`, `termEvalDBare_vertexRegion` | proved |
| reg.e13.e | constant × limit = Born constant × `F_V`, up to `μ^{−2ε}` and `1/(5! 12!)` | `vertexRegionConst_mul_kernelLimit` | proved |
| reg.e14.a | e12, e13 for any two-loop term with one cut line and a pre-integrand of vertex form | `VertexForm`, `VertexForm.termEvalDBare_eq`, `VertexForm.of_unrelabel` | proved |
| reg.e14.c, d | vertex form of `T_{T} Γ` left / right of the cut, both flows | `leftForm`, `rightForm` | proved |
| reg.e14.f, g | `evalD` of `approxTerm {T}` on `disExpr`, every labelling, both flows | `evalD_vertexLeft_relabel`, `evalD_vertexRight_relabel` | proved |
| reg.e14.h | sum over the labellings of one graph, both flows | `sum_targetTermD_vertex` | proved |
| reg.e14.i | quark, both classes: `2 e_f² F_V` × `ren.pdfBare T 0 (.quark f)` | `sum_targetTermD_vertex_pdfBare` | proved |
| reg.g1 | nested kernel: `l⁻`, `l_T` integrals, limit `0`, any term of nested form has bare value `0` | `NestedForm`, `NestedForm.termEvalDBare_eq_zero` | proved |
| reg.g2, g3 | nested form of `T_{T} T_{T,3} Γ` left / right of the cut, both flows | `leftNested`, `rightNested` | proved |
| reg.g4 | the nested term is `0` near `ε = 0`, every labelling, both flows | `evalD_nestedLeft_relabel`, `evalD_nestedRight_relabel` | proved |
| reg.g5 | full region term `C_{T}` = first term; sums over the labellings | `targetRegionD_vertex`, `sum_targetRegionD_vertex` | proved |
| reg.g | quark, both classes, with `ren.pdfBare T 0 (.quark f)` | `sum_targetRegionD_vertex_pdfBare` | proved |

Corrections to the proposals:
- e9: the cut Jacobian is exactly 1 (the only cut line is the hard one). The `l⁻` integral is `LF.minusValue` (a damped limit). It is the Lebesgue integral only for an integrable integrand, i.e. for `X ≠ 0, 1` (`integrable_vertexMinus`). So e12 holds almost everywhere in `l⁺`, which is enough.
- e10: `VertexKin` with `momentum 1` replaced by `k̂` is a new structure `VertexKinAt` on physical momenta, with `lam = 2Xm − ‖l_T‖²`. The `ρ²` part of `l_T²` comes from `lsq`, not from the momenta.
- e11: `numerator_vertex` does not apply: it needs `H.dir = 0`, and the evaluator has `dir = Pi.single j 1`, `extra = true`. The words with two `l̸_T` contribute. `vertexLeft_preIntegrandD_target` and `crossMat` contain them.
- e12: the target density sits at `(k̂⁺, ±k⁻, ±k_T)`; the sign is that of the routing and drops out of the outer integral. The proof needs `ε ≠ 0`, `‖ε‖ < 1`. The region term is in Feynman gauge (`gaugeParam = 1`).
- e13: no integrability of the density is used: the outer integral is that of a constant times the density. The continued limit is an equality on a punctured neighbourhood of `ε = 0`.

**reg.e14** (`HardKernelVertexRegion{Gen,Forms,Mirror,FormsRight,Class,Sum}.lean`). Value on one labelling, near `ε = 0`: `1/(5! 12!)` × `i.weight x · e_f² · (1/2 for F₁, 1 for F₂)` × `F_V` × `collinsTreePdf`.
- Coupling: the coupling factor of the graph is `μ^{2ε}`; it cancels the `μ^{−2ε}` of e13.e, so no `μ` is left outside `F_V`. The counterterm coefficient is 1 (no counterterm vertex).
- UV entries: `disExpr` carries `uvSubsOf R`; `termEvalDBare` does not read it. The value is therefore the bare one, with the UV pole of `F_V`.
- Right of the cut: `rightMirror` (B62) maps `vertexRightQ` to `vertexLeftQ` with target `γ⁰T†γ⁰`. The pre-integrand is the conjugate at `d̄`, so `vertexM false` appears and the sign of `i` in the constant changes; the two signs cancel.
- Antiquark: `antiMirror` (charge conjugate target), same constant, density `treeAntiquarkDensity`.
- `H3` (`CollinearScaling`) and `x < 1` are used only to write the `(k⁻, k_T)` integral in the order of `collinsTreePdf`.
- `labellings_vertexG_eq`: the classes of `vertexLeft`, `vertexRight` are those of `vertexG`, `vertexRG` in `sum_oneCut_noCt`.

**reg.g, the nested term** (`HardKernelVertexNested{,Forms,Class,Sum}.lean`). `{T, 3}` is a larger region than `{T}`, so `regionTermExpr {T} = T_{T} Γ − T_{T} T_{T,3} Γ` (`regionTermExpr_of_two`).
- Pre-integrand (after B133 (A)): constant × tree density at `k̂⁺` × `(1 − X)/[(2Xm − R + iη)(2Xm − R − 2m + iη)(−XQ² + iη)]`, with `m = k̂⁺l⁻`, `R = l_T²`. The `1/n·l` of the K gluon cancels against the slash, for `X ≠ 0`.
- `∫dm` gives `πi/(R − iη)` for `0 < X < 1` and `0` outside. The `l_T` integral gives `π^{1−ε} Γ(ε) (−iη)^{−ε}`.
- **The term is not `0` at fixed `η`.** It is of the size `η^{−Re ε} ln(1/η)`, so it is `0` only in the limit `η → 0⁺` for `Re ε < 0`; `limCont` continues this `0`. Numbers of the formula without the constant, `Q² = 4`: at `ε = −0.45`, `η = 10⁻³, 10⁻⁶, 10⁻⁹, 10⁻¹²`: `4.9, 0.42, 0.028, 0.0017`. The `l⁻` formula was checked by quadrature at two points inside and two outside `(0, 1)`.
- Bound in the proof: `|−XQ² ± iη| ≥ (XQ²)^{1−θ} η^θ` with `θ = −Re ε/2`, which leaves `η^θ ∫₀¹ X^{θ−1} dX`.
- The nested part needs neither `H3` nor the Feynman gauge as a hypothesis; the final values do, through the first term.
- `targetRegionD` is the sum of `evalD (regionTermExpr …)` over the regions with collinear set = target vertices (exactly one here).

Next: the region term of `{T, 3}`; then the sum over all one-cut graphs of `disGraphs 2` (other flavours and flows contribute their own PDFs), for which the classification behind `sum_oneCut_noCt` has to be used for the region side. The version with `ren.pdfBare` is written for the quark only; the antiquark value is in `sum_targetRegionD_vertex` (`a = true`) with `collinsTreePdf`.

## 11. Real cuts: status (2026-12-27)
**Proved** (`HardKernelRegionReal{,Radial,Vars,Limit,Form,Jump}.lean`); no `sorry`.

| ID | Statement | Lean |
|---|---|---|
| reg.a | value [GE.E29l] with the full `l` in the hard cut line: `k̂⁺ = l⁺ − q̂⁺ + l_T²/2(q̂⁻ − l⁻)`, factor `πθ/(q̂⁻ − l⁻)`. `TwoCut` does not apply (its `mom`, `lq` ask for no `l⁻`, `l_T`) | `TwoCutReal.termEvalDBlobAt_eq` |
| step 2 | `splitDR` of `F(l_T²)`, bounded, bounded support, admissible slices = Lebesgue integral, `Re s > 2` | `splitDR_iso` |
| step 5 | `(l⁺, l_T²) → (ξ, u)`; constant `2π²P⁺`, `l_T² = 2q⁻P⁺(ξ−x)u(1−u) = ŝu(1−u)` | `integral_region` |
| steps 3, 4 | Fubini with `(k⁻, k_T)`, then `η → 0⁺` | `integral_regionInner`, `tendsto_integral_regionInner` |
| steps 6, 7 | `z = x/ξ`; the `u` integral is `yInt` | `region_limit_eq_kernel` |
| graph side | outer integral, limit and bare value for a term with the data `RealForm` | `RealForm.tendsto_integral_hardValueOne`, `.termEvalDBare_eq` |
| density | `RealDens` from `HolderDensity` and the support | `realDens_of_holder` |

**B136 is decided and implemented:** the transverse integral is the Lebesgue integral where it converges (`regionInner` uses `DR.lebesgueDR`). `RealAdmissible` is gone from the theorems. The jump lemmas remain only for the former functional `regionInnerSplit`.

**Hypotheses on the hard factor** (`RealHard`): measurable; `≤ M/((ξ−x)u)` uniformly in `η`; bounded at fixed `η`, `l⁺`; limit `c₀/u + c₁ + c₂u`. By reading `HardKernelRealNum.lean` with `y = u`, `1 − z = (ξ−x)/ξ`, all four graphs fit at `η = 0` [P]; `|1/(D ± iη)| ≤ 1/|D|` carries the bound to `η > 0` if the numerator does not depend on `η` [P].

**reg.c, proved so far** (`HardKernelRegionReal{Word,Chain,Pre,Ladder}.lean`, `HardKernelReal.lean`):
- c1: matrices of the Dirac words with `l_T` (`rawMat_nested_lT`, `rawMat_crossed`, `rawMat_rung`, `rawMat_momenta`, `rawMat_odd`).
- c2: the hard line of a five-line chain as a sum of eight words (`chain5_mat`), with the line and vertex rules.
- c3, any `realG` with a `LoopRoute`: hard momenta (`LoopRoute.mom`), `l_T` coefficients (`.lt`), `hardShape = .one j (Pi.single j 1)` (`.shape`), two-cut data (`.twoCutReal`), pre-integrand = `C_F` × target density × projected trace (`preIntegrandD_real`).
- d5b: colour and spin sum for any target factor (`colourSum_real`).
- `TwoCutReal.lg` now asks only for the `l_T` coefficient of the gluon line. The old field `t.lsub hg = MomSub.id` does not hold for `T_{T} Γ`, because `lsub` projects loop `k` on every hard line.

- **The rung is done** (`HardKernelRegionRealRung{Trace,Value,Class}.lean`), structure function `F₂` (`F₁` below), quark flow, no gauge condition, H3 only. Near `ε = 0`, `ε ≠ 0`:
  - `evalD_ladder_relabel`, every labelling: `targetTermD ct T .F2 x Q μ ((ladderG f).relabel σV σH) = x · conv (disOneLoop … (ladderG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x`. The kernel contains `1/(5! 12!)`.
  - `sum_targetTermD_ladder`: the class sum is `5! 12!` times this.
  - Steps: `hardMat_rung` with `trace_rungWord`, `trace_rungWordP`; `realHard_rung`; `realForm_ladder`; `rungH_zero`; `termEvalDBare_rung`.
  - This is `T_{T} Γ` alone. The regions `{T,x}`, `{T,y}`, `{T,x,y}` of the rung are not included (below).

- **The struck line and both interference cuts are done** (`HardKernelRegionReal{Graphs,Trace,Terms}.lean`), with the hypotheses of the rung, `F₂`, quark flow:
  - `evalD_struck_relabel`, `evalD_outerLeft_relabel`, `evalD_outerRight_relabel`: every labelling, the statement of `evalD_ladder_relabel` with `struckG`, `outerLeftG`, `outerRightG`.
  - `sum_targetTermD_struck`, `sum_targetTermD_outerLeft`, `sum_targetTermD_outerRight`: the class sums.
  - `outerRightG` is computed directly, not by the mirror. Its gluon end left of the cut is `11`.
- **`F₁` is done for the same four graphs**, same hypotheses: `evalD_{ladder,struck,outerLeft,outerRight}_relabel_F1` and `sum_targetTermD_*_F1`.
  - The factor is `1`, not `x`: region term `= conv (disOneLoop … .F1 …) (ren.pdfBare …) x`. Both structure functions are `evalD_*_relabel_all i`, with the factor `StructFn.weight x`. It comes from the division by `weight z` in [G.37.E33] and `photonA_eq`, `photonB_eq`: both photon weights are `weight` times a function common to `F₁` and `F₂`.
  - Kernel side for any `i`: `disOneLoop_{ladder,struck,outerLeft,outerRight}_all`, `isPoly_real_all`, `polyFamily_real_all`. The `F₂` lemmas keep their statements and are now the case `i = .F2`.
- **General steps**, used by these graphs (the rung uses the route, transport and value steps, but keeps its own hard factor):
  - `exists_loopRoute` (`…Route.lean`): every routing of a labelling is a `LoopRoute`, if quark lines off the target join the other vertices and lines off all regions join the currents (`growSet`, decided by `decide`).
  - `LoopRoute.hardLine`, `realForm_of_trace`, `realHard_red` (`…Line.lean`): from the two traces to `RealForm` and `RealHard`.
  - `exists_form_relabel`, `termEvalDBare_real`, `sum_targetTermD_of_relabel` (`…Value.lean`): labelling, bare value, class sum.

**The photon momentum may run through the gluon.** For some labellings of the struck line the canonical routing has `c_q = qCoeff (gluon) ≠ 0` (B126, B129; `exists_qCoeff_gluon_ne_zero`). The first version of `LoopRoute` and `TwoCutReal` on this branch asked for `c_q = 0`, which is false there. Both now allow any `c_q`: the gluon carries `l = ±l_j + c_q q̂`, with the on-shell condition for the full `l` and the same `q̂` as in the hard factor. The `l⁺` integral then shifts by `c_q q̂⁺`, so the value does not depend on `c_q`. No definition of `main` was changed.

**Traces**, proved in Lean (`hardMat_rung`, `trace_struck`, `trace_outerLeft`, `trace_outerRight`; Lean uses `γ⁻/2`, which is the table divided by `2pp`). They do not depend on `l_T²` (`κ = 2(pp − xP)q⁻`, `α = pp·l⁻`, `σ = pp·q⁻`, `c = Pp/pp`, `tr(p̸ M)`):

| Graph | metric | momenta | denominators |
|---|---|---|---|
| rung | `16(1−ε)²ακ` | `16(2−d)c²(σ−α)α²` | `D_r D_r` |
| struck line | `16(1−ε)²ακ` | 0 | `D_K D_K` |
| interference | `−16(1−ε)[(2σ−κ)(σ−α)+εακ]` | 0 | `D_r D_K` |

   Here `D_r = feynmanDenom side (−2 pp l⁻) η`, `D_K = feynmanDenom side κ η`; at the point `(ξ, u)`: `l⁻ = q⁻u`, `κ = 2(ξ−x)Pq⁻`, `pp = ξP`.
   **Checked** (`scripts/real_region_traces.py`, all four graphs with both interference cuts): no entry had to be corrected.
   - Chains, words, line momenta and factors are built from the pairings in `HardKernelReal.lean` by the rules of `chain5_mat`, not from the table.
   - Explicit gamma matrices in `D = 4, 6, 8, 10`, `l_T ≠ 0` in all `D − 2` directions, random points: traces and denominators agree to 2e-14. Degree ≤ 2 in `d`, so this fixes the `d`-dependence.
   - Word lemmas at `d = 3.3, 4.7, 5.21, 2.9` with `l_reg² = −ρ²`: agree to 1e-14. `crossMat` agrees with the contraction identities.
   - Limit `η → 0`, pointwise for `F₁` and `F₂`: the integrand of the region term over that of `disOneLoop.plus ⊗ f⁰` is `1` for `F₁` and `x` for `F₂`, to 5e-13, all four graphs. Integrated: region / (`disOneLoop.plus ⊗ f⁰`) = 1 (`F₁`) and 0.3 = `x` (`F₂`), relative 3e-6 (40 nodes), `ε = −0.3, −0.45`; the two interference cuts together.
   - Not checked: complex `ε`, finite `η` in the integrals; labelling factor and charge are removed on both sides.

**Missing for reg.c:**
1. Antiquarks: the same statements for the reversed quark flow (the representatives with `anti = true`).
2. The nested subtractions (next paragraph).

**Nested subtractions** (2026-12-27): paper and numerics done for all terms; Lean: see the end of this paragraph. The struck line has no larger region.
Notation: `x` is the vertex at the initial quark (`3` in `realG`), `y` the other end of the gluon (`4`). In the rung both are at the initial quark. `S = k − l`, `K = k + q`, `z = xP⁺/k⁺`, `T_A Γ` as in [RG.11.d8].

| Term | Integrand from the definitions | Value |
|---|---|---|
| rung `C_{T,x} = T_{T,x}Γ − T_{T,x}T_{T,x,y}Γ`, and `C_{T,y}` | the K gluon enters next to a hard line with `Ŝ ∝ l̂ ∝ γ⁻`: `Ŝ̸ l̸̂ = 0` | both terms `0` at every `η`, no PDF partner |
| rung `C_{T,x,y} = T_{T,x,y}Γ` | Born × PDF rung | `weight x` × Born × PDF ladder, already proved ([P4.h11.c]) |
| interference `C_{T,x} = T_{T,x}Γ` (both cuts) | `p̸' l̸̂ K̸ = p̸' K²`: Born × (`n̸ S̸ n̸/(l⁺ S²)`, quark–Wilson line PDF graph) × `K²/(K² ∓ iη)`, `K² = 2l⁺q⁻` | Born ⊗ quark–Wilson line PDF graph for `η → 0⁺`, `Re ε < 0` |
| rung `C_{T}`: `−T_{T}T_{T,x,y}Γ` | Born × PDF rung at `k̂` | scaleless, `∝ η^{−ε}`, limit `0` |
| rung `C_{T}`: `∓T_{T}T_{T,x}…`, `∓T_{T}T_{T,y}…` (four terms) | contain `Ŝ̸ l̸̂` | `0` at every `η` |
| interference `C_{T}`: `−T_{T}T_{T,x}Γ` | Born × PDF at `k̂`, `Ŝ² = −l_T²/(1 − z)` | scaleless, `∝ η^{−ε}`, limit `0` |

So `C_{T} = T_{T}Γ` in the continued limit for the rung and both interference cuts, and `Σ_R C_R = T_{T}Γ + C_top`, `C_top = C_{T,x,y}` (rung), `C_{T,x}` (interference).
- `l_T` integral for the interference: `∫ 1/(S² ± iη) = −(1−z) π^{1−ε} Γ(ε) [(1−z)(−z k² ∓ iη)]^{−ε}`, with `k̂² = 0` in the nested term. The `l⁺` integrand is then `∝ (l⁺)^{−1−ε}`, integrable at `l⁺ → 0` for `Re ε < 0`.

**Checked** (`scripts/real_nested_regions.py`, 15 s; `F₁` and `F₂`; it transliterates the definitions, it does not run Lean):
- 0: 300 random labellings of each forward graph (600 cut graphs), all 17 chains of regions: the hard cut line is the struck quark, the gluon does not contain the `hardPlus` loop, no `q` on the gluon, `l_T` in the hard cut line only for `T_{T}`. A sample, not all labellings; for all of them `q` is covered by [GE.7v] and the loops by `exists_loopRoute`.
- 1: integrands at `η = 0.05` with an arbitrary target vector, `ε = −0.3, 0.2`: the zeros hold to 2e-12, the products to 1e-15.
- 2: integrals at fixed `(k⁻, k_T)`, `ε = −0.3, −0.45`: interference `C_{T,x}`/(Born ⊗ PDF) − 1 is 1.1e-3 and 4.0e-5 at `η = 10⁻¹⁰`, falling like `η^{−ε}`; nested / `C_top` is 9e-4 to 1.2e-3 and 2.6e-5 to 4.4e-5 there, fitted rates `η^{0.30}`, `η^{0.45}`. The PDF side is the formula above at `η = 0`, not the evaluator of `pdfGraphValue`.
- 3: (exact graph − `T_{T}Γ` − `C_top`)/`C_top` at `k⁻ = −0.05`, `k_T = 0.1`, `ε = −0.3`: rung `F₁` −4.3e-2 at `Q = 2`, −5.3e-4 at `Q = 64`; rung `F₂` −5.1e-2, −8.6e-4; interference (each cut, `F₁` and `F₂`) −3.7e-2, −3.7e-4. Last power of `1/Q` 1.34 to 1.37; `2 + 2ε = 1.4` is expected. This fixes the signs and the sum of the terms.
  Cutoff of the quadrature in `direct`: now 4.2 with 121 nodes (was 3.6 with 101); rerun, all checks pass, 24 s. The power was also confirmed by the lead (not by the script) at `ε = −0.45` (1.09, expected 1.1) and at `ε = −0.2` (1.56 at `Q = 128` and rising, expected 1.6; a cutoff of 3.6 is too small there).
- Not checked: colour and labelling factors, complex `ε`, antiquarks.

**Lean** (`HardKernelRealNestedTerms.lean`, no `sorry`): the expansions of the recursion [RG.13.d1] in the table, for every graph with the skeleton of the shape (so every labelling, both quark flows), before any evaluation:
`regionTermExpr_outer_x`, `regionTermExpr_outer_target` (interference, also the vertex), `regionTermExpr_ladder_x`, `_ladder_y`, `_ladder_target` (rung; `{T,x,y}` is `regionTermExpr_ladder_top`). 

**Values proved in Lean:** `C_{T,x,y}` of the rung, and the last line of the table with `C_{T}` of both interference cuts (`HardKernelRealNested{,Pre,Forms,Class}.lean`, no `sorry`; `F₁` and `F₂`, quark flow, every labelling, H3, `0 < x`, near `ε = 0`):
- `evalD_nestedLeft_relabel_outer`, `evalD_nestedRight_relabel_outer`: `T_{T}T_{T,x}Γ` has the value `0`.
- `targetRegionD_outerLeft_relabel`, `targetRegionD_outerRight_relabel`: `C_{T}Γ` has the value of `T_{T}Γ`. With `x < 1`, `targetRegionD_outer{Left,Right}_value` gives it as `weight x · conv (disOneLoop …) (ren.pdfBare T 0 …) x`; class sums `sum_targetRegionD_outer{Left,Right}`.
- Steps: `TwoCutNest` (two cut lines, `l_T` only in the gluon; `TwoCut` asks for `lsub hg = id`, false here), `NestForm` (pre-integrand = constant × density × `1/(K² ∓ iη)` × `1/(Ŝ² ± iη)`), `NestForm.termEvalDBare_eq_zero`, `preIntegrandD_nestLeft`, `preIntegrandD_nestRight`, `nestForm_outerLeft`, `nestForm_outerRight`.
- The gluon must not carry `q` here: `qCoeff_gluon`, from [GE.7v] (its end at `x` is in a region).
**Also proved (2026-12-27):** the value of `C_{T,x} = T_{T,x}Γ` of both interference cuts, quark flow (status below).
**The rung (2026-12-28, `OrderTwoLadderNest{Zero,Form,Top,Class}.lean`, quark flow, `F₁` and `F₂`, every labelling):** `evalD_rung_x`, `evalD_rung_y` (the eight terms with `T_{T,x}` or `T_{T,y}` are `0` at every `ε`),
`evalD_regionTerm_rung_xy` (`C_{T,x} = C_{T,y} = 0`), `evalD_rung_top` (`T_{T}T_{T,x,y}Γ` is `0` near `ε = 0`; integrand `∝ l_T²/((Ŝ²)² + η²)`), `targetRegionD_ladder_{relabel,value}`, `sum_targetRegionD_ladder` (`C_{T}Γ = T_{T}Γ`).
Since B137 (A) `T_{T}T_{T,x,y}Γ` is Born × PDF rung at `k̂` with the *projected* target; the script includes this.
**The antiquark rung (2026-12-28, `OrderTwoAnti{Mirror,Region,LadderPre,Ladder,LadderSum}.lean`):** the same statements for `(ladderG f).rev`, names with `_anti`, by comparison with the quark rung on the target `cjTarget T`.
The two theorems with the kernel need `gaugeParam = 1`, from `disOneLoop_rev`. General and reusable: `termEvalDBare_revTerm`, `approxChain_rev`, `collinearScaling_cjTarget`, `pdfBare_cjTarget`.
Numerics: `scripts/antiquark_ladder_region.py` (8 s), agreement 2.5e-15; it prints FAIL because one control has no power on this graph (explained there).
**The other antiquark graphs (2026-12-28, `OrderTwoAntiReal{,Pre,Nest,Sum}.lean`):** `C_{T} Γ`, nested terms and class sums of both interference cuts, the struck line and both vertices (`sum_targetRegionD_{outerLeft,outerRight,struck}_anti`, `sum_targetRegionD_vertex_pdfBare_anti`), `F₁` and `F₂`, with `gaugeParam = 1`. Numerics: `scripts/antiquark_real_region.py` (PASS, 3 s; not the vertices).
**Struck line (`RegionSumStruck.lean`):** `{T}` is its only region, so `C_{T} Γ = T_{T} Γ`, both flows (`sum_targetRegionD_struck{,_anti}`).

**`C_{T,x}` of the interference cuts against `pdfGraphValue`** (2026-12-27). PDF graphs: `chainWilsonGraph f true` for `outerLeftG`, its mirror `chainWilsonMirror f` (new) for `outerRightG`.
- Numerics (`scripts/real_nested_cx_pdf.py`, 2 s; criterion in its docstring, fixed before the first run and not changed; all checks pass). It transliterates the rules by hand and does not run Lean. The factors match, with no extra constant:
  - colour: `C_F · 1` between the target legs on both sides, to 2e-16;
  - integrand with all `i`, signs, `g_s = 4π`, `1/(5! 12!)`, explicit gamma matrices in `D = 4, 6, 8`: `(π/q⁻)` DIS / (`weight x · e_f² · (1/2 | 1)` PDF) = `[K²/(K² ∓ iη)] [(l⁺ ∓ iη)/l⁺]` to 7e-14, `F₁` and `F₂`;
  - values at fixed `(k⁻, k_T)`, η = 1e-10: DIS / limit − 1 is 1.1e-3 (`ε = −0.3`) and 4.0e-5 (`−0.45`), PDF / limit − 1 is 2.2e-3 and 1.1e-4, rates `η^{0.300}`, `η^{0.450}`.
  - By reading only: `(2π)` powers, coupling factor, the cut factors `π/l⁺`, `π/q⁻`. The limit part uses one integral formula for both sides.
- The PDF side also depends on `η`, through its eikonal factor. The hard denominator is `2q⁻` times the eikonal one at `η/(2q⁻)`, so the DIS integrand at `η` is Born times the PDF integrand with the eikonal `η` replaced by `η/(2q⁻)`. Both sides need the limit.
- Lean, no `sorry` (`PdfChainGluonMem.lean`, `PdfChainGluonPre.lean`, `HardKernelRealTopPre.lean`, `HardKernelRealTopForms.lean`), quark flow, `F₁` and `F₂`:
  - `chainWilsonReal_mem_pdfGraphs`, `chainWilsonMirror_mem_pdfGraphs`: both graphs are in `pdfGraphs nf (.quark f) 2`;
  - `colourSum_wilson` (`C_F`), `preIntegrandD_wilsonLeft`, `preIntegrandD_wilsonRight`: the PDF pre-integrand;
  - `preIntegrandD_xLeft_eq_pdf`, `preIntegrandD_xRight_eq_pdf`: region pre-integrand = Born × PDF pre-integrand up to the two eikonal factors, given equal line momenta on the two sides (hypotheses);
  - `preIntegrandD_topLeft`, `preIntegrandD_topRight`: the region pre-integrand at the momenta of the two cuts, for every `LoopRoute` without `q` in the gluon; `LoopRoute.twoCutTop`: its two-cut data.
- Items (a) to (e) (closed PDF value, region value, `l_T` integral and Fubini, `η → 0⁺`, labellings and class sum) are proved, see the status after the intended statement.

**Intended final statement for `C_{T,x}`** (fixed before the proof; (a) and (b) aim at the same integral). H3, `0 < x`, `0 < Q`, `i = F₁, F₂`, every labelling `Γ` of `outerLeftG f` and every labelling `Γ'` of `chainWilsonGraph f true` (`outerRightG f` and `chainWilsonMirror f`), near `ε = 0`, `ε ≠ 0`:
`evalD (T_{T,x} (disExpr … Γ i x Q μ)) ε = weight x · e_f² · (½ | 1) · pdfGraphValue th radialDimReg ct T (.quark f) Γ' x μ ε`.
- Common integral, `X = xP⁺`, `y = (k⁻, k_T)`, `t = l/(l + X)`, `μ_η = t(X k_T²/(l + X) − 2Xk⁻ ∓ iη)`: `J(η, η') = c(ε) ∫ dy ∫_{l>0} dl (π/l) E(l, η') 2X f(l + X, y) π^{1−ε} Γ(ε) (−t) μ_η^{−ε}`, `E` the eikonal propagator.
- PDF graph: `J(η, η)`, order `∫ d(p⁺, k_T) ∫ d^{2−2ε}S_T ∫ dk⁻`. Region: Born `× J(η, η/(2q⁻))`, order `∫ dy ∫ dl ∫ d^{2−2ε}l_T`. Lemma E (`MixedMass`) exchanges `k⁻` with the continued integral.
- Both have the limit `J(0, 0)` for `Re ε < 0`; the two continued limits then agree without a formula for the continuation in `ε`.

**Status: proved as stated**, for every `‖ε‖ < 1` (also `ε = 0`), no `sorry`:
- `evalD_topLeft_eq_pdf`, `evalD_topRight_eq_pdf` (`HardKernelRealPdfMatch.lean`): the value identity on every pair of labellings. `sum_evalD_top_eq_pdf`: the class sums; the region `{T, x}` of a labelling enters as a function `A` with a hypothesis that fixes it on the class.
- (a) `pdfGraphValue_wG`: both PDF graphs on every labelling (`HardKernelRealPdfRoute`, `PdfValue`; transport of the pre-integrand with a Wilson emission in `PdfRelabel`, `PdfMatch`).
- (b) `evalD_topLeft_relabel`, `evalD_topRight_relabel` (`HardKernelRealTopValue.lean`), from `twoCutTop`. `q` is never on the gluon: `qCoeff_gluon`.
- (c), (d) `HardKernelRealTopLimit.lean`: `splitDR_wilKer`, `splitDR_integral_wilKer`, `wilPhi_fubini`, `tendsto_integral_wilPhi`, `limCont_wil`. The domination uses H3 through `LadderAmp`; its `spacelike` clause makes the limiting mass nonnegative.
- The two sides agree in the continued limit only, not at each `η`.

Plan for the values, in this order (item 1 is done, as above):
1. Interference, `T_{T}T_{T,x}Γ → 0`: two-cut data for the pair-projected term (as `ladderTerm_twoCut`: `TwoCut`, since `l_T` is not in the hard cut line), the pre-integrand as in `leftT01_preIntegrandD`, then the `l_T` integral and the bound of `norm_nestedX_le`. `NestedForm` does not apply as it is: it is for one cut line and an `l⁻` integral.
   With `targetRegionD_relabel` this gives `targetRegionD = targetTermD`, hence the values of `evalD_outerLeft_relabel_all`, `evalD_outerRight_relabel_all`.
2. Interference, `C_{T,x}` (done, see above; the rest of this item is the earlier plan): the same two-cut data; match with the quark–Wilson line PDF graph (`chainWilsonGraph f true` [GE.E32m] has the right pairings for `outerLeftG`, by reading only: quark-gluon vertex left of the cut, Wilson vertex right, cut gluon, `nV = 5`, `nH = 12`, so the same `1/(5! 12!)`. Its membership in `pdfGraphs`, its colour factor and its value are not proved or computed. `outerRightG` needs the mirror graph, which has no representative in `PdfChainGluon.lean`; pinned Wilson loop, first branch of [GE.E29n]) as in `evalD_ladder_top_eq_pdfLadder`; the factor `K²/(K² ∓ iη)` needs dominated convergence in `l⁺`, so the match holds in the limit only, not at each `η` as for the rung.
3. Rung: a pre-integrand lemma "a hard line `∝ γ⁻` next to a K-gluon slash `∝ γ⁻` gives `0`" for the six terms with a K mark; then `T_{T}T_{T,x,y}Γ → 0` with `∫ t^{1−ε}/(t² + a²) dt`.

## 12. Counterterm region terms: status
**[P4.h13.reg.f] proved** (`HardKernelRegionCt.lean`), quark and antiquark flow, for every `ε ≠ 1`. `B f⁰` is `bornValue`: `i.weight x · e_f² · (½ | 1) ·` tree PDF.
- `ctCurrent` triangle: each labelling `δ₁ B f⁰/(3! 6!)`, class sum `δ₁ B f⁰` (`sum_regionTerm_curG`, `sum_labellings_curG`).
- Struck line with `ctQuark`: each labelling `−½ δ₂ B f⁰/(4! 8!)`, class sum `−½ δ₂ B f⁰` (`sum_regionTerm_ctStruck`, `sum_labellings_ctStruck`). Feynman gauge; at `ξ ≠ 1` the evaluator gives 0.
- All counterterm graphs of `disGraphs 2`: `Σ_f (2δ₁ − δ₂) B (f⁰_q + f⁰_q̄)` (`sum_regionTerm_ct`); near `ε = 0` this is `δ₂ B f⁰` by `ct_ward` (`eventually_sum_regionTerm_ct`), as in the table of section 4.

**Nested subtraction: none.** `{T}` is the only region of these graphs, so the region term is `T_{T} Γ` alone (`region_curG`, `region_ctStruck_labelling`, `evalD_regionTermExpr_of_unique`). The vertex graphs differ: they also have `{T, 3}`.

**Coverage** (`ct_classification`): every counterterm graph of `disGraphs 2` with a region is in these classes. The others have no region, for example the two-flavour cat's ears with `ctCurrent`. Target-leg `ctQuark` graphs are not in `disGraphs` ([G.20c]).

**[P4.h13.reg.d] proved** (`HardKernelRegionLim.lean`, `HardKernelRegionLimReal.lean`).
- `HolderAt.isLimCont_conv`: `IsLimCont` on the ball of radius `r ≤ α`, and `limCont v ε = conv (K ε) f x` for `0 < ‖ε‖ < r`. Input: `v η ε → ∫_x^1 dz/z K_ε(z) f(x/z)` for `Re ε < 0`.
- `IsPoly` at each `ε` is not enough: the dependence on `ε` must be analytic. `PolyFamily` adds this. It holds for the four real graphs (`polyFamily_real`, representatives) and for `realC2Coeff`.
- `exists_limCont_treePdf`: the form with `ren.pdfBare T 0`, one radius for all flavours and `x`. Only H3 is used.
- The limit `η → 0` and `ξ = x/z` are done for all four real graphs (section 11), for `T_{T} Γ`, `F₂`, quark flow.
