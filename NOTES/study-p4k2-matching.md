# P4 at k = 2, the C⁰⊗f² half: values, order of integration, PDF classification (study for P4.h11.c3, P4.h12, P4.h10.c)

**Summary**
1. **c3 is true and needs only H3.** The absolute constant is right (new check). The exchange of `∫dk⁻` with the continued transverse integral reduces to a one-dimensional exchange for a radial integral, because the shift `w = k_T − z p_T` makes the integrand isotropic on both sides.
2. **Obstruction 1: the ladder terms `C_{T,x}`, `C_{T,y}` are not 0 in general.** Both `T_{T,x}Γ` and `T_{T,x}T_{T,x,y}Γ` grow like `1/η`. `limCont` then gives 0 for a generic target, but for special H3 targets one of the two converges, and `C_{T,x}` has a finite nonzero value without a PDF partner. [P4] at `k = 2` looks false for such a target. Section 3; needs a decision.
3. `outer` (vertex and real interference), `A = {T,x}`: DIS = weight × Born × PDF integrand point by point, once the eikonal `η` is replaced by `η/(2q̂⁻)`. The values agree only in the limit `η → 0`, `Re ε < 0`.
4. `wilson`, `A = {T}`: same pointwise identity, ordering by ordering.
5. **Obstruction 2: H3 does not give the `η → 0` limit of the two-gluon Wilson terms.** `holder_gluon` treats one gluon with `l⁺ → 0` at a time; near `l₁⁺ = l₂⁺ = 0` an H3 amplitude can give a `log η` divergence. Section 5; needs a decision.
6. PDF side at `k = 2`, quark operator: 45 kept graphs, 18 in scope, of which 8 have a DIS partner, 7 vanish by H3 support, 3 vanish by `n·n = 0`.

Labels: [L] Lean, [D] read off a definition, [P] paper, [S] script. `GE` = `Graphs/GraphExpr.lean`. `z = xP⁺/p⁺`, `k = p − l`.
Scripts: **S1** `scripts/study_a_chain.py` (integrands), **S2** `scripts/study_a_exchange.py` (integrals), **S3** `scripts/study_a_pdf.py` (graphs). Seconds each. S1 is a hand
copy of the definitions with the quark flow left to right and `x` on the left. Mirror graphs and antiquark targets were **not** run.

## 1. Integrands [S1]

S1 multiplies out the chain factors of [GE.E22], [GE.E23a], [GE.E24c, m, z2, z4], [GE.E23b], [GE.E32b, d, e] with explicit matrices, in `D = 4` and in `D = 6` (true Clifford
algebra, regulated `ρ` in dimension 5), and includes `π/q̂⁻`, `1/(4π)`, the photon weights, `g_s = 4π` and all factors `±i`. Not multiplied out, because both sides have the same
[D]: `(2π)^{−8}(2π)^{2ε}`, `cutFactor(l⁺)`, `1/(5! 12!)`, the coupling of order two, `e_f²`, colour.

| DIS term | PDF graph | `DIS/(i.weight x · (1/2 or 1) · PDF) − 1`, 40 points, `η = .3, 1e-3`, F1 and F2 |
|---|---|---|
| ladder `{T,x,y}` | ladder | ≤ 3e-15 (`D = 4`), ≤ 9e-16 (`D = 6`), at equal `η` |
| interference `{T,x}` | `x` left, `eikonalG` right, gluon cut | ≤ 2e-14, PDF eikonal at `η/(2q̂⁻)` |
| vertex `{T,x}` | `x` left, `eikonalG` left | ≤ 1e-14, same |
| two target K gluons, same side / one per side | two `eikonalG` | ≤ 2e-15, same |

Controls: eikonal `η` with the wrong sign gives a ratio off by 0.24; a `D = 6` DIS chain against a `D = 4` PDF chain gives 2.10. So the constant of [P4.h11.c3] is `i.weight x · e_f² · (1/2 or 1)`.

Why the K factor works [P]: `P̸̂ ∝ γ⁺`, so `P̸̂ l̸ P̸̂` keeps only `l⁺`. The `l⁻` part dies by `γ⁺γ⁺ = 0`, the `l_T` part by the trace (odd). `l⁺` cancels `1/(n·l)` for `l⁺ ≠ 0`.

## 2. P4.h11.c3: the integrals

**Closed inner integral** [P]. With `w = k_T − z p_T`, `W = w² + ρ²`, `V = −p²`:
`k² ± iη = −(W + μ_±)/(1−z)`, `μ_± = (1−z)(zV ∓ iη)`. The numerator `γ^α k̸ γ⁺ k̸ γ_α = (2−d) k̸γ⁺k̸ = (2−d)(2k⁺k̸ − k²γ⁺)` is `c₀ + c₁·w + c₂W`, with `c_j` depending on `p`, `z` only.
By partial fractions (`μ₊ − μ₋ = −2iη(1−z) ≠ 0`) every term is a constant times `1/(W + μ_±)` or `w_i/(W + μ_±)`. Up to scaleless constants:
`splitDR(1/(W+μ))(2−2ε) = π^{1−ε} Γ(ε) μ^{−ε}`, and `splitDR(w_i/(W+μ)) = 0`.

**DIS side:** `T.amp(p)` is outside `splitDR` (`p` is fixed by `p⁻, p_T, l⁺`). No exchange at all; `l_T = (1−z)p_T − w` is a shift of an explicit integrand.
**PDF side:** at fixed `p⁺, p_T` the shift `k⁻ → p⁻ = k⁻ + l⁻(v, ρ)` is translation invariance of `dk⁻` at each `(v, ρ)`. Then `z`, `p_T` are constants, only `V` depends on `p⁻`, and the integrand of
`splitDR` is `∫dp⁻ a(p⁻)/(W + μ(p⁻))`, still a function of `W`.

So the whole exchange is **Lemma E** below. It avoids Fubini with a divergent integral.

**What converges** [P]
- Fixed `p`, `Re ε < 0`: `∫d²v` of `transverseDR` diverges like `|v|^{−2ε}`; it converges for `0 < Re ε < 1`. For `|v| < R` everything is entire in `s` up to the Gamma factors, since `η > 0` keeps `μ` off `(−∞, 0]`.
- Lemma E needs all moments `∫|a| (1+V)^N dp⁻`. H3 `decay` gives them at `p⁺ ≥ xP⁺ > 0`. A power tail `(1+V)^{−1.25}` does not (S2: second moment 101 → 285 when the grid is refined).
- Outer integral over `(p⁺, p⁻, p_T)` at `η > 0`, `Re ε < 0`: the integrand is `O((1−z)^{−Re ε})` at `l⁺ → 0` (`(1−z)²` from the two propagators, `(1−z)^{−1−ε}` from the master integral, `1/l⁺` from the cut). So plain Fubini holds outside.
- H3 is enough: `decay`, `support`, and `holder` only for measurability in `p`. `spacelike` is not used at `η > 0`. The limit `η → 0` is not used: `evalD_ladder_top_of_integral` needs equality at each `η`.

**Test** [S2, part A]: amplitude with cusps `|·|^{1/3}`, `V > 0` only, `ε = −.05, −.2, −.35`, `η = .2, .01`. Outside-in (radial integral of the `p⁻`-mixture, one subtraction) against inside-out (closed form):
relative differences 6e-12 to 1.4e-7 (largest at `ε = −.35`, there limited by the cutoff `u > 1e-9`; the grid does not change it). Control without the continued tail: off by a factor 1 to 18.
The test is in `W` alone. The `w_i` term (value 0 by oddness) is paper only.

**Lemmas for c3**

| ID (proposed) | Statement | Route, reuse | Lines |
|---|---|---|---|
| c3.e1 | `μ` measurable family in `Re μ ≥ −B(ω)`, `Im μ = −η'` (or `+η'`), `∫|a|(1+|μ|)^N < ∞` for all `N` ⇒ `ρ ↦ ∫ a(ω)/(M + ρ² + μ(ω)) dω` is `RadialAdmissible`, `M ≥ 0` | Taylor in `ρ²` for `ρ² < η'/2`; exact geometric remainder in `1/ρ²`. `Continuation.lean:52` | 150–250 |
| c3.e2 | off the poles `Ω_{s−2} radialDRAny(that)(s−2) = A(s) ∫ a(ω)(M + μ(ω))^{s/2−2}`, `A(s) = π^{s/2−1}Γ(2−s/2)` | true on a strip by Fubini, then identity theorem; one member: `transverseDR_propagatorIntegrandC` [P0.I4j] | 150 |
| c3.e3 (**E**) | `splitDR 2 (∫ a(ω)/(‖v+q‖² + ρ² + μ(ω)))(s) = π^{s/2}Γ(1−s/2) ∫ a(ω) μ(ω)^{s/2−1}` for `s` near 2, `s ≠ 2` | `splitDR_of_ball_full` [P0.H0] with `g(s,v) = ∫ a(ω)(‖v+q‖²+μ)^{s/2−2}`; shift inside the full integral as in `integral_translatedIsotropic` [P0.T3]; normal form [P0.S9b] turns `=ᶠ` into `=` at regular points | 200 |
| c3.e4 | the same with numerator `(v+q)_i`: value 0 | [P0.H0] with `F = 0`; converges only for `Re s < 1`, which [P0.H0] allows | 80 |
| c3.e5 | linearity of `splitDR` on the finite sums used | common full integral in [P0.H0], or stable radii `R ≥ 1` of e3, e4 | 80 |
| c3.f | `topInt = amp ⊗ N(p, w, W)` and `pdfInt = ∫dp⁻ amp ⊗ N`, with the same explicit `N` | [GE.E24z2] pieces of `ladderChain` at the cut positions, `bornHardMatrix_cut_weight` (`AssemblyBorn.lean:407`), colour sums as [P4.h7.h18] | 500–800 |
| c3.g | integrability in `(p⁺, p⁻, p_T)` and Fubini | H3 bounds as in `OrderOneWardH3.lean` (`legMajorant`, `integrable_legMajorant`) | 200 |

e1–e5 do not mention graphs and can run in parallel with f. Total 3–4 agent runs. Wrong turns to avoid: `radialDimReg_translation` (`admissible` excludes the mixture), the raw `(v, ρ)` Fubini at `Re ε < 0`.
Note for e3: use complex `μ` with `Im μ` of either sign; `complexMassDomain` covers only `Im μ < 0`, but `splitDR_translated` asks for `slitPlane`, which covers both.

## 3. Obstruction 1: ladder, `A = {T,x}` and `{T,y}`

Quark line `T x c | c' y T`. For `A = {T,x}` the hard part contains `y`, next to the right target leg. The line `c'–y` has both ends in `H`, so [RG.11.d5] projects its momentum to `(k⁺, 0, 0_T)`,
whose square is 0, and [GE.E22] gives `k̸̂/(0 − iη)`. The K gluon `x–y` is an `A–H` line and keeps its **exact** momentum in [GE.E23a] (`t.propMom h`), so `l̸` contains `l⁻` and `l_T`. Then [P], confirmed in S1 part B:

- `T_{T,x}Γ ∝ (1/η) · 2l⁻ · γ⁺/(k² + iη)`, from `γ⁻ l̸ γ⁻ = 2l⁻γ⁻`;
- `T_{T,x}T_{T,x,y}Γ`: the single pair projection stays at the inner lines [RG.11.d7], and `l̸γ⁻γ⁺ = 2l⁻γ⁺ − l̸_Tγ⁻γ⁺`. The first term cancels `T_{T,x}Γ`; the difference is `(1/η) l̸_T γ⁻γ⁺/(k²+iη)`.
- S1: entries grow by 100 per factor 100 in `η` for both terms (`D = 4, 6`); the difference has the direction above to 8e-16. After `∫d^{2−2ε}l_T` it is `∝ p_T`, not 0.

Consequence. [GE.17] evaluates the two terms separately, each with its own `limCont`. S2 part B, `ε = −0.3`:

| Target (both satisfy H3, smooth) | `T_{T,x}Γ` | `T_{T,x}T_{T,x,y}Γ − T_{T,x}Γ` | `C_{T,x}` in Lean |
|---|---|---|---|
| generic | `1.18e2 · (−i)/η` | `2.65 i/η` | `0 − 0` (no limit, `limCont = 0`) |
| `Φ = γ⁻F₁ + p̸_T F₂`, `F₁` with `∫dp_T² F₁·((1−z)p_T² − zV) = 0` at each `(p⁺, V)` | converges, −3.392 (`η = 1e-2 … 1e-6`: −3.3925 → −3.3924) | `2.65 i/η` | `−3.39 − 0 ≠ 0` |

Grid changes 1e-7, common factors dropped. The convergence in row 2 holds at every `Re ε < 0` because the condition does not contain `ε` [P], so `limCont` is the continued finite part. `{T,y}` is the mirror and adds the same sign [P].
S3 shows that the PDF graph of equal content is already matched by the interference term, so `C_{T,x}` of the ladder must be 0. Hence [P4.h12.a] for the ladder is false as stated for the second target, and [P4] at `k = 2` with it.
`design-p4-k2.md` §2 lists this case as a zero ("lightlike pair", `k̸̂ l̸̂ = 0`, B76). That is true for a projected `l̂`, not for the exact `l`. `design-p4-k2-class.md` §3 dropped the zero because B76 was about a target leg, and §2 lists the term as nonzero with a partner.
The same factor `1/(iη)` is in `T_{T}T_{T,x}` of the ladder; there the `l_T` integral is scaleless and gives `η^{−ε} → 0` [P], not run.

**Options** (lead)
- (a) In [GE.E23a] (and the 4-d [GE.E10b]) take the slash of a K gluon at its hard end from the vertex momentum `t.vertexMom hH`, as [GE.E24m] `tgtGluonKEntry` already does for target gluons. Then `k̸̂ l̸̂ = 0`: both ladder terms are 0 at each `η`
  (S1: exactly 0 for `T_{T,x}Γ`; for the nested term 5e-14 to 4e-10 against 3e4 to 3e8, rounding times `1/η`). The values of the interference and vertex terms do not change (S1 part C: ≤ 7e-15). Not checked: `T_{T}T_{T,x}`, and the proofs in `Assembly/UVCancel*` that unfold [GE.E23a].
- (b) A region clause that removes `{T,x}`, `{T,y}` from the ladder. Changes [RG.5], `contents` and [P4.h10.r].
- (c) Evaluate `C_R Γ` with one limit for the sum of its terms. Does not help: the difference itself is `∝ 1/η`.

Recommendation: (a). The 4-d region term has the same pointwise factor [D], so [R.15] at `k = 2` should be checked against it too.

## 4. P4.h12.a: one inner K gluon

After option (a), three classes: ladder (0), interference, vertex.

**h12.a0, ladder.** `evalD(T_{T,x}Γ) = 0` and `evalD(T_{T,x}T_{T,x,y}Γ) = 0`. Route: `preIntegrandD = 0` pointwise from `γ⁻γ⁻ = 0`. 200 lines, half a run. Depends on the decision.

**h12.a1, comparison of continued limits.** If `v η z − C w η z → 0` as `η → 0⁺` for all `z` in a ball with `Re z < 0`, then `limCont v ε = C · limCont w ε` in the ball.
Route: for `C ≠ 0`, `G ↦ C·G` maps `IsLimCont w` to `IsLimCont v` and back, so no existence of a continuation is needed; `C = 0` as in `limCont_const_mul` (`OrderTwoLadderReduce.lean:22`). 60 lines.

**h12.a2, interference.** Variables as in c3 (`p⁺ = xP⁺ + l⁺`). One propagator `1/(k² + iη)`, numerator `2k⁺γ⁺`, so the inner value is `−(1−z)π^{1−ε}Γ(ε)μ^{−ε}` on both sides (Lemma E on the PDF side).
Difference: `[1/(l⁺ − iη/(2q̂⁻)) − 1/(l⁺ − iη)] · (1/l⁺)(1−z)^{1−ε}(zV − iη)^{−ε}`, bounded by `C(1−z)^{−1−Re ε}` × (H3 majorant), so dominated convergence for `Re ε < 0`. No Hölder clause needed.

**h12.a3, vertex.** `p⁺ = xP⁺`, `y = l⁺/p⁺ ∈ (0,1)`, `l⁻` by residues: `μ = y(1−y)V − iη` (`design-rapidity.md` §2). Difference: `|μ^{−ε}| ≤ C((yV)^a + η^a)`, `a = −Re ε`, against `|1/(y − iη) − 1/(y − icη)|`,
whose `y`-integral is bounded uniformly in `η`. So the `η^a` part goes to 0 by scaling and the rest by dominated convergence.
Extra work: the DIS term integrates `l⁺` over `ℝ` ([GE.E29n], `hardPlus`), the PDF graph uses `endpointDR` between breakpoints ([GE.E29d]). Needed: zero outside `(0, xP⁺)` (both `l⁻` poles on one side) and `endpointDR_eq_integral` (`Endpoint.lean:434`).
On the PDF side `p⁻` is inside `minusValue` with `l⁻`: Fubini in `(p⁻, l⁻)`, then Lemma E.

**Sum over graphs.** The PDF graph (real, `x` left) has two DIS terms of equal content, interference and ladder. The class sum must use "ladder = 0", not a pairing of terms with graphs.

Sizes: a2 1–2 runs, a3 2 runs, relabelling invariance of the three terms and of the four PDF graphs 1–2 runs (models [P4.h11.c1], [P4.h11.c2]). a2 and a3 are parallel after Lemma E.

**Status (2026-12-28).** The final lemmas are in `WilsonOneClasses.lean`, by the shapes `outer m s` (DIS) and `mixed m s` (PDF).

- a1: `limCont_eq_of_tendsto_sub` (`WilsonOneLimit.lean`). Where both limits exist, `limCont_eq_of_tendsto` [P4.h13.reg.c.u.f] is enough; it is used for a2 and for the DIS side of a3.
- a2, quark: class sums, both sides of the cut: `sum_region_interference_left`, `_right` (`WilsonOneReal.lean`), from [P4.h13.reg.c.z].
- a2, antiquark: `regionTwoSum_interference_anti` (`WilsonOneAnti.lean`). DIS side from the quark graphs with the target `C T C` ([P4.h13.anti.r]), PDF side computed on the graph (`pdfGraphValue_rG`).
- All flows and cuts in one lemma: `regionTwoSum_eq`; in the form the assembly [P4.h15] asks for: `regionXClass`.
- a3, DIS side: value of `{T,x}` on every labelling, both sides, both flows (`evalD_virLeft_relabel`, `evalD_virRight_relabel`), as the continued limit of one integral `virU` over `(y, k⁻, k_T)`.
- a3, PDF side, both flows: the value on every labelling (`pdfGraphValue_vG`). Hence the class sums `regionTwoSum_vertex`, both flows and both sides. Both `l⁻` integrals are absolutely convergent at `η > 0`;
  the breakpoints of the gluon loop are `ξP⁺` apart. `[GE.E29d]` needs no extra hypothesis: at `η > 0`, `Re ε < 0` the `l⁺` integrand is `O(y^{−1−Re ε})`.
- The pre-integrand of all eight graphs `mixG f a m s` transports along every labelling in Feynman gauge (`xG_pre_unrelabel`).
- The limit `η → 0⁺` of the vertex exists for `Re ε < 0`: `|μ|^{−Re ε}/|y ± iκη| ≤ C L (y + η)^{−Re ε − 1}`, `L` the size of `(k⁻, k_T)`. The split into an `η^a` part and a rest is not needed.

## 5. P4.h12.b: two target K gluons

Tree shape, `limUnder` [GE.15d]. Target gluons use the projected slash [GE.E24m], so no `l⁻`, `l_T` appear. With `g₁` nearer to the current (operator), on the left:
DIS `1/((−2q̂⁻(g₁+g₂)⁺ + iη)(−2q̂⁻g₂⁺ + iη))`, PDF `1/((−(g₁+g₂)⁺ + iη)(−g₂⁺ + iη))`; on the right the complex conjugate. One DIS graph for each PDF graph and each ordering, no sum needed.
So `DIS(η) = C · PDF(η/(2q̂⁻))` at each `η` [S1 for the integrand; the change of variable `ℓ_k⁺ → k⁻` is that of [P4.h7]].

**Obstruction 2.** `limUnder (C · f) = C · limUnder f` needs the limit to exist (or `C = 1`): without a limit `limUnder` is one fixed unknown number, unlike `limCont`, which is 0. At `k = 1`, `limUnder_wardKernel` (`OrderOneWardCut.lean:283`) uses existence from `holder_gluon`.
At `k = 2` the integral is `∫dl₁⁺dl₂⁺ amp/((l₁+l₂ − iη)(l₂ − iη))`. `holder_gluon` asks all other legs, also the second gluon, to stay `≥ δP⁺`, with a constant that may grow as `δ → 0`. Nothing controls the corner `l₁⁺, l₂⁺ → 0`.
S2 part C: amplitude `e^{−r²} φ(l₁⁺/l₂⁺)`, bounded, symmetric in the gluons.

| `φ` | same side, `η = 1e-2, 1e-4, 1e-6, 1e-8` | one per side |
|---|---|---|
| 1 | −4.857, −4.934, −4.935, −4.935 | 9.650, 9.867, 9.870, 9.870 |
| `1 + sin(2θ)/2` | 5.51, 19.8, 34.3, 48.8 (`+(π/2) ln(1/η)`) | 27.7, 56.6, 85.6, 114.5 |

The second amplitude is allowed by H3 as it is written [P] (full Dirac, colour and `p_T` dependence taken as a smooth factor). So h12.b cannot be proved from H3 as stated, and is false for this target unless the junk value is 0.
**Options** (lead): (a) extend `holder_gluon` to a set of gluon legs, all of which may reach `l⁺ = 0`, quark legs interior; physically the same assumption as B82. (b) define the tree value with `lim` 0 when there is no limit (changes [GE.15d]);
then `C · 0 = 0` and h12.b holds with no new hypothesis. Recommendation: (a) if the PDF should be meaningful, (b) if a cheap proof is wanted; H3 is a main hypothesis, so this is the project lead's choice.

Lemmas: b1 `limUnder (f ∘ (·/r)) = limUnder f` for `r > 0` (no existence needed, `map (·/r) 𝓝[>]0 = 𝓝[>]0`), 20 lines. b2 integrand identity, six graphs up to mirror and flow, 500 lines (model: `OrderOneWardDis`, `OrderOneWardPdf`, `OrderOneWardMatch`; PDF denominators `eikOuterGluons_two` `PdfTwoEmission.lean:54`).
b3 with (a): two-variable pole limit, 400 lines (extend `WilsonPole.lean`); with (b): nothing. b4 relabelling, 300 lines. 3–5 runs with (a), 2–3 with (b). Independent of c3 and h12.a.
Colour [D]: both chains give `T^{a₂}T^{a₁}` in the same order; the antiquark sign `(−1)` per `eikonalG` [GE.E9e] was read, not run.

**Status (2026-12-28), `scripts/study_wilson2.py`:** the integrands match for LL, LR and RR, quark and antiquark, both gluon orders, colour included (3e-16).
Graphs where two target gluons meet in a `ggg` vertex have no region term of their own and no PDF partner: on both sides [G.20c] excludes them (60 DIS and 48 PDF graphs, none kept),
because the vertex is a correction on one target leg and belongs to `T.amp` (Q-TLEG). Nothing has to cancel. Option (a) as implemented (B134) controls the corner but not the pole lines: B161.

## 6. P4.h10.c: PDF graphs at k = 2 [S3]

Per quark flavour, up to labels; the antiquark operator has the same counts (45, 18). The gluon operator (77 graphs) is out of scope.

| Class (quark operator) | graphs | value | reason, lemma |
|---|---|---|---|
| ladder | 1 | partner of ladder `{T,x,y}` | [P4.h11.d2] |
| `x` + `eikonalG`: `x` left/right × `eikonalG` left/right | 4 | partners of vertex (2) and interference (2) | h12.a |
| two target gluons on `eikonalG`: LL, LR, RR | 3 | partners of `wilson` | h12.b, `twoEmissionLeft`, `twoEmissionBoth` |
| in scope, both target legs on one side of the cut | 7 (3 `qqg qqg`, 4 `qqg eikonalG`) | 0 | H3: `conservation` makes the left plus sum 0, `support` makes it positive, so `amp = 0` |
| gluon joining two `eikonalG` | 3 | 0 | `n·n = 0` in [GE.E32b], needs `ξ = 1`: `label` end gives 0; the `lin` term has coefficient `ξ − 1` |
| `qqg qqg`, gluon legs at `T` | 4, one with a DIS partner (gluon pair → quark, also 0) | 0 | scope |
| `eikonalG` + `qqg` / `ggg` / `ghost` | 12 / 4 / 4 | 0 | scope of `pdfChain` [GE.E32] |
| two `eikonalG`, not one quark pair + gluons on the Wilson line | 3 | 0 | scope |

At `k = 1` the same script gives 6 kept, 2 in scope, as in [P4.h8.s2.z3]. No `ctQuark`: it would be a correction on a target leg.
S3 uses the pairing of `p4_k2_classify.py` ("equal content"). Real Wilson graphs have two DIS terms each (section 4).

**Lemma list** (pattern of [P4.h10.a])

| ID | Statement | Route | Runs |
|---|---|---|---|
| h10.c1 | vertices of a graph in `pdfGraphs nf a 2`: `T`, two operators, two order-one vertices of kind `qqg`, `ggg`, `ghost`, `eikonalG`, or one of order two | as `pdfOrderOne_vertex_kind` [P4.h8.s2.z13] | 0.5 |
| h10.c2 | value 0 if a `ggg`, `gggg`, ghost or `ct` vertex occurs | `pdfPreIntegrandD_eq_zero_of_gluonic` [P4.h8.s2.z32]; `ct` kinds: `pdfChain = none` | 0.5 |
| h10.c3 | value 0 if both quark legs of `T` are on one side | `amp = 0` by H3, so `targetFactor = 0`; any `k` | 0.5 |
| h10.c4 | value 0 if a gluon joins two `eikonalG` (`ξ = 1`) | `eikVertexD = 0` | 0.3 |
| h10.c5 | skeleton of `T`, `op_L`, `op_R`, `u`, `v`: quark flow, Wilson paths, gluon pairing, sides; finite check | general matching lemma [P4.h10.a.m1], `decide +kernel` as [P4.h10.a.m18] | 1–2 |
| h10.c6 | outside the 8 live shapes `pdfChain = none` or c3, c4 | c5 | 0.5 |
| h10.c | `∑ pdfGraphValue` over `pdfGraphs nf a 2` = sum over the labellings of the 8 shapes, 0 for the gluon | regrouping [P4.h8.s2.m11] | 0.5 |

Independent of h11 and h12; can start now. 3–4 runs in total.

**Status (2026-12-27): done in Lean**, `PdfTwo{Pattern,Vanish,Classify,Graphs,Sum}.lean`, for the quark and the antiquark operator, `radialDimReg`, `ξ = 1`, `x > 0`, every `ε`.

- Sum: `sum_pdfGraphs_two_eq_classes` [P4.h10.c], over `PdfTwoShape` = `ladder`, `mixed m s`, `wilson c` (8 classes). Quark operator with the named graphs (`pdfLadder`, `chainWilsonGraph`, `chainWilsonMirror`, `twoEmissionLeft`, `twoEmissionBoth`): `sum_pdfGraphs_two_quark` [P4.h10.c.4].
- Labellings per class: `PdfTwoShape.card_labellings`, `5! 12!` (ladder, mixed) and `5! 14!` (wilson).
- Zeros: `pdfGraphValue_two_eq_zero_of_not_class` [P4.h10.c.2]. The finite check finds the same 18 graphs in scope as the script.
- Gluon operator: value 0 at every order, by scope only (`pdfGraphValue_gluon_eq_zero`).
- Correction to the table: of the 3 `qqg qqg` zeros only 2 have both target legs on one side. The third is the ladder with `x` right and `y` left; its legs are on both sides (swapped). It is 0 because the Wilson line of the left operator carries `ξP⁺` across the cut, so the cut quark line carries `−ξP⁺ < 0` (`pdfGraphValue_eq_zero_of_op_cut`). This needs `ξ > 0`, not H3.

## 7. Order of work

**Hypotheses of [P4]** [D] (`Factorize.lean:649`): it has no `gaugeParam = 1`, and `k ≤ K` with `K` arbitrary, so its `sorry` covers all `k ≥ 2`. The commit 242f5cb statement of c3 and all of this study have `ξ = 1`
(numerators of section 2, the `n·n = 0` graphs of section 6). To use them, [P4] needs `ξ = 1` and `k ≤ 2`, or a version with these hypotheses for the one-loop theorem. Lead's decision.

1. Decisions: section 3 (K-gluon slash), section 5 (H3 or tree limit), hypotheses of [P4].
2. In parallel now: Lemma E (c3.e1–e5), c3.f, h10.c, h12.a1.
3. After Lemma E: c3.g, h12.a2, h12.a3. After the decisions: h12.a0, h12.b.

Total 14–21 runs, against 6–11 in `design-p4-k2-class.md` §6. The difference is the vertex (h12.a3), relabelling for the new classes and h10.c, which was not split before.

Not checked: mirror graphs and antiquark flow numerically; `T_{T}T_{T,x}`; the effect of option (a) on proved lemmas; the integrated values of the vertex and interference terms (S1 is pointwise; `r2_rapidity_check.py` has the scalar virtual limit); S1 against Lean itself.
