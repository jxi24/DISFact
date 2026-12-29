import DISFact.Regions.Approximator
import DISFact.Graphs.StruckLine
import DISFact.Renorm.PDF
import DISFact.Foundations.Dirac
import DISFact.DimReg.Continuation

/-!
# Chapter 5 — Regions: hypotheses H3, H4, H5

* **H3** (`TargetSubgraph.CollinearScaling`) is stated with the target subgraph in
  `DISFact.Graphs.FeynmanRules`, because H2's finiteness clause also refers to it.
H4 and H5 are stated for one target at a time and assumed, in the main theorems, for each target
obeying H3 (decision of the project lead, 2026-12-02, B10), as is H1 finiteness (`FiniteFor`).

* **H4** (`LeadingRegions.InclusiveDIS`): power counting — an envelope for each forward graph whose
  integral against the cut measure, weighted by the accuracy weight `min((λ*/Q)^a, (m/λ*)^b)`, is
  power suppressed.
* **H5** (`ApproximatorBounds`): integrability of the integrand and the remainder, and pointwise
  bounds relative to the envelope: the collinear-subtracted integrand and the maximal-region terms
  are `O((λ*/Q)^a E)`, and the remainder is `O((m/λ*)^b E)`.

Multi-scale form (decision Q-RG17/D4 option 1, 2026-12-02; `NOTES/design-qd.md` appendix): each
region `R` has its own scale `λ_R` ([RG.12]) and the graph's collinear scale is
`λ* = min_{R not maximal} λ_R` ([RG.12a]). Collins's mechanism: the remainder is small because the
collinear and hard approximation errors combine into `min((λ*/Q)^a, (m/λ*)^b)`. H4 and H5 are
stated for `gPower ≤ 2` (decision Q-D6, 2026-12-02: the handbag at `k = 0`, the O(g) target-gluon
graphs at `k = 1`, one-loop graphs at `k = 2`). Integrals and almost-everywhere bounds are with
respect to `cutMeasure Γ` ([G.31a], decision Q-D1, 2026-12-02). All-order statements:
`NOTES/questions.md` Q10 (Soper). The error scale is `(m/Q)^p log^N(Q/m)` as `Q → ∞` at fixed `x`.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[H4.d1]** Power-suppressed error scale `(m/Q)^p log^k(Q/m)`. -/
noncomputable def powerScale (m p : ℝ) (k : ℕ) (Q : ℝ) : ℝ := (m / Q) ^ p * Real.log (Q / m) ^ k

/-- **[H4.d2] Accuracy weight** at collinear scale `λ*`: `min((λ*/Q)^a, (m/λ*)^b)`, with no case
split (decision Q-RG17/D4 option 1, 2026-12-02). A graph with no non-maximal region has
`λ* = Q` ([RG.12a]), hence weight `min(1, (m/Q)^b)`. -/
noncomputable def accuracyWeight (m a b lam Q : ℝ) : ℝ := min ((lam / Q) ^ a) ((m / lam) ^ b)

/-- **[H4] Leading regions and power counting** for one target `T` (one loop, `gPower ≤ 2`;
decisions 2026-12-02, Q-D1, Q-D6 and Q-RG17/D4 option 1; stated per target, decision of the
project lead, 2026-12-02, B10). Data: accuracy exponents `a, b > 0` and a nonnegative envelope
`E(Q, ℓ)` for each forward graph `G` (per forward graph, on the loop variables shared by its cuts:
decision of the project lead, 2026-12-04, B25 option (i)), such that the envelope weighted by the
accuracy weight at the forward graph's collinear scale `λ*_G` ([RG.12h]) integrates (against
`fwdMeasure G` [RG.12e]) to a power-suppressed amount. With H5 (pointwise
accuracy relative to `E`) this encodes the Libby–Sterman result that the collinear and hard
regions are the only leading ones (Collins §10.1). Assumed in the main theorems for each target
obeying H3, so one pathological target cannot make H4 false for all. Statement beyond one loop:
`NOTES/blockers.md` B1, `NOTES/questions.md` Q10.

**All-orders:** every field is guarded by `k ≤ 2`, so for `k ≥ 3` H4 says nothing and [P5.F], [P5]
cannot follow from it (#47). -/
structure LeadingRegions.InclusiveDIS (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) where
  /-- accuracy exponent of the collinear approximators -/
  a : ℝ
  /-- accuracy exponent of the hard approximators -/
  b : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  /-- envelope `E(Q, ℓ)` of the forward graph `G` for structure function `i`, `x`, `μr`, on the
  loop variables shared by its cuts (B25 option (i)) -/
  envelope : StructFn → ℝ → ℝ → (G : FGraph th.nf) → ℝ → FwdLoop G → ℝ
  envelope_nonneg : ∀ i x μr G Q ℓ, 0 ≤ envelope i x μr G Q ℓ
  /-- the weighted envelope is integrable and its integral is power suppressed -/
  envelope_bound : ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf k,
      (∀ᶠ Q in atTop, Integrable (fun ℓ =>
        accuracyWeight T.m a b (fwdCollinearScale T k G Q ℓ) Q * envelope i x μr G Q ℓ)
          (fwdMeasure G)) ∧
      ∃ p > (0 : ℝ), ∃ N : ℕ,
        (fun Q => ∫ ℓ, accuracyWeight T.m a b (fwdCollinearScale T k G Q ℓ) Q *
            envelope i x μr G Q ℓ ∂fwdMeasure G) =O[atTop] powerScale T.m p N

/-- **[R.15a.d1a] Dim-reg value of one UV subtraction of a term** (B21 (c2.0), decision of the
project lead, 2026-12-07: the normalization of [GE.15d]). For the `uvSub` entry on loop `u`: the
`d`-extension [G.35s.d8] `uvSubtraction (uvBarInput t u ℓ) μ ε` of the subtraction (asymptote
coefficient `A₀ + ε C` since 2026-12-23, B105; old: `A_ε`), at
`μ = kin.μ`, depends on loop `u`'s transverse momentum only through `l_T,u² = ρ²`; it is integrated
by `D.integral (2 − 2ε) 0` (the `l_T`-angle-averaged family [GE.E30a], B87, [G.35s.6]), times `(2π)^{2ε}` (the one
`dᵈl/(2π)ᵈ` of [GE.E29]; the 4-dimensional `(2π)^{−4·loops}` and the cut Jacobian are inside
[GE.E30a]), and integrated over loop `u`'s `l⁻` (Lebesgue; old: `l⁺`, B99 (A), project
lead 2026-12-22, through [GE.E30a]) and the other loops' variables (with
the pinned measure [GE.E31a], as in the `.one` branch of [GE.15d]). -/
noncomputable def uvSubValueD (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ε : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ (2 * ε) *
    ∫ b : {k // k ≠ u} → LF.Momentum, ∫ lp : ℝ,
      D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
        uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) t.kin.μ ε (ρ ^ 2))
      ∂MeasureTheory.volume ∂GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1

/-- **[R.15a.d1r] Dim-reg value of the UV subtractions of a struck-line self-energy** (B93 (A),
project lead 2026-12-22): the `uvSub` entries of [GE.14r], half per side of the cut, with the prefactor
of [R.15a.d1b]. Its value is `+½ δ₂ ×` Born per side up to `O(ε)`. `0` where [GE.14r] is `0`. -/
noncomputable def struckUVValueD (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ) (ε : ℂ) : ℂ :=
  open Classical in
  if t.kin.gaugeParam ≠ 1 then 0
  else match GE.struckSE t with
    | none => 0
    | some t' => (1 / 2 : ℂ) * (GE.ctCoeff t' ε *
        FR.couplingFactor t'.kin.μ ε (Γ.g.gPower - 2 * GE.ctOrderSum (Γ := Γ)) *
        (t'.uvSub.map fun u => uvSubValueD D t' u.loop ε).sum)

/-- **[R.15a.d1b] Dim-reg value of the UV subtractions of a term** (B21 (c2.0); decision of the
project lead, 2026-12-07): the part of the dim-reg value [GE.15] of `t` that is not the
`d`-extension of its 4-dimensional value [GE.14].
* Where [GE.14] is `0` (PDF-counterterm terms, PDF terms, counterterm graphs) the `d`-extension is
  `0`, so this is the whole value `termEvalD D t ε` (B21, "Decomposition": `DR[rem Γ_ct]` sits on
  the subtraction side; a counterterm graph's remainder is `O(1/ε)` times a power-suppressed
  tree difference, not continuous at `ε = 0`).
* On the terms [GE.15d] amputates (on-shell insertions [GE.E27b], value `0` in `d` dimensions)
  it is [R.15a.d1r], the subtractions of the struck-line integrand [GE.14r] (old → new, B93 (A),
  project lead 2026-12-22; old: `0`, as [GE.14] was `0` there, B33 (a)).
* Otherwise it is the sum over the term's `uvSub` entries of [R.15a.d1a], with the prefactor of
  [GE.15d]: the counterterm coefficient [GE.E14r] and the bare-coupling factor
  `μ^{ε (gPower − 2 Σ j_v)}` [GE.E14s] (both `1` at `ε = 0`, as in the 4-dimensional [GE.14]). -/
noncomputable def termUVValueD (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ) : ℂ → ℂ :=
  fun ε =>
    if t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ) then GE.termEvalD D t ε
    else if GE.onShellInsertion t then struckUVValueD D t ε
    else GE.ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * GE.ctOrderSum (Γ := Γ)) *
      (t.uvSub.map fun u => uvSubValueD D t u.loop ε).sum

/-- **[R.15a.d1] Dim-reg value of the UV subtractions of a remainder** (B21 (c2.0), decision of
the project lead, 2026-12-07, option (a): the normalization of [GE.15d]): the `d`-dimensional value
`DR[s]` of the integrand-level UV subtractions `s` of the terms of the remainder `Γ − ∑_R C_R Γ`
([G.35], [G.35s.d8]), i.e. the linear extension of [R.15a.d1b] to `regionRemainderExpr`, each term
weighted with its coefficient. `termEvalD` ignores `uvSub` ([GE.15]), so `DR[rem] − DR[s]` is the
dim-reg value of the `d`-extension `r_d` of the 4-d remainder (`NOTES/blockers/B21.md`,
"Condition 2 as a Lean statement"). -/
noncomputable def remainderUVValueD (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) : ℂ → ℂ :=
  Finsupp.linearCombination ℂ (termUVValueD (th := th) D) (regionRemainderExpr th ct T Γ i x Q μr)

/-- **[R.15a.d2] Dim-reg value of the `d`-extended remainder** `DR[r_d]` (B21 (c2.0)): the
dim-reg value [GE.17] of the remainder `Γ − ∑_R C_R Γ` minus the dim-reg value [R.15a.d1] of its UV
subtractions, i.e. the remainder with its UV subtractions kept in `d` dimensions. -/
noncomputable def remainderValueDExt (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) : ℂ :=
  GE.evalD D (regionRemainderExpr th ct T Γ i x Q μr) ε - remainderUVValueD D th ct T Γ i x Q μr ε

/-- **[R.15a.d1c]** A term on which [GE.14] is not identically `0` and which has no `uvSub`
entries has no UV-subtraction value. -/
theorem termUVValueD_of_uvSub_nil (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (h0 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = false)
    (h : t.uvSub = []) : termUVValueD D t = 0 := by
  have hs : ∀ ε, struckUVValueD D t ε = 0 := by
    intro ε
    unfold struckUVValueD
    split_ifs
    · rfl
    · split
      · rfl
      · rename_i t' ht'
        obtain ⟨r, rfl⟩ := GE.struckSE_eq_withRes ht'
        simp [GE.Term.withRes, h]
  funext ε
  simp only [termUVValueD, h0, h]
  split_ifs <;> simp_all

/-- **[R.15a.d1d]** On a counterterm graph the UV-subtraction value [R.15a.d1b] of a term is its
whole dim-reg value [GE.15]. -/
theorem termUVValueD_of_hasCt (D : DimReg) {Γ : CutGraph th.nf} (h : GE.hasCt (Γ := Γ) = true)
    (t : GE.Term Γ) : termUVValueD D t = GE.termEvalD D t := by
  funext ε
  simp [termUVValueD, h]

/-- **[R.15a.d2a]** On a counterterm graph the `d`-extended remainder [R.15a.d2] is `0`, as is
its 4-dimensional integrand ([GE.14]). -/
theorem remainderValueDExt_of_hasCt (D : DimReg) (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (h : GE.hasCt (Γ := Γ) = true) (ε : ℂ) :
    remainderValueDExt D th ct T Γ i x Q μr ε = 0 := by
  have e : termUVValueD (th := th) D = GE.termEvalD (Γ := Γ) D :=
    funext (termUVValueD_of_hasCt D h)
  simp only [remainderValueDExt, remainderUVValueD, GE.evalD, e, sub_self]

/-- **[R.15a.d3] Transverse dim-reg value** in `2 − 2ε` transverse dimensions of a radial
integrand with admissibility data `A`: `Ω_{2−2ε} · DR_{2−2ε}[f]` ([P0], split radius `1`). -/
noncomputable def transverseValueD {f : ℝ → ℂ} (A : DR.RadialAdmissible f) (ε : ℂ) : ℂ :=
  DR.sphereArea (2 - 2 * ε) * DR.radialDR A 1 (2 - 2 * ε)

/-- **[R.15a.d4] Dim-reg continuity of the remainder of one forward graph** (B21 (c2.0), the H5
clause `dimReg`; decision of the project lead, 2026-12-07, option (a)). For all large `Q` there are
outer variables `ω ∈ Ω` with a measure `ν` and, for each `ε` and `ω`, a transverse radial integrand
`f ε ω` (in `r = |k_T|` of the transverse integral done last) with admissibility data `A ε ω`
([P0.d8]), such that, for a.e. `ω`,
* `ε ↦ DR_{2−2ε}[f ε ω]` is continuous at `ε = 0` (dim-reg continuity of the family, as given by
  admissibility data holomorphic in `ε` near `0`), `2 ∉ closure (A 0 ω).poles`, and
  `r ↦ r · f 0 ω r` is integrable on `(0, ∞)` (the 4-d transverse integral converges);
and
* the transverse values [R.15a.d3] are bounded by one `ν`-integrable `g`, uniformly for small
  `ε ≠ 0` (dominated convergence for the outer integral), and are measurable in `ω`;
* the `d`-extended remainder [R.15a.d2], summed over the cuts of `G`, is the outer integral of the
  transverse values for small `ε ≠ 0`, and the 4-d remainder integral [RG.15] over `fwdMeasure G`
  is its `ε = 0` form `∫ Ω₂ ∫₀^∞ r f 0 ω r dr dν`. -/
def DimRegContinuityAt (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf) : Prop :=
  ∀ᶠ Q in atTop, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (f : ℂ → Ω → ℝ → ℂ)
      (A : ∀ ε ω, DR.RadialAdmissible (f ε ω)) (g : Ω → ℝ),
    Integrable g ν ∧
    (∀ᵐ ω ∂ν,
      Tendsto (fun ε => DR.radialDR (A ε ω) 1 (2 - 2 * ε)) (nhdsWithin 0 {0}ᶜ)
        (nhds (DR.radialDR (A 0 ω) 1 2)) ∧
      (2 : ℂ) ∉ closure (A 0 ω).poles ∧
      IntegrableOn (fun r : ℝ => (r : ℂ) ^ ((2 : ℂ) - 1) * f 0 ω r) (Ioi 0)) ∧
    (∀ᶠ ε in nhdsWithin 0 {0}ᶜ,
      AEStronglyMeasurable (fun ω => transverseValueD (A ε ω) ε) ν ∧
      ∀ᵐ ω ∂ν, ‖transverseValueD (A ε ω) ε‖ ≤ g ω) ∧
    (∀ᶠ ε in nhdsWithin 0 {0}ᶜ,
      ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ren.ct T ⟨G, s⟩ i x Q μr ε =
        ∫ ω, transverseValueD (A ε ω) ε ∂ν) ∧
    ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ ∂fwdMeasure G =
      ∫ ω, DR.sphereArea 2 * DR.radialIntegral 2 (f 0 ω) ∂ν

/-- **[H5] Approximator accuracy** for one target `T` (one loop, `gPower ≤ 2`; decisions
2026-12-02, Q-D1, Q-D6 and Q-RG17/D4 option 1; stated per target, decision of the project lead,
2026-12-02, B10), relative to the envelope of H4, at the collinear scale `λ* = λ*(Q, ℓ)`
([RG.12a]), almost everywhere and for all large `Q`, **summed over the cuts of each forward graph
`G`** ([RG.12g]) at the loop variables shared by its cuts, with the forward graph's collinear scale
`λ*_G` ([RG.12h]), envelope and measure `fwdMeasure G` (decisions of the project lead, 2026-12-04:
B21 condition 1 option (A), which settles B12.5, and B25 option (i); per cut graph the remainder is
not integrable, because of the soft endpoint of the one-loop vertex, `NOTES/blockers.md` B21):
* `integrable`: the summed integrand and the summed remainder `Γ − ∑_R C_R Γ` are integrable.
  Individual subtraction terms are *not* integrable in 4 dimensions (UV-divergent collinear `k_T`
  integral,
  removed by PDF renormalization in dim reg, Collins §10.1.4; `NOTES/blockers.md` B1); they are
  integrated in dim reg instead (`regionTermValue`);
* `collinear` (Collins §10.7, theorems 1–2 for the maximal regions): the collinear-subtracted
  integrand `Γ − ∑_{R not maximal} C_R Γ` and the maximal-region terms `∑_{R maximal} C_R Γ` are
  both `≤ C (λ*/Q)^a E`;
* `hard` (accuracy of the maximal-region approximators near the closest collinear pinch surface,
  Collins (10.80)): the remainder `Γ − ∑_R C_R Γ` is `≤ C (m/λ*)^b E`.
* `dimReg` (B21 (c2.0); statement change approved by the project lead, 2026-12-07, option (a)):
  dim-reg continuity [R.15a.d4] of the `d`-extended remainder of each forward graph: radial
  admissibility data for its transverse integrands, continuous in `ε` at `0`, `2` off the poles,
  and an integrable bound in the outer variables uniform for small `ε ≠ 0`. At one loop this is
  expected to be a theorem ([R.15c], `DISFact/Assembly/OpenTasks.lean`), after which it can be
  dropped.
For a chain `c < R_H` this is the earlier single-scale H5; for graphs with no region (`λ* = Q`)
`hard` says `|Γ| ≤ C (m/Q)^b E`.

**Limitation at `k = 2`** (project lead, 2026-12-23; B105, B103): the clauses are unchanged, and they
exclude targets whose `γ⁻` component does not vanish at `k⁻ = 0`: `integrable` fails for these
(argued and tested by script, not proved in Lean).

**All-orders:** the `k ≤ 2` guards (#47); `integrable` is the mixed 4-d formulation, exact only at
one loop (#48); the clauses are single-scale and bound composite subtracted integrands (#52). -/
structure ApproximatorBounds (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (hLR : LeadingRegions.InclusiveDIS ren T) : Prop where
  integrable : ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf k,
      ∀ᶠ Q in atTop,
        Integrable (sumCuts k G fun Γ => disIntegrand th ren.ct T Γ i x Q μr) (fwdMeasure G) ∧
        Integrable (sumCuts k G fun Γ => regionRemainder th ren.ct T Γ i x Q μr) (fwdMeasure G)
  collinear : ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf k,
      ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ᵐ ℓ ∂fwdMeasure G,
        ‖sumCuts k G (fun Γ => collinearSubtracted th ren.ct T Γ i x Q μr) ℓ‖ ≤
          C * (fwdCollinearScale T k G Q ℓ / Q) ^ hLR.a * hLR.envelope i x μr G Q ℓ ∧
        ‖sumCuts k G (fun Γ => maximalTerms th ren.ct T Γ i x Q μr) ℓ‖ ≤
          C * (fwdCollinearScale T k G Q ℓ / Q) ^ hLR.a * hLR.envelope i x μr G Q ℓ
  hard : ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf k,
      ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ᵐ ℓ ∂fwdMeasure G,
        ‖sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ‖ ≤
          C * (T.m / fwdCollinearScale T k G Q ℓ) ^ hLR.b * hLR.envelope i x μr G Q ℓ
  dimReg : ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf k,
      DimRegContinuityAt ren T k i x μr G

/-- **[H3.1.d1a]** Where the index-independent Gaussian can have a nonzero amplitude:
each allowed exchange has positive sign. -/
private def GaussLegs {nf : ℕ} (legs : List (FieldKind nf × Bool)) : Prop :=
  ∀ s : TargetLegSwap legs, (legs.get s.i).1.exchangeSign = 1

/-- **[H3.1.d1b]** A quark on the left and an antiquark on the right admit no identical-leg swap. -/
private theorem noSwap_quarkPair {nf : ℕ} {f g : Fin nf}
    (s : TargetLegSwap [(.quark f, true), (.antiquark g, false)]) : False := by
  have he := congrArg Prod.snd s.identical
  have hne := s.distinct
  generalize s.i = i at he hne
  generalize s.j = j at he hne
  fin_cases i <;> fin_cases j <;> first | exact hne rfl | cases he

/-- **[H3.1.d1c]** The Gaussian accepts the quark-pair leg list. -/
theorem gaussLegs_quarkPair {nf : ℕ} (f : Fin nf) :
    GaussLegs [(.quark f, true), (.antiquark f, false)] :=
  fun s => (noSwap_quarkPair s).elim

/-- **[H3.1.d1d]** Side-restricted sums are invariant under swapping identical same-side legs. -/
private theorem TargetLegSwap.sum_side {nf : ℕ} {legs : List (FieldKind nf × Bool)}
    (s : TargetLegSwap legs) {A : Type*} [AddCommMonoid A] (side : Bool)
    (v : Fin legs.length → A) :
    (∑ j with (legs.get j).2 = side, v (s.perm j)) =
      ∑ j with (legs.get j).2 = side, v j := by
  simp only [Finset.sum_filter]
  simpa only [s.get_perm] using
    Equiv.sum_comp s.perm (fun j => if (legs.get j).2 = side then v j else 0)

/-- **[H3.1.d1] Witness target for H3.1:** `P⁺ = m = 1`, and for every leg list the Gaussian
`∏ⱼ exp(−(|kⱼ⁻| P⁺ + |kⱼ_T|²)/m²)` in `k⁻`, `k_T` on the collinear scale, times the indicator
that the total left plus momentum is in `(0, P⁺]`, every leg has `|kⱼ⁺| ≤ P⁺`, and momentum is
conserved across the cut (left total = right total, componentwise). The amplitude is independent of
spin and colour and vanishes on lists with repeated identical same-side fermions (B45). -/
noncomputable def gaussTarget (nf : ℕ) : TargetSubgraph nf where
  Pplus := 1
  Pplus_pos := one_pos
  m := 1
  m_pos := one_pos
  amp legs ks _ _ :=
    open Classical in
    if GaussLegs legs ∧ 0 < ∑ j with (legs.get j).2 = true, (ks j).plus ∧
        ∑ j with (legs.get j).2 = true, (ks j).plus ≤ 1 ∧ (∀ j, |(ks j).plus| ≤ 1) ∧
        ((∑ j with (legs.get j).2 = true, (ks j).plus) =
            ∑ j with (legs.get j).2 = false, (ks j).plus ∧
          (∑ j with (legs.get j).2 = true, (ks j).minus) =
            ∑ j with (legs.get j).2 = false, (ks j).minus ∧
          (∑ j with (legs.get j).2 = true, (ks j).perp) =
            ∑ j with (legs.get j).2 = false, (ks j).perp) then
      ((∏ j, Real.exp (-((|(ks j).minus| * 1 + ‖(ks j).perp‖ ^ 2) / 1 ^ 2)) : ℝ) : ℂ)
    else 0
  amp_exchange := by
    classical
    intro legs s ks spins colors
    change (if _ then _ else _) = _ * (if _ then _ else _)
    simp only [Function.comp_apply]
    have hplus : (∀ j, |(ks (s.perm j)).plus| ≤ 1) ↔ ∀ j, |(ks j).plus| ≤ 1 :=
      ⟨fun h j => by simpa using h (s.perm.symm j), fun h j => h (s.perm j)⟩
    simp only [hplus,
      s.sum_side true (fun j => (ks j).plus), s.sum_side false (fun j => (ks j).plus),
      s.sum_side true (fun j => (ks j).minus), s.sum_side false (fun j => (ks j).minus),
      s.sum_side true (fun j => (ks j).perp), s.sum_side false (fun j => (ks j).perp),
      Equiv.prod_comp s.perm (fun j => Real.exp (-((|(ks j).minus| * 1 +
        ‖(ks j).perp‖ ^ 2) / 1 ^ 2)))]
    split_ifs with h
    · rw [h.1 s, one_mul]
    · rw [mul_zero]

/-- **[H3.1.a] A Gaussian falls faster than any power:** for `u ≥ 0` and every real `N`,
`e^{−u} ≤ e · ⌈N⌉! · (1 + u)^{−N}` (from `xⁿ/n! ≤ eˣ`). -/
theorem exp_neg_le_mul_rpow {u : ℝ} (hu : 0 ≤ u) (N : ℝ) :
    Real.exp (-u) ≤ (Real.exp 1 * (Nat.ceil N).factorial) * (1 + u) ^ (-N) := by
  set n := Nat.ceil N
  have hx : 1 ≤ 1 + u := by linarith
  have hx0 : 0 < 1 + u := by linarith
  have h1 : (1 + u) ^ N ≤ (1 + u) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil N)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (1 + u) ^ n ≤ Real.exp (1 + u) * n.factorial := by
    have := Real.pow_div_factorial_le_exp (1 + u) hx0.le n
    rwa [div_le_iff₀ hf] at this
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx0 N)]
  calc Real.exp (-u) * (1 + u) ^ N ≤ Real.exp (-u) * (1 + u) ^ n := by gcongr
    _ ≤ Real.exp (-u) * (Real.exp (1 + u) * n.factorial) := by gcongr
    _ = Real.exp 1 * n.factorial := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp

/-- **[H3.1.c1]** `1 + Σ xⱼ ≤ ∏ (1 + xⱼ)` for nonnegative `xⱼ`. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j) : 1 + ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 + x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have ih' := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ s, x j :=
      Finset.sum_nonneg fun j hj => hx j (Finset.mem_insert_of_mem hj)
    nlinarith

/-- **[H3.1.c2]** `|e^{−U} − e^{−V}| ≤ (e^{−U} + e^{−V}) · min(|U − V|, 1)`. -/
theorem exp_neg_sub_exp_neg_le (U V : ℝ) :
    |Real.exp (-U) - Real.exp (-V)| ≤
      (Real.exp (-U) + Real.exp (-V)) * min |U - V| 1 := by
  have key : ∀ A B : ℝ, A ≤ B → |Real.exp (-A) - Real.exp (-B)| ≤
      Real.exp (-A) * min |A - B| 1 := by
    intro A B hAB
    have hle : Real.exp (-B) ≤ Real.exp (-A) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    have hB : Real.exp (-B) = Real.exp (-A) * Real.exp (-(B - A)) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : 1 - Real.exp (-(B - A)) ≤ B - A := by
      have := Real.add_one_le_exp (-(B - A)); linarith
    have h2 : 1 - Real.exp (-(B - A)) ≤ 1 := by
      have := Real.exp_pos (-(B - A)); linarith
    rw [hB]
    have hpos := Real.exp_pos (-A)
    have : Real.exp (-A) * (1 - Real.exp (-(B - A))) ≤ Real.exp (-A) * min (B - A) 1 :=
      mul_le_mul_of_nonneg_left (le_min h1 h2) hpos.le
    linarith
  rcases le_total U V with h | h
  · have := key U V h
    have h0 : 0 ≤ Real.exp (-V) * min |U - V| 1 :=
      mul_nonneg (Real.exp_pos _).le (le_min (abs_nonneg _) zero_le_one)
    nlinarith
  · have := key V U h
    rw [abs_sub_comm, abs_sub_comm V U] at this
    have h0 : 0 ≤ Real.exp (-U) * min |U - V| 1 :=
      mul_nonneg (Real.exp_pos _).le (le_min (abs_nonneg _) zero_le_one)
    nlinarith

/-- **[H3.1.c3]** `(1 + u) e^{−u} ≤ e · ⌈N + 1⌉! · (1 + u)^{−N}` for `u ≥ 0` (from [H3.1.a]). -/
theorem one_add_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) (N : ℝ) :
    (1 + u) * Real.exp (-u) ≤
      (Real.exp 1 * (Nat.ceil (N + 1)).factorial) * (1 + u) ^ (-N) := by
  have h := exp_neg_le_mul_rpow hu (N + 1)
  have hx0 : 0 < 1 + u := by linarith
  have hsplit : (1 + u) ^ (-N) = (1 + u) * (1 + u) ^ (-(N + 1)) := by
    rw [show -N = 1 + (-(N + 1)) by ring, Real.rpow_add hx0, Real.rpow_one]
  rw [hsplit]
  calc (1 + u) * Real.exp (-u)
      ≤ (1 + u) * ((Real.exp 1 * (Nat.ceil (N + 1)).factorial) * (1 + u) ^ (-(N + 1))) :=
        mul_le_mul_of_nonneg_left h hx0.le
    _ = _ := by ring

/-- **[H3.1.c4]** `|‖p‖² − ‖q‖²| ≤ ‖p − q‖ (2‖p‖ + ‖p − q‖)`. -/
theorem sq_norm_sub_sq_norm_le {E : Type*} [SeminormedAddCommGroup E] (p q : E) :
    |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (2 * ‖p‖ + ‖p - q‖) := by
  have h1 : |‖p‖ - ‖q‖| ≤ ‖p - q‖ := abs_norm_sub_norm_le p q
  have h2 : ‖q‖ ≤ ‖p‖ + ‖p - q‖ := by
    have := norm_sub_norm_le q p; rw [norm_sub_rev q p] at this; linarith
  have hp := norm_nonneg p; have hq := norm_nonneg q
  rw [show ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ ‖p‖ + ‖q‖)]
  exact mul_le_mul h1 (by linarith) (by linarith) (norm_nonneg _)

/-- **[H3.1.c5]** Change of the Gaussian exponent `U = Σⱼ (|aⱼ| + ‖pⱼ‖²)` between two
configurations at distance `D ≥ Σⱼ (|aⱼ − bⱼ| + ‖pⱼ − qⱼ‖)`: `|U − V| ≤ D + D² + 2D Σⱼ ‖pⱼ‖`. -/
theorem gauss_exponent_diff_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (a b : Fin n → ℝ) (p q : Fin n → E) (D : ℝ)
    (hD : ∑ j, (|a j - b j| + ‖p j - q j‖) ≤ D) :
    |∑ j, (|a j| + ‖p j‖ ^ 2) - ∑ j, (|b j| + ‖q j‖ ^ 2)| ≤
      D + D ^ 2 + 2 * D * ∑ j, ‖p j‖ := by
  have hd : ∀ j, ‖p j - q j‖ ≤ D := fun j => by
    have := Finset.single_le_sum (f := fun j => |a j - b j| + ‖p j - q j‖)
      (fun i _ => add_nonneg (abs_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
    linarith [abs_nonneg (a j - b j)]
  have hsa : ∑ j, |a j - b j| ≤ D := le_trans (Finset.sum_le_sum fun j _ => by
      simp only [le_add_iff_nonneg_right, norm_nonneg]) hD
  have hsd : ∑ j, ‖p j - q j‖ ≤ D := le_trans (Finset.sum_le_sum fun j _ => by
      simp only [le_add_iff_nonneg_left, abs_nonneg]) hD
  have hD0 : 0 ≤ D := le_trans (Finset.sum_nonneg fun j _ => norm_nonneg _) hsd
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, ((|a j| + ‖p j‖ ^ 2) - (|b j| + ‖q j‖ ^ 2))|
      ≤ ∑ j, |(|a j| + ‖p j‖ ^ 2) - (|b j| + ‖q j‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|a j - b j| + (D * ‖p j - q j‖ + 2 * D * ‖p j‖)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : |(|a j| + ‖p j‖ ^ 2) - (|b j| + ‖q j‖ ^ 2)| ≤
            |(|a j| - |b j|)| + |‖p j‖ ^ 2 - ‖q j‖ ^ 2| := by
          rw [show (|a j| + ‖p j‖ ^ 2) - (|b j| + ‖q j‖ ^ 2) =
            (|a j| - |b j|) + (‖p j‖ ^ 2 - ‖q j‖ ^ 2) by ring]
          exact abs_add_le _ _
        have h2 := abs_abs_sub_abs_le_abs_sub (a j) (b j)
        have h3 := sq_norm_sub_sq_norm_le (p j) (q j)
        have h4 : ‖p j - q j‖ * (2 * ‖p j‖ + ‖p j - q j‖) ≤
            D * ‖p j - q j‖ + 2 * D * ‖p j‖ := by
          have := hd j; have := norm_nonneg (p j); have := norm_nonneg (p j - q j)
          nlinarith
        linarith
    _ = ∑ j, |a j - b j| + D * ∑ j, ‖p j - q j‖ + 2 * D * ∑ j, ‖p j‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]; ring
    _ ≤ D + D ^ 2 + 2 * D * ∑ j, ‖p j‖ := by
        have := mul_le_mul_of_nonneg_left hsd hD0
        nlinarith

/-- **[H3.1.c6]** `(1 + Σⱼ ‖pⱼ‖) e^{−U} ≤ (2 e ⌈N + 1⌉!)ⁿ ∏ⱼ (1 + |aⱼ| + ‖pⱼ‖²)^{−N}`. -/
theorem gauss_weight_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] (a : Fin n → ℝ)
    (p : Fin n → E) (N : ℝ) :
    (1 + ∑ j, ‖p j‖) * Real.exp (-∑ j, (|a j| + ‖p j‖ ^ 2)) ≤
      (2 * (Real.exp 1 * (Nat.ceil (N + 1)).factorial)) ^ n *
        ∏ j, (1 + (|a j| + ‖p j‖ ^ 2)) ^ (-N) := by
  set c := Real.exp 1 * (Nat.ceil (N + 1)).factorial
  have h1 := one_add_sum_le_prod_one_add Finset.univ (fun j => ‖p j‖)
    fun j _ => norm_nonneg _
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  have hc : (2 * c) ^ n = ∏ _j : Fin n, (2 * c) := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  calc (1 + ∑ j, ‖p j‖) * ∏ j, Real.exp (-(|a j| + ‖p j‖ ^ 2))
      ≤ (∏ j, (1 + ‖p j‖)) * ∏ j, Real.exp (-(|a j| + ‖p j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
    _ = ∏ j, ((1 + ‖p j‖) * Real.exp (-(|a j| + ‖p j‖ ^ 2))) := by
        rw [Finset.prod_mul_distrib]
    _ ≤ ∏ j, (2 * c * (1 + (|a j| + ‖p j‖ ^ 2)) ^ (-N)) := by
        refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg
          (add_nonneg zero_le_one (norm_nonneg _)) (Real.exp_pos _).le) fun j _ => ?_
        have hu : 0 ≤ |a j| + ‖p j‖ ^ 2 := by positivity
        have h2 := one_add_mul_exp_neg_le hu N
        have h3 : 1 + ‖p j‖ ≤ 2 * (1 + (|a j| + ‖p j‖ ^ 2)) := by
          nlinarith [abs_nonneg (a j), norm_nonneg (p j), sq_nonneg (‖p j‖ - 1)]
        calc (1 + ‖p j‖) * Real.exp (-(|a j| + ‖p j‖ ^ 2))
            ≤ 2 * (1 + (|a j| + ‖p j‖ ^ 2)) * Real.exp (-(|a j| + ‖p j‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = 2 * ((1 + (|a j| + ‖p j‖ ^ 2)) * Real.exp (-(|a j| + ‖p j‖ ^ 2))) := by ring
          _ ≤ 2 * (c * (1 + (|a j| + ‖p j‖ ^ 2)) ^ (-N)) := by linarith
          _ = 2 * c * (1 + (|a j| + ‖p j‖ ^ 2)) ^ (-N) := by ring

/-- **[H3.1.c7] Lipschitz bound for a product of Gaussians** in `aⱼ` and `pⱼ`, with constant
`2 (2 e ⌈N + 1⌉!)ⁿ` and the decay weights of both configurations. -/
theorem gauss_holder_aux {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] (a b : Fin n → ℝ)
    (p q : Fin n → E) (D N : ℝ) (hD : ∑ j, (|a j - b j| + ‖p j - q j‖) ≤ D) :
    |Real.exp (-∑ j, (|a j| + ‖p j‖ ^ 2)) - Real.exp (-∑ j, (|b j| + ‖q j‖ ^ 2))| ≤
      2 * (2 * (Real.exp 1 * (Nat.ceil (N + 1)).factorial)) ^ n * D *
        (∏ j, (1 + (|a j| + ‖p j‖ ^ 2)) ^ (-N) + ∏ j, (1 + (|b j| + ‖q j‖ ^ 2)) ^ (-N)) := by
  set U := ∑ j, (|a j| + ‖p j‖ ^ 2)
  set V := ∑ j, (|b j| + ‖q j‖ ^ 2)
  set K := (2 * (Real.exp 1 * (Nat.ceil (N + 1)).factorial)) ^ n
  have hD0 : 0 ≤ D :=
    le_trans (Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (norm_nonneg _)) hD
  have hD' : ∑ j, (|b j - a j| + ‖q j - p j‖) ≤ D := by
    simpa only [abs_sub_comm, norm_sub_rev] using hD
  have k1 := gauss_exponent_diff_le a b p q D hD
  have k2 := gauss_exponent_diff_le b a q p D hD'
  rw [abs_sub_comm] at k2
  have hmin : ∀ S : ℝ, 0 ≤ S → |U - V| ≤ D + D ^ 2 + 2 * D * S →
      min |U - V| 1 ≤ 2 * D * (1 + S) := by
    intro S hS h
    rcases le_total D 1 with hD1 | hD1
    · have : D ^ 2 ≤ D := by nlinarith
      exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have hS : 0 ≤ ∑ j, ‖p j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hS' : 0 ≤ ∑ j, ‖q j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have m1 := hmin _ hS k1
  have m2 := hmin _ hS' k2
  have w1 := gauss_weight_le a p N
  have w2 := gauss_weight_le b q N
  have e := exp_neg_sub_exp_neg_le U V
  have eU := Real.exp_pos (-U); have eV := Real.exp_pos (-V)
  calc |Real.exp (-U) - Real.exp (-V)|
      ≤ (Real.exp (-U) + Real.exp (-V)) * min |U - V| 1 := e
    _ = Real.exp (-U) * min |U - V| 1 + Real.exp (-V) * min |U - V| 1 := by ring
    _ ≤ Real.exp (-U) * (2 * D * (1 + ∑ j, ‖p j‖)) +
        Real.exp (-V) * (2 * D * (1 + ∑ j, ‖q j‖)) := by gcongr
    _ = 2 * D * ((1 + ∑ j, ‖p j‖) * Real.exp (-U)) +
        2 * D * ((1 + ∑ j, ‖q j‖) * Real.exp (-V)) := by ring
    _ ≤ 2 * D * (K * ∏ j, (1 + (|a j| + ‖p j‖ ^ 2)) ^ (-N)) +
        2 * D * (K * ∏ j, (1 + (|b j| + ‖q j‖ ^ 2)) ^ (-N)) := by gcongr
    _ = _ := by ring

/-- **[H3.1.c8] Old decay weight against the virtuality weight** (condition 4 option (b),
2026-12-03): for a leg with `|k⁺| ≤ 1` and `M = max N 0`,
`(1 + |k⁻| + |k_T|²)^{−M} ≤ 2^M (1 + |k²| + |k_T|²)^{−N}`, since
`|k²| = |2k⁺k⁻ − |k_T|²| ≤ 2|k⁻| + |k_T|²`. -/
theorem lc_weight_le (k : LC) (hk : |k.plus| ≤ 1) (N : ℝ) :
    (1 + (|k.minus| + ‖k.perp‖ ^ 2)) ^ (-max N 0) ≤
      2 ^ max N 0 * (1 + (|LC.dot k k| + ‖k.perp‖ ^ 2)) ^ (-N) := by
  have hdot : LC.dot k k = 2 * k.plus * k.minus - ‖k.perp‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  have hpm : |k.plus * k.minus| ≤ |k.minus| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hk
  have habs : |LC.dot k k| ≤ 2 * |k.minus| + ‖k.perp‖ ^ 2 := by
    rw [hdot]
    calc |2 * k.plus * k.minus - ‖k.perp‖ ^ 2| ≤ |2 * k.plus * k.minus| + |‖k.perp‖ ^ 2| :=
          abs_sub _ _
      _ = 2 * |k.plus * k.minus| + ‖k.perp‖ ^ 2 := by
          rw [mul_assoc, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖k.perp‖)]
      _ ≤ 2 * |k.minus| + ‖k.perp‖ ^ 2 := by linarith
  have hB : 0 < 1 + (|k.minus| + ‖k.perp‖ ^ 2) := by positivity
  have hA1 : 1 ≤ 1 + (|LC.dot k k| + ‖k.perp‖ ^ 2) := by
    have := abs_nonneg (LC.dot k k); nlinarith [sq_nonneg ‖k.perp‖]
  have hA : 1 + (|LC.dot k k| + ‖k.perp‖ ^ 2) ≤ 2 * (1 + (|k.minus| + ‖k.perp‖ ^ 2)) := by
    linarith [sq_nonneg ‖k.perp‖]
  rcases le_total 0 N with hN | hN
  · rw [max_eq_left hN]
    have h1 : (2 * (1 + (|k.minus| + ‖k.perp‖ ^ 2))) ^ (-N) ≤
        (1 + (|LC.dot k k| + ‖k.perp‖ ^ 2)) ^ (-N) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hA (by linarith)
    rw [Real.mul_rpow (by norm_num) hB.le] at h1
    have h2 : (2 : ℝ) ^ N * (2 : ℝ) ^ (-N) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have h3 : (0 : ℝ) ≤ 2 ^ N := by positivity
    calc (1 + (|k.minus| + ‖k.perp‖ ^ 2)) ^ (-N)
        = 2 ^ N * (2 ^ (-N) * (1 + (|k.minus| + ‖k.perp‖ ^ 2)) ^ (-N)) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 ^ N * (1 + (|LC.dot k k| + ‖k.perp‖ ^ 2)) ^ (-N) := by gcongr
  · rw [max_eq_right hN, neg_zero, Real.rpow_zero, Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hA1 (by linarith)

/-- **[H3.1.c9]** Product form of [H3.1.c8]: if every leg has `|kⱼ⁺| ≤ 1`, then with
`M = max N 0`, `∏ⱼ (1 + |kⱼ⁻| + |kⱼ_T|²)^{−M} ≤ (2^M)ⁿ ∏ⱼ (1 + |kⱼ²| + |kⱼ_T|²)^{−N}`. -/
theorem lc_prod_weight_le {n : ℕ} (k : Fin n → LC) (hk : ∀ j, |(k j).plus| ≤ 1) (N : ℝ) :
    ∏ j, (1 + (|(k j).minus| + ‖(k j).perp‖ ^ 2)) ^ (-max N 0) ≤
      (2 ^ max N 0) ^ n * ∏ j, (1 + (|LC.dot (k j) (k j)| + ‖(k j).perp‖ ^ 2)) ^ (-N) := by
  have hc : ((2 : ℝ) ^ max N 0) ^ n = ∏ _j : Fin n, (2 : ℝ) ^ max N 0 := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (by positivity) _)
    fun j _ => lc_weight_le (k j) (hk j) N

/-- **[H3.1.c10]** A nonzero `gaussTarget` amplitude has every leg with `|kⱼ⁺| ≤ P⁺ = 1`. -/
theorem gaussTarget_leg_le (nf : ℕ) {legs : List (FieldKind nf × Bool)}
    {ks : Fin legs.length → LC} {spins : (j : Fin legs.length) → (legs.get j).1.spinIdx}
    {colors : (j : Fin legs.length) → (legs.get j).1.colorIdx}
    (h : (gaussTarget nf).amp legs ks spins colors ≠ 0) : ∀ j, |(ks j).plus| ≤ 1 := by
  simp only [gaussTarget] at h
  split_ifs at h with hc
  · exact hc.2.2.2.1
  · exact absurd rfl h

/-- **[H3.1.a1]** Pointwise bound of `gaussTarget`:
`|amp| ≤ ∏ⱼ exp(−(|kⱼ⁻| P⁺ + |kⱼ_T|²)/m²)`. -/
theorem gaussTarget_norm_amp_le (nf : ℕ) (legs : List (FieldKind nf × Bool))
    (ks : Fin legs.length → LC) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    ‖(gaussTarget nf).amp legs ks spins colors‖ ≤
      ∏ j, Real.exp (-((|(ks j).minus| * (gaussTarget nf).Pplus + ‖(ks j).perp‖ ^ 2) /
        (gaussTarget nf).m ^ 2)) := by
  simp only [gaussTarget]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
  · rw [norm_zero]
    exact Finset.prod_nonneg fun j _ => (Real.exp_pos _).le

/-- **[H3.1.c18] Hölder core of `gaussTarget`:** on any set of configurations with total left plus
fraction in `[δ, 1 − δ]`, every leg `|kⱼ⁺| ≤ P⁺` (B161; before: `≤ (1 − δ) P⁺`) and momentum conservation, the Gaussian obeys
the H3 Hölder estimate with `α = 1` and `C = 2 (2 e ⌈M + 1⌉!)^{#legs} (2^M)^{#legs}`. Shared by the
interior clause and the gluon-endpoint clause (B82 (A′)); no lower bound on `|kⱼ⁺|` is used. -/
theorem gaussTarget_holder_on (nf : ℕ) (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) {δ : ℝ} (hδ : 0 < δ) (N : ℝ)
    (Q : (Fin legs.length → LC) → Prop)
    (hQ : ∀ k, Q k →
      δ ≤ (∑ j with (legs.get j).2 = true, (k j).plus) / (gaussTarget nf).Pplus ∧
      (∑ j with (legs.get j).2 = true, (k j).plus) / (gaussTarget nf).Pplus ≤ 1 - δ ∧
      (∀ j, |(k j).plus| ≤ (gaussTarget nf).Pplus) ∧
      (∑ j with (legs.get j).2 = true, (k j).plus) =
          ∑ j with (legs.get j).2 = false, (k j).plus ∧
        (∑ j with (legs.get j).2 = true, (k j).minus) =
          ∑ j with (legs.get j).2 = false, (k j).minus ∧
        (∑ j with (legs.get j).2 = true, (k j).perp) =
          ∑ j with (legs.get j).2 = false, (k j).perp) :
    ∃ C : ℝ, ∀ ks ks', Q ks → Q ks' →
      ‖(gaussTarget nf).amp legs ks spins colors - (gaussTarget nf).amp legs ks' spins colors‖ ≤
        C * (gaussTarget nf).collinearDist ks ks' ^ (1 : ℝ) *
          ((gaussTarget nf).decayWeight N ks + (gaussTarget nf).decayWeight N ks') := by
  refine ⟨2 * (2 * (Real.exp 1 * (Nat.ceil (max N 0 + 1)).factorial)) ^ legs.length *
      (2 ^ max N 0) ^ legs.length, fun ks ks' h h' => ?_⟩
  by_cases hlegs : GaussLegs legs
  swap
  · simp only [gaussTarget, hlegs, false_and, ite_false, sub_self, norm_zero,
      TargetSubgraph.collinearDist, TargetSubgraph.decayWeight]
    positivity
  have hle : ∀ k : Fin legs.length → LC, Q k →
      ∀ j, |(k j).plus| ≤ 1 := by
    intro k hk j
    have := (hQ k hk).2.2.1 j
    simpa only [gaussTarget] using this
  have hamp : ∀ k : Fin legs.length → LC, Q k →
      (gaussTarget nf).amp legs k spins colors =
        ((Real.exp (-∑ j, (|(k j).minus| + ‖(k j).perp‖ ^ 2)) : ℝ) : ℂ) := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hQ k hk
    simp only [gaussTarget, div_one] at h1 h2 h3 ⊢
    split_ifs with hc
    · simp only [one_pow, div_one, mul_one]
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    · exact absurd ⟨hlegs, by linarith, by linarith, h3, h4⟩ hc
  rw [hamp ks h, hamp ks' h', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_one]
  have hD : ∑ j, (|(ks j).minus - (ks' j).minus| + ‖(ks j).perp - (ks' j).perp‖) ≤
      (gaussTarget nf).collinearDist ks ks' := by
    simp only [TargetSubgraph.collinearDist, gaussTarget, div_one, one_pow, mul_one]
    exact Finset.sum_le_sum fun j _ => by linarith [abs_nonneg ((ks j).plus - (ks' j).plus)]
  have hw : ∀ k : Fin legs.length → LC, (gaussTarget nf).decayWeight N k =
      ∏ j, (1 + (|LC.dot (k j) (k j)| + ‖(k j).perp‖ ^ 2)) ^ (-N) := by
    intro k
    simp only [TargetSubgraph.decayWeight, gaussTarget, div_one, one_pow]
  rw [hw ks, hw ks']
  have g := gauss_holder_aux (fun j => (ks j).minus) (fun j => (ks' j).minus)
    (fun j => (ks j).perp) (fun j => (ks' j).perp) _ (max N 0) hD
  have w1 := lc_prod_weight_le ks (hle ks h) N
  have w2 := lc_prod_weight_le ks' (hle ks' h') N
  have hD0 : 0 ≤ (gaussTarget nf).collinearDist ks ks' :=
    le_trans (Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (norm_nonneg _)) hD
  have hK : 0 ≤ 2 * (2 * (Real.exp 1 * (Nat.ceil (max N 0 + 1)).factorial)) ^ legs.length *
      (gaussTarget nf).collinearDist ks ks' := by positivity
  refine g.trans ?_
  calc _ ≤ 2 * (2 * (Real.exp 1 * (Nat.ceil (max N 0 + 1)).factorial)) ^ legs.length *
        (gaussTarget nf).collinearDist ks ks' *
        ((2 ^ max N 0) ^ legs.length *
            ∏ j, (1 + (|LC.dot (ks j) (ks j)| + ‖(ks j).perp‖ ^ 2)) ^ (-N) +
          (2 ^ max N 0) ^ legs.length *
            ∏ j, (1 + (|LC.dot (ks' j) (ks' j)| + ‖(ks' j).perp‖ ^ 2)) ^ (-N)) :=
        mul_le_mul_of_nonneg_left (add_le_add w1 w2) hK
    _ = _ := by ring

/-- **[H3.b1] The clauses of [H3] without `spacelike`** (Q-TIMELIKE, project lead 2026-12-24): support,
per-leg support, conservation, decay, `holder` and `gluon_zero`, with the texts of [H3]. Used for the
Gaussian targets [H3.1.d1], [H3.1.d3], whose support contains timelike momenta. -/
structure TargetSubgraph.CollinearScalingBase {nf : ℕ} (T : TargetSubgraph nf) : Prop where
  /-- support: the total plus momentum leaving `T` on the left of the cut is a fraction in
  `(0, 1]` of `P⁺` -/
  support : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    0 < (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ∧
      (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1
  /-- per-leg support: every leg of a nonzero amplitude has `|k⁺| ≤ P⁺` (momentum conservation
  in the infinite-momentum frame; decision 2026-12-02, B10) -/
  leg_support : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    ∀ j, |(ks j).plus| ≤ T.Pplus
  /-- momentum conservation: the total momentum leaving `T` on the left of the cut equals the total
  momentum entering `T` on the right (componentwise; decision 2026-12-02, B10) -/
  conservation : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    (∑ j with (legs.get j).2 = true, (ks j).plus) =
        ∑ j with (legs.get j).2 = false, (ks j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks j).minus) =
        ∑ j with (legs.get j).2 = false, (ks j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks j).perp) =
        ∑ j with (legs.get j).2 = false, (ks j).perp
  /-- decay in the leg virtualities and `k_T` on the collinear scale, faster than any power
  (decision of the project lead, 2026-12-02, B10), with an integrable growth at small `k⁺`
  (decision of the project lead, 2026-12-03, condition 4 option (b), marked REVISIT): one exponent
  `η ∈ (0, 1]`, and for each leg configuration and **every** `N` a constant `C` with
  `∏ⱼ |kⱼ⁺/P⁺|^{1−η} · |amp| ≤ C ∏ⱼ (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}`, i.e.
  `|amp| ≤ C ∏ⱼ |kⱼ⁺/P⁺|^{η−1} (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}` away from `kⱼ⁺ = 0` -/
  decay : ∃ η N₀ : ℝ, 1 / 2 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧ ∀ legs spins colors,
    (∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
      (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ →
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks) ∧
    ∃ C : ℝ, ∀ ks,
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N₀ ks
  /-- Hölder continuity in the interior of the support, in collinear units (decision of the
  project lead, 2026-12-03, B19, option (A); Collins §11.2.1): one exponent `α ∈ (0, 1]`, and for
  every margin `δ > 0` and power `N` a constant `C` with
  `|amp ks − amp ks'| ≤ C · dist(ks, ks')^α · (w_N(ks) + w_N(ks'))` on interior momentum-conserving
  configurations -/
  holder : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ,
    ∀ ks ks', T.InteriorConserving δ legs ks → T.InteriorConserving δ legs ks' →
      ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
        C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')
  /-- the amplitude where a nonempty set `S` of gluon legs may reach zero plus momentum, all at the same
  time and with both signs (decisions of the project lead: 2026-12-18, B82, option (A′); 2026-12-26, B134,
  option (A); 2026-12-28, B161, option (A)): one exponent `α ∈ (0, 1]`, and for every margin `δ₀ > 0` of the
  total left plus fraction and every power `N` numbers `β ∈ (0, 1]`, `ρ > 1`, `M ≥ 0`, `C`, such that for
  **every** margin `δ > 0` of the individual legs, on the configurations [H3.d3m],
  (1) `∏_{j ∉ S} |kⱼ⁺/P⁺|^{1−β} · |amp| ≤ C w_N (1 + (|K²| + K_T²)/m²)^{−N} (1 + Σ_{j∈S} |kⱼ⁻|P⁺/m²)^{−ρ}`, `K` the
  total momentum on the left [H3.d8]: no growth in the gluon legs of `S`, and decay in `K` and in the gluon
  minus momenta (the last two factors: decision of the project lead, 2026-12-28, B165, option (A) modified);
  (2) `|amp ks − amp ks'| ≤ C δ^{−M} · dist(ks, ks')^α · (w_N(ks) + w_N(ks'))`: no jump at zero plus momentum,
  and at most a power growth of the constant when a leg outside `S` reaches `k⁺ = 0` or a leg reaches `±P⁺`.
  Old → new: `holder_gluon`, (2) with a constant `C(δ)` for `δ₀ = δ`, which follows ([H3.g0]) -/
  gluon_zero : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ₀ : ℝ, 0 < δ₀ → ∀ N : ℝ,
    ∃ β ρ M C : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 < ρ ∧ 0 ≤ M ∧ ∀ (S : Finset (Fin legs.length)) (δ : ℝ), 0 < δ →
      (∀ ks, T.GluonSetConserving δ₀ δ legs S ks →
        (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β)) * ‖T.amp legs ks spins colors‖ ≤
          C * (T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks)) ∧
      ∀ ks ks', T.GluonSetConserving δ₀ δ legs S ks → T.GluonSetConserving δ₀ δ legs S ks' →
        ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
          C * δ ^ (-M) * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')

/-- **[H3.b4] Hölder continuity across zero gluon plus momentum:** the clause `holder_gluon` of [H3.b1] in its form
before B161 (decisions B82, option (A′), 2026-12-18, and B134, option (A), 2026-12-26): the second part of
`gluon_zero` for `δ₀ = δ`. -/
theorem TargetSubgraph.CollinearScalingBase.holder_gluon {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScalingBase) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ N : ℝ,
      ∃ C : ℝ, ∀ (S : Finset (Fin legs.length)) ks ks', T.GluonSetEndpointConserving δ legs S ks →
        T.GluonSetEndpointConserving δ legs S ks' →
        ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
          C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks') := by
  obtain ⟨α, h0, h1, H⟩ := hT.gluon_zero
  refine ⟨α, h0, h1, fun legs spins colors δ hδ N => ?_⟩
  obtain ⟨β, ρ, M, C, -, -, -, -, hC⟩ := H legs spins colors δ hδ N
  exact ⟨C * δ ^ (-M), fun S ks ks' h h' => (hC S δ hδ).2 ks ks' h h'⟩

/-- **[H3.b2]** H3 contains the clauses [H3.b1]. -/
theorem TargetSubgraph.CollinearScaling.toBase {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScaling) : T.CollinearScalingBase :=
  ⟨hT.support, hT.leg_support, hT.conservation, hT.decay, hT.holder, hT.gluon_zero⟩

/-- **[H3.b3]** The clauses [H3.b1] and `spacelike` give H3. -/
theorem TargetSubgraph.CollinearScalingBase.toCollinearScaling {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScalingBase)
    (hs : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
      LC.dot
        ⟨∑ j with (legs.get j).2 = true, (ks j).plus, ∑ j with (legs.get j).2 = true, (ks j).minus,
          ∑ j with (legs.get j).2 = true, (ks j).perp⟩
        ⟨∑ j with (legs.get j).2 = true, (ks j).plus, ∑ j with (legs.get j).2 = true, (ks j).minus,
          ∑ j with (legs.get j).2 = true, (ks j).perp⟩ ≤ 0) : T.CollinearScaling :=
  ⟨hT.support, hT.leg_support, hT.conservation, hT.decay, hT.holder, hT.gluon_zero, hs⟩

/-- **[H3.1.c19] Decay of `gaussTarget` without a small-`k⁺` factor:** for every `N` there is `C ≥ 0` with
`|amp| ≤ C w_N`, on all configurations, also with gluon legs at zero plus momentum. -/
theorem gaussTarget_amp_le_decayWeight (nf : ℕ) (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ks, ‖(gaussTarget nf).amp legs ks spins colors‖ ≤
      C * (gaussTarget nf).decayWeight N ks := by
  refine ⟨(Real.exp 1 * (Nat.ceil (max N 0)).factorial) ^ legs.length *
    (2 ^ max N 0) ^ legs.length, by positivity, fun ks => ?_⟩
  have hw : (gaussTarget nf).decayWeight N ks =
      ∏ j, (1 + (|LC.dot (ks j) (ks j)| + ‖(ks j).perp‖ ^ 2)) ^ (-N) := by
    simp only [TargetSubgraph.decayWeight, gaussTarget, div_one, one_pow]
  rw [hw]
  have hK : 0 ≤ (Real.exp 1 * (Nat.ceil (max N 0)).factorial) ^ legs.length := by positivity
  by_cases h0 : (gaussTarget nf).amp legs ks spins colors = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg hK (by positivity))
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _)
  have hle := gaussTarget_leg_le nf h0
  have h1 : ‖(gaussTarget nf).amp legs ks spins colors‖ ≤
      ∏ j, Real.exp (-(|(ks j).minus| + ‖(ks j).perp‖ ^ 2)) :=
    (gaussTarget_norm_amp_le nf legs ks spins colors).trans_eq
      (Finset.prod_congr rfl fun j _ => by simp only [gaussTarget, mul_one, one_pow, div_one])
  have h2 : ∏ j, Real.exp (-(|(ks j).minus| + ‖(ks j).perp‖ ^ 2)) ≤
      (Real.exp 1 * (Nat.ceil (max N 0)).factorial) ^ legs.length *
        ∏ j, (1 + (|(ks j).minus| + ‖(ks j).perp‖ ^ 2)) ^ (-max N 0) := by
    have hc : (Real.exp 1 * (Nat.ceil (max N 0)).factorial) ^ legs.length =
        ∏ _j : Fin legs.length, (Real.exp 1 * (Nat.ceil (max N 0)).factorial) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
      fun j _ => exp_neg_le_mul_rpow (by positivity) _
  have h3 := lc_prod_weight_le ks hle N
  calc ‖(gaussTarget nf).amp legs ks spins colors‖ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK
    _ = _ := by ring

/-- **[H3.w1]** The decay weight [H3.d1] is nonnegative. -/
theorem TargetSubgraph.decayWeight_nonneg' {nf : ℕ} (T : TargetSubgraph nf) (N : ℝ)
    {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) : 0 ≤ T.decayWeight N ks :=
  Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _

/-- **[H3.w2]** The total weight [H3.d9] is nonnegative. -/
theorem TargetSubgraph.totalWeight_nonneg {nf : ℕ} (T : TargetSubgraph nf) (N : ℝ)
    {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) : 0 ≤ T.totalWeight N ks :=
  Real.rpow_nonneg (by have := T.m_pos; positivity) _

/-- **[H3.w3]** The gluon minus weight [H3.d10] is nonnegative. -/
theorem TargetSubgraph.gluonMinusWeight_nonneg {nf : ℕ} (T : TargetSubgraph nf) (ρ : ℝ)
    {legs : List (FieldKind nf × Bool)} (S : Finset (Fin legs.length)) (ks : Fin legs.length → LC) :
    0 ≤ T.gluonMinusWeight ρ S ks :=
  Real.rpow_nonneg (by have := T.m_pos; have := T.Pplus_pos; positivity) _

/-- **[H3.w4]** The total weight is at most one for `N ≥ 0`. -/
theorem TargetSubgraph.totalWeight_le_one {nf : ℕ} (T : TargetSubgraph nf) {N : ℝ} (hN : 0 ≤ N)
    {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) : T.totalWeight N ks ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (by have := T.m_pos; positivity)) (neg_nonpos.2 hN)

/-- **[H3.w5]** The gluon minus weight is at most one for `ρ ≥ 0`. -/
theorem TargetSubgraph.gluonMinusWeight_le_one {nf : ℕ} (T : TargetSubgraph nf) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {legs : List (FieldKind nf × Bool)} (S : Finset (Fin legs.length)) (ks : Fin legs.length → LC) :
    T.gluonMinusWeight ρ S ks ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (by have := T.m_pos; have := T.Pplus_pos; positivity)) (neg_nonpos.2 hρ)

/-- **[H3.w6]** The decay weight falls with the power. -/
theorem TargetSubgraph.decayWeight_anti {nf : ℕ} (T : TargetSubgraph nf) {N N' : ℝ} (h : N ≤ N')
    {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) :
    T.decayWeight N' ks ≤ T.decayWeight N ks :=
  Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _) fun j _ =>
    Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (by have := T.m_pos; positivity)) (neg_le_neg h)

/-- **[H3.w7]** The total weight falls with the power. -/
theorem TargetSubgraph.totalWeight_anti {nf : ℕ} (T : TargetSubgraph nf) {N N' : ℝ} (h : N ≤ N')
    {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) :
    T.totalWeight N' ks ≤ T.totalWeight N ks :=
  Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (by have := T.m_pos; positivity)) (neg_le_neg h)

/-- **[H3.b5] The two estimates of `gluon_zero`** for given exponents and constants, the text of the clause after
its quantifiers `∃ β ρ M C`. Only used in proofs. -/
def TargetSubgraph.GluonZeroBound {nf : ℕ} (T : TargetSubgraph nf) (α δ₀ N β ρ M C : ℝ)
    (legs : List (FieldKind nf × Bool)) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) : Prop :=
  ∀ (S : Finset (Fin legs.length)) (δ : ℝ), 0 < δ →
    (∀ ks, T.GluonSetConserving δ₀ δ legs S ks →
      (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β)) * ‖T.amp legs ks spins colors‖ ≤
        C * (T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks)) ∧
    ∀ ks ks', T.GluonSetConserving δ₀ δ legs S ks → T.GluonSetConserving δ₀ δ legs S ks' →
      ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
        C * δ ^ (-M) * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')

/-- **[H3.b6]** The estimates [H3.b5] at a larger power give those at a smaller one. -/
theorem TargetSubgraph.GluonZeroBound.mono {nf : ℕ} {T : TargetSubgraph nf} {α δ₀ N N' β ρ M C : ℝ}
    {legs : List (FieldKind nf × Bool)} {spins : (j : Fin legs.length) → (legs.get j).1.spinIdx}
    {colors : (j : Fin legs.length) → (legs.get j).1.colorIdx} (hN : N ≤ N') (hC : 0 ≤ C)
    (h : T.GluonZeroBound α δ₀ N' β ρ M C legs spins colors) :
    T.GluonZeroBound α δ₀ N β ρ M C legs spins colors := fun S δ hδ => by
  refine ⟨fun ks hk => ((h S δ hδ).1 ks hk).trans (mul_le_mul_of_nonneg_left ?_ hC),
    fun ks ks' hk hk' => ((h S δ hδ).2 ks ks' hk hk').trans (mul_le_mul_of_nonneg_left
      (add_le_add (T.decayWeight_anti hN ks) (T.decayWeight_anti hN ks')) ?_)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (T.decayWeight_anti hN ks) (T.totalWeight_anti hN ks)
      (T.totalWeight_nonneg _ _) (T.decayWeight_nonneg' _ _)) (T.gluonMinusWeight_nonneg _ _ _)
  · have hd : 0 ≤ T.collinearDist ks ks' := Finset.sum_nonneg fun j _ => by
      have := T.Pplus_pos; have := T.m_pos; positivity
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hd _)

/-- **[H3.1.c21]** `(1 + U)^{−N} ≤ c^N x^{−N}` for `0 < x ≤ c (1 + U)`, `N ≥ 0`. -/
theorem one_add_rpow_neg_le {U x c N : ℝ} (hU : 0 ≤ U) (hx : 0 < x) (hc : 0 < c) (hN : 0 ≤ N)
    (h : x ≤ c * (1 + U)) : (1 + U) ^ (-N) ≤ c ^ N * x ^ (-N) := by
  have hU1 : 0 < 1 + U := by linarith
  have h1 : (c * (1 + U)) ^ (-N) ≤ x ^ (-N) := Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.2 hN)
  rw [Real.mul_rpow hc.le hU1.le] at h1
  have h2 : c ^ N * c ^ (-N) = 1 := by rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  calc (1 + U) ^ (-N) = c ^ N * (c ^ (-N) * (1 + U) ^ (-N)) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc.le _)

/-- **[H3.1.c22]** For `|k⁺| ≤ 1`: `|k²| + |k_T|² ≤ 2 (|k⁻| + |k_T|²)`. -/
theorem lc_dot_add_le (k : LC) (hk : |k.plus| ≤ 1) :
    |LC.dot k k| + ‖k.perp‖ ^ 2 ≤ 2 * (|k.minus| + ‖k.perp‖ ^ 2) := by
  have hdot : LC.dot k k = 2 * (k.plus * k.minus) - ‖k.perp‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  have h1 : |k.plus * k.minus| ≤ |k.minus| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hk
  have h2 := abs_le.1 h1
  have h3 := sq_nonneg ‖k.perp‖
  have h4 : |LC.dot k k| ≤ 2 * |k.minus| + ‖k.perp‖ ^ 2 := by
    rw [hdot, abs_le]; constructor <;> linarith [h2.1, h2.2]
  linarith

/-- **[H3.1.c20] Size of `gaussTarget` with all weights of `gluon_zero`:** for `N ≥ 0` there is `C ≥ 0` with
`|amp| ≤ C w_N (1 + |K²| + K_T²)^{−N} (1 + Σ_{j∈S} |kⱼ⁻|)^{−2}`, for every set `S` of legs. -/
theorem gaussTarget_amp_le_weights (nf : ℕ) (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) {N : ℝ} (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (Fin legs.length)) ks,
      ‖(gaussTarget nf).amp legs ks spins colors‖ ≤ C * ((gaussTarget nf).decayWeight N ks *
        (gaussTarget nf).totalWeight N ks * (gaussTarget nf).gluonMinusWeight 2 S ks) := by
  set n : ℝ := (legs.length : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set R : ℝ := N * n + N + 2 with hR
  set E : ℝ := Real.exp 1 * (Nat.ceil R).factorial with hE
  have hE0 : 0 ≤ E := by positivity
  have hc : 0 < 2 * (n + 1) := by positivity
  refine ⟨E * ((2 ^ N) ^ legs.length * (2 * (n + 1)) ^ N), by positivity, fun S ks => ?_⟩
  have hV : 0 ≤ (gaussTarget nf).decayWeight N ks * (gaussTarget nf).totalWeight N ks *
      (gaussTarget nf).gluonMinusWeight 2 S ks :=
    mul_nonneg (mul_nonneg (TargetSubgraph.decayWeight_nonneg' _ _ _)
      (TargetSubgraph.totalWeight_nonneg _ _ _)) (TargetSubgraph.gluonMinusWeight_nonneg _ _ _ _)
  by_cases h0 : (gaussTarget nf).amp legs ks spins colors = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (by positivity) hV
  have hle := gaussTarget_leg_le nf h0
  have hK : |(TargetSubgraph.leftMomentum ks).plus| ≤ 1 := by
    simp only [gaussTarget] at h0
    split_ifs at h0 with hs
    · exact abs_le.2 ⟨by linarith [hs.2.1, show (TargetSubgraph.leftMomentum ks).plus =
        ∑ j with (legs.get j).2 = true, (ks j).plus from rfl], hs.2.2.1⟩
    · exact absurd rfl h0
  set U : ℝ := ∑ j, (|(ks j).minus| + ‖(ks j).perp‖ ^ 2) with hUdef
  have hu : ∀ j, 0 ≤ |(ks j).minus| + ‖(ks j).perp‖ ^ 2 := fun j => by positivity
  have hU : 0 ≤ U := Finset.sum_nonneg fun j _ => hu j
  have hU1 : 0 < 1 + U := by linarith
  have h1 : ‖(gaussTarget nf).amp legs ks spins colors‖ ≤ Real.exp (-U) := by
    refine (gaussTarget_norm_amp_le nf legs ks spins colors).trans_eq ?_
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [gaussTarget, mul_one, one_pow, div_one, hUdef]
  -- the legs
  have hw : ((1 + U) ^ (-N)) ^ legs.length ≤
      (2 ^ N) ^ legs.length * (gaussTarget nf).decayWeight N ks := by
    have e1 : ((1 + U) ^ (-N)) ^ legs.length = ∏ _j : Fin legs.length, (1 + U) ^ (-N) := by simp
    have e2 : ((2 : ℝ) ^ N) ^ legs.length = ∏ _j : Fin legs.length, (2 : ℝ) ^ N := by simp
    rw [e1, e2, TargetSubgraph.decayWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg hU1.le _) fun j _ => ?_
    simp only [gaussTarget, div_one, one_pow]
    refine one_add_rpow_neg_le hU (by positivity) two_pos hN ?_
    have a1 := lc_dot_add_le (ks j) (hle j)
    have a2 : |(ks j).minus| + ‖(ks j).perp‖ ^ 2 ≤ U :=
      Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ j)
    linarith
  -- the total momentum
  have hKm : |(TargetSubgraph.leftMomentum ks).minus| ≤ U := by
    change |∑ j with (legs.get j).2 = true, (ks j).minus| ≤ U
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => abs_nonneg _).trans ?_
    exact Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (sq_nonneg _)
  have hKT : ‖(TargetSubgraph.leftMomentum ks).perp‖ ^ 2 ≤ n * U := by
    have b1 : ‖(TargetSubgraph.leftMomentum ks).perp‖ ≤ ∑ j, ‖(ks j).perp‖ := by
      change ‖∑ j with (legs.get j).2 = true, (ks j).perp‖ ≤ _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => norm_nonneg _)
    have b2 : (∑ j, ‖(ks j).perp‖) ^ 2 ≤ n * ∑ j, ‖(ks j).perp‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin legs.length)))
        (f := fun j => ‖(ks j).perp‖)
      simpa [hn] using this
    have b3 : ∑ j, ‖(ks j).perp‖ ^ 2 ≤ U :=
      Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (abs_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) b1 2).trans
      (b2.trans (mul_le_mul_of_nonneg_left b3 hn0))
  have hT : (1 + U) ^ (-N) ≤ (2 * (n + 1)) ^ N * (gaussTarget nf).totalWeight N ks := by
    simp only [TargetSubgraph.totalWeight, gaussTarget, div_one, one_pow]
    refine one_add_rpow_neg_le hU (by positivity) hc hN ?_
    have a1 := lc_dot_add_le _ hK
    nlinarith
  -- the gluon minus momenta
  have hG : (1 + U) ^ (-(2 : ℝ)) ≤ (gaussTarget nf).gluonMinusWeight 2 S ks := by
    simp only [TargetSubgraph.gluonMinusWeight, gaussTarget, div_one, one_pow, mul_one]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have a1 : ∑ j ∈ S, |(ks j).minus| ≤ U :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => abs_nonneg _).trans
        (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (sq_nonneg _))
    linarith
  have hsplit : (1 + U) ^ (-R) =
      ((1 + U) ^ (-N)) ^ legs.length * (1 + U) ^ (-N) * (1 + U) ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast ((1 + U) ^ (-N)), ← Real.rpow_mul hU1.le, ← Real.rpow_add hU1,
      ← Real.rpow_add hU1]
    congr 1
    rw [hR, hn]; ring
  calc ‖(gaussTarget nf).amp legs ks spins colors‖ ≤ Real.exp (-U) := h1
    _ ≤ E * (1 + U) ^ (-R) := exp_neg_le_mul_rpow hU R
    _ = E * (((1 + U) ^ (-N)) ^ legs.length * (1 + U) ^ (-N) * (1 + U) ^ (-(2 : ℝ))) := by rw [hsplit]
    _ ≤ E * ((2 ^ N) ^ legs.length * (gaussTarget nf).decayWeight N ks *
          ((2 * (n + 1)) ^ N * (gaussTarget nf).totalWeight N ks) *
          (gaussTarget nf).gluonMinusWeight 2 S ks) := by
        have c1 : 0 ≤ (1 + U) ^ (-N) := Real.rpow_nonneg hU1.le _
        have c2 : 0 ≤ (1 + U) ^ (-(2 : ℝ)) := Real.rpow_nonneg hU1.le _
        have d1 : 0 ≤ (2 ^ N) ^ legs.length * (gaussTarget nf).decayWeight N ks :=
          (pow_nonneg c1 _).trans hw
        have d2 := c1.trans hT
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hw hT c1 d1) hG c2 (mul_nonneg d1 d2)) hE0
    _ = _ := by ring

/-- **[H3.1.b]** `gaussTarget` obeys the clauses [H3.b1] of H3 (all but `spacelike`; old → new, Q-TIMELIKE,
project lead 2026-12-24: `CollinearScaling` → `CollinearScalingBase`, since its support contains timelike
momenta): support, per-leg support, momentum
conservation, decay faster than any power with `η = 1` and `C = (2^M e ⌈M⌉!)^{#legs}`,
`M = max N 0` ([H3.1.c9]; condition 4 option (b), 2026-12-03), and Hölder continuity in the
interior of the support with exponent `α = 1` and `C = 2 (2 e ⌈M + 1⌉!)^{#legs} (2^M)^{#legs}`
([H3.1.c7]; decision B19, option (A), 2026-12-03). -/
theorem gaussTarget_collinearScaling (nf : ℕ) : (gaussTarget nf).CollinearScalingBase where
  support legs ks spins colors h := by
    simp only [gaussTarget] at h ⊢
    split_ifs at h with hc
    · exact ⟨by simpa using hc.2.1, by simpa using hc.2.2.1⟩
    · exact absurd rfl h
  leg_support legs ks spins colors h := by
    simp only [gaussTarget] at h ⊢
    split_ifs at h with hc
    · exact hc.2.2.2.1
    · exact absurd rfl h
  conservation legs ks spins colors h := by
    simp only [gaussTarget] at h ⊢
    split_ifs at h with hc
    · exact hc.2.2.2.2
    · exact absurd rfl h
  decay := by
    refine ⟨1, 2, by norm_num, le_rfl, by norm_num, fun legs spins colors => ⟨fun δ _ N => ?_, ?_⟩⟩
    · obtain ⟨C, -, hC⟩ := gaussTarget_amp_le_decayWeight nf legs spins colors N
      exact ⟨C, fun ks _ => by simpa using hC ks⟩
    · obtain ⟨C, -, hC⟩ := gaussTarget_amp_le_decayWeight nf legs spins colors 2
      exact ⟨C, fun ks => by simpa using hC ks⟩
  holder := ⟨1, one_pos, le_rfl, fun legs spins colors δ hδ N =>
    gaussTarget_holder_on nf legs spins colors hδ N ((gaussTarget nf).InteriorConserving δ legs)
      fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun j => (h3 j).2.trans
        (mul_le_of_le_one_left (gaussTarget nf).Pplus_pos.le (by linarith)), h4⟩⟩
  gluon_zero := ⟨1, one_pos, le_rfl, fun legs spins colors δ₀ hδ₀ N => by
    have hN : 0 ≤ max N 0 := le_max_right _ _
    obtain ⟨C, hC⟩ := gaussTarget_holder_on nf legs spins colors hδ₀ (max N 0)
      (fun k => ∃ δ S, 0 < δ ∧ (gaussTarget nf).GluonSetConserving δ₀ δ legs S k)
      fun _ ⟨_, _, hδ, _, _, h1, h2, h3, _, h4⟩ => ⟨h1, h2, fun j => (h3 j).trans
        (mul_le_of_le_one_left (gaussTarget nf).Pplus_pos.le (by linarith)), h4⟩
    obtain ⟨C', hC0, hC'⟩ := gaussTarget_amp_le_weights nf legs spins colors hN
    have hW := (gaussTarget nf).decayWeight_nonneg' (max N 0) (legs := legs)
    have hd : ∀ k k' : Fin legs.length → LC, 0 ≤ (gaussTarget nf).collinearDist k k' :=
      fun k k' => Finset.sum_nonneg fun j _ => by
        have := (gaussTarget nf).Pplus_pos; have := (gaussTarget nf).m_pos; positivity
    refine ⟨1, 2, 0, max C C', one_pos, le_rfl, one_lt_two, le_rfl, ?_⟩
    refine TargetSubgraph.GluonZeroBound.mono (le_max_left N 0) (hC0.trans (le_max_right _ _)) ?_
    refine fun S δ hδ => ⟨fun ks _ => ?_, fun ks ks' h h' => ?_⟩
    · simp only [sub_self, Real.rpow_zero, Finset.prod_const_one, one_mul]
      exact (hC' S ks).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (mul_nonneg (hW ks) (TargetSubgraph.totalWeight_nonneg _ _ _))
          (TargetSubgraph.gluonMinusWeight_nonneg _ _ _ _)))
    · rw [neg_zero, Real.rpow_zero, mul_one]
      refine (hC ks ks' ⟨δ, S, hδ, h⟩ ⟨δ, S, hδ, h'⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (hd _ _) _)) (add_nonneg (hW _) (hW _))⟩

/-- **[H3.1.d1e]** The Gaussian accepts a quark and two gluons on the left and an antiquark on the right. -/
private theorem gaussLegs_twoGluon {nf : ℕ} (f : Fin nf) : GaussLegs
    [(.quark f, true), (.gluon, true), (.gluon, true), (.antiquark f, false)] := by
  intro s
  have he := s.identical
  have hne := s.distinct
  generalize s.i = i at he hne ⊢
  generalize s.j = j at he hne
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hne | simp at he

/-- **[H3.1.k0]** The Gaussian amplitude with two gluon legs at zero plus momentum is not zero. -/
theorem gaussTarget_twoGluon_ne_zero (nf : ℕ) (f : Fin nf) (spins colors) :
    (gaussTarget nf).amp [(.quark f, true), (.gluon, true), (.gluon, true), (.antiquark f, false)]
      ![⟨1 / 2, -1, 0⟩, ⟨0, -1, 0⟩, ⟨0, -1, 0⟩, ⟨1 / 2, -3, 0⟩] spins colors ≠ 0 := by
  simp only [gaussTarget]
  rw [if_pos]
  · exact Complex.ofReal_ne_zero.2 (Finset.prod_pos fun j _ => Real.exp_pos _).ne'
  · refine ⟨gaussLegs_twoGluon f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Finset.sum_filter, Fin.sum_univ_four]
    · simp [Finset.sum_filter, Fin.sum_univ_four]; norm_num
    · intro j
      change Fin 4 at j
      fin_cases j <;> norm_num [abs_le]
    · simp [Finset.sum_filter, Fin.sum_univ_four]
    · simp [Finset.sum_filter, Fin.sum_univ_four]; norm_num
    · simp [Finset.sum_filter, Fin.sum_univ_four]

/-! ### Joint non-vacuity: a quark-only witness (decision of the project lead, 2026-12-03)

The main theorems are non-vacuous only if one target satisfies H3, H1 finiteness, H4 and H5 at
once, with one valid MS-bar scheme ([P5.V]), and the target is not trivial: the zero amplitude
satisfies every hypothesis. The witness is the Gaussian restricted to one quark–antiquark leg
pair with the leading-twist Dirac structure `γ⁻` and colour `δ_{cc'}`, so that its tree-level
quark density is nonzero and gluon-leg graphs vanish identically. -/

/-- **[H3.d5] Light-cone Dirac matrices** `γ^± = (γ⁰ ± γ³)/√2` (contravariant components, the
light-cone convention of [F1.7]) in the explicit Dirac representation [F1.D5]. -/
noncomputable def gammaPlus : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • DiracModel4.slashM ![1, 0, 0, 1]

/-- **[H3.d5a]** `γ⁻ = (γ⁰ − γ³)/√2`. -/
noncomputable def gammaMinus : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • DiracModel4.slashM ![1, 0, 0, -1]

/-- **[H3.d4] Integrand of the tree-level quark density** of flavor `f` at leg momentum `k`:
`Σ_c tr[(γ⁺/2) Φ_{·c,·c}(k)]` with `Φ` the quark-pair amplitude
`T.amp [(.quark f, true), (.antiquark f, false)] (k, k)` (orientation and normalization Q-G29,
decision of the project lead, 2026-12-03: row = Dirac index of the quark leaving `T` on the left).
The tree-level PDF is `f_q(ξ) = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) treeQuarkDensity f k`. -/
noncomputable def TargetSubgraph.treeQuarkDensity {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf)
    (k : LC) : ℂ :=
  ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) j i *
    T.amp [(.quark f, true), (.antiquark f, false)] ![k, k]
      (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))

/-- **[H3.d6] Target with a reweighted amplitude:** the same `P⁺` and `m`, and the amplitude
multiplied by a momentum-independent function `w` invariant under identical-leg exchanges (B46). -/
def TargetSubgraph.mulWeight {nf : ℕ} (T : TargetSubgraph nf)
    (w : (legs : List (FieldKind nf × Bool)) → ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ)
    (hw : TargetLegAmplitude.ExchangeLaw (fun legs _ => w legs) (fun _ => 1)) : TargetSubgraph nf :=
  { T with
    amp := fun legs ks spins colors => w legs spins colors * T.amp legs ks spins colors
    amp_exchange := T.weighted_amp_exchange _ hw }

/-- **[H3.2.b] The clauses [H3.b1] are preserved by a bounded momentum-independent weight:** if `T` obeys them and
`w` is permutation-invariant with `‖w‖ ≤ B`, then the reweighted target obeys them with the same
exponents `η` and `α` and constants multiplied by `B`. -/
theorem TargetSubgraph.CollinearScalingBase.mulWeight {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScalingBase)
    (w : (legs : List (FieldKind nf × Bool)) → ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ)
    (hw : TargetLegAmplitude.ExchangeLaw (fun legs _ => w legs) (fun _ => 1))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ legs spins colors, ‖w legs spins colors‖ ≤ B) :
    (T.mulWeight w hw).CollinearScalingBase where
  support legs ks spins colors h := hT.support legs ks spins colors (right_ne_zero_of_mul h)
  leg_support legs ks spins colors h := hT.leg_support legs ks spins colors (right_ne_zero_of_mul h)
  conservation legs ks spins colors h :=
    hT.conservation legs ks spins colors (right_ne_zero_of_mul h)
  decay := by
    obtain ⟨η, N₀, hη0, hη1, hN₀, hd⟩ := hT.decay
    refine ⟨η, N₀, hη0, hη1, hN₀, fun legs spins colors => ?_⟩
    suffices key : ∀ (N C : ℝ) ks,
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks →
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖w legs spins colors * T.amp legs ks spins colors‖ ≤
          B * C * T.decayWeight N ks by
      refine ⟨fun δ hδ N => ?_, ?_⟩
      · obtain ⟨C, hC⟩ := (hd legs spins colors).1 δ hδ N
        exact ⟨B * C, fun ks hk => key N C ks (hC ks hk)⟩
      · obtain ⟨C, hC⟩ := (hd legs spins colors).2
        exact ⟨B * C, fun ks => key N₀ C ks (hC ks)⟩
    intro N C ks h1
    have h0 : 0 ≤ (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ :=
      mul_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
    rw [norm_mul]
    calc (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) *
          (‖w legs spins colors‖ * ‖T.amp legs ks spins colors‖)
        = ‖w legs spins colors‖ *
            ((∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖) := by ring
      _ ≤ B * (C * T.decayWeight N ks) :=
          mul_le_mul (hB legs spins colors) h1 h0 hB0
      _ = B * C * T.decayWeight N ks := by ring
  holder := by
    obtain ⟨α, hα0, hα1, hh⟩ := hT.holder
    refine ⟨α, hα0, hα1, fun legs spins colors δ hδ N => ?_⟩
    obtain ⟨C, hC⟩ := hh legs spins colors δ hδ N
    refine ⟨B * C, fun ks ks' h h' => ?_⟩
    have h1 := hC ks ks' h h'
    change ‖w legs spins colors * T.amp legs ks spins colors -
        w legs spins colors * T.amp legs ks' spins colors‖ ≤
      B * C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')
    rw [← mul_sub, norm_mul]
    calc ‖w legs spins colors‖ * ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖
        ≤ B * (C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')) :=
          mul_le_mul (hB legs spins colors) h1 (norm_nonneg _) hB0
      _ = B * C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks') := by
          ring
  gluon_zero := by
    obtain ⟨α, hα0, hα1, hh⟩ := hT.gluon_zero
    refine ⟨α, hα0, hα1, fun legs spins colors δ₀ hδ₀ N => ?_⟩
    obtain ⟨β, ρ, M, C, hβ0, hβ1, hρ, hM, hC⟩ := hh legs spins colors δ₀ hδ₀ N
    refine ⟨β, ρ, M, B * C, hβ0, hβ1, hρ, hM, fun S δ hδ => ⟨fun ks h => ?_, fun ks ks' h h' => ?_⟩⟩
    · have h1 := (hC S δ hδ).1 ks h
      have h0 : 0 ≤ (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β)) * ‖T.amp legs ks spins colors‖ :=
        mul_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
      change (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β)) *
          ‖w legs spins colors * T.amp legs ks spins colors‖ ≤
        B * C * (T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks)
      rw [norm_mul, mul_left_comm, mul_assoc B]
      exact mul_le_mul (hB legs spins colors) h1 h0 hB0
    · have h1 := (hC S δ hδ).2 ks ks' h h'
      change ‖w legs spins colors * T.amp legs ks spins colors -
          w legs spins colors * T.amp legs ks' spins colors‖ ≤
        B * C * δ ^ (-M) * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')
      rw [← mul_sub, norm_mul]
      refine (mul_le_mul (hB legs spins colors) h1 (norm_nonneg _) hB0).trans_eq ?_
      ring

/-- **[H3.2] H3 is preserved by a bounded momentum-independent weight:** if `T` obeys H3 and
`w` is permutation-invariant with `‖w‖ ≤ B`, then the reweighted target obeys H3 with the same
exponents `η` and `α` and constants multiplied by `B`. -/
theorem TargetSubgraph.CollinearScaling.mulWeight {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScaling)
    (w : (legs : List (FieldKind nf × Bool)) → ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ)
    (hw : TargetLegAmplitude.ExchangeLaw (fun legs _ => w legs) (fun _ => 1))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ legs spins colors, ‖w legs spins colors‖ ≤ B) :
    (T.mulWeight w hw).CollinearScaling :=
  (hT.toBase.mulWeight w hw hB0 hB).toCollinearScaling fun legs ks spins colors h =>
    hT.spacelike legs ks spins colors (right_ne_zero_of_mul h)

/-- **[H3.1.d2] Weight of the quark-only witness** for flavor `f`: on the leg pair
`[(.quark f, true), (.antiquark f, false)]` it is `(γ⁻)_{ij} δ_{cc'}`, the leading-twist Dirac
structure (`Φ ≈ ½ f(ξ) P⁺ γ⁻` with `P⁺ = 1`) and the colour singlet; on every other leg list it
is `0`. -/
noncomputable def quarkPairWeight {nf : ℕ} (f : Fin nf) :
    (legs : List (FieldKind nf × Bool)) → ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ
  | [(.quark f₁, true), (.antiquark f₂, false)], spins, colors =>
      open Classical in
      if f₁ = f ∧ f₂ = f then
        gammaMinus (spins 0 : Fin 4) (spins 1 : Fin 4) *
          (if (colors 0 : Fin 3) = (colors 1 : Fin 3) then 1 else 0)
      else 0
  | _, _, _ => 0

/-- **[H3.1.d2a]** The quark-pair weight is invariant under identical same-side swaps. -/
theorem quarkPairWeight_exchange {nf : ℕ} (f : Fin nf) :
    TargetLegAmplitude.ExchangeLaw (fun legs _ => quarkPairWeight f legs) (fun _ => 1) := by
  intro legs s ks spins colors
  simp only [one_mul]
  have hzero : ∀ (sp : (j : Fin legs.length) → (legs.get j).1.spinIdx)
      (co : (j : Fin legs.length) → (legs.get j).1.colorIdx),
      quarkPairWeight f legs sp co = 0 := by
    intro sp co
    unfold quarkPairWeight
    split
    · exact (noSwap_quarkPair s).elim
    · rfl
  rw [hzero, hzero]

/-- **[H3.1.c11]** The quark-only weight is bounded by `Σᵢⱼ ‖(γ⁻)ᵢⱼ‖`. -/
theorem norm_quarkPairWeight_le {nf : ℕ} (f : Fin nf) (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    ‖quarkPairWeight f legs spins colors‖ ≤ ∑ i, ∑ j, ‖gammaMinus i j‖ := by
  have hS : 0 ≤ ∑ i, ∑ j, ‖gammaMinus i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hle : ∀ a b : Fin 4, ‖gammaMinus a b‖ ≤ ∑ i, ∑ j, ‖gammaMinus i j‖ := fun a b =>
    (Finset.single_le_sum (f := fun j => ‖gammaMinus a j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖gammaMinus i j‖)
        (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ a))
  unfold quarkPairWeight
  split
  · split_ifs <;> simp only [norm_zero, mul_one, mul_zero] <;>
      first | exact hS | exact hle _ _
  · simpa using hS

/-- **[H3.1.d3] Quark-only witness target** of flavor `f`: the Gaussian [H3.1.d1] times the
weight [H3.1.d2]. Only the quark pair `[(.quark f, true), (.antiquark f, false)]` has a nonzero
amplitude, `(γ⁻)_{ij} δ_{cc'} exp(−(|k⁻| + |k_T|²))` on the support. -/
noncomputable def gaussQuarkTarget (nf : ℕ) (f : Fin nf) : TargetSubgraph nf :=
  (gaussTarget nf).mulWeight (quarkPairWeight f) (quarkPairWeight_exchange f)

/-- **[H3.1.e]** The quark-only Gaussian obeys the clauses [H3.b1] of H3 ([H3.2.b] with [H3.1.b] and
[H3.1.c11]). Old → new (Q-TIMELIKE, project lead 2026-12-24): `CollinearScaling` →
`CollinearScalingBase`; its support contains timelike momenta. -/
theorem gaussQuarkTarget_collinearScaling (nf : ℕ) (f : Fin nf) :
    (gaussQuarkTarget nf f).CollinearScalingBase :=
  (gaussTarget_collinearScaling nf).mulWeight _ (quarkPairWeight_exchange f)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (norm_quarkPairWeight_le f)

/-- **[H3.1.c12]** `tr[(γ⁺/2) γ⁻] = 2` (`tr(γ⁺γ⁻) = 4 g^{+−} = 4`). -/
theorem trace_half_gammaPlus_mul_gammaMinus :
    ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) j i * gammaMinus i j = 2 := by
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [gammaPlus, gammaMinus, Matrix.smul_apply, smul_eq_mul, DiracModel4.slashM,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
  norm_num [Matrix.vecHead, Matrix.vecTail]
  linear_combination (4 : ℂ) * h2

/-- **[H3.1.f] The witness has a nonzero tree-level quark density:** at `k = (½, 0, 0_T)` the
integrand [H3.d4] is `3 · tr[(γ⁺/2) γ⁻] = 6`. -/
theorem gaussQuarkTarget_treeQuarkDensity (nf : ℕ) (f : Fin nf) :
    (gaussQuarkTarget nf f).treeQuarkDensity f ⟨1 / 2, 0, 0⟩ = 6 := by
  have hamp : ∀ (i j : Fin 4) (c : Fin 3),
      (gaussQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
        ![⟨1 / 2, 0, 0⟩, ⟨1 / 2, 0, 0⟩] (Fin.cons i (Fin.cons j finZeroElim))
        (Fin.cons c (Fin.cons c finZeroElim)) = gammaMinus i j := by
    intro i j c
    simp only [gaussQuarkTarget, TargetSubgraph.mulWeight, quarkPairWeight, gaussTarget, and_self,
      ite_true]
    split_ifs with hc hg
    · simp [Fin.prod_univ_two]
      rfl
    · exact absurd (by
        simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, gaussLegs_quarkPair]
        norm_num) hg
    · exact absurd rfl hc
    · exact absurd rfl hc
  simp only [TargetSubgraph.treeQuarkDensity, hamp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, trace_half_gammaPlus_mul_gammaMinus, nsmul_eq_mul]
  norm_num

end DISFact
