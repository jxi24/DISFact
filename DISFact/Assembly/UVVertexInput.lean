import DISFact.Assembly.UVCancelVertexLeftFourTotal
import DISFact.Assembly.UVCancelCatEarsResidue
import DISFact.Assembly.UVCatEarsN1Integral
import DISFact.Assembly.RouteClassRight
import DISFact.Assembly.UVCatEarsN1EtaAe

/-!
# [R.15a.3.p2.v170]–[R.15a.3.p2.v176] The loop input of a vertex graph and its UV value (B62 V11)

[R.15a.3.p2.v171] is the per-graph input, the same for the four vertex graphs: the `l⁻` integrals of `A₀` of the
four region terms at almost every outer point, term by term. Term by term, because [R.15a.3.E.h2k3] then needs no
outer integrability. [R.15a.3.p2.v176] is the instance `vertexLeft`, from [R.15a.3.p2.v113g]–[R.15a.3.p2.v113i].
-/

namespace DISFact

open DISFact.GE MeasureTheory Filter Topology CatEarsResidue

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v170]** The four terms of the remainder for two nested regions `A₁ ⊇ A₀`: `b`, `T₀ b`, `T₁ b`,
`T₀ T₁ b`. -/
noncomputable def vtxTerms {nf : ℕ} {Γ : CutGraph nf} (A₀ A₁ : Finset (Fin Γ.g.nV)) (p₀ p₁ : PairProj Γ)
    (b : Term Γ) : Fin 4 → Term Γ
  | 0 => b
  | 1 => pairRegionTerm p₀ A₀ b
  | 2 => pairRegionTerm p₁ A₁ b
  | 3 => pairRegionTerm p₀ A₀ (pairRegionTerm p₁ A₁ b)

/-- **[R.15a.3.p2.v170a]** The coefficients of the four `l⁻` integrals in units of `c · tree`: `1, −1, 2, 0`. -/
def vtxCoeff : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | 3 => 0

/-- **[R.15a.3.p2.v171] The loop input of a vertex graph:** for almost every outer point `b`, `∫ dl⁻ A₀` of the four
terms is `c B`, `−c B₀`, `2 c B₀`, `0` (`B` the tree, `B₀` the tree with `T₀`), so that the remainder has
`c (B − B₀)`. -/
structure LoopInput {Γ : CutGraph th.nf} (t : Fin 4 → Term Γ) (u : Fin Γ.g.loops) (c : ℂ)
    (B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ) : Prop where
  /-- the exact term -/
  exact : ∀ᵐ b : {k // k ≠ u} → LF.Momentum,
    ∫ l : ℝ, uvLogCoeff (uvBarInput (t 0) u (withHard u b l 0) 0) = c * B b
  /-- the three region terms -/
  region : ∀ j : Fin 4, j ≠ 0 → ∀ᵐ b : {k // k ≠ u} → LF.Momentum,
    ∫ l : ℝ, uvLogCoeff (uvBarInput (t j) u (withHard u b l 0) 0) = vtxCoeff j * c * B₀ b

/-- **[R.15a.3.p2.v172] The UV value from the loop input:** near `ε = 0` the four values combine to
`P̃(ε)/ε · c (∫B − ∫B₀)` ([R.15a.3.E.h2k3], term by term; `B`, `B₀` need not be integrable). -/
theorem LoopInput.value {Γ : CutGraph th.nf} {t : Fin 4 → Term Γ} {u : Fin Γ.g.loops} {c : ℂ}
    {B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ} (h : LoopInput t u c B B₀) {μ : ℝ} (hμ : 0 < μ)
    (hm : ∀ j, (t j).kin.μ = μ) (hp : ∀ j, (t j).kin.pdf = none) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      FR.couplingSqFactor μ ε * uvSubValueD radialDimReg (t 0) u ε -
          FR.couplingSqFactor μ ε * uvSubValueD radialDimReg (t 1) u ε -
          (FR.couplingSqFactor μ ε * uvSubValueD radialDimReg (t 2) u ε -
            FR.couplingSqFactor μ ε * uvSubValueD radialDimReg (t 3) u ε) =
        poleFactor ε / ε * (c * ((∫ b, B b) - ∫ b, B₀ b)) := by
  have hpin : ∀ j, (pinMeasure fun k : {k // k ≠ u} => pinPlus (t j) k.1) = volume := fun j =>
    pinMeasure_of_none _ fun k => pinPlus_dis _ (hp j) _
  have key : ∀ (j : Fin 4) (c' : ℂ) (F : ({k // k ≠ u} → LF.Momentum) → ℂ),
      (∀ᵐ b : {k // k ≠ u} → LF.Momentum,
        ∫ l : ℝ, uvLogCoeff (uvBarInput (t j) u (withHard u b l 0) 0) = c' * F b) →
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), FR.couplingSqFactor μ ε * uvSubValueD radialDimReg (t j) u ε =
        poleFactor ε / ε * (c' * ∫ b, F b) := fun j c' F hF => by
    have := uvSubValueD_coupling_eventually_eq (t j) u (by rw [hm j]; exact hμ) c' F (by rw [hpin j]; exact hF)
    rwa [hpin j, hm j] at this
  filter_upwards [key 0 _ _ h.exact, key 1 _ _ (h.region 1 (by decide)), key 2 _ _ (h.region 2 (by decide)),
    key 3 _ _ (h.region 3 (by decide))] with ε h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  simp only [vtxCoeff]
  ring

/-- **[R.15a.3.p2.v173]** The UV value [R.15a.d1b] of a term with one [GE.19a] entry on an ordinary graph of order two
(as in [R.15a.3.E.h2n14g], for any term). -/
theorem termUVValueD_of_entry (D : DimReg) {Γ : CutGraph th.nf} (t : Term Γ) (hg : Γ.g.gPower = 2)
    (hhas : hasCt (Γ := Γ) = false) (hon : onShellInsertion t = false) (hp : t.pdfCt = none)
    (hp' : t.kin.pdf = none) {u : Fin Γ.g.loops} (hs : t.uvSub = [⟨u, .vertex⟩]) (ε : ℂ) :
    termUVValueD D t ε = FR.couplingSqFactor t.kin.μ ε * uvSubValueD D t u ε := by
  have hco := ctCoeff_mul_couplingFactor_of_hasCt t hhas ε
  have h2 : FR.couplingFactor t.kin.μ ε 2 = FR.couplingSqFactor t.kin.μ ε := by
    simpa using FR.couplingFactor_two_mul t.kin.μ ε 1
  simp only [termUVValueD, hp, hp', hhas, hon, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ite_false]
  rw [hco, hg, h2, hs]
  simp

/-- **[R.15a.3.p2.v174] The UV value of a graph with two nested regions**, started from any routing with one entry:
the general form of [R.15a.3.p2.v89]. -/
theorem remainderUVValueDAt_eq_four (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) {p₀ p₁ : PairProj Γ}
    (h₀ : ∀ t : Term Γ, approxTerm R₀.A t = Finsupp.single (pairRegionTerm p₀ R₀.A t) 1)
    (h₁ : ∀ t : Term Γ, approxTerm R₁.A t = Finsupp.single (pairRegionTerm p₁ R₁.A t) 1)
    (hg : Γ.g.gPower = 2) (hhas : hasCt (Γ := Γ) = false) (hon : ∀ t : Term Γ, onShellInsertion t = false)
    (i : StructFn) (x Q μr : ℝ) (R : MomentumRouting Γ) {u : Fin Γ.g.loops} (hu : uvSubsOf R = [⟨u, .vertex⟩])
    (ε : ℂ) :
    let t := vtxTerms R₀.A R₁.A p₀ p₁ { Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R }
    remainderUVValueDAt D th ct T Γ i x Q μr R ε =
      FR.couplingSqFactor μr ε * uvSubValueD D (t 0) u ε - FR.couplingSqFactor μr ε * uvSubValueD D (t 1) u ε -
        (FR.couplingSqFactor μr ε * uvSubValueD D (t 2) u ε -
          FR.couplingSqFactor μr ε * uvSubValueD D (t 3) u ε) := by
  intro t
  have e : ∀ j, termUVValueD D (t j) ε = FR.couplingSqFactor μr ε * uvSubValueD D (t j) u ε := fun j => by
    have h1 : (t j).pdfCt = none ∧ (t j).kin.pdf = none ∧ (t j).uvSub = uvSubsOf R ∧ (t j).kin.μ = μr := by
      fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rw [termUVValueD_of_entry D (t j) hg hhas (hon _) h1.1 h1.2.1 (h1.2.2.1.trans hu) ε, h1.2.2.2]
  rw [← e 0, ← e 1, ← e 2, ← e 3, remainderUVValueDAt, Subtraction.remainder_eq_of_two _ _ hlt hall]
  simp only [LinearMap.toAddMonoidHom_coe, approx_single, one_smul, h₀, h₁, map_add, map_sub,
    Finsupp.linearCombination_single, Pi.add_apply, Pi.sub_apply]
  simp only [t, vtxTerms]
  ring

/-- **[R.15a.3.p2.v175]** A property of almost every momentum of the outer loop `o` holds for almost every outer
point. -/
theorem ae_outer {ι : Type*} [Fintype ι] (o : ι) {p : LF.Momentum → Prop} (h : ∀ᵐ z : LF.Momentum, p z) :
    ∀ᵐ b : ι → LF.Momentum, p (b o) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure LF.Momentum)) o).ae h

/-- **[R.15a.3.p2.v175a]** The loop momenta of [GE.E29c] as an update at the UV loop. -/
theorem withHard_eq_update {nf : ℕ} {Γ : CutGraph nf} (u : Fin Γ.g.loops) (b : {k // k ≠ u} → LF.Momentum) (l : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : withHard u b l v = Function.update (withHard u b 0 0) u (l, v) := by
  funext k
  by_cases h : k = u
  · subst h; simp [withHard]
  · simp [withHard, h]

/-- **[R.15a.3.p2.v260]** [R.15a.3.p2.v176] for any list of UV subtractions: the inputs do not read it. -/
theorem vertexLeft_loopInput_uvSub (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ)
    {R : MomentumRouting (CtGraphs.vertexLeft f)} {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : Centre (CtGraphs.vertexLeftQFrame false f) R 1 o u)
    (hq : R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ R.qCoeff 5 = R.qCoeff 7 ∧ R.qCoeff 7 = 1) (lu : List (UVSub (CtGraphs.vertexLeft f)))
    {b : Term (CtGraphs.vertexLeft f)}
    (hb : b = { Term.base (disKin th ct T i x Q μr) R with uvSub := lu }) :
    LoopInput (vtxTerms (Γ := CtGraphs.vertexLeft f) {0} {0, 3} (.quark 0 1) (.quark 2 1) b) u (vertexLeftC f b)
      (fun z => vertexLeftTree f b o u (withHard u z 0 0))
      (fun z => vertexLeftTreeHard f (vertexLeftT0 f b) o u (withHard u z 0 0)) := by
  have hr : b.route = R := by rw [hb]; rfl
  have hC' : Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u := by rw [hr]; exact hC
  obtain ⟨q2, q4, q5, q7⟩ : b.route.qCoeff 2 = 0 ∧ b.route.qCoeff 4 = 0 ∧ b.route.qCoeff 5 = b.route.qCoeff 7 ∧
      b.route.qCoeff 7 = 1 := by rw [hr]; exact hq
  have hk : ∀ k : Kin th.nf, k.x = x → k.Q = Q → k.q.plus ≠ 0 ∧ k.q.minus ≠ 0 := fun k h1 h2 => by
    have h := (CtGraphs.kin_q_plus_ne k (by rw [h1]; exact hx0) (by rw [h1]; exact hx1)).1
    exact ⟨h, kin_q_minus_ne k h (by rw [h2]; exact hQ)⟩
  have k0 := hk b.factorTerm.kin (by rw [hb]; rfl) (by rw [hb]; rfl)
  have k1 := hk (vertexLeftT1 f b).factorTerm.kin (by rw [hb]; rfl) (by rw [hb]; rfl)
  have a0 := ae_vertexLeftOuter f b hC' q7 k0.1 k0.2
  have a1 := ae_vertexLeftOuter f (vertexLeftT1 f b) hC' q7 k1.1 k1.2
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hpdf : b.kin.pdf = none := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hres : ∀ e, b.res e = none := by rw [hb]; exact fun _ => rfl
  have h4 : b.gnum 4 = .feynman := by rw [hb]; simp [Term.base]
  have h9 : b.gnum 9 = .feynman := by rw [hb]; simp [Term.base]
  have hξ' : b.kin.gaugeParam = 1 := by rw [hb]; exact hξ
  have hv : b.vsub 0 = MomSub.id _ := by rw [hb]; rfl
  have hv4 : b.vsub 4 = MomSub.id _ := by rw [hb]; rfl
  have hl : ∀ h, b.lsub h = MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have ho : ∀ z : {k // k ≠ u} → LF.Momentum, withHard u z 0 0 o = z ⟨o, hC.ne⟩ := fun z => by simp [withHard, hC.ne]
  clear hb
  have reg := fun (z : {k // k ≠ u} → LF.Momentum)
      (hz : VertexLeftOuter f (vertexLeftT1 f b) o u (z ⟨o, hC.ne⟩).1) =>
    vertexLeft_integral_uvLogCoeff_regions f b hp hpdf hins hres h4 h9 hξ' hv hl hv4 hC' q2 q4 q5 (withHard u z 0 0) 0
      (by rw [ho]; exact hz)
  refine ⟨?_, fun j hj => ?_⟩
  · filter_upwards [ae_outer ⟨o, hC.ne⟩ a0] with z hz
    refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    exact (vertexLeft_integral_uvLogCoeff_exact f b hp hpdf hins hres h4 h9 hξ' hv hl hh hC' q2 q4 q5
      (withHard u z 0 0) 0 (by rw [ho]; exact hz)).2
  · filter_upwards [ae_outer ⟨o, hC.ne⟩ a1] with z hz
    refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    fin_cases j
    · exact absurd rfl hj
    · refine (vertexLeft_integral_uvLogCoeff_target f b hp hpdf hins hres h4 h9 hξ' hv hl hv4 hC' q2 q4 q5
        (withHard u z 0 0) 0 (by rw [ho]; exact hz)).2.trans ?_
      simp only [vtxCoeff]
      ring
    · refine (reg z hz).1.2.trans ?_
      simp only [vtxCoeff]
      ring
    · refine (integral_congr_ae (reg z hz).2).trans ?_
      simp [vtxCoeff]

/-- **[R.15a.3.p2.v176] The loop input on `vertexLeft`** (quark, Left), for every routing with the shell centre `κ = 1`
and `q` on the frame lines as in [R.15a.3.p2.v113k]; `c = iπκ` [R.15a.3.p2.v109f], trees [R.15a.3.p2.v109f]. -/
theorem vertexLeft_loopInput (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ)
    {R : MomentumRouting (CtGraphs.vertexLeft f)} {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : Centre (CtGraphs.vertexLeftQFrame false f) R 1 o u)
    (hq : R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ R.qCoeff 5 = R.qCoeff 7 ∧ R.qCoeff 7 = 1) {b : Term (CtGraphs.vertexLeft f)}
    (hb : b = { Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R }) :
    LoopInput (vtxTerms (Γ := CtGraphs.vertexLeft f) {0} {0, 3} (.quark 0 1) (.quark 2 1) b) u (vertexLeftC f b)
      (fun z => vertexLeftTree f b o u (withHard u z 0 0))
      (fun z => vertexLeftTreeHard f (vertexLeftT0 f b) o u (withHard u z 0 0)) :=
  vertexLeft_loopInput_uvSub hξ ct T f i hx0 hx1 hQ μr hC hq (uvSubsOf R) hb

end DISFact
