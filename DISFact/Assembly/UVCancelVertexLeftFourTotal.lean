import DISFact.Assembly.UVCancelVertexLeftFourPoint

/-!
# `∫ dl⁻ A₀` of the four terms on `vertexLeft` and their sum `c (B − T_{0} B)` (B62 V9.3 c)

The region terms enter by the names `vertexLeftT0`, `vertexLeftT1`, `vertexLeftT01`. In units of `c · tree`:
`+1`, `−1`, `+2`, `0` (`scripts/b62_v93_norm.py`).
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter GE
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v113]** `T_{0} b`. -/
noncomputable def vertexLeftT0 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) :
    GE.Term (CtGraphs.vertexLeft f) := GE.pairRegionTerm (.quark 0 1) {0} b

/-- **[R.15a.3.p2.v113]** `T_{0,3} b`. -/
noncomputable def vertexLeftT1 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) :
    GE.Term (CtGraphs.vertexLeft f) := GE.pairRegionTerm (.quark 2 1) {0, 3} b

/-- **[R.15a.3.p2.v113]** `T_{0} (T_{0,3} b)`. -/
noncomputable def vertexLeftT01 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) :
    GE.Term (CtGraphs.vertexLeft f) := GE.pairRegionTerm (.quark 0 1) {0} (vertexLeftT1 f b)

/-- **[R.15a.3.p2.v113a]** The line substitutions of `T_{0} b` on the lines `2`, `4`, `5`, `7`. -/
theorem vertexLeft_target_lsub (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u) (h : Fin 12)
    (hh : h = 2 ∨ h = 4 ∨ h = 5 ∨ h = 7) (L) :
    ((vertexLeftT0 f b).lsub h).apply L o = ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩ ∧
      ((vertexLeftT0 f b).lsub h).apply L u = L u := by
  obtain ⟨io, iu, -⟩ := vertexLeft_inflow f b.route hC
  have c0 : (CtGraphs.vertexLeft f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0} : Finset (Fin 5)) := by
    rcases hh with rfl | rfl | rfl | rfl <;> simp
  unfold vertexLeftT0
  rw [GE.pairRegionTerm_lsub_apply, GE.pairRegionTerm_lsub_apply, ite_eq_left ⟨c0, io⟩,
    ite_eq_right fun h => iu h.2, hl, GE.MomSub.id_apply, zero_mul, zero_smul]
  exact ⟨rfl, rfl⟩

/-- **[R.15a.3.p2.v113b]** What `T_{0} b` and `T_{0,3} b` share. -/
theorem vertexLeft_regions_shared (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) :
    (vertexLeftT0 f b).kin = b.kin ∧ (vertexLeftT1 f b).kin = b.kin ∧ (vertexLeftT0 f b).route = b.route ∧
      (vertexLeftT1 f b).route = b.route ∧ (vertexLeftT1 f b).blobMap = (vertexLeftT0 f b).blobMap ∧
      (vertexLeftT1 f b).factorTerm.kin = (vertexLeftT0 f b).factorTerm.kin ∧
      (vertexLeftT0 f b).factorTerm.kin.projectorP = ⟨b.kin.T.Pplus, 0, 0⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by
    simp [vertexLeftT0, GE.Kin.projectorP, GE.Term.factorTerm, addPair, kGluonsExcept, onShellHard, momProj]⟩

/-- **[R.15a.3.p2.v113c]** The target factor [GE.E11] at `vT` reads of the term only the kinematics, the routing, the
marked leg and the substitution at `vT`. -/
theorem GE.targetFactor_congr_term {nf : ℕ} {Γ : CutGraph nf} (t t' : GE.Term Γ) (σ : GE.Assign Γ)
    (L : GE.FullLoop Γ) (vT : Fin Γ.g.nV) (hk : t.kin = t'.kin) (hr : t.route = t'.route)
    (hb : t.blobMap = t'.blobMap) (hv : t.vsub vT = t'.vsub vT) :
    GE.targetFactor t σ L vT = GE.targetFactor t' σ L vT := by
  have hm : ∀ x, Γ.g.vtx x = vT → t.vertexMom x L = t'.vertexMom x L := fun x hx => by
    unfold GE.Term.vertexMom
    rw [hx, hr, hk, hv]
  have hed : GE.targetFactorEdges t vT = GE.targetFactorEdges t' vT := by
    unfold GE.targetFactorEdges
    rw [hk]
  have key : ∀ hs : List (Fin Γ.g.nH), (∀ x ∈ hs, t.vertexMom x L = t'.vertexMom x L) →
      GE.targetFactorOn t σ L hs = GE.targetFactorOn t' σ L hs := by
    intro hs h
    unfold GE.targetFactorOn
    dsimp only
    rw [hk, hb]
    congr 1
    funext j
    rw [h _ (List.get_mem _ _)]
  unfold GE.targetFactor
  rw [GE.fermionOrderSign_congr hed.symm, ← hed]
  refine congrArg (fun z : ℂ => _ * z) (key _ fun x hx => hm x ?_)
  simpa [GE.hList] using (GE.mem_targetFactorEdges t vT x).1 hx

/-- **[R.15a.3.p2.v113e]** `A₀(T_{0} b)` at a point `ℓ'` over the outer point `ℓ`. -/
theorem vertexLeft_uvLogCoeff_target (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) {ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)}
    (hℓ : ℓ' o = ℓ o) {l : ℝ} (hlu : (ℓ' u).1 = l) {P : ℝ}
    (hP : P = -((vertexLeftT0 f b).route.loopCoeff 7 o *
      ((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.plus)))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1)
    (hi : VertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1 l) :
    uvLogCoeff (GE.uvBarInput (vertexLeftT0 f b) u ℓ' 0) =
      LF.loopA0 (fun n => l + ![0 + vertexLeftE f (vertexLeftT0 f b) u, 0, 0] n)
        ![(vertexLeftT0 f b).route.loopCoeff 2 u * ((vertexLeftT0 f b).route.loopCoeff 7 o * P +
            (vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.plus),
          (vertexLeftT0 f b).route.loopCoeff 2 u * ((vertexLeftT0 f b).route.loopCoeff 7 o * P), 0]
        ![fun i => (vertexLeftT0 f b).route.loopCoeff 2 u * (0 * (vertexLeftT0 f b).route.loopCoeff 7 o) * (ℓ o).2 i,
          fun i => (vertexLeftT0 f b).route.loopCoeff 2 u * (0 * (vertexLeftT0 f b).route.loopCoeff 7 o) * (ℓ o).2 i, 0]
        (vertexLeftBil f (vertexLeftT0 f b).factorTerm (vertexLeftHardFactor f (vertexLeftT0 f b))
          (vertexLeftTrace f (vertexLeftT0 f b) o u ℓ P)
          ((vertexLeftT0 f b).factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0))) := by
  have hs := vertexLeft_target_lsub f b hl hC
  have hv' : (vertexLeftT0 f b).vsub 0 = GE.MomSub.id _ :=
    (vertexLeft_region_marks f (.quark 0 1) b).2.2.2.1.trans hv
  obtain ⟨⟨B, w, N, h1, h2, h3⟩, -⟩ := vertexLeft_shellForm_regions f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5
    ℓ' (by rw [hℓ]; exact ho) (by rw [hℓ, hlu]; exact hi)
  subst hP
  have hw : vertexLeftTrace f (GE.pairRegionTerm (.quark 0 1) {0} b) o u ℓ' =
      vertexLeftTrace f (GE.pairRegionTerm (.quark 0 1) {0} b) o u ℓ :=
    funext fun P => (vertexLeft_weight_congr f (vertexLeftT0 f b) hv' hC hℓ P).2
  rw [hw] at h3
  exact vertexLeft_uvLogCoeff_point f (vertexLeftT0 f b) hC hq2 hq4 hq5 0 (fun L => (hs 4 (by simp) L).2)
    (fun L => (hs 2 (by simp) L).2) (fun L => (hs 2 (by simp) L).1) (fun L => (hs 5 (by simp) L).2)
    (fun L => (hs 5 (by simp) L).1) (fun L => (hs 7 (by simp) L).1) hℓ hlu (zero_mul _).symm rfl h1 h2 h3

/-- **[R.15a.3.p2.v113f]** `A₀(T_{0,3} b)` is a step and `A₀(T_{0} T_{0,3} b) = 0`, at a point `ℓ'` over `ℓ`. -/
theorem vertexLeft_uvLogCoeff_pair (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) {ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)}
    (hℓ : ℓ' o = ℓ o) {l : ℝ} (hlu : (ℓ' u).1 = l) {K : ℂ}
    (hK : vertexLeftPairCoeff f (vertexLeftT1 f b) o u ℓ' = K)
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1)
    (hi : VertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1 l) :
    uvLogCoeff (GE.uvBarInput (vertexLeftT1 f b) u ℓ' 0) = 2 * Real.pi * Complex.I *
        (K * (((vertexLeftT1 f b).route.loopCoeff 2 u : ℤ) : ℝ)) /
          (4 * vertexLeftE f (vertexLeftT1 f b) u * vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1) *
        ((if (1 : ℝ) * (2 * l) < 0 then 1 else 0) -
          (if (1 : ℝ) * (2 * (l + vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1)) < 0 then 1 else 0)) ∧
      uvLogCoeff (GE.uvBarInput (vertexLeftT01 f b) u ℓ' 0) = 0 := by
  obtain ⟨-, ⟨B, w, h1⟩, B₂, hB, h2⟩ := vertexLeft_shellForm_regions f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5
    ℓ' (by rw [hℓ]; exact ho) (by rw [hℓ, hlu]; exact hi)
  rw [vertexLeft_pairNum_eq] at h1 h2
  refine ⟨?_, h2.uvLogCoeff_same hB⟩
  rw [hℓ, hlu] at h1
  have h3 := h1.uvLogCoeff_pair ho.2.1 ho.1
  have hK' : vertexLeftPairCoeff f (GE.pairRegionTerm (.quark 2 1) {0, 3} b) o u ℓ' = K := hK
  rw [hK'] at h3
  exact h3

/-- **[R.15a.3.p2.v113d]** The coefficient `K` of `T_{0,3} b` [R.15a.3.p2.v104f] through the target sum of `T_{0} b`. -/
theorem vertexLeftPairCoeff_eq (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hv : b.vsub 0 = GE.MomSub.id _) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {P : ℝ}
    (hP : P = -((vertexLeftT0 f b).route.loopCoeff 7 o *
      ((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.plus))) :
    vertexLeftPairCoeff f (vertexLeftT1 f b) o u ℓ = vertexLeftHardFactor f (vertexLeftT0 f b) *
      (vertexLeftPref f * (2 * vertexLeftTgt f (vertexLeftT0 f b) o u ℓ P) *
        (64 * Real.pi ^ 2 * (b.kin.charge f : ℂ) ^ 2 * Complex.I *
          ((GE.photonSplit 4 (vertexLeftT0 f b).factorTerm.kin.projectorP (vertexLeftT0 f b).factorTerm.kin.q
            (vertexLeftT0 f b).factorTerm.kin.Q (vertexLeftT0 f b).factorTerm.kin.i).1 * (2 - 4)) *
          (((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.minus : ℝ) : ℂ) ^ 2)) := by
  have hv0 : (vertexLeftT0 f b).vsub 0 = GE.MomSub.id _ :=
    (vertexLeft_region_marks f (.quark 0 1) b).2.2.2.1.trans hv
  have hv1 : (vertexLeftT1 f b).vsub 0 = GE.MomSub.id _ :=
    (vertexLeft_region_marks f (.quark 2 1) b).2.2.2.2.trans hv
  have hF : ∀ y, (CtGraphs.vertexLeftQFrame false f).β y = 0 → (vertexLeftT0 f b).route.loopCoeff y u = 0 := by
    intro y hy
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (b.route.conserved u) y
    have h2 : b.route.loopCoeff y u = 0 := by simpa [hC.cu, hy] using this
    exact h2
  have hw : ∀ σ, GE.targetFactor (vertexLeftT1 f b) σ (GE.frameLoops o u (Function.update ℓ u 0) 0 P 0) 0 =
      GE.targetFactor (vertexLeftT0 f b) σ (GE.frameLoops o u ℓ 0 P 0) 0 := by
    obtain ⟨k0, k1, r0, r1, hb, -⟩ := vertexLeft_regions_shared f b
    have hu : Function.update ℓ u 0 o = ℓ o := Function.update_of_ne hC.ne _ _
    intro σ
    rw [GE.targetFactor_congr_term (vertexLeftT1 f b) (vertexLeftT0 f b) σ _ 0 (k1.trans k0.symm) (r1.trans r0.symm)
      hb (hv1.trans hv0.symm)]
    exact vertexLeft_targetFactor_frame f (vertexLeftT0 f b) hv0 (hF 0 rfl) (hF 1 rfl) hC.all hu 0 P 0 σ
  have hS : ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
      GE.colorFactorD (vertexLeftT1 f b).factorTerm σ *
        GE.targetFactor (vertexLeftT1 f b) σ (GE.frameLoops o u (Function.update ℓ u 0) 0 P 0) 0 *
      DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
        (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1) = 2 * vertexLeftTgt f (vertexLeftT0 f b) o u ℓ P := by
    unfold vertexLeftTgt tgtSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hc : GE.colorFactorD (vertexLeftT1 f b).factorTerm σ = GE.colorFactorD (vertexLeftT0 f b).factorTerm σ := by
      unfold GE.colorFactorD
      rw [(vertexLeft_regions_shared f b).2.2.2.2.2.1]
    rw [hw σ, hc,
      Matrix.smul_apply, smul_eq_mul]
    change _ * DiracModel4.γ _ _ _ = 2 * (_ * (1 / 2 * DiracModel4.γ _ _ _))
    ring
  rw [← hS, hP]
  rfl

/-- **[R.15a.3.p2.v113g] V9.3 c for `b`:** `∫ dl⁻ A₀(b) = c B`. -/
theorem vertexLeft_integral_uvLogCoeff_exact (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hh : b.hardPlus = none)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (x : EuclideanSpace ℝ (Fin 2))
    (ho : VertexLeftOuter f b o u (ℓ o).1) :
    Integrable (fun l : ℝ => uvLogCoeff (GE.uvBarInput b u (Function.update ℓ u (l, x)) 0)) ∧
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput b u (Function.update ℓ u (l, x)) 0) =
        vertexLeftC f b * vertexLeftTree f b o u ℓ := by
  have huo : ∀ l : ℝ, Function.update ℓ u (l, x) o = ℓ o := fun l => Function.update_of_ne hC.ne _ _
  have huu : ∀ l : ℝ, (Function.update ℓ u (l, x) u).1 = l := fun l => by rw [Function.update_self]
  have ht : vertexLeftTree f b o u ℓ = GE.exactFactor b 7 o ℓ * vertexLeftEntry f b o u ℓ (GE.exactPlus b 7 o ℓ)
      (vertexLeftTreeMat f b o u ℓ (GE.exactPlus b 7 o ℓ)) := by
    delta vertexLeftTree
    exact congrArg₂ (fun (z : ℂ) (P : ℝ) => z * vertexLeftEntry f b o u ℓ P (vertexLeftTreeMat f b o u ℓ P)) rfl rfl
  rw [ht]
  exact vertexLeft_integral_of_ae_exact f b ℓ rfl ho.1 ho.2.1 ho.2.2.1
    ((ae_vertexLeftInner f b o u (ℓ o).1).mono fun l hi =>
      vertexLeft_uvLogCoeff_exact f b hp hpdf hins hres h4 h9 hξ hv hl hh hC hq2 hq4 hq5 (huo l) (huu l) ho hi)

/-- **[R.15a.3.p2.v113h] V9.3 c for `T_{0} b`:** `∫ dl⁻ A₀(T_{0} b) = −c T_{0} B`. -/
theorem vertexLeft_integral_uvLogCoeff_target (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (x : EuclideanSpace ℝ (Fin 2))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) :
    Integrable (fun l : ℝ => uvLogCoeff (GE.uvBarInput (vertexLeftT0 f b) u (Function.update ℓ u (l, x)) 0)) ∧
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput (vertexLeftT0 f b) u (Function.update ℓ u (l, x)) 0) =
        -(vertexLeftC f b * vertexLeftTreeHard f (vertexLeftT0 f b) o u ℓ) := by
  have huo : ∀ l : ℝ, Function.update ℓ u (l, x) o = ℓ o := fun l => Function.update_of_ne hC.ne _ _
  have huu : ∀ l : ℝ, (Function.update ℓ u (l, x) u).1 = l := fun l => by rw [Function.update_self]
  exact vertexLeft_integral_of_ae_target f (vertexLeftT0 f b) (vertexLeft_regions_shared f b).2.2.2.2.2.2 hC
    (fun L => (vertexLeft_target_lsub f b hl hC 7 (by simp) L).1) ℓ ho.2.1 rfl
    (by funext n i; fin_cases n <;> simp)
    ((ae_vertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1).mono fun l hi =>
      vertexLeft_uvLogCoeff_target f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5 (huo l) (huu l) rfl ho hi)

/-- **[R.15a.3.p2.v113l]** The value of [R.15a.3.p2.v105] in units of `c · T_{0} B`. -/
theorem vertexLeft_pair_value (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u) (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) :
    2 * Real.pi * Complex.I * (vertexLeftPairCoeff f (vertexLeftT1 f b) o u ℓ *
        (((b.route.loopCoeff 2 u : ℤ) : ℝ) : ℂ)) /
          (4 * vertexLeftE f (vertexLeftT1 f b) u * vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1) *
        vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1 =
      2 * (vertexLeftC f b * vertexLeftTreeHard f (vertexLeftT0 f b) o u ℓ) := by
  have hs : (((b.route.loopCoeff 2 u : ℤ) : ℝ) : ℂ) * ((b.route.loopCoeff 2 u : ℤ) : ℝ) = 1 := by
    have : b.route.loopCoeff 2 u = 1 ∨ b.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> rw [h] <;> norm_num
  have hδ : ((vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ho.1
  have he : vertexLeftE f (vertexLeftT1 f b) u = ((b.route.loopCoeff 2 u : ℤ) : ℝ) *
      ((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.minus) := rfl
  have hQ : (((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.minus : ℝ) : ℂ) ≠ 0 := by
    have h := ho.2.1
    rw [he] at h
    exact_mod_cast right_ne_zero_of_mul h
  have hκ : vertexLeftC f b = Real.pi * Complex.I * (-Complex.I * (Complex.I * (b.kin.charge f : ℂ)) *
      (-Complex.I * (b.kin.charge f : ℂ)) * ((Complex.I * (4 * Real.pi)) ^ 2 * Complex.I * Complex.I)) := by
    unfold vertexLeftC vertexLeftKappa
    push_cast
    rfl
  have hT := vertexLeftTreeHard_eq f (vertexLeftT0 f b) (vertexLeft_regions_shared f b).2.2.2.2.2.2 hC
    (fun L => (vertexLeft_target_lsub f b hl hC 7 (by simp) L).1) ℓ
  have heC : ((vertexLeftE f (vertexLeftT1 f b) u : ℝ) : ℂ) = ((b.route.loopCoeff 2 u : ℤ) : ℝ) *
      (((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.minus : ℝ) : ℂ) := by
    rw [he, Complex.ofReal_mul]
  rw [vertexLeftPairCoeff_eq f b hv hC ℓ rfl, hT, hκ, heC]
  generalize ((vertexLeftDelta f (vertexLeftT1 f b) o u (ℓ o).1 : ℝ) : ℂ) = δ at hδ ⊢
  generalize (((vertexLeftT0 f b).route.qCoeff 7 * (vertexLeftT0 f b).factorTerm.kin.q.minus : ℝ) : ℂ) = Q at hQ ⊢
  generalize (((b.route.loopCoeff 2 u : ℤ) : ℝ) : ℂ) = s at hs ⊢
  generalize vertexLeftHardFactor f (vertexLeftT0 f b) = H
  generalize vertexLeftTgt f (vertexLeftT0 f b) o u ℓ _ = T
  generalize (GE.photonSplit 4 _ _ _ _).1 = a
  generalize vertexLeftPref f = p
  generalize (b.kin.charge f : ℂ) = c
  exact LF.pair_arith hs hQ hδ

/-- **[R.15a.3.p2.v113i] V9.3 c for `T_{0,3} b`, `T_{0} T_{0,3} b`:** the value of [R.15a.3.p2.v105] is `2 c T_{0} B`, and `0`. -/
theorem vertexLeft_integral_uvLogCoeff_regions (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (x : EuclideanSpace ℝ (Fin 2))
    (ho : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) :
    (Integrable (fun l : ℝ => uvLogCoeff (GE.uvBarInput (vertexLeftT1 f b) u (Function.update ℓ u (l, x)) 0)) ∧
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput (vertexLeftT1 f b) u (Function.update ℓ u (l, x)) 0) =
        2 * (vertexLeftC f b * vertexLeftTreeHard f (vertexLeftT0 f b) o u ℓ)) ∧
      ∀ᵐ l : ℝ, uvLogCoeff (GE.uvBarInput (vertexLeftT01 f b) u (Function.update ℓ u (l, x)) 0) = 0 := by
  have huo : ∀ l : ℝ, Function.update ℓ u (l, x) o = ℓ o := fun l => Function.update_of_ne hC.ne _ _
  have huu : ∀ l : ℝ, (Function.update ℓ u (l, x) u).1 = l := fun l => by rw [Function.update_self]
  have key := (ae_vertexLeftInner f (vertexLeftT1 f b) o u (ℓ o).1).mono fun l hi =>
    vertexLeft_uvLogCoeff_pair f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5 (huo l) (huu l)
      (K := vertexLeftPairCoeff f (vertexLeftT1 f b) o u ℓ)
      (by rw [vertexLeftPairCoeff, vertexLeftPairConst_update, vertexLeftPairCoeff]) ho hi
  refine ⟨?_, key.mono fun l h => h.2⟩
  obtain ⟨i, h1⟩ := LF.integral_step_of_ae (key.mono fun l h => h.1)
  refine ⟨i, h1.trans ?_⟩
  exact vertexLeft_pair_value f b hv hl hC ℓ ho

/-- **[R.15a.3.p2.v113j] V9.3 c, the total on `vertexLeft`** (quark, Left): the subtracted input
`b − T_{0} b − (T_{0,3} b − T_{0} T_{0,3} b)` integrates over `l⁻` to `c (B − T_{0} B)`, `c = iπ κ`. -/
theorem vertexLeft_integral_uvLogCoeff_total (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    (hh : b.hardPlus = none)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (x : EuclideanSpace ℝ (Fin 2))
    (ho : VertexLeftOuter f b o u (ℓ o).1) (ho₁ : VertexLeftOuter f (vertexLeftT1 f b) o u (ℓ o).1) :
    let A := fun (t : GE.Term (CtGraphs.vertexLeft f)) (l : ℝ) =>
      uvLogCoeff (GE.uvBarInput t u (Function.update ℓ u (l, x)) 0)
    Integrable (fun l => A b l - A (vertexLeftT0 f b) l - (A (vertexLeftT1 f b) l - A (vertexLeftT01 f b) l)) ∧
      ∫ l, (A b l - A (vertexLeftT0 f b) l - (A (vertexLeftT1 f b) l - A (vertexLeftT01 f b) l)) =
        vertexLeftC f b * (vertexLeftTree f b o u ℓ - vertexLeftTreeHard f (vertexLeftT0 f b) o u ℓ) := by
  have h := vertexLeft_integral_uvLogCoeff_regions f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5 ℓ x ho₁
  exact LF.integral_four
    (vertexLeft_integral_uvLogCoeff_exact f b hp hpdf hins hres h4 h9 hξ hv hl hh hC hq2 hq4 hq5 ℓ x ho)
    (vertexLeft_integral_uvLogCoeff_target f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5 ℓ x ho₁) h.1 h.2

/-- **[R.15a.3.p2.v113k]** [R.15a.3.p2.v113j] for almost every outer point, for `q⁺, q⁻ ≠ 0` in both kinematics. -/
theorem vertexLeft_integral_uvLogCoeff_total_ae (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    (hh : b.hardPlus = none)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (x : EuclideanSpace ℝ (Fin 2))
    (hq7 : b.route.qCoeff 7 = 1) (qp : b.factorTerm.kin.q.plus ≠ 0) (qm : b.factorTerm.kin.q.minus ≠ 0)
    (qp₁ : (vertexLeftT1 f b).factorTerm.kin.q.plus ≠ 0) (qm₁ : (vertexLeftT1 f b).factorTerm.kin.q.minus ≠ 0) :
    ∀ᵐ z : LF.Momentum, ∫ l : ℝ,
      (uvLogCoeff (GE.uvBarInput b u (Function.update (Function.update ℓ o z) u (l, x)) 0) -
        uvLogCoeff (GE.uvBarInput (vertexLeftT0 f b) u (Function.update (Function.update ℓ o z) u (l, x)) 0) -
        (uvLogCoeff (GE.uvBarInput (vertexLeftT1 f b) u (Function.update (Function.update ℓ o z) u (l, x)) 0) -
          uvLogCoeff (GE.uvBarInput (vertexLeftT01 f b) u (Function.update (Function.update ℓ o z) u (l, x)) 0))) =
        vertexLeftC f b * (vertexLeftTree f b o u (Function.update ℓ o z) -
          vertexLeftTreeHard f (vertexLeftT0 f b) o u (Function.update ℓ o z)) := by
  filter_upwards [ae_vertexLeftOuter f b hC hq7 qp qm,
    ae_vertexLeftOuter f (vertexLeftT1 f b) hC hq7 qp₁ qm₁] with z h1 h2
  have hz : (Function.update ℓ o z) o = z := Function.update_self _ _ _
  exact (vertexLeft_integral_uvLogCoeff_total f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hh hC hq2 hq4 hq5 (Function.update ℓ o z) x
    (by rw [hz]; exact h1) (by rw [hz]; exact h2)).2

end DISFact
