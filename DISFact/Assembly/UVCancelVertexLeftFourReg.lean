import DISFact.Assembly.UVCancelVertexLeftFourVal
import DISFact.Assembly.UVCancelVertexFrameFour

/-!
# [R.15a.3.p2] The region terms of `vertexLeft` as residue sums (B62 V9.2, items 2 and 3)

`T_{0} b`, `T_{0,3} b`, `T_{0} (T_{0,3} b)`: [GE.E30b] for `η > 0` and its limit `η → 0⁺`, also at `ε = 0`,
`l_reg² = 0` (`d = 4`).
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter
open scoped Topology

variable {nf : ℕ} {th : QCDTheory}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v99a]** A line momentum with two loops. -/
theorem lineMomentum_two (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) {o u : Fin Γ.g.loops}
    (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u) (L : FullLoop Γ) :
    lineMomentum R q h L =
      ⟨R.loopCoeff h o * (L o).plus + R.loopCoeff h u * (L u).plus + R.qCoeff h * q.plus,
        R.loopCoeff h o * (L o).minus + R.loopCoeff h u * (L u).minus + R.qCoeff h * q.minus,
        (R.loopCoeff h o : ℝ) • (L o).perp + (R.loopCoeff h u : ℝ) • (L u).perp +
          (R.qCoeff h : ℝ) • q.perp⟩ := by
  have hU : (Finset.univ : Finset (Fin Γ.g.loops)) = {o, u} := by
    ext j; simpa using hall j
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hU, Finset.sum_pair hne]

/-- **[R.15a.3.p2.v99b]** The line substitution of a region term, applied. -/
theorem pairRegionTerm_lsub_apply (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ)
    (h : Fin Γ.g.nH) (L : FullLoop Γ) (j : Fin Γ.g.loops) :
    ((pairRegionTerm p A t).lsub h).apply L j =
      if (Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A) ∧ j ∈ inflowLoops t.route A then
        LC.collinearProj ((t.lsub h).apply L j) else (t.lsub h).apply L j := by
  change ((if Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A then
    (hardSub t.route A).comp (t.lsub h) else t.lsub h) : MomSub Γ).apply L j = _
  by_cases hA : Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A
  · rw [if_pos hA, MomSub.apply_comp, hardSub_apply]
    simp only [hA, not_false_eq_true, and_self, true_and]
  · rw [if_neg hA, if_neg fun h => hA h.1]

/-- **[R.15a.3.p2.v99b]** The projection of a region term keeps the plus components seen by a vertex. -/
theorem pairRegionTerm_vsub_plus (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ)
    (v : Fin Γ.g.nV) (L : FullLoop Γ) (j : Fin Γ.g.loops) :
    (((pairRegionTerm p A t).vsub v).apply L j).plus = ((t.vsub v).apply L j).plus := by
  change (((if v ∈ A then t.vsub v else (hardSub t.route A).comp (t.vsub v)) : MomSub Γ).apply L j).plus = _
  by_cases hA : v ∈ A
  · rw [ite_eq_left hA]
  · rw [ite_eq_right hA, MomSub.apply_comp, hardSub_apply]
    split_ifs <;> rfl

/-- **[R.15a.3.p2.v99c]** The cut line that sees only `ℓ_o⁺` has no slope in `ℓ_u⁺`, no `l̸_T`. -/
theorem OneCut.slope_hard {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops} (h : OneCut t c o u)
    (hl : ∀ L, (t.lsub c).apply L o = ⟨(L o).plus, 0, 0⟩) :
    plusSlope t u c = 0 ∧ ltCoeff t.factorTerm (Pi.single u 1) c = 0 := by
  constructor
  · have h1 := congrArg LC.plus (hl fun k => if k = u then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩)
    have h2 : (t.lsub c o u).plus = 0 := by
      simpa [MomSub.apply, CompScale.apply, apply_ite, h.ne] using h1
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases h.all j with rfl | rfl
    · rw [h2, mul_zero]
    · rw [h.cu]; simp
  · have h' : OneCut t.factorTerm c o u := ⟨h.reps, h.ne, h.all, h.co, h.cu, h.eik, h.tgt⟩
    have hl' : ∀ L, (t.factorTerm.lsub c).apply L o = ⟨(L o).plus, 0, 0⟩ := hl
    simp only [ltCoeff, Term.propMom, h'.line, hl']
    simp

/-- **[R.15a.3.p2.v99d] The hard one-cut value [R.15a.3.p2.v92g] from the numerator over three
denominators:** the residue sum for `η > 0`, and its limit `η → 0⁺`. -/
theorem hardFrameValue_line (t : Term Γ) (c : Fin Γ.g.nH) (o u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ)
    (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) {a b : Fin 3 → ℝ} (ha : ∀ j, a j ≠ 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) {N : ℂ[X]} (hN : N.natDegree ≤ 2)
    (hG : ∀ η y : ℝ, y ≠ 0 → preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v
        (-(t.route.loopCoeff c o * (t.route.qCoeff c * t.factorTerm.kin.q.plus))) y, lsq, true⟩
          η (4 - 2 * ε) =
      N.eval (y : ℂ) / ∏ j, ((a j : ℂ) * y + b j + ((1 : ℝ) * η : ℝ) * Complex.I)) :
    (∀ η, 0 < η → hardFrameValue t c o u ℓ ε lsq v η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        LF.lineSum 1 a b
          (C (LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) * N) η) ∧
      Tendsto (hardFrameValue t c o u ℓ ε lsq v) (𝓝[>] 0)
        (𝓝 (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * LF.lineSum 1 a b
          (C (LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) * N) 0)) := by
  have hN' : (C (LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) * N).natDegree + 1
      ≤ 3 := by
    have := natDegree_C_mul_le (LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) N
    omega
  obtain ⟨l1, l2⟩ := limUnder_of_line ha hab hN' (G := fun η y =>
    (LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) *
      preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v
        (-(t.route.loopCoeff c o * (t.route.qCoeff c * t.factorTerm.kin.q.plus))) y, lsq, true⟩
          η (4 - 2 * ε)) (fun η _ => by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
      rw [hG η y hy, eval_mul, eval_C, mul_div_assoc])
  exact ⟨fun η hη => by rw [hardFrameValue, l1 η hη], l2.const_mul _⟩

end GE

/-- **[R.15a.3.p2.v99e] The hard momenta of `T_{0,3} b`, `T_{0} T_{0,3} b` on `vertexLeft`** at the shell
centre `κ = 1`, `r` the `q` coefficient of the cut line, `s = ±1` the sign of `ℓ_u` on line `2`:
`p₇ = (0, r q̂⁻, 0)`, `p₅ = (s y, r q̂⁻, 0)`, `p₄ = −s ℓ_u`, `p₂⁺ = −r q̂⁺ + s y`. -/
theorem vertexLeft_pair_moms (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7)
    (hl7 : ∀ L, (t.lsub 7).apply L o = ⟨(L o).plus, 0, 0⟩)
    (hl5 : ∀ L j, (t.lsub 5).apply L j = ⟨(L j).plus, 0, 0⟩)
    (hl4 : ∀ L, (t.lsub 4).apply L u = L u)
    (hl2 : ∀ L j, ((t.lsub 2).apply L j).plus = (L j).plus)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    let L := GE.frameLoops o u ℓ v (-(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus))) y
    let s : ℝ := t.route.loopCoeff 2 u
    t.propMom 7 L = ⟨0, t.route.qCoeff 7 * t.kin.q.minus, 0⟩ ∧
      t.propMom 5 L = ⟨-(-s * y), t.route.qCoeff 7 * t.kin.q.minus, 0⟩ ∧
      t.propMom 4 L = ⟨-s * y, -s * (ℓ u).1, -s • v⟩ ∧
      (t.propMom 2 L).plus = -(t.route.qCoeff 7 * t.kin.q.plus) - -s * y := by
  intro L s
  have hcu : t.route.loopCoeff 7 u = 0 := hC.cu
  have hto : t.route.loopCoeff 2 o = t.route.loopCoeff 7 o := by
    have := hC.tout; rw [one_mul] at this; exact this
  have hco : (t.route.loopCoeff 7 o : ℝ) * t.route.loopCoeff 7 o = 1 := by
    have : t.route.loopCoeff 7 o = 1 ∨ t.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [h] <;> norm_num
  have e5 : ∀ j, t.route.loopCoeff 5 j = t.route.loopCoeff 2 j := fun j => by
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved j) 5
    have h2 : t.route.loopCoeff 5 j = 0 * t.route.loopCoeff 7 j + 1 * t.route.loopCoeff 2 j := this
    rw [h2]; ring
  have e4 : ∀ j, t.route.loopCoeff 4 j = t.route.loopCoeff 7 j - t.route.loopCoeff 2 j := fun j => by
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved j) 4
    have h2 : t.route.loopCoeff 4 j = 1 * t.route.loopCoeff 7 j + -1 * t.route.loopCoeff 2 j := this
    rw [h2]; ring
  have e4o : t.route.loopCoeff 4 o = 0 := by rw [e4, hto, sub_self]
  have e4u : t.route.loopCoeff 4 u = -t.route.loopCoeff 2 u := by rw [e4, hcu, zero_sub]
  have Lo : (L o).plus = -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus)) := by
    simp [L, GE.frameLoops]
  have Lu : L u = ⟨y, (ℓ u).1, v⟩ := by simp [L, GE.frameLoops, hC.ne.symm]
  have hz : (t.route.loopCoeff 7 o : ℝ) * -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.kin.q.plus)) =
      -(t.route.qCoeff 7 * t.kin.q.plus) := by linear_combination -(t.route.qCoeff 7 * t.kin.q.plus) * hco
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl7, hcu, Lo, hz, GE.Kin.q_perp]
    simp
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl5, e5, hto, hq5, Lo, Lu, hz,
      GE.Kin.q_perp]
    simp [s]
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl4, e4o, e4u, hq4, Lu,
      GE.Kin.q_perp]
    simp [s]
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl2, hto, hq2, Lo, Lu, hz]
    simp [s]

/-- **[R.15a.3.p2.v99f1]** The constant of the numerator of `T_{0,3} b`, `T_{0} T_{0,3} b`, at the outer point
`ℓ_o` (loop `u` is set to `0`: the constant does not see `ℓ_u`). -/
noncomputable def vertexLeftPairConst (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (d : ℂ) : ℂ :=
  let P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))
  let ab := GE.photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i
  let Q : ℝ := t.route.qCoeff 7 * t.factorTerm.kin.q.minus
  let S : ℂ := ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
    GE.colorFactorD t.factorTerm σ *
        GE.targetFactor t σ (GE.frameLoops o u (Function.update ℓ u 0) 0 P 0) 0 *
      DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
        (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)
  vertexLeftPref f * S *
    (64 * Real.pi ^ 2 * (t.kin.charge f : ℂ) ^ 2 * Complex.I * (ab.1 * (2 - d)) * (Q : ℂ) ^ 2)

/-- **[R.15a.3.p2.v99f1]** It does not see the loop `u`. -/
theorem vertexLeftPairConst_update (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (d : ℂ)
    (x : LF.Momentum) :
    vertexLeftPairConst f t o u (Function.update ℓ u x) d = vertexLeftPairConst f t o u ℓ d := by
  simp only [vertexLeftPairConst, Function.update_idem]

/-- **[R.15a.3.p2.v99f1]** The numerator of `T_{0,3} b`, `T_{0} T_{0,3} b`: `K (s y − r q̂⁺)`. -/
noncomputable def vertexLeftPairNum (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (d : ℂ) : ℂ[X] :=
  C (vertexLeftPairConst f t o u ℓ d * ((t.route.loopCoeff 2 u : ℤ) : ℝ)) * X +
    C (vertexLeftPairConst f t o u ℓ d * (-(t.route.qCoeff 7 * t.factorTerm.kin.q.plus) : ℝ))

/-- **[R.15a.3.p2.v99f] The pre-integrand of `T_{0,3} b` and `T_{0} T_{0,3} b` in the frame:** a
polynomial in `y` over the three linear denominators, for `y ≠ 0`; in fact `K (−r q̂⁺ + s y)` with `K`
free of `y`, `η` and `v`. After B133 (A) the K-marked end `9` reads the momentum of vertex `4`; only its
plus component enters, which the projection keeps (`hv4`). -/
theorem vertexLeft_preIntegrandD_pair_line_vtx (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none) (hlp : t.leadingPower = true)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h4 : t.gnum 4 ≠ .kGluon)
    (h9 : t.gnum 9 = .kGluon) (hv : t.vsub 0 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7)
    (hl7 : ∀ L, (t.lsub 7).apply L o = ⟨(L o).plus, 0, 0⟩)
    (hl5 : ∀ L j, (t.lsub 5).apply L j = ⟨(L j).plus, 0, 0⟩)
    (hl4 : ∀ L, (t.lsub 4).apply L u = L u)
    (hl2 : ∀ L j, ((t.lsub 2).apply L j).plus = (L j).plus)
    (hv4 : ∀ L, ((t.vsub 4).apply L u).plus = (L u).plus)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (lsq : ℝ) (d : ℂ) :
    let P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))
    ∀ (v : EuclideanSpace ℝ (Fin 2)) (η y : ℝ), y ≠ 0 →
      GE.preIntegrandD t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η d =
        (vertexLeftPairNum f t o u ℓ d).eval (y : ℂ) / ∏ j, ((GE.lineA t.factorTerm o u ℓ v P (vertexLeftLines j) : ℂ) * y +
          GE.lineB t.factorTerm o u ℓ v P lsq (vertexLeftLines j) +
            ((1 : ℝ) * η : ℝ) * Complex.I) := by
  intro P v η y hy
  set s : ℝ := ((t.route.loopCoeff 2 u : ℤ) : ℝ) with hs
  have hs0 : s ≠ 0 := by
    have : t.route.loopCoeff 2 u = 1 ∨ t.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> rw [hs, h] <;> norm_num
  have hF : ∀ x, (CtGraphs.vertexLeftQFrame false f).β x = 0 → t.route.loopCoeff x u = 0 := by
    intro x hx
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved u) x
    simpa [hC.cu, hx] using this
  have hm := vertexLeft_pair_moms f t.factorTerm hC hq2 hq4 hq5 hl7 hl5 hl4 hl2 ℓ v
  have hP : t.factorTerm.kin.projectorP = ⟨t.kin.T.Pplus, 0, 0⟩ := by
    simp [GE.Kin.projectorP, GE.Term.factorTerm, hlp]
  have hlt : ∀ h, (∀ L j, ((t.lsub h).apply L j).perp = 0) →
      GE.ltCoeff t.factorTerm (Pi.single u 1) h = 0 := by
    intro h hh
    have hh' : ∀ L j, ((t.factorTerm.lsub h).apply L j).perp = 0 := hh
    simp only [GE.ltCoeff, GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hh']
    simp
  have h5' := hlt 5 fun L j => by rw [hl5]
  have h7' := (GE.OneCut.slope_hard (vertexLeftQ_oneCut false f t hC) hl7).2
  let ab := GE.photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i
  let Q : ℝ := t.route.qCoeff 7 * t.factorTerm.kin.q.minus
  let kp : ℝ := -(t.route.qCoeff 7 * t.factorTerm.kin.q.plus)
  let S : ℂ := ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
    GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u (Function.update ℓ u 0) 0 P 0) 0 *
      DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
        (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)
  let K : ℂ := vertexLeftPref f * S *
    (64 * Real.pi ^ 2 * (t.kin.charge f : ℂ) ^ 2 * Complex.I * (ab.1 * (2 - d)) * (Q : ℂ) ^ 2)
  change _ = (C (K * s) * X + C (K * kp) : ℂ[X]).eval (y : ℂ) / _
  obtain ⟨m7, m5, m4, m2⟩ := hm y
  have e4o : t.route.loopCoeff 4 o = 0 := by
    have h1 : t.route.loopCoeff 4 o = 1 * t.route.loopCoeff 7 o + -1 * t.route.loopCoeff 2 o :=
      (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved o) 4
    have h2 : t.route.loopCoeff 2 o = t.route.loopCoeff 7 o := by
      have := hC.tout; rw [one_mul] at this; exact this
    rw [h1, h2]; ring
  have hK : (GE.lcNeg (t.factorTerm.vertexMom 9 (GE.frameLoops o u ℓ v P y))).plus = -s * y := by
    have h1 : t.factorTerm.vertexMom 9 (GE.frameLoops o u ℓ v P y) = GE.lcNeg (GE.lineMomentum t.route t.factorTerm.kin.q 4
        ((t.vsub 4).apply (GE.frameLoops o u ℓ v P y))) := GE.lineMomentum_rev t.route t.factorTerm.kin.q 4 _
    have h2 : (t.factorTerm.propMom 4 (GE.frameLoops o u ℓ v P y)).plus = -s * y :=
      congrArg LC.plus m4
    have h3 : t.factorTerm.propMom 4 (GE.frameLoops o u ℓ v P y) = GE.lineMomentum t.route t.factorTerm.kin.q 4
        ((t.lsub 4).apply (GE.frameLoops o u ℓ v P y)) := rfl
    rw [h3, GE.lineMomentum_two _ _ _ hC.ne hC.all] at h2
    rw [h1, GE.lineMomentum_two _ _ _ hC.ne hC.all]
    simp only [GE.lcNeg, neg_neg, hv4, hl4, e4o, Int.cast_zero, zero_mul] at h2 ⊢
    exact h2
  obtain ⟨K, hKe⟩ : ∃ K : LC, t.factorTerm.vertexMom 9 (GE.frameLoops o u ℓ v P y) = GE.lcNeg K :=
    ⟨GE.lcNeg (t.factorTerm.vertexMom 9 (GE.frameLoops o u ℓ v P y)), by simp [GE.lcNeg]⟩
  obtain ⟨y', l', w'⟩ := K
  obtain rfl : y' = -s * y := by rw [hKe] at hK; simpa [GE.lcNeg] using hK
  have hg := GE.gluonTermsD_kGluon_pair_vtx t.factorTerm
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η 4 rfl h4 h9 ⟨-s * y, l', w'⟩ hKe
  have hS1 := vertexLeftS1_line_vtx f t.factorTerm
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η d ab (l := l') (w := w')
    (mul_ne_zero (neg_ne_zero.mpr hs0) hy) m7 m5 m2 hP
  have hpre := vertexLeft_preIntegrandD_pair_lin f t hp hpdf
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η d _ _ _ hins hres h5' h7' hg
  have hT := fun σ => vertexLeft_targetFactor_frame f t hv (hF 0 rfl) (hF 1 rfl) hC.all
    (ℓ := ℓ) (ℓ' := Function.update ℓ u 0) (by rw [Function.update_of_ne hC.ne]) v P y σ
  rw [hpre]
  have hside : (CtGraphs.vertexLeft f).side ((CtGraphs.vertexLeft f).g.vtx 4) = true := rfl
  rw [hside, hS1]
  have hsum : ∀ A : ℂ, ∑ σ ∈ Finset.univ.filter
      (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
      GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u ℓ v P y) 0 *
        (A * DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
          (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) = S * A := by
    intro A
    simp only [S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hT]; ring
  rw [hsum]
  simp only [GE.feynmanDenom_frameLoops t.factorTerm _ hC.ne hC.all, Fin.prod_univ_three,
    vertexLeftLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X]
  simp only [show t.factorTerm.kin.charge = t.kin.charge from rfl,
    show t.factorTerm.route = t.route from rfl, K, Q, kp]
  push_cast
  ring

/-- **[R.15a.3.p2.v99g] The value form of a region term on `vertexLeft`** (V9.2, items 2 and 3): outside the
set where a slope of the lines `4`, `5`, `2` vanishes or two poles meet, [GE.E30b] is the residue sum
[R.15a.3.p2.v93b] of a numerator of degree at most two, continuous in `v`, for `η > 0`. -/
def VertexLeftLineValue (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ)
    (lsq : ℝ) (N : EuclideanSpace ℝ (Fin 2) → ℂ[X]) : Prop :=
  let P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))
  LF.LineForm 1 (GE.uvBarPoint t u ℓ ε lsq)
    (fun j => GE.lineA t.factorTerm o u ℓ 0 P (vertexLeftLines j))
    (fun v j => GE.lineB t.factorTerm o u ℓ v P lsq (vertexLeftLines j)) N

/-- **[R.15a.3.p2.v99g]** The prefactor and the cut factor of a region term on `vertexLeft`. -/
noncomputable def vertexLeftHardFactor (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
    (LF.cutFactor (t.route.qCoeff 7 * t.factorTerm.kin.q.minus) : ℂ)

/-- **[R.15a.3.p2.v99g]** From the hard one-cut value and the numerator over the denominators. -/
theorem vertexLeftLineValue_of (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ) (lsq : ℝ)
    (hU : ∀ v η, GE.uvBarPoint t u ℓ ε lsq v η = GE.hardFrameValue t (7 : Fin 12) o u ℓ ε lsq v η)
    {N : EuclideanSpace ℝ (Fin 2) → ℂ[X]} (hd : ∀ v, (N v).natDegree ≤ 2)
    (hc : ∀ y : ℝ, Continuous fun v => (N v).eval (y : ℂ))
    (hE : let P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))
      ∀ v (η y : ℝ), y ≠ 0 →
        GE.preIntegrandD t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η (4 - 2 * ε) =
          (N v).eval (y : ℂ) / ∏ j, ((GE.lineA t.factorTerm o u ℓ v P (vertexLeftLines j) : ℂ) * y +
            GE.lineB t.factorTerm o u ℓ v P lsq (vertexLeftLines j) +
              ((1 : ℝ) * η : ℝ) * Complex.I)) :
    VertexLeftLineValue f t o u ℓ ε lsq (fun v => C (vertexLeftHardFactor f t) * N v) := by
  refine ⟨fun v => (natDegree_C_mul_le _ _).trans (hd v), fun y => ?_, fun ha v hab η hη => ?_⟩
  · simp only [eval_mul, eval_C]
    exact (hc y).const_mul _
  have hA := fun j => GE.lineA_frame t.factorTerm hne hall ℓ v
    (-(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))) (vertexLeftLines j)
  have h1 := (GE.hardFrameValue_line t (7 : Fin 12) o u ℓ ε lsq v ha hab (hd v)
    fun η y hy => (hE v η y hy).trans (by simp only [hA])).1 η hη
  rw [hU, h1, LF.lineSum_C_mul, LF.lineSum_C_mul, vertexLeftHardFactor, mul_assoc]

/-- **[R.15a.3.p2.v99h] Inflow loops at a shell centre of `vertexLeft`:** `{0}` sees `ℓ_o` only, `{0, 3}`
sees both loops. -/
theorem vertexLeft_inflow (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f)) {κ : ℤ}
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) R κ o u) :
    o ∈ inflowLoops R {0} ∧ u ∉ inflowLoops R {0} ∧ ∀ j, j ∈ inflowLoops R {0, 3} := by
  have hF := fun x j => (CtGraphs.vertexLeftQFrame false f).eq _ (R.conserved j) x
  have hcu : R.loopCoeff 7 u = 0 := hC.cu
  have hco : R.loopCoeff 7 o ≠ 0 := by
    have : R.loopCoeff 7 o = 1 ∨ R.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [h] <;> decide
  have htu : R.loopCoeff 2 u ≠ 0 := by
    have : R.loopCoeff 2 u = 1 ∨ R.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> rw [h] <;> decide
  have e10 : ∀ j, R.loopCoeff 10 j = R.loopCoeff 7 j := fun j => by
    have h : R.loopCoeff 10 j = 1 * R.loopCoeff 7 j + 0 * R.loopCoeff 2 j := hF 10 j
    rw [h]; ring
  have e3 : ∀ j, R.loopCoeff 3 j = -R.loopCoeff 7 j := fun j => by
    have h : R.loopCoeff 3 j = -1 * R.loopCoeff 7 j + 0 * R.loopCoeff 2 j := hF 3 j
    rw [h]; ring
  have e9 : ∀ j, R.loopCoeff 9 j = -1 * R.loopCoeff 7 j + 1 * R.loopCoeff 2 j := fun j => hF 9 j
  obtain ⟨-, h0⟩ := vertexLeftQ_cut_outside false f {0} (Or.inl rfl)
  obtain ⟨-, h1⟩ := vertexLeftQ_cut_outside false f {0, 3} (Or.inr rfl)
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨10, h0, by rw [e10]; exact hco⟩
  · simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_not]
    intro h hh
    have : h = 3 ∨ h = 10 := by
      revert hh
      fin_cases h <;> simp [hardAttach]
    rcases this with rfl | rfl
    · rw [e3, hcu, neg_zero]
    · rw [e10, hcu]
  · simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hC.all j with rfl | rfl
    · exact ⟨10, h1, by rw [e10]; exact hco⟩
    · exact ⟨9, by simp [hardAttach], by rw [e9, hcu, mul_zero, zero_add, one_mul]; exact htu⟩

/-- **[R.15a.3.p2.v99i] The marks of the region terms** on `vertexLeft`: `T_{0}` leaves the gluon marks,
`T_{0,3}` marks the end `9`; both leave the target vertex. -/
theorem vertexLeft_region_marks (f : Fin th.nf) (p : GE.PairProj (CtGraphs.vertexLeft f))
    (t : GE.Term (CtGraphs.vertexLeft f)) :
    (GE.pairRegionTerm p {0} t).gnum = t.gnum ∧
      (GE.pairRegionTerm p {0, 3} t).gnum 4 = t.gnum 4 ∧
      (GE.pairRegionTerm p {0, 3} t).gnum 9 = .kGluon ∧
      (GE.pairRegionTerm p {0} t).vsub 0 = t.vsub 0 ∧
      (GE.pairRegionTerm p {0, 3} t).vsub 0 = t.vsub 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext h
    fin_cases h <;>
      simp (config := {decide := true}) [GE.pairRegionTerm, addPair, kGluonsExcept, hardAttach,
        onShellHard, momProj]
  all_goals
    simp (config := {decide := true}) [GE.pairRegionTerm, addPair, kGluonsExcept, hardAttach,
      onShellHard, momProj]

/-- **[R.15a.3.p2.v99j]** Two collinear projections, the inner one present. -/
theorem collinearProj_ite (c d : Prop) [Decidable c] [Decidable d] (hd : d) (x : LC) :
    (if c then LC.collinearProj (if d then LC.collinearProj x else x)
      else if d then LC.collinearProj x else x) = ⟨x.plus, 0, 0⟩ := by
  rw [if_pos hd]
  split_ifs <;> rfl

/-- **[R.15a.3.p2.v99j]** Collinear projections keep the plus component. -/
theorem collinearProj_ite_plus (c d : Prop) [Decidable c] [Decidable d] (x : LC) :
    (if c then LC.collinearProj (if d then LC.collinearProj x else x)
      else if d then LC.collinearProj x else x).plus = x.plus := by
  split_ifs <;> rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v99] V9.2, items 2 and 3 for the three region terms on `vertexLeft`:** for the unprojected
term `b` (no substitutions, Feynman gluon at `ξ = 1`) at the shell centre `κ = 1`, `T_{0} b`, `T_{0,3} b` and
`T_{0} (T_{0,3} b)` have the value form [R.15a.3.p2.v99g]. For `T_{0} b` with `ε ≠ 0` or `l_reg² = 0`; so
`ε = 0`, `l_reg² = 0`, the point that enters `A₀`, is included. -/
theorem vertexLeft_uvBarPoint_regions_line (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (lsq : ℝ) (ε : ℂ) :
    let T₀ := GE.pairRegionTerm (.quark 0 1) {0} b
    let T₁ := GE.pairRegionTerm (.quark 2 1) {0, 3} b
    let T₀₁ := GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)
    (ε ≠ 0 ∨ lsq = 0 → ∃ N, VertexLeftLineValue f T₀ o u ℓ ε lsq N ∧ ∀ v (y : ℝ), (N v).eval (y : ℂ) = vertexLeftHardFactor f T₀ *
        (vertexLeftKappa f T₀.factorTerm * vertexLeftTrace f T₀ o u ℓ
          (-(T₀.route.loopCoeff 7 o * (T₀.route.qCoeff 7 * T₀.factorTerm.kin.q.plus)))
          (vertexLeftNumMat f T₀.factorTerm ⟨Pi.single u 1, GE.frameLoops o u ℓ v
            (-(T₀.route.loopCoeff 7 o * (T₀.route.qCoeff 7 * T₀.factorTerm.kin.q.plus))) y, lsq, true⟩ (4 - 2 * ε)))) ∧
      VertexLeftLineValue f T₁ o u ℓ ε lsq
        (fun _ => C (vertexLeftHardFactor f T₁) * vertexLeftPairNum f T₁ o u ℓ (4 - 2 * ε)) ∧
      VertexLeftLineValue f T₀₁ o u ℓ ε lsq
        (fun _ => C (vertexLeftHardFactor f T₀₁) * vertexLeftPairNum f T₀₁ o u ℓ (4 - 2 * ε)) := by
  intro T₀ T₁ T₀₁
  have hdeg : ∀ (t : GE.Term (CtGraphs.vertexLeft f)) d, (vertexLeftPairNum f t o u ℓ d).natDegree ≤ 2 :=
    fun t d => natDegree_linear_le.trans (by norm_num)
  obtain ⟨io, iu, ia⟩ := vertexLeft_inflow f b.route hC
  have hU := fun v η => vertexLeftQ_uvBarPoint_regions false f (hl _) hC ℓ ε lsq v η
  have hid : ∀ h L, (b.lsub h).apply L = L := fun h L => by rw [hl, GE.MomSub.id_apply]
  have hF : ∀ x, (CtGraphs.vertexLeftQFrame false f).β x = 0 → b.route.loopCoeff x u = 0 := by
    intro x hx
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (b.route.conserved u) x
    simpa [hC.cu, hx] using this
  obtain ⟨g0, -, -, v0, -⟩ := vertexLeft_region_marks f (.quark 0 1) b
  obtain ⟨-, g4, g9, -, v1⟩ := vertexLeft_region_marks f (.quark 2 1) b
  obtain ⟨g0', -, -, v0', -⟩ := vertexLeft_region_marks f (.quark 0 1)
    (GE.pairRegionTerm (.quark 2 1) {0, 3} b)
  have a1 : ∀ (h : Fin 12) L j, ((GE.pairRegionTerm (.quark 2 1) {0, 3} b).lsub h).apply L j =
      if (h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 11) then LC.collinearProj (L j) else L j := by
    intro h L j
    rw [GE.pairRegionTerm_lsub_apply, hid]
    simp only [ia j, and_true]
    refine if_congr ?_ rfl rfl
    fin_cases h <;> simp
  have a2 : ∀ (h : Fin 12) L j, ((GE.pairRegionTerm (.quark 0 1) {0}
      (GE.pairRegionTerm (.quark 2 1) {0, 3} b)).lsub h).apply L j =
      if ((CtGraphs.vertexLeft f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0} : Finset (Fin 5))) ∧
          j ∈ inflowLoops b.route {0} then
        LC.collinearProj (if (h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 11) then LC.collinearProj (L j) else L j)
      else if (h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 11) then LC.collinearProj (L j) else L j := by
    intro h L j
    rw [GE.pairRegionTerm_lsub_apply, a1]
    rfl
  refine ⟨fun hε => ?_, ?_, ?_⟩
  · have hsl := GE.OneCut.slope_hard
      ((vertexLeftQ_oneCut false f b hC).region (.quark 0 1) {0}) (fun L => by
        rw [GE.pairRegionTerm_lsub_apply, hid,
          if_pos ⟨(vertexLeftQ_cut_outside false f {0} (Or.inl rfl)).1, io⟩]
        rfl)
    obtain ⟨N, hN, hcN, hn, hE⟩ := vertexLeft_preIntegrandD_target_line f
      (GE.pairRegionTerm (.quark 0 1) {0} b) (by simp [addPair, kGluonsExcept, onShellHard, momProj, hp])
      hpdf hins hres (by rw [g0, h4]) (by rw [g0, h9]) hξ (by rw [v0, hv]) hC.ne hC.all
      (hF 0 rfl) (hF 1 rfl) hsl.1 hsl.2 ℓ
      (-(b.route.loopCoeff 7 o * (b.route.qCoeff 7 *
        (GE.pairRegionTerm (.quark 0 1) {0} b).factorTerm.kin.q.plus))) lsq (4 - 2 * ε)
      (hε.imp_left fun h0 h => h0 (by linear_combination (-1 / 2 : ℂ) * h))
    exact ⟨_, vertexLeftLineValue_of f _ hC.ne hC.all ℓ ε lsq (fun v η => (hU v η).1) hN hcN
      fun v η y _ => hE v η y, fun v y => by rw [eval_mul, eval_C, hn]; rfl⟩
  · refine vertexLeftLineValue_of f _ hC.ne hC.all ℓ ε lsq (fun v η => (hU v η).2.1)
      (fun _ => hdeg _ _) (fun _ => continuous_const) ?_
    exact vertexLeft_preIntegrandD_pair_line_vtx f (GE.pairRegionTerm (.quark 2 1) {0, 3} b)
      (by simp [addPair, kGluonsExcept, onShellHard, momProj, hp]) hpdf rfl hins hres
      (by rw [g4, h4]; simp) g9 (by rw [v1, hv]) hC hq2 hq4 hq5
      (fun L => by rw [a1]; rfl) (fun L j => by rw [a1]; rfl) (fun L => by rw [a1]; rfl)
      (fun L j => by rw [a1]; rfl)
      (fun L => by rw [GE.pairRegionTerm_vsub_plus, hv4, GE.MomSub.id_apply]) ℓ lsq (4 - 2 * ε)
  · refine vertexLeftLineValue_of f _ hC.ne hC.all ℓ ε lsq (fun v η => (hU v η).2.2)
      (fun _ => hdeg _ _) (fun _ => continuous_const) ?_
    exact vertexLeft_preIntegrandD_pair_line_vtx f
      (GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b))
      (by
        have h1 : (GE.pairRegionTerm (.quark 2 1) {0, 3} b).pairProj = [.quark 2 1] := addPair_of_nil _ hp
        exact (addPair_of_not_disjoint _ ((overlapsPair_of_single _ h1).trans rfl)).trans h1) hpdf rfl hins hres
      (by rw [g0', g4, h4]; simp) (by rw [g0', g9]) (v0'.trans (v1.trans hv)) hC hq2 hq4 hq5
      (fun L => (a2 7 L o).trans (collinearProj_ite _ _ (by simp) _))
      (fun L j => (a2 5 L j).trans (collinearProj_ite _ _ (by simp) _))
      (fun L => by rw [a2, if_neg fun h => iu h.2]; rfl)
      (fun L j => (congrArg LC.plus (a2 2 L j)).trans (collinearProj_ite_plus _ _ _))
      (fun L => by rw [GE.pairRegionTerm_vsub_plus, GE.pairRegionTerm_vsub_plus, hv4, GE.MomSub.id_apply]) ℓ lsq
      (4 - 2 * ε)

end DISFact
