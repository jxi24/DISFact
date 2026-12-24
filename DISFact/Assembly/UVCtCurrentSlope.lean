import DISFact.Assembly.UVCtCurrentRelabel
import DISFact.Assembly.UVCatEarsN1Entry

/-!
# [R.15a.3.p2.v127]–[R.15a.3.p2.v129] The `ε`-dependence of the Born handbags

Rung V10 of [R.15a.3.p2] at `k = 2`. In the handbag the metric part of the photon projector [GE.E23b] gives `v̸` (`F1`)
or `r v̸` (`F2`, `r = P·q/P̃²`) for every `d`; only the `P^μ P^ν` part depends on `d`, through `1/(d − 2)`. Its
coefficient at `d = 4` is the combination `r⁻¹ F2 − F1` of the two structure functions, so the slope at `ε = 0` is
`½ (r⁻¹ F2 − F1)`, times `1` (`F1`) or `r` (`F2`). The projected handbag has no `ε`-dependence ([P4.h7.h62]).
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.p2.v127a]** `1/(d − 2) − 1/2` at `d = 4 − 2ε`. -/
noncomputable def epsSlope (ε : ℂ) : ℂ := 1 / ((4 - 2 * ε) - 2) - 1 / 2

/-- **[R.15a.3.p2.v127b]** [R.15a.3.p2.v127a] vanishes at `ε = 0`. -/
theorem epsSlope_zero : epsSlope 0 = 0 := by norm_num [epsSlope]

/-- **[R.15a.3.p2.v127c]** [R.15a.3.p2.v127a] has slope `1/2` at `ε = 0`. -/
theorem hasDerivAt_epsSlope : HasDerivAt epsSlope (1 / 2) 0 := by
  have h1 : HasDerivAt (fun ε : ℂ => (4 - 2 * ε) - 2) (-2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 4).sub_const 2
  have h := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).div h1 (by norm_num)).sub_const (1 / 2)
  have e : ((0 : ℂ) * ((4 - 2 * 0) - 2) - 1 * (-2)) / ((4 - 2 * 0) - 2) ^ 2 = 1 / 2 := by norm_num
  rw [e] at h
  exact h

/-- **[R.15a.3.p2.v127d]** Weight of the slope: `1` for `F1`, `r` for `F2`. -/
def slopeWeight (i : StructFn) (r : ℂ) : ℂ :=
  match i with
  | .F1 => 1
  | .F2 => r

/-- **[R.15a.3.p2.v127] The Born matrix at `d` from its values at `4`** ([R.15a.3.p2j.h47]), for `r ≠ 0`. -/
theorem handbagMat_eq_four (k : Kin nf) (i : StructFn) (hr : f2Ratio k ≠ 0) {d : ℂ} (hd : d ≠ 2) (v : LC) :
    handbagMat { k with i := i } d v = handbagMat { k with i := i } 4 v +
      ((1 / (d - 2) - 1 / 2) * slopeWeight i (f2Ratio k)) •
        ((f2Ratio k)⁻¹ • handbagMat { k with i := .F2 } 4 v - handbagMat { k with i := .F1 } 4 v) := by
  have hP : ∀ j, ({ k with i := j } : Kin nf).projectorP = k.projectorP := fun _ => rfl
  have hq : ∀ j, ({ k with i := j } : Kin nf).q = k.q := fun _ => rfl
  have hd' : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  unfold f2Ratio at hr ⊢
  cases i <;>
  · simp only [handbagMat, photonChainMat, photonSplit, hP, hq, slopeWeight]
    generalize (LC.dot k.projectorP k.projectorP : ℂ) + (LC.dot k.projectorP k.q : ℂ) ^ 2 / (k.Q : ℂ) ^ 2 = S at hr ⊢
    generalize (LC.dot k.projectorP k.q : ℂ) = p at hr ⊢
    have hS : S ≠ 0 := fun h => hr (by simp [h])
    have hp : p ≠ 0 := fun h => hr (by simp [h])
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    generalize DiracModel4.γ (cvec v) a b = A
    generalize (DiracModel4.γ (cvec k.projectorP) * DiracModel4.γ (cvec v) * DiracModel4.γ (cvec k.projectorP)) a b = B
    field_simp
    ring

/-- **[R.15a.3.p2.v128a]** The quark integrand [R.15a.3.p2j.h110] at `d` from its values at `4`. -/
theorem ctCurrentVal_eq_four (k : Kin nf) (f : Fin nf) (i : StructFn) (hr : f2Ratio k ≠ 0) {d : ℂ} (hd : d ≠ 2)
    (p : LF.Momentum) :
    ctCurrentVal { k with i := i } f d p = ctCurrentVal { k with i := i } f 4 p +
      ((1 / (d - 2) - 1 / 2) * slopeWeight i (f2Ratio k)) *
        ((f2Ratio k)⁻¹ * ctCurrentVal { k with i := .F2 } f 4 p - ctCurrentVal { k with i := .F1 } f 4 p) := by
  have hq : ∀ j, ({ k with i := j } : Kin nf).q = k.q := fun _ => rfl
  simp only [ctCurrentVal, handbagAmp, hq]
  rw [handbagMat_eq_four k i hr hd]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **[R.15a.3.p2.v128b]** The antiquark integrand [R.15a.3.p2m.h96] at `d` from its values at `4`. -/
theorem antiCtCurrentVal_eq_four (k : Kin nf) (f : Fin nf) (i : StructFn) (hr : f2Ratio k ≠ 0) {d : ℂ} (hd : d ≠ 2)
    (p : LF.Momentum) :
    antiCtCurrentVal { k with i := i } f d p = antiCtCurrentVal { k with i := i } f 4 p +
      ((1 / (d - 2) - 1 / 2) * slopeWeight i (f2Ratio k)) *
        ((f2Ratio k)⁻¹ * antiCtCurrentVal { k with i := .F2 } f 4 p - antiCtCurrentVal { k with i := .F1 } f 4 p) := by
  have hq : ∀ j, ({ k with i := j } : Kin nf).q = k.q := fun _ => rfl
  simp only [antiCtCurrentVal, antiHandbagAmp, hq]
  rw [handbagMat_eq_four k i hr hd]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **[R.15a.3.p2.v128c]** Integration of a relation as in [R.15a.3.p2.v128a]. -/
theorem integral_of_eq_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {g g0 g1 g2 : α → ℂ} (c r : ℂ)
    (h0 : Integrable g0 μ) (h1 : Integrable g1 μ) (h2 : Integrable g2 μ)
    (h : ∀ p, g p = g0 p + c * (r * g2 p - g1 p)) :
    ∫ p, g p ∂μ = (∫ p, g0 p ∂μ) + c * (r * (∫ p, g2 p ∂μ) - ∫ p, g1 p ∂μ) := by
  simp only [h]
  have hi : Integrable (fun p => r * g2 p - g1 p) μ := (h2.const_mul r).sub h1
  rw [integral_add h0 (hi.const_mul c), integral_const_mul, integral_sub (h2.const_mul r) h1,
    integral_const_mul]

/-- **[R.15a.3.p2.v128d]** The inverse projector ratio on DIS kinematics: `r⁻¹ = (1 + 4x²m²/Q²)/(2x)`. -/
theorem inv_f2Ratio_disKin {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    {x Q : ℝ} (hx : 0 < x) (hQ : Q ≠ 0) (μ : ℝ) :
    (f2Ratio (disKin th ct T i x Q μ))⁻¹ = (((1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) / (2 * x) : ℝ) : ℂ) := by
  have hP := T.Pplus_pos.ne'
  have h1 : LC.dot (disKin th ct T i x Q μ).projectorP (disKin th ct T i x Q μ).q = Q ^ 2 / (2 * x) :=
    dot_P_photonMom T hx hQ
  have h2 : LC.dot (disKin th ct T i x Q μ).projectorP (disKin th ct T i x Q μ).projectorP = T.m ^ 2 := by
    change LC.dot T.P T.P = _
    simp only [LC.dot, TargetSubgraph.P, inner_zero_left, sub_zero]
    field_simp
    ring
  rw [f2Ratio, h1, h2]
  change (((Q ^ 2 / (2 * x) : ℝ) : ℂ) / (((T.m ^ 2 : ℝ) : ℂ) + ((Q ^ 2 / (2 * x) : ℝ) : ℂ) ^ 2 / (Q : ℂ) ^ 2))⁻¹ = _
  rw [show ((Q ^ 2 / (2 * x) : ℝ) : ℂ) / (((T.m ^ 2 : ℝ) : ℂ) + ((Q ^ 2 / (2 * x) : ℝ) : ℂ) ^ 2 / (Q : ℂ) ^ 2) =
    ((Q ^ 2 / (2 * x) / (T.m ^ 2 + (Q ^ 2 / (2 * x)) ^ 2 / Q ^ 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv]
  congr 1
  have hxn := hx.ne'
  field_simp
  ring

/-- **[R.15a.3.p2.v128e]** The projector ratio does not vanish on DIS kinematics. -/
theorem f2Ratio_disKin_ne_zero {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    {x Q : ℝ} (hx : 0 < x) (hQ : Q ≠ 0) (μ : ℝ) : f2Ratio (disKin th ct T i x Q μ) ≠ 0 := by
  intro h
  have h1 := inv_f2Ratio_disKin ct T i hx hQ μ
  have h2 : 0 < (1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) / (2 * x) := by positivity
  rw [h, inv_zero] at h1
  exact h2.ne (Complex.ofReal_injective (by rw [← h1, Complex.ofReal_zero]))

section Values

variable {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
  (i : StructFn) (x Q μr : ℝ)

/-- **[R.15a.3.p2.v129a]** Bare Born value of flavour `f`, quark plus antiquark handbag. -/
noncomputable def bornSum (ε : ℂ) : ℂ :=
  evalD D (disExpr th ct T (handbag f) i x Q μr) ε + evalD D (disExpr th ct T (antiHandbagB f) i x Q μr) ε

/-- **[R.15a.3.p2.v129b]** Region term `T_{0}` of [R.15a.3.p2.v129a]. -/
noncomputable def bornSumT (ε : ℂ) : ℂ :=
  evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (handbag f) i x Q μr)) ε +
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (antiHandbagB f) i x Q μr)) ε

/-- **[R.15a.3.p2.v129c]** The combination `r⁻¹ F2 − F1` of the bare Born values at `ε = 0`; twice the slope of the
`F1` value. On paper `∝ ∫ tr(T·P̸p̸P̸)/P̃²` (B62, V9–V11). -/
noncomputable def bornRest : ℂ :=
  (f2Ratio (disKin th ct T .F1 x Q μr))⁻¹ * bornSum D ct T f .F2 x Q μr 0 - bornSum D ct T f .F1 x Q μr 0

variable {x Q}

/-- **[R.15a.3.p2.v129] The bare Born value at `ε`** from its values at `ε = 0`. -/
theorem bornSum_eq (hT : T.CollinearScaling) (hx : 0 < x) (hQ : Q ≠ 0) {ε : ℂ} (hε : ε ≠ 1) :
    bornSum D ct T f i x Q μr ε = bornSum D ct T f i x Q μr 0 +
      epsSlope ε * slopeWeight i (f2Ratio (disKin th ct T .F1 x Q μr)) * bornRest D ct T f x Q μr := by
  have hr := f2Ratio_disKin_ne_zero ct T .F1 hx hQ μr
  have hd : (4 - 2 * ε : ℂ) ≠ 2 := fun h => hε (by linear_combination (-1 / 2 : ℂ) * h)
  have hA : ∀ j, (disKin th ct T j x Q μr).q.plus < 0 := fun j => disKin_q_plus_neg ct T j Q μr hx
  have hp : ∀ j, (disKin th ct T j x Q μr).q.perp = 0 := fun j => by simp [disKin, Kin.q, photonMom]
  have hq := fun j => integrable_ctCurrentVal (disKin th ct T j x Q μr) hT f 4 (hA j) (hp j)
  have ha := fun j => integrable_antiCtCurrentVal (disKin th ct T j x Q μr) hT f 4 (hA j) (hp j)
  have e1 := integral_of_eq_four _ _ (hq i) (hq .F1) (hq .F2)
    (fun p => ctCurrentVal_eq_four (disKin th ct T .F1 x Q μr) f i hr hd p)
  have e2 := integral_of_eq_four _ _ (ha i) (ha .F1) (ha .F2)
    (fun p => antiCtCurrentVal_eq_four (disKin th ct T .F1 x Q μr) f i hr hd p)
  have h4 : (4 - 2 * 0 : ℂ) = 4 := by norm_num
  simp only [bornRest, bornSum, (evalD_handbag_eq D ct T f _ x Q μr _).1,
    (evalD_antiHandbagB_eq D ct T f _ x Q μr _).1, h4]
  have e1' : (∫ p, ctCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) = _ := e1
  have e2' : (∫ p, antiCtCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) = _ := e2
  rw [e1', e2', epsSlope]
  ring

/-- **[R.15a.3.p2.v129d]** Value at `ε ≠ 1` of [R.15a.3.p2.v129b]: free of `ε` and of `Q`, `F2 = 2x F1`. -/
noncomputable def bornTreeT (T : TargetSubgraph th.nf) (f : Fin th.nf) (x : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))) * ((th.charge f : ℂ) ^ 2 * (1 / 2)) *
    ((∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ, T.treeQuarkDensity f ⟨x * T.Pplus, m, kT⟩) +
      ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ, T.treeAntiquarkDensity f ⟨x * T.Pplus, m, kT⟩)

/-- **[R.15a.3.p2.v129e]** [R.15a.3.p2.v129b] in closed form ([P4.h7.h62], [P4.h7.h63]). -/
theorem bornSumT_eq (hT : T.CollinearScaling) (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) {ε : ℂ} (hε : ε ≠ 1) :
    bornSumT D ct T f i x Q μr ε = slopeWeight i (2 * x) * bornTreeT T f x := by
  have hd : (4 - 2 * ε : ℂ) ≠ 2 := fun h => hε (by linear_combination (-1 / 2 : ℂ) * h)
  obtain ⟨R, hR, -⟩ := routing_bornHandbag f
  obtain ⟨S, hS, -⟩ := routing_bornAntiHandbag f
  have c1 : FR.couplingFactor μr ε (handbag f).g.gPower = 1 := by
    simp [FR.couplingFactor, FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have c2 : FR.couplingFactor μr ε (antiHandbagB f).g.gPower = 1 := by
    simp [FR.couplingFactor, FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  rw [bornSumT, evalD_target_bornHandbag_explicit D ct T hT f i μr ε hx hx1 hQ hd hR,
    evalD_target_bornAntiHandbag_explicit D ct T hT f i μr ε hx hx1 hQ hd hS, c1, c2, bornTreeT]
  cases i
  · simp only [StructFn.weight, slopeWeight, ite_true]
    push_cast
    ring
  · simp only [StructFn.weight, slopeWeight, reduceCtorEq, ite_false]
    ring

/-- **[R.15a.3.p2.v129f]** The rest [R.15a.3.p2.v129c] through the subtracted Born values and `4x²m²/Q²` times the
projected one. -/
theorem bornRest_eq (hT : T.CollinearScaling) (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) :
    bornRest D ct T f x Q μr =
      (((1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) / (2 * x) : ℝ) : ℂ) *
          (bornSum D ct T f .F2 x Q μr 0 - bornSumT D ct T f .F2 x Q μr 0) -
        (bornSum D ct T f .F1 x Q μr 0 - bornSumT D ct T f .F1 x Q μr 0) +
        ((4 * x ^ 2 * (T.m / Q) ^ 2 : ℝ) : ℂ) * bornTreeT T f x := by
  rw [bornRest, inv_f2Ratio_disKin ct T .F1 hx hQ μr, bornSumT_eq D ct T f .F1 μr hT hx hx1 hQ zero_ne_one,
    bornSumT_eq D ct T f .F2 μr hT hx hx1 hQ zero_ne_one]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  simp only [slopeWeight]
  push_cast
  field_simp
  ring

end Values

end DISFact.CtGraphs
