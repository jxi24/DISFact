import DISFact.Assembly.NonVacuityVertexRem

/-!
# [P5.V.1.X3] The region terms of the vertex orders and the cut sum near `ε = 0`

`vtxV`: region term `T_{T}` of the virtual cut (massless form factor times the density). `vtxUR`, `vtxUV`: region terms
`T_{T,x}` of the real and the virtual cut (gluon in the PDF). `first_near`, `second_near`: the cut sum of each forward graph
with a vertex order is the exact value of two cuts, minus one explicit function, minus the UV value. The explicit function is
the same for both orders.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval NonVacuityPdf _root_.DISFact.PdfTwo
  _root_.DISFact.WilsonOne _root_.DISFact.CatEarsResidue

attribute [local irreducible] CtGraphs.labellings

/-! ### The explicit functions -/

/-- **[P5.V.1.X3.d5]** The region term `T_{T}` of a virtual vertex cut, without the coupling factor: `F_V` at `Q²`. -/
noncomputable def vtxV (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * wF * (regCoef i x * (-(1 / 2) * (((1 - x) ^ 2 : ℝ) * ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) *
    (Gamma (1 - ε) ^ 2 * Gamma (1 + ε) / Gamma (1 - 2 * ε)) * ((2 - ε + 2 * ε ^ 2) / (ε ^ 2 * (1 - 2 * ε))))))

/-- **[P5.V.1.X3.d6]** The region term `T_{T,x}` of a real vertex cut, without the coupling factor. -/
noncomputable def vtxUR (e : ℝ) (i : StructFn) (x : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (regCoef i x * (Gamma ε * ((∫ y, subF x ε y) +
    ((1 - x : ℝ) : ℂ) ^ (-ε) / (-ε) * (((1 - x) ^ 2 : ℝ) * wI x ε))))

/-- **[P5.V.1.X3.d7]** The region term `T_{T,x}` of a virtual vertex cut, without the coupling factor. -/
noncomputable def vtxUV (e : ℝ) (i : StructFn) (x : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (regCoef i x * -(Gamma ε * (wB ε / (-ε) * (((1 - x) ^ 2 : ℝ) * wI x ε))))

/-- **[P5.V.1.X3.d8]** All region terms of a vertex order. The poles `1/ε²` cancel in it. The pole `1/ε` that is left is
that of the UV subtraction. -/
noncomputable def vtxReg (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  vtxT e i x Q ε + vtxUR e i x ε + (vtxV e i x Q ε + vtxUV e i x ε)

/-- **[P5.V.1.X3.h8]** The normalization of the PDF graphs in terms of that of the form factor. -/
theorem wN_eq (ε : ℂ) : wN ε = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (2 * FR.CF * (4 * Real.pi : ℂ) ^ ε) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have key : (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (1 - ε) = Real.pi * (4 * Real.pi : ℂ) ^ ε := by
    have c1 : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have c2 : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have n1 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
    have n2 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 4 * Real.pi ≠ 0)
    have l4 : Real.log (4 * Real.pi) = 2 * Real.log (2 * Real.pi) - Real.log Real.pi := by
      rw [Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hp.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [cpow_sub _ _ hpi, cpow_one, c1, c2, cpow_def_of_ne_zero n1, cpow_def_of_ne_zero n2, cpow_def_of_ne_zero hpi,
      ← ofReal_log (x := 2 * Real.pi) (by positivity), ← ofReal_log (x := 4 * Real.pi) (by positivity),
      ← ofReal_log (x := Real.pi) hp.le, l4, mul_div_assoc', mul_comm _ (Real.pi : ℂ),
      mul_div_assoc, ← Complex.exp_sub]
    congr 2
    push_cast; ring
  unfold wN loopNorm
  rw [FR.CF_eq]
  have h : ((2 * Real.pi : ℂ) ^ 8)⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) * ((4 * Real.pi : ℂ) ^ 2 * (4 / 3) * (2 * Real.pi)) *
      (Real.pi : ℂ) ^ (1 - ε) = ((2 * Real.pi : ℂ) ^ 8)⁻¹ * ((4 * Real.pi : ℂ) ^ 2 * (4 / 3) * (2 * Real.pi)) *
        ((2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (1 - ε)) := by ring
  rw [h, key]
  field_simp
  ring

/-- **[P5.V.1.X3.h9]** The Born factor in front of a PDF graph. -/
theorem born_weight' (i : StructFn) (x : ℝ) (e : ℂ) {A c M B : ℂ} (hA : A = wL⁻¹ * (c * (M * B))) :
    (i.weight x : ℂ) * ((e ^ 2 * (if i = .F1 then 1 / 2 else 1))) * A = c * (wL⁻¹ * e ^ 2 * M * (regCoef i x * B)) := by
  rw [hA]
  cases i <;> simp [StructFn.weight, regCoef] <;> ring

/-- **[P5.V.1.X3.h10]** The four functions are meromorphic at `0`. -/
theorem meromorphicAt_vtx (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    MeromorphicAt (vtxV e i x Q) 0 ∧ MeromorphicAt (vtxUR e i x) 0 ∧ MeromorphicAt (vtxUV e i x) 0 ∧
      MeromorphicAt (vtxReg e i x Q) 0 := by
  obtain ⟨g0, -, g1, -, g2⟩ := gamma_mero
  have m : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → MeromorphicAt g 0 := fun h => h.meromorphicAt
  have mN : MeromorphicAt (ladN e) 0 := by
    unfold ladN
    exact (MeromorphicAt.const _ 0).fun_mul (m analyticAt_wN)
  have aI : AnalyticAt ℂ (fun ε => (((1 - x) ^ 2 : ℝ) : ℂ) * wI x ε) 0 :=
    analyticAt_const.mul (dominated_wP_one hx hx1.le).analyticAt
  have mneg : MeromorphicAt (fun ε : ℂ => -ε) 0 := m (by fun_prop)
  have hp : ∀ {a : ℝ}, 0 < a → MeromorphicAt (fun ε : ℂ => (a : ℂ) ^ (-ε)) 0 := fun h =>
    m (analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 h))
  have gp : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 + ε)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one (by fun_prop) (by simp)
  have h1 : MeromorphicAt (vtxV e i x Q) 0 := by
    unfold vtxV
    simp only [div_eq_mul_inv (Gamma (1 - _) ^ 2 * _)]
    exact (mN.fun_mul (MeromorphicAt.const _ 0)).fun_mul ((MeromorphicAt.const _ 0).fun_mul ((MeromorphicAt.const _ 0).fun_mul
      ((((MeromorphicAt.const _ 0).fun_mul (hp (by positivity))).fun_mul (((m (g2.fun_pow 2)).fun_mul (m gp)).fun_mul (m g1))).fun_mul
        ((m (by fun_prop)).fun_div (m (by fun_prop))))))
  have h2 : MeromorphicAt (vtxUR e i x) 0 := by
    unfold vtxUR
    exact mN.fun_mul ((MeromorphicAt.const _ 0).fun_mul (g0.fun_mul ((m (dominated_subF hx hx1).analyticAt).fun_add
      (((hp (sub_pos.2 hx1)).fun_div mneg).fun_mul (m aI)))))
  have h3 : MeromorphicAt (vtxUV e i x) 0 := by
    unfold vtxUV
    exact mN.fun_mul ((MeromorphicAt.const _ 0).fun_mul (g0.fun_mul (((m wB_facts.1).fun_div mneg).fun_mul (m aI))).fun_neg)
  refine ⟨h1, h2, h3, ?_⟩
  unfold vtxReg
  exact ((meromorphicAt_vtxT e i hx hx1 hQ).fun_add h2).fun_add (h1.fun_add h3)

variable {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x Q μ : ℝ}

/-! ### The region term `T_{T,x}` -/

/-- **[P5.V.1.X3.b] The region term `T_{T,x}` of the real cuts** near `ε = 0`, on every labelling. -/
theorem vtx_pdf_real (hξ : th.gaugeParam = 1) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (μ : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)),
      (∑ R ∈ (Finset.univ : Finset (Region ((outerLeftG f).relabel σV σH))).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct (edgeQuarkTarget th.nf f) ((outerLeftG f).relabel σV σH) i x Q μ R) ε =
          FR.couplingFactor μ ε 2 * vtxUR (th.charge f) i x ε) ∧
      ∑ R ∈ (Finset.univ : Finset (Region ((outerRightG f).relabel σV σH))).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct (edgeQuarkTarget th.nf f) ((outerRightG f).relabel σV σH) i x Q μ R) ε =
          FR.couplingFactor μ ε 2 * vtxUR (th.charge f) i x ε := by
  have hT : (edgeQuarkTarget th.nf f).CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  have hhalf : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), ‖ε‖ < 1 / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with ε h
    exact mem_ball_zero_iff.1 h
  have aI : AnalyticAt ℂ (fun ε => (((1 - x) ^ 2 : ℝ) : ℂ) * wI x ε) 0 :=
    analyticAt_const.mul (dominated_wP_one hx hx1.le).analyticAt
  have mG : MeromorphicAt (fun ε => wN ε * (Gamma ε * ((∫ y, subF x ε y) +
      ((1 - x : ℝ) : ℂ) ^ (-ε) / (-ε) * (((1 - x) ^ 2 : ℝ) * wI x ε)))) 0 :=
    analyticAt_wN.meromorphicAt.fun_mul (gamma_mero.1.fun_mul ((dominated_subF hx hx1).analyticAt.meromorphicAt.fun_add
      (((analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 (sub_pos.2 hx1))).meromorphicAt.fun_div
        analyticAt_id.neg.meromorphicAt).fun_mul aI.meromorphicAt)))
  have hr := fun b => real_class ct hξ f hx μ b mG (by
    filter_upwards [self_mem_nhdsWithin, hhalf] with ε hre he
    rw [(integral_realF hx hx1 hre he).2]; ring)
  filter_upwards [hr true, hr false, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h1 h2 hb σV σH
  have hε : ‖ε‖ < 1 := mem_ball_zero_iff.1 hb
  have hc := fun b => classSum_real ct hξ (edgeQuarkTarget th.nf f) hT μ hx f false b hε
  have hN : ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) = wL := by unfold wL; push_cast; rfl
  have key : ∀ (b : Bool) {A G : ℂ}, edgeClass ct f x μ ε (.mixed b (!b)) = G →
      PdfTwo.classSum ct (edgeQuarkTarget th.nf f) (ladderParton f false) ((PdfTwo.PdfTwoShape.mixed b (!b)).graph f false) x μ ε =
        ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * A → A = wL⁻¹ * G := fun b A G e1 e2 => by
    rw [hN] at e2
    rw [← e1, show edgeClass ct f x μ ε (.mixed b (!b)) = _ from e2, inv_mul_cancel_left₀ wL_ne]
  constructor
  · obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).1
    exact (sum_region_card_two_relabel ct _ hlt hall hA₁ (show ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 from by decide)
      (fun e => absurd ((congrArg Finset.card hA₀).symm.trans e) (show ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 from by decide))
      i x Q μ σV σH ε).trans ((evalD_topLeft_relabel i ct _ hT μ hx hQ f σV σH hε).trans
        (born_weight' i x (th.charge f) (key true h1 (hc true))))
  · obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).2
    exact (sum_region_card_two_relabel ct _ hlt hall hA₁ (show ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 from by decide)
      (fun e => absurd ((congrArg Finset.card hA₀).symm.trans e) (show ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 from by decide))
      i x Q μ σV σH ε).trans ((evalD_topRight_relabel i ct _ hT μ hx hQ f σV σH hε).trans
        (born_weight' i x (th.charge f) (key false h2 (hc false))))

/-- **[P5.V.1.X3.c] The region term `T_{T,x}` of the virtual cuts** near `ε = 0`, on every graph of the class. -/
theorem vtx_pdf_virtual (hξ : th.gaugeParam = 1) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (μ : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ Γ : CutGraph th.nf, InClass Γ (vertexLeftQ false f) ∨ InClass Γ (vertexRightQ false f) →
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct (edgeQuarkTarget th.nf f) Γ i x Q μ R) ε =
          FR.couplingFactor μ ε 2 * vtxUV (th.charge f) i x ε := by
  have hT : (edgeQuarkTarget th.nf f).CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  have aI : AnalyticAt ℂ (fun ε => (((1 - x) ^ 2 : ℝ) : ℂ) * wI x ε) 0 :=
    analyticAt_const.mul (dominated_wP_one hx hx1.le).analyticAt
  have mG : MeromorphicAt (fun ε => wN ε * -(Gamma ε * (wB ε / (-ε) * (((1 - x) ^ 2 : ℝ) * wI x ε)))) 0 :=
    analyticAt_wN.meromorphicAt.fun_mul (gamma_mero.1.fun_mul ((wB_facts.1.meromorphicAt.fun_div
      analyticAt_id.neg.meromorphicAt).fun_mul aI.meromorphicAt)).fun_neg
  have hr := fun b => vir_class ct hξ f hx hx1.le μ b mG (by
    filter_upwards [self_mem_nhdsWithin] with ε hre
    rw [integral_virF hre]; ring)
  filter_upwards [hr true, hr false, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h1 h2 hb Γ hΓ
  have hε : ‖ε‖ < 1 := mem_ball_zero_iff.1 hb
  have key : ∀ (b : Bool) {G : ℂ}, edgeClass ct f x μ ε (.mixed b b) = G →
      virValue b false (edgeQuarkTarget th.nf f) f x μ ε = wL⁻¹ * G := fun b G e1 => by
    have h := classSum_const ct (edgeQuarkTarget th.nf f) (ladderParton f false) (vG false f b) x μ ε
      (virValue b false (edgeQuarkTarget th.nf f) f x μ ε) (fun Γ' h' => by
        obtain ⟨τV, τH, rfl⟩ := OrderTwo.exists_relabel_of_mem h'
        exact pdfGraphValue_vG ct hξ _ hT (preForm_quark f b) τV τH hx hx1 μ hε)
      (PdfTwo.PdfTwoShape.card_labellings f false (.mixed b b))
    rw [← e1, show edgeClass ct f x μ ε (.mixed b b) = _ from h, inv_mul_cancel_left₀ wL_ne]
  rcases hΓ with hΓ | hΓ
  · obtain ⟨σV, σH, rfl⟩ := hΓ.exists_relabel
    exact (sum_region_virLeft_relabel i ct _ hT μ hx hx1 hQ false f σV σH hε).trans (born_weight' i x (th.charge f) (key true h1))
  · obtain ⟨σV, σH, rfl⟩ := hΓ.exists_relabel
    exact (sum_region_virRight_relabel i ct _ hT μ hx hx1 hQ false f σV σH hε).trans (born_weight' i x (th.charge f) (key false h2))

/-! ### The region term `T_{T}` of the virtual cuts -/

/-- **[P5.V.1.X3.h11]** The value of the form factor term in the normalization of the other region terms. -/
theorem vtxV_value (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) :
    1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (bornWeight th f i x *
      PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε *
        collinsTreePdf (edgeQuarkTarget th.nf f) (flowDensity (!false) (edgeQuarkTarget th.nf f) f) x) =
      FR.couplingFactor μ ε 2 * vtxV (th.charge f) i x Q ε := by
  have hN : ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) = wL := by unfold wL; push_cast; rfl
  have hc : FR.couplingFactor μ ε 2 = (μ : ℂ) ^ (2 * ε) := by simp [FR.couplingFactor]
  have hb : bornWeight th f i x = (th.charge f : ℂ) ^ 2 * regCoef i x := by
    unfold bornWeight
    cases i <;> simp [StructFn.weight, regCoef]
    ring
  rw [show flowDensity (!false) (edgeQuarkTarget th.nf f) f = (edgeQuarkTarget th.nf f).treeQuarkDensity f from rfl,
    edge_treePdf th.nf f ⟨hx, hx1⟩, PartonicV.vertexFormFactor_radialDimReg μ (by positivity) h0 h1, hN, hc, hb]
  unfold vtxV ladN
  rw [wN_eq, one_div]
  ring

/-- **[P5.V.1.X3.d] The region term `T_{T}` of the virtual cuts** near `ε = 0`, on every graph of the class. -/
theorem vtx_region_virtual (hξ : th.gaugeParam = 1) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) {Γ : CutGraph th.nf}
    (hΓ : InClass Γ (vertexLeftQ false f) ∨ InClass Γ (vertexRightQ false f)) :
    targetRegionD ct (edgeQuarkTarget th.nf f) i x Q μ Γ =ᶠ[𝓝[≠] 0]
      fun ε => FR.couplingFactor μ ε 2 * vtxV (th.charge f) i x Q ε := by
  have hT : (edgeQuarkTarget th.nf f).CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  have hv : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 0 ∧ ‖ε‖ < 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with ε h h' using ⟨h, mem_ball_zero_iff.1 h'⟩
  rcases hΓ with hΓ | hΓ
  · obtain ⟨σV, σH, rfl⟩ := hΓ.exists_relabel
    refine (targetRegionD_left_relabel ct _ i μ hx hQ false f σV σH).trans ?_
    unfold targetTermD
    rw [targetSet_vertexLeft false f σV σH]
    filter_upwards [evalD_vertexLeft_relabel hξ ct _ hT i hx hx1 hQ hμ false f σV σH, hv] with ε h1 h2
    exact h1.trans (vtxV_value f i hx hx1 hQ h2.1 h2.2)
  · obtain ⟨σV, σH, rfl⟩ := hΓ.exists_relabel
    refine (targetRegionD_right_relabel ct _ i μ hx hQ false f σV σH).trans ?_
    unfold targetTermD
    rw [targetSet_vertexRight false f σV σH]
    filter_upwards [evalD_vertexRight_relabel hξ ct _ hT i hx hx1 hQ hμ false f σV σH, hv] with ε h1 h2
    exact h1.trans (vtxV_value f i hx hx1 hQ h2.1 h2.2)

/-! ### The cut sums -/

/-- **[P5.V.1.X3.h12]** The classes of the four cuts. -/
theorem vertex_classes (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    (InClass ((outerLeftG f).relabel σV σH) ((OrderTwoShape.outer true false).graph f f false) ∧
      InClass ((outerRightG f).relabel σV σH) ((OrderTwoShape.outer false true).graph f f false)) ∧
    (InClass ((vertexG f).relabel σV σH) ((OrderTwoShape.outer true true).graph f f false) ∧
      InClass ((vertexRG f).relabel σV σH) ((OrderTwoShape.outer false false).graph f f false)) ∧
    (InClass ((vertexG f).relabel σV σH) (vertexLeftQ false f) ∧ InClass ((vertexRG f).relabel σV σH) (vertexRightQ false f)) := by
  obtain ⟨-, e2, e3, -⟩ := graph_eq f f
  obtain ⟨v1, v2, -, -⟩ := graph_virt f f
  obtain ⟨l1, l2⟩ := labellings_vertexG_eq f
  refine ⟨⟨inClass_relabel e2 rfl, inClass_relabel e3 rfl⟩, ⟨inClass_relabel v1 rfl, inClass_relabel v2 rfl⟩, ?_, ?_⟩
  · unfold InClass
    exact l1 ▸ relabel_mem_self (vertexG f) σV σH
  · unfold InClass
    exact l2 ▸ relabel_mem_self (vertexRG f) σV σH

/-- **[P5.V.1.X3.e] The two cuts of the order `vertexFirst` near `ε = 0`:** exact values minus [P5.V.1.X3.d8] minus the UV
value `poleFactor/ε · vtxResidue`. -/
theorem first_near (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    (fun ε => remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((outerLeftG f).relabel σV σH) i x Q μ ε +
      remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((vertexG f).relabel σV σH) i x Q μ ε) =ᶠ[𝓝[≠] 0]
    fun ε => evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((outerLeftG f).relabel σV σH) i x Q μ) ε +
      evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((vertexG f).relabel σV σH) i x Q μ) ε -
      FR.couplingFactor μ ε 2 * vtxReg (th.charge f) i x Q ε -
      poleFactor ε / ε * vtxResidue ren.ct (edgeQuarkTarget th.nf f) true f i x Q μ := by
  have hT : (edgeQuarkTarget th.nf f).CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨⟨c1, -⟩, ⟨c2, -⟩, ⟨c3, -⟩⟩ := vertex_classes f σV σH
  have hU := (vertexInput_all hξ ren.ct (edgeQuarkTarget th.nf f) f i hx hx1 hQ.ne' μ 0).value hμ _ (by
    have h := c3; unfold InClass at h; exact h)
  filter_upwards [(targetRegionD_outerLeft_relabel i ren.ct _ hT μ hx hQ f σV σH).trans
      ((vtx_region_real th ren f i hx hx1 hQ hμ).1 σV σH), vtx_pdf_real ren.ct f i hξ hx hx1 hQ μ,
    vtx_region_virtual ren.ct f i hξ hx hx1 hQ hμ (.inl c3), vtx_pdf_virtual ren.ct f i hξ hx hx1 hQ μ, hU] with ε h1 h2 h3 h4 h5
  rw [outer_remainder ren.ct _ f i x Q μ c1, outer_remainder ren.ct _ f i x Q μ c2, h1, (h2 σV σH).1, h3, h4 _ (.inl c3), h5,
    (outer_uv_zero ren.ct _ f i x Q μ σV σH).1]
  simp only [vtxReg, Pi.zero_apply, vtxFlow]
  ring

/-- **[P5.V.1.X3.f] The two cuts of the order `vertexSecond` near `ε = 0`:** the same region and UV terms as in
[P5.V.1.X3.e]. Only the exact values differ. -/
theorem second_near (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    (fun ε => remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((outerRightG f).relabel σV σH) i x Q μ ε +
      remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((vertexRG f).relabel σV σH) i x Q μ ε) =ᶠ[𝓝[≠] 0]
    fun ε => evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((outerRightG f).relabel σV σH) i x Q μ) ε +
      evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((vertexRG f).relabel σV σH) i x Q μ) ε -
      FR.couplingFactor μ ε 2 * vtxReg (th.charge f) i x Q ε -
      poleFactor ε / ε * vtxResidue ren.ct (edgeQuarkTarget th.nf f) true f i x Q μ := by
  have hT : (edgeQuarkTarget th.nf f).CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c3⟩⟩ := vertex_classes f σV σH
  have hU := (vertexInput_all hξ ren.ct (edgeQuarkTarget th.nf f) f i hx hx1 hQ.ne' μ 2).value hμ _ (by
    have h := c3; unfold InClass at h; exact h)
  filter_upwards [(targetRegionD_outerRight_relabel i ren.ct _ hT μ hx hQ f σV σH).trans
      ((vtx_region_real th ren f i hx hx1 hQ hμ).2 σV σH), vtx_pdf_real ren.ct f i hξ hx hx1 hQ μ,
    vtx_region_virtual ren.ct f i hξ hx hx1 hQ hμ (.inr c3), vtx_pdf_virtual ren.ct f i hξ hx hx1 hQ μ, hU] with ε h1 h2 h3 h4 h5
  rw [outer_remainder ren.ct _ f i x Q μ c1, outer_remainder ren.ct _ f i x Q μ c2, h1, (h2 σV σH).2, h3, h4 _ (.inr c3), h5,
    (outer_uv_zero ren.ct _ f i x Q μ σV σH).2]
  simp only [vtxReg, Pi.zero_apply, vtxFlow]
  ring

end DISFact.NonVac
