import DISFact.Assembly.WilsonTwoHard
import DISFact.Assembly.OrderOneWardPdf
import DISFact.Assembly.PdfTwoGraphs

/-!
# [P4.h12.b] Struck propagators and Wilson propagators, ordering by ordering

For each placement `c` of the two target gluons the two struck propagators of the DIS graph with their Ward numerators are the two
Wilson propagators of the PDF graph `wilG` [P4.h10.c.d43] with their couplings, at the regulator `η/(2q̂⁻)`.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.d5]** The two poles of the placement `c`, `gᵢ` as in [P4.h12.b.d4]. -/
noncomputable def twoPoles (c : Option Bool) (η g₁ g₂ g₃ : ℝ) : ℂ :=
  match c with
  | some true => wardKernel true η g₁ * wardKernel true η g₂
  | some false => wardKernel false η g₂ * wardKernel false η g₃
  | none => wardKernel true η g₁ * wardKernel false η g₃

/-- **[P4.h12.b.5] Struck side:** the factor of [P4.h12.b.4] is `(4π)²` times the two poles at `η/(2q̂⁻)`. -/
theorem struck_eq_twoPoles (c : Option Bool) {qm : ℝ} (hqm : 0 < qm) (g₁ g₂ g₃ η : ℝ) :
    (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / struckDen c qm g₁ g₂ g₃ η =
      (4 * Real.pi) ^ 2 * twoPoles c (η / (2 * qm)) g₁ g₂ g₃ := by
  have key : ∀ (s s' : Bool) (g g' : ℝ), (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 /
      (Model.SM.feynmanDenom s (-(2 * qm * g) : ℝ) η * Model.SM.feynmanDenom s' (-(2 * qm * g') : ℝ) η) =
      (4 * Real.pi) ^ 2 * (wardKernel s (η / (2 * qm)) g * wardKernel s' (η / (2 * qm)) g') := by
    intro s s' g g'
    have h1 := ward_propagator s hqm g η
    have h2 := ward_propagator s' hqm g' η
    calc _ = (-((4 * Real.pi : ℝ) : ℂ) * (2 * qm) / Model.SM.feynmanDenom s (-(2 * qm * g) : ℝ) η) *
        (-((4 * Real.pi : ℝ) : ℂ) * (2 * qm) / Model.SM.feynmanDenom s' (-(2 * qm * g') : ℝ) η) := by
          rw [div_mul_div_comm]; congr 1; ring
      _ = _ := by rw [h1, h2]; ring
  rcases c with _ | _ | _ <;> exact key _ _ _ _

/-- **[P4.h12.b.d6]** The couplings `± i g_s` of the two Wilson vertices of the placement `c`. -/
noncomputable def wilCoupling (c : Option Bool) : ℂ :=
  Chain.sideConj (c.getD true) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
    Chain.sideConj (c.getD false) (Complex.I * ((4 * Real.pi : ℝ) : ℂ))

/-- **[P4.h12.b.6a]** Emissions seen by the uncut Wilson segments of `wilG`, both gluons on the left. -/
theorem wilG_emissions_left (f : Fin nf) (anti : Bool) :
    eikEmissions (Γ := wilG f anti (some true)) (5 : Fin 14) = [(10 : Fin 14), (13 : Fin 14)] ∧
      eikEmissions (Γ := wilG f anti (some true)) (9 : Fin 14) = [(13 : Fin 14)] := by
  obtain ⟨h1, h2⟩ := eikOuterGluons_two (Γ := wilG f anti (some true)) (v := (1 : Fin 5))
    (w := (3 : Fin 5)) (w' := (4 : Fin 5)) (e := (5 : Fin 14)) (e' := (9 : Fin 14))
    (e'' := (12 : Fin 14)) (g := (10 : Fin 14)) (g' := (13 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
  exact ⟨by simp [eikEmissions, h1], by simp [eikEmissions, h2]⟩

/-- **[P4.h12.b.6b]** The same with both gluons on the right; the segment of the gluon `10` is read from its end `11`. -/
theorem wilG_emissions_right (f : Fin nf) (anti : Bool) :
    eikEmissions (Γ := wilG f anti (some false)) (7 : Fin 14) = [(3 : Fin 14), (2 : Fin 14)] ∧
      eikEmissions (Γ := wilG f anti (some false)) (11 : Fin 14) = [(2 : Fin 14)] := by
  obtain ⟨h1, h2⟩ := eikOuterGluons_two (Γ := wilG f anti (some false)) (v := (2 : Fin 5))
    (w := (4 : Fin 5)) (w' := (3 : Fin 5)) (e := (7 : Fin 14)) (e' := (11 : Fin 14))
    (e'' := (8 : Fin 14)) (g := (13 : Fin 14)) (g' := (10 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
  exact ⟨by simp [eikEmissions, h1], by simp [eikEmissions, h2]⟩

/-- **[P4.h12.b.6c]** The same with one gluon on each side. -/
theorem wilG_emissions_both (f : Fin nf) (anti : Bool) :
    eikEmissions (Γ := wilG f anti none) (5 : Fin 14) = [(10 : Fin 14)] ∧
      eikEmissions (Γ := wilG f anti none) (7 : Fin 14) = [(3 : Fin 14)] := by
  have h1 := eikOuterGluons_one (Γ := wilG f anti none) (v := (1 : Fin 5)) (w := (3 : Fin 5))
    (e := (5 : Fin 14)) (e' := (9 : Fin 14)) (g := (10 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
  have h2 := eikOuterGluons_one (Γ := wilG f anti none) (v := (2 : Fin 5)) (w := (4 : Fin 5))
    (e := (7 : Fin 14)) (e' := (12 : Fin 14)) (g := (13 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl)
  exact ⟨by simp [eikEmissions, h1], by simp [eikEmissions, h2]⟩

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.6d]** With both gluons on the right, the far end `9` of a segment sees the emission of its near end `11`. -/
theorem wilG_emissions_right_far (f : Fin nf) (anti : Bool) :
    eikEmissions (Γ := wilG f anti (some false)) (9 : Fin 14) = [(2 : Fin 14)] := by
  have h : eikNearEnd (Γ := wilG f anti (some false)) (9 : Fin 14) = eikNearEnd (Γ := wilG f anti (some false)) (11 : Fin 14) := by
    have n9 : eikNear (Γ := wilG f anti (some false)) (9 : Fin 14) = false := by cases anti <;> rfl
    have n11 : eikNear (Γ := wilG f anti (some false)) (11 : Fin 14) = true := by cases anti <;> rfl
    unfold eikNearEnd
    rw [n9, n11]
    rfl
  rw [← (wilG_emissions_right f anti).2]
  unfold eikEmissions eikOuterGluons
  rw [h]

/-- **[P4.h12.b.6e]** Two Wilson propagators with their couplings are two poles. -/
theorem eikonalProp_two (s s' : Bool) (g g' η : ℝ) :
    Model.SM.eikonalProp s (-g) η * Model.SM.eikonalProp s' (-g') η *
        (Chain.sideConj s (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * Chain.sideConj s' (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) =
      (4 * Real.pi) ^ 2 * (wardKernel s η g * wardKernel s' η g') := by
  have h1 := eikonalProp_mul_coupling s g η
  have h2 := eikonalProp_mul_coupling s' g' η
  calc _ = (Model.SM.eikonalProp s (-g) η * Chain.sideConj s (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) *
      (Model.SM.eikonalProp s' (-g') η * Chain.sideConj s' (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- **[P4.h12.b.6f]** The eikonal lines of `wilG`. -/
theorem wilG_eikonal_reps (f : Fin nf) (anti : Bool) (c : Option Bool) :
    (Finset.univ.filter fun h : Fin 14 => h < (wilG f anti c).g.pair h ∧ ((wilG f anti c).g.field h == .eikonal) = true) =
      {5, 7, 9} := by
  rcases c with _ | _ | _ <;> cases anti <;> ext h <;> fin_cases h <;> simp [FieldKind.dual]

/-- **[P4.h12.b.7a] PDF side, both gluons left:** Wilson propagators times couplings are `(4π)²` times the poles [P4.h12.b.d5]; `g₁`
is the plus momentum of both gluons into the line, `g₂` that of the gluon next to the cut. -/
theorem eikLinesD_wilG_left (f : Fin nf) (anti : Bool) (t : Term (wilG f anti (some true)))
    (H : HardSplit (wilG f anti (some true))) (η : ℝ) {g₁ g₂ : ℝ} (g₃ : ℝ)
    (h1 : (t.propMom (10 : Fin 14) H.loops).plus + (t.propMom (13 : Fin 14) H.loops).plus = -g₁)
    (h2 : (t.propMom (13 : Fin 14) H.loops).plus = -g₂) :
    eikLinesD t H η * wilCoupling (some true) = (4 * Real.pi) ^ 2 * twoPoles (some true) η g₁ g₂ g₃ := by
  have h5 : eikPropagatorPlus t H (5 : Fin 14) = -g₁ := by
    rw [← h1]; simp [eikPropagatorPlus, eikPlusAt, (wilG_emissions_left f anti).1]
  have h9 : eikPropagatorPlus t H (9 : Fin 14) = -g₂ := by
    rw [← h2]; simp [eikPropagatorPlus, eikPlusAt, (wilG_emissions_left f anti).2]
  have e : eikLinesD t H η = Model.SM.eikonalProp true (-g₁) η * Model.SM.eikonalProp true (-g₂) η := by
    change (∏ h ∈ Finset.univ.filter (fun h : Fin 14 => h < (wilG f anti (some true)).g.pair h ∧
      ((wilG f anti (some true)).g.field h == .eikonal) = true), _) = _
    rw [wilG_eikonal_reps, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ← h5, ← h9]
    simp [Canon.isCut]
  rw [e]
  exact eikonalProp_two true true g₁ g₂ η

/-- **[P4.h12.b.7b] PDF side, both gluons right:** `g₃` is the plus momentum of both gluons, `g₂` that of the gluon next to the cut. -/
theorem eikLinesD_wilG_right (f : Fin nf) (anti : Bool) (t : Term (wilG f anti (some false)))
    (H : HardSplit (wilG f anti (some false))) (η : ℝ) (g₁ : ℝ) {g₂ g₃ : ℝ}
    (h3 : (t.propMom (3 : Fin 14) H.loops).plus + (t.propMom (2 : Fin 14) H.loops).plus = -g₃)
    (h2 : (t.propMom (2 : Fin 14) H.loops).plus = -g₂) :
    eikLinesD t H η * wilCoupling (some false) = (4 * Real.pi) ^ 2 * twoPoles (some false) η g₁ g₂ g₃ := by
  have h7 : eikPropagatorPlus t H (7 : Fin 14) = -g₃ := by
    rw [← h3]; simp [eikPropagatorPlus, eikPlusAt, (wilG_emissions_right f anti).1]
  have h9 : eikPropagatorPlus t H (9 : Fin 14) = -g₂ := by
    rw [← h2]; simp [eikPropagatorPlus, eikPlusAt, wilG_emissions_right_far f anti]
  have e : eikLinesD t H η = Model.SM.eikonalProp false (-g₂) η * Model.SM.eikonalProp false (-g₃) η := by
    change (∏ h ∈ Finset.univ.filter (fun h : Fin 14 => h < (wilG f anti (some false)).g.pair h ∧
      ((wilG f anti (some false)).g.field h == .eikonal) = true), _) = _
    rw [wilG_eikonal_reps, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ← h7, ← h9]
    simp [Canon.isCut, mul_comm]
  rw [e]
  exact eikonalProp_two false false g₂ g₃ η

/-- **[P4.h12.b.7c] PDF side, one gluon on each side of the cut.** -/
theorem eikLinesD_wilG_both (f : Fin nf) (anti : Bool) (t : Term (wilG f anti none))
    (H : HardSplit (wilG f anti none)) (η : ℝ) {g₁ g₃ : ℝ} (g₂ : ℝ)
    (h1 : (t.propMom (10 : Fin 14) H.loops).plus = -g₁) (h3 : (t.propMom (3 : Fin 14) H.loops).plus = -g₃) :
    eikLinesD t H η * wilCoupling none = (4 * Real.pi) ^ 2 * twoPoles none η g₁ g₂ g₃ := by
  have h5 : eikPropagatorPlus t H (5 : Fin 14) = -g₁ := by
    rw [← h1]; simp [eikPropagatorPlus, eikPlusAt, (wilG_emissions_both f anti).1]
  have h7 : eikPropagatorPlus t H (7 : Fin 14) = -g₃ := by
    rw [← h3]; simp [eikPropagatorPlus, eikPlusAt, (wilG_emissions_both f anti).2]
  have e : eikLinesD t H η = Model.SM.eikonalProp true (-g₁) η * Model.SM.eikonalProp false (-g₃) η := by
    change (∏ h ∈ Finset.univ.filter (fun h : Fin 14 => h < (wilG f anti none).g.pair h ∧
      ((wilG f anti none).g.field h == .eikonal) = true), _) = _
    rw [wilG_eikonal_reps, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ← h5, ← h7]
    simp [Canon.isCut]
  rw [e]
  exact eikonalProp_two true false g₁ g₃ η

/-- **[P4.h12.b.8] The hard part of the region term is the Wilson line:** the hard matrix of the DIS graph with two target K gluons is
`e_f² (4π)²` times the two poles [P4.h12.b.d5] at `η/(2q̂⁻)`, the target slots contracted with `n`, times the Born matrix. The PDF
graph `wilG` has the same poles at `η` ([P4.h12.b.7a]–[P4.h12.b.7c]). -/
theorem pairHardMatD_eq_twoPoles (f : Fin nf) (anti : Bool) (c : Option Bool)
    (t : Term (repGraphW f anti (c.getD true) (c.getD false))) (L : FullLoop (repGraphW f anti (c.getD true) (c.getD false)))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hqm : 0 < qm) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain anti) μT =
      ((t.kin.charge f : ℂ) ^ 2 * ((4 * Real.pi) ^ 2 * twoPoles c (η / (2 * qm)) g₁ g₂ g₃) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  rw [pairHardMatD_wilChain f anti c t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5, mul_div_assoc,
    struck_eq_twoPoles c hqm]

end OrderTwo

end DISFact
