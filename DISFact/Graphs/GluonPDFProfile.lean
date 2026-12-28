import DISFact.Graphs.GluonPDFDirection

namespace DISFact.GluonPDF.RealThreePorts

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf} (r : RealThreePorts Γ)

/-- **[G.38]** Real cubic numerator with the transverse target trace
and the single uncut propagator, including its side prescription. -/
noncomputable def numerator (g : ℝ) (j e : LC) (t : Term Γ) :
    HardSplit Γ → ℝ → ℂ → ℂ :=
  realThreeKernel t r.i (fun H D => transverseTrace D * r.factor t g j e H D)

/-- **[G.38]** At the base term the cut and uncut line sums give the
same numerator for every choice of the unused polarization components. Old → new:
with the factor `−1` of [N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem lines_base_eq (ok : Γ.IsGluonPDF) (kin : Kin nf) (R : MomentumRouting Γ)
    (gauge : kin.gaugeParam = 1) (g : ℝ) (j e : LC)
    (other : GEnd → GEnd → ℂ) (cut uncut : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ) :
    r.lines (Term.base kin R) g j e other cut uncut = fun H η D =>
      (if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) * r.numerator g j e (Term.base kin R) H η D := by
  rw [r.lines_eq _ g j e other cut uncut gauge (fun _ => rfl)]
  funext H η D
  unfold numerator realThreeKernel
  rw [r.traced_eq ok]
  ring

/-- **[G.38]** For every real cubic attachment in the one-contact sector,
a successful evaluation is equivalent to a pinned routing with one
admissible PDF direction and value zero. Selection failure remains visible. -/
theorem profile_iff (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0) (z : ℝ) (ε value : ℂ) :
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    let h := if Γ.side r.v then r.s.c else Γ.g.pair r.s.c
    realBaseIntegral kin (r.numerator g j e) z ε = some value ↔
      ∃ R l k L c, routing Γ = some R ∧ externalPoint R kin.q = some (l, k, L) ∧
        realDirection R w h = some c ∧ 0 = value := by
  intro w h
  obtain ⟨wire, physical⟩ := r.select ok legs order count
  change pdfCutLine Γ = some w at wire
  change cutReps (Γ := Γ) = [h] at physical
  cases hr : routing Γ with
  | none => simp [realBaseIntegral, hr]
  | some R =>
    cases pin : externalPoint R kin.q with
    | none => simp [realBaseIntegral, hr, wire, physical, pin]
    | some p =>
      obtain ⟨l, k, L⟩ := p
      cases dir : realDirection R w h with
      | none => simp [realBaseIntegral, hr, wire, physical, pin, dir]
      | some c =>
        have zero : pdfReal radialDimReg (Term.base kin R) L c w h
            (r.numerator g j e (Term.base kin R)) z ε = 0 := by
          have hq := pdfBase_q_collinear kin R hx
          have hL := pdfExternalPoint_collinear R kin.q hq l k L pin
          exact realThree_zero (Term.base kin R) r.i _ L c w h z ε rfl hq hL
            (pdfPropMom_minus_zero _ L h rfl hq hL) (fun lp m ρ D => congrArg _
              (r.factor_fixed _ g j e hj he L c (fun _ => rfl) (fun _ => rfl) hq hL lp m ρ D))
        simp [realBaseIntegral, hr, wire, physical, pin, dir, zero]

end DISFact.GluonPDF.RealThreePorts

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

/-- **[G.38]** The reduced numerator on the canonical example reaches
the successful branch with the actual Wilson and physical cut labels. -/
theorem realCubic_profile (kin : Kin 0) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin (realCubicPorts.numerator g j e) z ε = some 0 := by
  have order := realCubic_order_two
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at order
  have hc : realCubic.g.gluonContacts = {1} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact realCubic_slots v
  obtain ⟨R, L, hr, pin, _, _, dir, _⟩ := realCubic_pdf_direction kin.q
  apply (realCubicPorts.profile_iff realCubic_valid (by unfold partonicTreeLegs; decide)
    order.2 (by rw [hc, Finset.card_singleton]) kin hx gauge g j e hj he z ε 0).mpr
  exact ⟨R, 0, 1, L, ![0,1], hr, pin, dir, rfl⟩

end DISFact.GluonPDF
