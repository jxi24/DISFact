import DISFact.Graphs.GluonPDFBase

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Integer slope before the real cast in the two Jacobians of G.38.E5. -/
def cutSlope (R : MomentumRouting Γ) (c : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) : ℤ :=
  ∑ j, R.loopCoeff h j * c j

/-- **[G.38]** Take the sole target-preserving candidate only when both
the Wilson measurement and the physical mass-shell constraint vary along it. -/
def realDirection (R : MomentumRouting Γ) (w h : Fin Γ.g.nH) :
    Option (Fin Γ.g.loops → ℤ) :=
  match hardDirs R with
  | [c] => if cutSlope R c w ≠ 0 ∧ cutSlope R c h ≠ 0 then some c else none
  | _ => none

/-- **[G.38]** Selection requires uniqueness before testing either slope. -/
theorem realDirection_iff (R : MomentumRouting Γ) (w h : Fin Γ.g.nH)
    (c : Fin Γ.g.loops → ℤ) :
    realDirection R w h = some c ↔
      hardDirs R = [c] ∧ cutSlope R c w ≠ 0 ∧ cutSlope R c h ≠ 0 := by
  unfold realDirection
  cases hardDirs R with
  | nil => simp
  | cons d ds =>
    cases ds with
    | cons => simp
    | nil =>
      by_cases hd : d = c
      · subst d
        simp
      · by_cases hs : cutSlope R d w ≠ 0 ∧ cutSlope R d h ≠ 0 <;> simp [hs, hd]

/-- **[G.38]** The cut-coordinate routing also passes the PDF test. -/
theorem realCubic_cut_direction :
    realDirection realCubicRoute 4 3 = some ![1,-1] := by
  apply (realDirection_iff _ _ _ _).mpr
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- **[G.38]** The canonical target leg fixes the first coordinate.
Both cuts respond to the remaining Wilson shift with opposite unit slopes. -/
theorem realCubic_pdf_direction (q : LC) :
    ∃ R L, routing realCubic = some R ∧ externalPoint R q = some (0, 1, L) ∧
      pdfCutLine realCubic = some 4 ∧ cutReps (Γ := realCubic) = [3] ∧
      realDirection R 4 3 = some ![0,1] ∧
      cutSlope R ![0,1] 4 = 1 ∧ cutSlope R ![0,1] 3 = -1 := by
  have wire : Canon.hasCutWilson realCubic = true := by decide
  unfold routing
  rw [ite_eq_left wire]
  let route := (canonicalRouting realCubic).map MomentumRouting.orientWilson
  let c : Fin realCubic.g.loops → ℤ := ![0,1]
  let row : Fin realCubic.g.loops → ℤ := ![-1,0]
  have data : route.map (fun R =>
      (realDirection R 4 3, R.loopCoeff 0, cutSlope R c 4, cutSlope R c 3)) =
      some (some c, row, 1, -1) := by
    unfold route c row
    decide
  obtain ⟨R, hr⟩ : ∃ R, route = some R := by
    cases e : route with
    | none => rw [e] at data; contradiction
    | some R => exact ⟨R, rfl⟩
  simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at data
  let i : Fin realCubic.g.loops := ⟨0, by decide⟩
  refine ⟨R, pinExternal R q (momentum 1) 0 i (fun _ => ⟨0,0,0⟩), hr, ?_,
    by decide, by decide, data.1, data.2.2⟩
  change ((List.finRange realCubic.g.loops).find? (fun k =>
    R.loopCoeff 0 k == 1 || R.loopCoeff 0 k == -1)).bind (fun k =>
      some (0, 1, pinExternal R q (momentum 1) 0 k (fun _ => ⟨0,0,0⟩))) = _
  rw [data.2.1]
  rfl

/-- **[G.38]** Evaluate the radial real base integral with the graph's own
routing and cut labels. Missing kinematics or an unsupported cut configuration
returns none, keeping failed selection distinct from a vanishing integral. -/
noncomputable def realBaseIntegral (kin : Kin nf)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ) : Option ℂ :=
  match routing Γ, pdfCutLine Γ, cutReps (Γ := Γ) with
  | some R, some w, [h] =>
    match externalPoint R kin.q, realDirection R w h with
    | some (_, _, L), some c =>
      let t := Term.base kin R
      some (pdfReal radialDimReg t L c w h (num t) z ε)
    | _, _ => none
  | _, _, _ => none

/-- **[G.38]** The canonical real cubic kernel vanishes on the direction
selected by the PDF constraints, without a non-eikonal pivot assumption. -/
theorem realCubic_canonical_zero (kin : Kin 0) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (other : GEnd → GEnd → ℂ)
    (cut uncut : HardSplit realCubic → ℝ → ℂ → GEnd → GEnd → ℂ) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin (fun t => realCubicPorts.lines t g j e other cut uncut) z ε =
      some 0 := by
  obtain ⟨R, L, hr, pin, wire, physical, dir, _⟩ := realCubic_pdf_direction kin.q
  simp only [realBaseIntegral, hr, wire, physical, pin, dir]
  exact congrArg some (realCubicPorts.base_zero realCubic_valid kin
    R hx gauge g j e hj he other cut uncut L ![0,1] 0 1 pin z ε)

end DISFact.GluonPDF
