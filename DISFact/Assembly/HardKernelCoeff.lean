import DISFact.Assembly.HardKernelTreeWeight
import DISFact.Assembly.HardKernelConv
import DISFact.Assembly.HardKernelRealValue
import DISFact.Assembly.AssemblyBornClassify
import DISFact.Assembly.BornSubtraction

/-!
# [P4.h14.g] The subtraction of the one-loop coefficient

The pairing [A.1e] at `j = 1` for a quark or antiquark target: the bare order-two partonic PDF vanishes, the Born
coefficient is `e_f²` (`F₂/x`) or `e_f²/2` (`F₁`), and by [H2.z1] only the diagonal kernel `Z¹_qq` is left.
-/

namespace DISFact.HardKernel

open Filter Topology MeasureTheory Set
open HardKernelReal (bornFactor)

/-- **[P4.h14.g9]** The flavour of a quark or antiquark; the parton `a` with `anti`. -/
def fermion {nf : ℕ} (anti : Bool) (f : Fin nf) : Parton nf := if anti then .antiquark f else .quark f

/-- **[P4.h14.g10]** The Born sum for a quark or antiquark target. -/
theorem sum_disTree_fermion (th : QCDTheory) (i : StructFn) (anti : Bool) (f : Fin th.nf) :
    ∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th (fermion anti f) Γ i).delta =
      (th.charge f : ℂ) ^ 2 * bornFactor i := by
  rw [sum_disTree_eq_sum_bornLabellings]
  cases anti
  · exact (sum_bornHandbagLabellings_delta th f i).1
  · exact (sum_bornHandbagLabellings_delta th f i).2

/-- **[P4.h14.g11] The pairing [A.1e] of the one-loop coefficient** for a quark or antiquark target: near `ε = 0` the
subtraction is `ρ^{−2ε} Z¹_qq` times the Born coefficient, with the same neighbourhood for all `φ` and `x`. -/
theorem eventually_coeffEpsPairing_one {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (i : StructFn) (anti : Bool) (f : Fin th.nf) (rr rf : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ (φ : ℝ → ℂ) (x : ℝ),
      coeffEpsPairing ren 1 i (fermion anti f) rr rf (fun l b => if l < 1 then coeff ren l i b rr rf else 0) ε φ x =
        conv (partonicDISOrderTwo th radialDimReg ren.ct (fermion anti f) i 1 rr ε) φ x -
          (th.charge f : ℂ) ^ 2 * bornFactor i *
            (((rf / rr : ℝ) : ℂ) ^ (-2 * ε) * conv (FR.expectedZ1qq ε) φ x) := by
  set a : Parton th.nf := fermion anti f with ha
  have hag : a ≠ .gluon := by cases anti <;> simp [ha, fermion]
  have hZ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ b : Parton th.nf, b ≠ .gluon →
      ren.Z 1 b a ε = if b = a then FR.expectedZ1qq ε else 0 :=
    Filter.eventually_all.2 fun b => by
      by_cases hb : b = .gluon
      · exact Eventually.of_forall fun ε h => absurd hb h
      · exact (hren.Z_one b a hb hag).mono fun ε h _ => h
  filter_upwards [hZ] with ε hε φ x
  have hren2 : ∀ b, partonicPDFRenConv ren 2 a b rf rr ε φ = fun y =>
      ((rf / rr : ℝ) : ℂ) ^ (-2 * ε) * conv (ren.Z 1 b a ε) φ y := by
    intro b
    rw [partonicPDFRenConv_two_eq ren rr rf hren]
    funext y
    have h2 : partonicPDFSum ren 2 a b rr ε = 0 := by
      by_cases hab : a = b
      · rw [← hab]; exact partonicPDFSum_two_fermion ren a hag rr ε
      · exact partonicPDFSum_two_of_ne ren a b rr ε hab
    rw [h2, conv_zero, zero_add, partonicKernel_tree, partonicPDFTreeWeight_eq_one a hag, ren.couplingPow_one_one]
    simp only [one_mul]
  unfold coeffEpsPairing
  rw [Finset.sum_range_one]
  simp only [Nat.sub_zero, mul_one, zero_lt_one, if_true, hren2, coeff_tree_eq_delta]
  have hc : ∀ (c : ℂ) (g : ℝ → ℂ), conv ⟨c, 0, 0⟩ g x = c * g x := fun c g => by simp [conv]
  simp only [hc]
  rw [Finset.sum_eq_single a]
  · rw [hε a hag, ite_eq_left rfl, sum_disTree_fermion]
    simp [partonicDISSum]
  · intro b _ hba
    by_cases hb : b = .gluon
    · have h0 : (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th b Γ i).delta) = 0 := by
        rw [sum_disTree_eq_sum_bornLabellings, hb]
        exact Finset.sum_empty
      rw [h0, zero_mul]
    · rw [hε b hb, ite_eq_right hba, conv_zero, mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **[P4.h14.g12]** `coeff` at order one is the choice for the pairing [A.1e] with the Born coefficients. -/
theorem coeff_one_eq {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D) (i : StructFn) (a : Parton th.nf)
    (rr rf : ℝ) : coeff ren 1 i a rr rf = chooseCoeff (IsCoeffLimit (coeffEpsPairing ren 1 i a rr rf
      (fun l b => if l < 1 then coeff ren l i b rr rf else 0))) := by
  unfold coeff
  rw [coeffRec]

end DISFact.HardKernel
