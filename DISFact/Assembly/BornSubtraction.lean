import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.CoefficientInduction

namespace DISFact

variable {th : QCDTheory} {D : DimReg}
variable (ren : MSbarScheme th D) (i : StructFn) (rr rf : ℝ)

/-- **[A.1e]** The Born coefficient acts pointwise even on a regulated PDF
for which no test-function regularity has been established. -/
theorem conv_coeff_tree_eq_delta_mul (b : Parton th.nf) (f : ℝ → ℂ) (x : ℝ) :
    conv (coeff ren 0 i b rr rf) f x = (coeff ren 0 i b rr rf).delta * f x := by
  rw [coeff_tree_eq_delta]
  simp [conv]

/-- **[A.1e]** In every positive hard order the highest PDF order enters
pointwise with the Born weight. All other PDF orders are at most 2j. -/
theorem coeffEpsPairing_succ_born (j : ℕ) (a : Parton th.nf) (ε : ℂ)
    (φ : ℝ → ℂ) (x : ℝ) :
    coeffEpsPairing ren (j + 1) i a rr rf (fun m c => coeff ren m i c rr rf) ε φ x =
      conv (partonicDISSum ren (2 * (j + 1)) a i 1 rr ε) φ x -
        ((∑ b, (coeff ren 0 i b rr rf).delta *
          partonicPDFRenConv ren (2 * (j + 1)) a b rf rr ε φ x) +
         ∑ m ∈ Finset.range j, ∑ b, conv (coeff ren (m + 1) i b rr rf)
           (partonicPDFRenConv ren (2 * (j - m)) a b rf rr ε φ) x) := by
  unfold coeffEpsPairing
  rw [Finset.sum_range_succ']
  simp [conv_coeff_tree_eq_delta_mul]
  exact add_comm _ _

/-- **[A.1d]** At coupling power two only the diagonal first-order
factor enters. Function equality allows rewriting inside a convolution
without distributing that convolution over a sum. -/
theorem partonicPDFRenConv_two_eq (hren : ren.Valid) (a b : Parton th.nf)
    (ε : ℂ) (φ : ℝ → ℂ) :
    partonicPDFRenConv ren 2 a b rf rr ε φ = fun y =>
      conv (partonicPDFSum ren 2 a b rr ε) φ y +
        ren.couplingPow 1 1 ε (rf / rr) * ∑ c,
          conv (ren.Z 1 b c ε) (conv (partonicPDFSum ren 0 a c rr ε) φ) y := by
  funext y
  have hzero := sum_conv_Z_zero_eq ren hren b ε
    (fun c => conv (partonicPDFSum ren 2 a c rr ε) φ) y
  simp only [partonicPDFRenConv, show 2 / 2 + 1 = 2 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.mul_sum]
  simp [MSbarScheme.couplingPowDiagonal, ren.couplingPow_zero_of_pos, hzero]

/-- **[A.1d]** Separate the off-diagonal coupling contribution from the
order-four PDF. The kernel K has no coupling re-expansion factors. -/
theorem partonicPDFRenConv_four_split (hren : ren.Valid) (a b : Parton th.nf)
    (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    let K := fun j k => ∑ c, conv (ren.Z j b c ε)
      (conv (partonicPDFSum ren k a c rr ε) φ) x
    partonicPDFRenConv ren 4 a b rf rr ε φ x =
      (conv (partonicPDFSum ren 4 a b rr ε) φ x +
       ren.couplingPow 1 1 ε (rf / rr) * K 1 2 +
       ren.couplingPow 2 2 ε (rf / rr) * K 2 0) +
       ren.couplingPow 1 2 ε (rf / rr) * K 1 0 := by
  dsimp only
  rw [partonicPDFRenConv_four, sum_conv_Z_zero_eq ren hren b ε
    (fun c => conv (partonicPDFSum ren 4 a c rr ε) φ) x]
  simp only [Finset.mul_sum]
  ring

/-- **[A.1e]** Exact dependence of the two-loop subtraction on the first
off-diagonal coupling coefficient. Its multiplier uses only Born hard weights,
the first PDF counterterm and the bare tree PDF. -/
theorem coeffEpsPairing_two_split (hren : ren.Valid) (a : Parton th.nf)
    (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    let w := fun b => (coeff ren 0 i b rr rf).delta
    let K := fun b j k => ∑ c, conv (ren.Z j b c ε)
      (conv (partonicPDFSum ren k a c rr ε) φ) x
    let diag := fun b => conv (partonicPDFSum ren 4 a b rr ε) φ x +
      ren.couplingPow 1 1 ε (rf / rr) * K b 1 2 +
      ren.couplingPow 2 2 ε (rf / rr) * K b 2 0
    coeffEpsPairing ren 2 i a rr rf (fun m c => coeff ren m i c rr rf) ε φ x =
      conv (partonicDISSum ren 4 a i 1 rr ε) φ x -
        ((∑ b, w b * diag b) + ∑ b, conv (coeff ren 1 i b rr rf)
          (fun y => conv (partonicPDFSum ren 2 a b rr ε) φ y +
            ren.couplingPow 1 1 ε (rf / rr) * ∑ c,
              conv (ren.Z 1 b c ε) (conv (partonicPDFSum ren 0 a c rr ε) φ) y) x) -
        ren.couplingPow 1 2 ε (rf / rr) * ∑ b, w b * K b 1 0 := by
  dsimp only
  rw [coeffEpsPairing_two]
  simp only [conv_coeff_tree_eq_delta_mul, partonicPDFRenConv_four_split ren rr rf hren,
    partonicPDFRenConv_two_eq ren rr rf hren, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  ring

end DISFact
