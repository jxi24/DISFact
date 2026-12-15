import DISFact.Assembly.Coefficient
import DISFact.Graphs.TreePdfCollins

/-!
# Born matching in P4

The hard cut fixes an incoming momentum fraction. The tree coefficient acts by evaluating
the target PDF at the argument of the convolution.
-/

namespace DISFact

open Filter Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h1]** At positive finite `Q`, the fraction fixed by the projected Born cut of a
massive target is strictly smaller than Bjorken `x` (Q9, B68). -/
theorem bornCutFraction_lt_bjorken (T : TargetSubgraph th.nf) {x Q : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) :
    -(GE.photonMom T.Pplus T.m x Q).plus / T.Pplus < x := by
  have hm := T.m_pos
  have hcor : 0 < 4 * x ^ 2 * T.m ^ 2 / Q ^ 2 := by positivity
  have hs := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
    (show 1 < 1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2 by linarith)
  rw [Real.sqrt_one] at hs
  simp only [GE.photonMom, neg_neg, mul_div_cancel_right₀ _ T.Pplus_pos.ne']
  unfold GE.xNachtmann
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hx (sub_pos.mpr hs)]

end DISFact
