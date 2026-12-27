import DISFact.Assembly.OneLoopCoeff

namespace DISFact

variable {th : QCDTheory} {D : DimReg}
variable (ren : MSbarScheme th D) (i : StructFn) (rr rf : ℝ)

/-- **[P5.F]** At odd coupling power the highest hard coefficient multiplies
the order-one PDF. No vanishing assumption on odd PDF orders is needed. -/
theorem sum_conv_coeff_odd (T : TargetSubgraph th.nf) (j : ℕ) (x μr μf : ℝ) :
    (∑ m ∈ Finset.range ((2 * j + 1) / 2 + 1), ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (2 * j + 1 - 2 * m) a μf μr) x) =
    (∑ m ∈ Finset.range j, ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (2 * j + 1 - 2 * m) a μf μr) x) +
    ∑ a : Parton th.nf, conv (coeff ren j i a rr rf) (pdf ren T 1 a μf μr) x := by
  rw [show (2 * j + 1) / 2 = j by omega, Finset.sum_range_succ,
    show 2 * j + 1 - 2 * j = 1 by omega]

/-- **[P5.F]** Any witness agreeing through hard order J gives the full
factorized sum through coupling power 2J+1, including the odd endpoint. -/
theorem sum_conv_coeff_eq_of_agree (T : TargetSubgraph th.nf) {J k : ℕ}
    (hk : k ≤ 2 * J + 1) (C : ℕ → Parton th.nf → CoeffFn)
    (hC : ∀ m ≤ J, ∀ a, C m a = coeff ren m i a rr rf) (x μr μf : ℝ) :
    (∑ m ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
      conv (C m a) (pdf ren T (k - 2 * m) a μf μr) x) =
    ∑ m ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (k - 2 * m) a μf μr) x := by
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mem_range] at hm
  rw [hC m (by omega) a]

/-- **[P5.F]** The existing one-loop coefficient witness also suffices for
the factorized sum at coupling power three. This leaves the power bound open. -/
theorem sum_conv_oneLoopCoeff_three (T : TargetSubgraph th.nf) (x μr μf : ℝ) :
    (∑ m ∈ Finset.range (3 / 2 + 1), ∑ a : Parton th.nf,
      conv (oneLoopCoeff ren m i a rr rf) (pdf ren T (3 - 2 * m) a μf μr) x) =
    ∑ m ∈ Finset.range (3 / 2 + 1), ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (3 - 2 * m) a μf μr) x := by
  refine sum_conv_coeff_eq_of_agree ren i rr rf T (J := 1) (k := 3) (by omega)
    (fun m a => oneLoopCoeff ren m i a rr rf) ?_ x μr μf
  intro m hm a
  simp [oneLoopCoeff, hm]

end DISFact
