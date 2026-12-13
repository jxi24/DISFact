import DISFact.Assembly.Coefficient

/-!
# Chapter 8 — One-loop coefficient witness ([P5.1.h1]–[P5.1.h4])

Target-independent coefficient witness for the one-loop theorem `[P5.1]` `dis_factorization_oneLoop`
(`DISFact/Main.lean`): equals `coeff ren` [A.1] at `a_s` orders `j = 0, 1` and is `0` above order
`1`, so `[P5.1]` depends on coefficient regularity only at the two physical orders `j ≤ 1`
(`[P5.1.h2]`), not on all-order `[A.3]` `coeff_regular`.
-/

namespace DISFact

variable {th : QCDTheory} {D : DimReg}

/-- **[P5.1.h1]** One-loop coefficient witness: equals `coeff ren` at `a_s` orders `j = 0, 1` and
is `0` above order `1`, so `[P5.1]` depends on coefficient regularity only at `j ≤ 1` instead of
all-order `[A.3]`. -/
noncomputable def oneLoopCoeff (ren : MSbarScheme th D) (j : ℕ) (i : StructFn)
    (a : Parton th.nf) (rr rf : ℝ) : CoeffFn :=
  if j ≤ 1 then coeff ren j i a rr rf else 0

/-- **[P5.1.h2]** Regularity of the coefficient functions at the two physical one-loop
orders `j ≤ 1` (`j = 0, 1`): replaces all-order `[A.3]` `coeff_regular` in `[P5.1]`. -/
theorem coeff_regular_oneLoop (ren : MSbarScheme th D) (hren : ren.Valid) {j : ℕ} (hj : j ≤ 1)
    (i : StructFn) (a : Parton th.nf) (rr rf : ℝ) :
    (coeff ren j i a rr rf).Regular :=
  coeff_regular ren hren j i a rr rf

/-- **[P5.1.h3]** Every order of `oneLoopCoeff ren` is regular (`CoeffFn.Regular`): from
`[P5.1.h2]` for `j ≤ 1` and `[R.5b]` `CoeffFn.regular_zero` above order `1`. -/
theorem oneLoopCoeff_regular (ren : MSbarScheme th D) (hren : ren.Valid) (j : ℕ) (i : StructFn)
    (a : Parton th.nf) (rr rf : ℝ) :
    (oneLoopCoeff ren j i a rr rf).Regular := by
  unfold oneLoopCoeff
  split_ifs with hj
  · exact coeff_regular_oneLoop ren hren hj i a rr rf
  · exact CoeffFn.regular_zero

/-- **[P5.1.h4]** Agreement in the `[P5.1a]` factorized sum: for `k ≤ 2`, every `j` in
`Finset.range (k / 2 + 1)` obeys `j ≤ 1`, so the sum with `oneLoopCoeff ren` equals the sum with
`coeff ren`. -/
theorem sum_conv_oneLoopCoeff_eq (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x Q μr μf : ℝ) :
    (∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
        conv (oneLoopCoeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x) =
      ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
        conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x := by
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => ?_
  have hj1 : j ≤ 1 := by
    rw [Finset.mem_range] at hj
    omega
  simp [oneLoopCoeff, hj1]

end DISFact
