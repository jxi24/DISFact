import DISFact.Assembly.OneLoopCoeff

namespace DISFact

variable {th : QCDTheory} {D : DimReg}

/-- **[A.1g]** Either successful branch of the tie-break returns a witness. -/
theorem chooseCoeff_spec_of_exists {P : CoeffFn → Prop} (h : ∃ C, P C) :
    P (chooseCoeff P) := by
  unfold chooseCoeff
  split_ifs with hd
  · exact hd.choose_spec
  · exact h.choose_spec

variable (ren : MSbarScheme th D) (i : StructFn) (rr rf : ℝ)

/-- **[A.1h]** The recursion guard is invisible inside the subtraction sum. -/
theorem coeff_eq_chooseCoeff (j : ℕ) (a : Parton th.nf) :
    coeff ren j i a rr rf = chooseCoeff (IsCoeffLimit
      (coeffEpsPairing ren j i a rr rf (fun l b => coeff ren l i b rr rf))) := by
  unfold coeff
  rw [coeffRec]
  apply congrArg chooseCoeff
  apply congrArg IsCoeffLimit
  funext ε φ x
  unfold coeffEpsPairing
  refine congrArg (fun z : ℂ => conv (partonicDISSum ren (2 * j) a i 1 rr ε) φ x - z) ?_
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [ite_eq_left (Finset.mem_range.mp hl)]

/-- **[A.1]** Through any fixed order, existence of a regular limit given all
lower-order limits suffices for the actual recursive choices to realize those limits. -/
theorem coeff_limits_through (J : ℕ)
    (step : ∀ j ≤ J, (∀ l < j, ∀ b, IsCoeffLimit
      (coeffEpsPairing ren l i b rr rf (fun m c => coeff ren m i c rr rf))
      (coeff ren l i b rr rf)) → ∀ a, ∃ C, IsCoeffLimit
      (coeffEpsPairing ren j i a rr rf (fun m c => coeff ren m i c rr rf)) C) :
    ∀ j ≤ J, ∀ a, IsCoeffLimit
      (coeffEpsPairing ren j i a rr rf (fun m c => coeff ren m i c rr rf))
      (coeff ren j i a rr rf) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj a
    rw [coeff_eq_chooseCoeff ren i rr rf j a]
    exact chooseCoeff_spec_of_exists (step j hj (fun l hl => ih l hl (by omega)) a)

/-- **[A.1e]** At two loops the subtractions use the order-four PDF with the
Born coefficient and the order-two PDF with the one-loop coefficient. -/
theorem coeffEpsPairing_two (a : Parton th.nf) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    coeffEpsPairing ren 2 i a rr rf (fun m c => coeff ren m i c rr rf) ε φ x =
      conv (partonicDISSum ren 4 a i 1 rr ε) φ x -
        ((∑ b, conv (coeff ren 0 i b rr rf) (partonicPDFRenConv ren 4 a b rf rr ε φ) x) +
         (∑ b, conv (coeff ren 1 i b rr rf) (partonicPDFRenConv ren 2 a b rf rr ε φ) x)) := by
  simp [coeffEpsPairing, Finset.sum_range_succ]

/-- **[A.1e]** The existing one-loop witness supplies every subtraction needed
at two loops, independently of the choice of the order-two coefficient. -/
theorem coeffEpsPairing_two_oneLoopCoeff (a : Parton th.nf) :
    coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf) =
      coeffEpsPairing ren 2 i a rr rf (fun m c => coeff ren m i c rr rf) := by
  funext ε φ x
  simp [coeffEpsPairing, Finset.sum_range_succ, oneLoopCoeff]

/-- **[A.1]** A regular limit computed using the one-loop witness suffices to
identify the pairing of the recursively selected two-loop coefficient. -/
theorem coeff_two_isLimit (a : Parton th.nf)
    (h : ∃ C, IsCoeffLimit
      (coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf)) C) :
    IsCoeffLimit (coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf))
      (coeff ren 2 i a rr rf) := by
  rw [coeffEpsPairing_two_oneLoopCoeff] at h ⊢
  rw [coeff_eq_chooseCoeff ren i rr rf 2 a]
  exact chooseCoeff_spec_of_exists h

/-- **[A.1f]** Two representatives of the same regulated limit act identically
on smooth tests in the open interval, even when their fields differ. -/
theorem IsCoeffLimit.conv_eq_of_same_pair {pair : ℂ → (ℝ → ℂ) → ℝ → ℂ}
    {C C' : CoeffFn} (h : IsCoeffLimit pair C) (h' : IsCoeffLimit pair C')
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    conv C φ x = conv C' φ x :=
  tendsto_nhds_unique (h.2 φ hφ x hx) (h'.2 φ hφ x hx)

/-- **[A.1]** An explicit two-loop limit computed from the one-loop subtraction
can replace the recursive choice when paired with a smooth test. -/
theorem conv_coeff_two_eq_of_limit (a : Parton th.nf) {C : CoeffFn}
    (h : IsCoeffLimit
      (coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf)) C)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    conv (coeff ren 2 i a rr rf) φ x = conv C φ x :=
  (coeff_two_isLimit ren i rr rf a ⟨C, h⟩).conv_eq_of_same_pair h φ hφ x hx

/-- **[P5.F]** At even order, only the last term of the factorized sum
requires the new hard coefficient. Its PDF is at tree level. -/
theorem sum_conv_coeff_even (T : TargetSubgraph th.nf) (j : ℕ) (x μr μf : ℝ) :
    (∑ m ∈ Finset.range (2 * j / 2 + 1), ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (2 * j - 2 * m) a μf μr) x) =
    (∑ m ∈ Finset.range j, ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (2 * j - 2 * m) a μf μr) x) +
    ∑ a : Parton th.nf, conv (coeff ren j i a rr rf) (pdf ren T 0 a μf μr) x := by
  rw [show 2 * j / 2 = j by omega, Finset.sum_range_succ, Nat.sub_self]

/-- **[P5.F]** At coupling power four the full sum extends the sum using the
one-loop witness by precisely the two-loop coefficient against the tree PDF. -/
theorem sum_conv_coeff_four (T : TargetSubgraph th.nf) (x μr μf : ℝ) :
    (∑ m ∈ Finset.range (4 / 2 + 1), ∑ a : Parton th.nf,
      conv (coeff ren m i a rr rf) (pdf ren T (4 - 2 * m) a μf μr) x) =
    (∑ m ∈ Finset.range (4 / 2 + 1), ∑ a : Parton th.nf,
      conv (oneLoopCoeff ren m i a rr rf) (pdf ren T (4 - 2 * m) a μf μr) x) +
    ∑ a : Parton th.nf, conv (coeff ren 2 i a rr rf) (pdf ren T 0 a μf μr) x := by
  simp [Finset.sum_range_succ, oneLoopCoeff, conv_zero]

/-- **[H2.d5]** At coupling power four the only off-diagonal coefficient
that can contribute is the coefficient of order two in the first power.
The kernel argument covers both target and partonic PDF convolutions. -/
theorem pdfKernel_four (p : ℕ → ℕ → ℂ) (hp : ∀ m > 0, p 0 m = 0)
    (h0 : p 0 0 = 1) (K : ℕ → ℕ → Parton th.nf → ℂ) :
    (∑ m ∈ Finset.range (4 / 2 + 1), ∑ j ∈ Finset.range (m + 1), ∑ c,
      p j m * K j (4 - 2 * m) c) =
    (∑ c, K 0 4 c) + (∑ c, p 1 1 * K 1 2 c) +
      ((∑ c, p 1 2 * K 1 0 c) + ∑ c, p 2 2 * K 2 0 c) := by
  simp [Finset.sum_range_succ, hp, h0]

/-- **[A.1d]** The two-loop partonic PDF paired with a test function.
The first off-diagonal coupling coefficient multiplies only the tree-level bare PDF. -/
theorem partonicPDFRenConv_four (a b : Parton th.nf) (μf μr : ℝ) (ε : ℂ)
    (φ : ℝ → ℂ) (y : ℝ) :
    partonicPDFRenConv ren 4 a b μf μr ε φ y =
      (∑ c, conv (ren.Z 0 b c ε) (conv (partonicPDFSum ren 4 a c μr ε) φ) y) +
      (∑ c, ren.couplingPow 1 1 ε (μf / μr) *
        conv (ren.Z 1 b c ε) (conv (partonicPDFSum ren 2 a c μr ε) φ) y) +
      ((∑ c, ren.couplingPow 1 2 ε (μf / μr) *
        conv (ren.Z 1 b c ε) (conv (partonicPDFSum ren 0 a c μr ε) φ) y) +
       ∑ c, ren.couplingPow 2 2 ε (μf / μr) *
        conv (ren.Z 2 b c ε) (conv (partonicPDFSum ren 0 a c μr ε) φ) y) := by
  exact pdfKernel_four (th := th) (fun j m => ren.couplingPow j m ε (μf / μr))
    (fun _ hm => ren.couplingPow_zero_of_pos hm ε _) (ren.couplingPow_zero_zero ε _)
    (fun j k c => conv (ren.Z j b c ε) (conv (partonicPDFSum ren k a c μr ε) φ) y)

/-- **[H2.d5]** The target PDF has the same four terms as the partonic PDF
before taking the regulator limit. -/
theorem MSbarScheme.pdfRenEps_four (T : TargetSubgraph th.nf) (a : Parton th.nf)
    (μf μr : ℝ) (ε : ℂ) (x : ℝ) :
    ren.pdfRenEps T 4 a μf μr ε x =
      (∑ c, conv (ren.Z 0 a c ε) (ren.pdfBare T 4 c μr ε) x) +
      (∑ c, ren.couplingPow 1 1 ε (μf / μr) *
        conv (ren.Z 1 a c ε) (ren.pdfBare T 2 c μr ε) x) +
      ((∑ c, ren.couplingPow 1 2 ε (μf / μr) *
        conv (ren.Z 1 a c ε) (ren.pdfBare T 0 c μr ε) x) +
       ∑ c, ren.couplingPow 2 2 ε (μf / μr) *
        conv (ren.Z 2 a c ε) (ren.pdfBare T 0 c μr ε) x) := by
  exact pdfKernel_four (th := th) (fun j m => ren.couplingPow j m ε (μf / μr))
    (fun _ hm => ren.couplingPow_zero_of_pos hm ε _) (ren.couplingPow_zero_zero ε _)
    (fun j k c => conv (ren.Z j a c ε) (ren.pdfBare T k c μr ε) x)

/-- **[H2.d5]** The order-zero kernel acts as the identity in both order-four
PDF expansions. The input family can already include a test convolution. -/
theorem sum_conv_Z_zero_eq (hren : ren.Valid) (a : Parton th.nf) (ε : ℂ)
    (f : Parton th.nf → ℝ → ℂ) (x : ℝ) :
    (∑ c, conv (ren.Z 0 a c ε) (f c) x) = f a x := by
  rw [Finset.sum_eq_single a]
  · simp [hren.Z_zero, conv_deltaOne]
  · intro c _ hc
    simp [hren.Z_zero, Ne.symm hc, conv_zero]
  · simp

end DISFact
