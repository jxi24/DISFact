import DISFact.Renorm.MSbar

/-!
# One and two independent Mellin arguments

The powers below are finite combinatorics. The convolution identities use the
totalized R.8 operation. For distributional applications check `Admissible` on
each active slot and `IteratedDomain` on an ordered pair of slots.
-/

namespace DISFact.ConvolutionSlots

/-- **[P4]** A hard power j and two PDF powers r, s, each triple counted once. -/
def orders (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (k / 2 + 1)) ×ˢ (Finset.range (k + 1) ×ˢ Finset.range (k + 1))).filter
    (fun p => 2 * p.1 + p.2.1 + p.2.2 = k)

/-- **[P4]** All solutions are represented, including odd PDF powers. -/
theorem mem_orders {k j r s : ℕ} :
    (j, r, s) ∈ orders k ↔ 2 * j + r + s = k := by
  simp only [orders, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- **[P4]** Nested summation bounds determine the last power uniquely. -/
theorem bounded_orders {k j r s : ℕ} :
    (j, r, s) ∈ orders k ↔ j ∈ Finset.range (k / 2 + 1) ∧
      r ∈ Finset.range (k - 2*j + 1) ∧ s = k - 2*j - r := by
  simp only [mem_orders, Finset.mem_range]
  omega

/-- **[P4]** Fixing the second PDF power at zero gives the DIS summation indices. -/
theorem dis_orders {k j r : ℕ} :
    (j, r, 0) ∈ orders k ↔ j ∈ Finset.range (k / 2 + 1) ∧ r = k - 2*j := by
  simp only [mem_orders, Finset.mem_range]
  omega

/-- **[P4]** Regression through two loops, including the mixed (0,1,1) term. -/
theorem orders_through_four :
    orders 0 = {(0,0,0)} ∧
    orders 1 = {(0,0,1), (0,1,0)} ∧
    orders 2 = {(0,0,2), (0,1,1), (0,2,0), (1,0,0)} ∧
    orders 3 = {(0,0,3), (0,1,2), (0,2,1), (0,3,0), (1,0,1), (1,1,0)} ∧
    orders 4 = {(0,0,4), (0,1,3), (0,2,2), (0,3,1), (0,4,0),
      (1,0,2), (1,1,1), (1,2,0), (2,0,0)} := by
  decide +kernel

/-- **[R.8]** A sufficient domain for the three actual interval integrals. -/
def Admissible (C : CoeffFn) (f : ℝ → ℂ) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧ C.Regular ∧
  IntervalIntegrable (fun z => C.plus z * (f (x / z) / z - f x)) MeasureTheory.volume x 1 ∧
  IntervalIntegrable C.plus MeasureTheory.volume 0 x ∧
  IntervalIntegrable (fun z => C.reg z * f (x / z) / z) MeasureTheory.volume x 1

/-- **[R.8]** Inner B convolution followed by A at independent fractions x and y.
No exchange of integration is implicit. -/
noncomputable def pair (A B : CoeffFn) (h : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  conv A (fun u => conv B (h u) y) x

/-- **[R.8]** Ordered distributional domain including the outer subtraction point.
For an exchange on a coupled test one still needs a joint integrability argument. -/
def IteratedDomain (A B : CoeffFn) (h : ℝ → ℝ → ℂ) (x y : ℝ) : Prop :=
  (∀ u ∈ Set.Icc x 1, Admissible B (h u) y) ∧
  Admissible A (fun u => conv B (h u) y) x

/-- **[R.8]** Multiplying by a fixed spectator value preserves the pairing domain. -/
theorem Admissible.mul {C : CoeffFn} {f : ℝ → ℂ} {x : ℝ} (h : Admissible C f x) (c : ℂ) :
    Admissible C (fun t => f t * c) x := by
  have hp : (fun z : ℝ => C.plus z * (f (x / z) * c / z - f x * c)) =
      fun z => C.plus z * (f (x / z) / z - f x) * c := by
    funext z
    ring
  have hr : (fun z : ℝ => C.reg z * (f (x / z) * c) / z) =
      fun z => C.reg z * f (x / z) / z * c := by
    funext z
    ring
  obtain ⟨hx, hC, hplus, htail, hreg⟩ := h
  refine ⟨hx, hC, ?_, htail, ?_⟩
  · rw [hp]
    exact hplus.mul_const c
  · rw [hr]
    exact hreg.mul_const c

/-- **[R.8]** Homogeneity holds even for totalized interval integrals. -/
theorem conv_mul (C : CoeffFn) (f : ℝ → ℂ) (x : ℝ) (c : ℂ) :
    conv C (fun t => f t * c) x = conv C f x * c := by
  have hp : (fun z : ℝ => C.plus z * (f (x / z) * c / z - f x * c)) =
      fun z => C.plus z * (f (x / z) / z - f x) * c := by
    funext z
    ring
  have hr : (fun z : ℝ => C.reg z * (f (x / z) * c) / z) =
      fun z => C.reg z * f (x / z) / z * c := by
    funext z
    ring
  unfold conv
  rw [hp, hr, intervalIntegral.integral_mul_const c, intervalIntegral.integral_mul_const c]
  ring

/-- **[R.8]** Separate one-slot domains suffice for a product test. -/
theorem domain_product {A B : CoeffFn} {f g : ℝ → ℂ} {x y : ℝ}
    (hf : Admissible A f x) (hg : Admissible B g y) :
    IteratedDomain A B (fun u v => f u * g v) x y := by
  constructor
  · intro u _
    simp_rw [mul_comm (f u)]
    exact hg.mul (f u)
  · have hi (u : ℝ) : conv B (fun v => f u * g v) y = f u * conv B g y := by
      simp_rw [mul_comm (f u)]
      exact conv_mul B g y (f u)
    simp_rw [hi]
    exact hf.mul (conv B g y)

/-- **[R.8]** For a product test each factor pairs against its own coefficient. -/
theorem pair_product (A B : CoeffFn) (f g : ℝ → ℂ) (x y : ℝ) :
    pair A B (fun u v => f u * g v) x y = conv A f x * conv B g y := by
  unfold pair
  have hi (u : ℝ) : conv B (fun v => f u * g v) y = f u * conv B g y := by
    simp_rw [mul_comm (f u)]
    exact conv_mul B g y (f u)
  simp_rw [hi]
  exact conv_mul A f x _

/-- **[R.8]** Slot exchange for separable tests uses no Fubini assumption. -/
theorem pair_product_swap (A B : CoeffFn) (f g : ℝ → ℂ) (x y : ℝ) :
    pair A B (fun u v => f u * g v) x y = pair B A (fun v u => g v * f u) y x := by
  rw [pair_product, pair_product, mul_comm]

/-- **[R.9]** A delta in the second slot recovers the active DIS convolution. -/
theorem pair_delta_right (A : CoeffFn) (h : ℝ → ℝ → ℂ) (x y : ℝ) :
    pair A CoeffFn.deltaOne h x y = conv A (fun u => h u y) x := by
  simp only [pair, conv_deltaOne]

/-- **[R.9]** A delta in the first slot recovers the other DIS convolution. -/
theorem pair_delta_left (B : CoeffFn) (h : ℝ → ℝ → ℂ) (x y : ℝ) :
    pair CoeffFn.deltaOne B h x y = conv B (h x) y := by
  exact conv_deltaOne (fun u => conv B (h u) y) x

end DISFact.ConvolutionSlots
