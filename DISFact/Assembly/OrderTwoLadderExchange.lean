import DISFact.DimReg.SplitMixtureSum
import DISFact.Assembly.OrderTwoLadderPdf

/-!
# [P4.h11.c3.g] The order of integration in the ladder

The integrand `ladKer` of the ladder in the target leg `p = (p⁺, m, k_T)` and the struck quark's
transverse momentum `v`, with weights `B` that depend on `p` only. In `w = v − z k_T`, `z = X/p⁺`, it is
the two-denominator form [P4.h11.c3.e5.d1], so its continued transverse integral is known at fixed `p`
(DIS side) and for the integral over `m` (PDF side). Both orders of integration agree for weights with
the bounds of H3.
-/

namespace DISFact

namespace OrderTwo

open Complex MeasureTheory Set Filter Topology DR

/-- **[P4.h11.c3.g.d1]** Size of the target leg variables `y = (m, k_T)`. -/
noncomputable def legSize (y : LF.Momentum) : ℝ := 1 + |y.1| + ‖y.2‖ ^ 2

/-- **[P4.h11.c3.g.h1]** Bounds by the size of the leg variables. -/
theorem legSize_bounds (y : LF.Momentum) :
    1 ≤ legSize y ∧ |y.1| ≤ legSize y ∧ ‖y.2‖ ^ 2 ≤ legSize y ∧ ‖y.2‖ ≤ legSize y := by
  unfold legSize
  have h1 := abs_nonneg y.1
  have h2 := sq_nonneg ‖y.2‖
  exact ⟨by linarith, by linarith, by linarith, by nlinarith [sq_nonneg (‖y.2‖ - 1)]⟩

/-- **[P4.h11.c3.g.d2] Weights of the ladder:** continuous for `X < p⁺ < P⁺`, zero for `p⁺ > P⁺`, and of
rapid decay in `(m, k_T)`, uniformly in `X < p⁺ ≤ P₁` for every `P₁ < P⁺`; of decay with the one power `σ₀ > 3`
uniformly in `p⁺ > X`. -/
structure LadderAmp (σ₀ X P : ℝ) (B : ℝ → LF.Momentum → ℂ) : Prop where
  /-- the power up to `p⁺ = P⁺` -/
  three_lt : 3 < σ₀
  /-- continuity inside the support -/
  cont : ContinuousOn (fun y : LF.Momentum × ℝ => B y.2 y.1) (univ ×ˢ Ioo X P)
  /-- support -/
  supp : ∀ p, P < p → ∀ y, B p y = 0
  /-- rapid decay away from `p⁺ = P⁺` -/
  decay : ∀ P₁, P₁ < P → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, X < p → p ≤ P₁ → ∀ y, ‖B p y‖ * legSize y ^ N ≤ C
  /-- decay with one power up to `p⁺ = P⁺` -/
  decay_top : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, X < p → ∀ y, ‖B p y‖ * legSize y ^ σ₀ ≤ C

/-- **[P4.h11.c3.g.h2a]** A weight has rapid decay at each fixed `p⁺ ≠ P⁺`. -/
theorem LadderAmp.decay_at {σ₀ X P p : ℝ} {B : ℝ → LF.Momentum → ℂ} (hB : LadderAmp σ₀ X P B) (hp : X < p) (hpP : p ≠ P)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖B p y‖ * legSize y ^ N ≤ C := by
  rcases lt_or_gt_of_ne hpP with h | h
  · obtain ⟨C, hC0, hC⟩ := hB.decay p h N
    exact ⟨C, hC0, hC p hp le_rfl⟩
  · exact ⟨0, le_rfl, fun y => by rw [hB.supp p h y, norm_zero, zero_mul]⟩

/-- **[P4.h11.c3.g.h2b]** Bound of a finite linear combination from bounds of the terms with a common weight. -/
theorem norm_sum_mul_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) {F : ι → ℂ} {C : ι → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ i ∈ S, ‖F i‖ * w ≤ C i) : ‖∑ i ∈ S, F i * c i‖ * w ≤ ∑ i ∈ S, C i * ‖c i‖ :=
  calc ‖∑ i ∈ S, F i * c i‖ * w ≤ (∑ i ∈ S, ‖F i * c i‖) * w := mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw
    _ = ∑ i ∈ S, ‖F i‖ * w * ‖c i‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [norm_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (norm_nonneg _)

/-- **[P4.h11.c3.g.h2]** Finite linear combinations of weights are weights. -/
theorem LadderAmp.sum {ι : Type*} (S : Finset ι) {σ₀ X P : ℝ} (hσ : 3 < σ₀) (c : ι → ℂ) {B : ι → ℝ → LF.Momentum → ℂ}
    (h : ∀ i ∈ S, LadderAmp σ₀ X P (B i)) : LadderAmp σ₀ X P fun p y => ∑ i ∈ S, B i p y * c i where
  three_lt := hσ
  cont := continuousOn_finsetSum S fun i hi => (h i hi).cont.mul continuousOn_const
  supp p hp y := Finset.sum_eq_zero fun i hi => by rw [(h i hi).supp p hp y, zero_mul]
  decay P₁ hP₁ N := by
    classical
    choose! C hC0 hC using fun i hi => (h i hi).decay P₁ hP₁ N
    exact ⟨∑ i ∈ S, C i * ‖c i‖, Finset.sum_nonneg fun i hi => mul_nonneg (hC0 i hi) (norm_nonneg _),
      fun p hp hp1 y => norm_sum_mul_le S c (pow_nonneg (zero_le_one.trans (legSize_bounds y).1) N)
        fun i hi => hC i hi p hp hp1 y⟩
  decay_top := by
    classical
    choose! C hC0 hC using fun i hi => (h i hi).decay_top
    exact ⟨∑ i ∈ S, C i * ‖c i‖, Finset.sum_nonneg fun i hi => mul_nonneg (hC0 i hi) (norm_nonneg _),
      fun p hp y => norm_sum_mul_le S c (Real.rpow_nonneg (zero_le_one.trans (legSize_bounds y).1) _)
        fun i hi => hC i hi p hp y⟩

/-- **[P4.h11.c3.g.d3]** Virtuality `k² = 2X(m − l⁻) − v² − ρ²` of the struck quark, `l` on shell. -/
noncomputable def ladVirt (X p m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  2 * X * (m - pdfGluonMinus X (p, kT) v ρ) - ‖v‖ ^ 2 - ρ ^ 2

/-- **[P4.h11.c3.g.d4] The integrand of the ladder** in the target leg `(p, m, k_T)` and the struck
quark's transverse momentum `(v, ρ)`, for weights `B₀`, `B₂`, `B₁`. -/
noncomputable def ladKer (X η : ℝ) (B₀ B₂ : ℝ → LF.Momentum → ℂ) (B₁ : Fin 2 → ℝ → LF.Momentum → ℂ)
    (p m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  (LF.cutFactor (p - X) : ℂ) *
    ((B₀ p (m, kT) + ((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) * B₂ p (m, kT) + ∑ j, ((v j : ℝ) : ℂ) * B₁ j p (m, kT)) /
      (((ladVirt X p m kT v ρ : ℝ) + I * η) * ((ladVirt X p m kT v ρ : ℝ) - I * η)))

/-- **[P4.h11.c3.g.d5]** The complex masses `μ_± = (1 − z)(z k_T² − 2Xm ∓ iη)`, `s = ±1`. -/
noncomputable def ladMass (X η s p : ℝ) (y : LF.Momentum) : ℂ :=
  ((1 - X / p : ℝ) : ℂ) * (((X / p * ‖y.2‖ ^ 2 - 2 * X * y.1 : ℝ) : ℂ) - s * η * I)

/-- **[P4.h11.c3.g.d6]** Weight of the constant term. -/
noncomputable def ladA0 (X : ℝ) (B₀ B₂ : ℝ → LF.Momentum → ℂ) (B₁ : Fin 2 → ℝ → LF.Momentum → ℂ)
    (p : ℝ) (y : LF.Momentum) : ℂ :=
  ((LF.cutFactor (p - X) * (1 - X / p) ^ 2 : ℝ) : ℂ) *
    (B₀ p y + (((X / p) ^ 2 * ‖y.2‖ ^ 2 : ℝ) : ℂ) * B₂ p y + ∑ j, ((X / p * y.2 j : ℝ) : ℂ) * B₁ j p y)

/-- **[P4.h11.c3.g.d7]** Weight of `W`. -/
noncomputable def ladA2 (X : ℝ) (B₂ : ℝ → LF.Momentum → ℂ) (p : ℝ) (y : LF.Momentum) : ℂ :=
  ((LF.cutFactor (p - X) * (1 - X / p) ^ 2 : ℝ) : ℂ) * B₂ p y

/-- **[P4.h11.c3.g.d8]** Weights of the terms linear in `w`. -/
noncomputable def ladA1 (X : ℝ) (B₂ : ℝ → LF.Momentum → ℂ) (B₁ : Fin 2 → ℝ → LF.Momentum → ℂ)
    (p : ℝ) (y : LF.Momentum) : Option (Fin 2) → ℂ
  | none => ((LF.cutFactor (p - X) * (1 - X / p) ^ 2 * (2 * (X / p)) : ℝ) : ℂ) * B₂ p y
  | some j => ((LF.cutFactor (p - X) * (1 - X / p) ^ 2 : ℝ) : ℂ) * B₁ j p y

/-- **[P4.h11.c3.g.d9]** Directions of the terms linear in `w`. -/
noncomputable def ladDir (kT : EuclideanSpace ℝ (Fin 2)) : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => kT
  | some j => EuclideanSpace.single j 1

/-- **[P4.h11.c3.g.h3]** `k² = 2Xm − z k_T² − W/(1 − z)`, `W = (v − z k_T)² + ρ²`. -/
theorem ladVirt_eq {X p : ℝ} (hX : 0 < X) (hp : X < p) (m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    ladVirt X p m kT v ρ * (1 - X / p) =
      -((‖v - (X / p) • kT‖ ^ 2 + ρ ^ 2) + (1 - X / p) * (X / p * ‖kT‖ ^ 2 - 2 * X * m)) := by
  have hp0 : p ≠ 0 := (hX.trans hp).ne'
  have hl : p - X ≠ 0 := sub_ne_zero.2 hp.ne'
  unfold ladVirt pdfGluonMinus LF.onShellMinus
  dsimp only
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    real_inner_comm v kT]
  field_simp
  ring

/-- **[P4.h11.c3.g.h4] The integrand in the variable `w = v − z k_T`** has the form of [P4.h11.c3.e5.d1]. -/
theorem ladKer_eq {X p η : ℝ} (hX : 0 < X) (hp : X < p) (B₀ B₂ : ℝ → LF.Momentum → ℂ)
    (B₁ : Fin 2 → ℝ → LF.Momentum → ℂ) (m : ℝ) (kT v w : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (hw : w = v - (X / p) • kT) :
    ladKer X η B₀ B₂ B₁ p m kT v ρ =
      (ladA0 X B₀ B₂ B₁ p (m, kT) + ladA2 X B₂ p (m, kT) * ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) +
        ∑ j ∈ (Finset.univ : Finset (Option (Fin 2))),
          ((inner ℝ (ladDir kT j) w : ℝ) : ℂ) * ladA1 X B₂ B₁ p (m, kT) j) /
      ((((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + ladMass X η 1 p (m, kT)) *
        (((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + ladMass X η (-1) p (m, kT))) := by
  have hp0 : 0 < p := hX.trans hp
  have ht : 0 < 1 - X / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have htc : ((1 - X / p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hS := ladVirt_eq hX hp m kT v ρ
  rw [← hw] at hS
  have hS' : ((ladVirt X p m kT v ρ : ℝ) : ℂ) * ((1 - X / p : ℝ) : ℂ) =
      -(((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + ((1 - X / p : ℝ) : ℂ) *
        ((X / p * ‖kT‖ ^ 2 - 2 * X * m : ℝ) : ℂ)) := by exact_mod_cast hS
  have e1 : ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + ladMass X η 1 p (m, kT) =
      -(((1 - X / p : ℝ) : ℂ) * ((ladVirt X p m kT v ρ : ℝ) + I * η)) := by
    unfold ladMass; push_cast at hS' ⊢; linear_combination hS'
  have e2 : ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + ladMass X η (-1) p (m, kT) =
      -(((1 - X / p : ℝ) : ℂ) * ((ladVirt X p m kT v ρ : ℝ) - I * η)) := by
    unfold ladMass; push_cast at hS' ⊢; linear_combination hS'
  have hv : v = w + (X / p) • kT := by rw [hw]; abel
  have n1 : ((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) = ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) +
      ((2 * (X / p) * inner ℝ kT w : ℝ) : ℂ) + (((X / p) ^ 2 * ‖kT‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm kT w]
    push_cast; ring
  have n2 : ∀ j, ((v j : ℝ) : ℂ) = ((w j : ℝ) : ℂ) + ((X / p * kT j : ℝ) : ℂ) := by
    intro j; rw [hv]; simp
  rw [e1, e2, neg_mul_neg, Fintype.sum_option]
  unfold ladKer ladA0 ladA2 ladA1 ladDir
  dsimp only
  rw [n1]
  simp only [n2, EuclideanSpace.inner_single_left, map_one, one_mul, Fin.sum_univ_two]
  rw [show ((1 - X / p : ℝ) : ℂ) * ((ladVirt X p m kT v ρ : ℝ) + I * η) *
      (((1 - X / p : ℝ) : ℂ) * ((ladVirt X p m kT v ρ : ℝ) - I * η)) =
      ((1 - X / p : ℝ) : ℂ) ^ 2 * (((ladVirt X p m kT v ρ : ℝ) + I * η) *
        ((ladVirt X p m kT v ρ : ℝ) - I * η)) by ring,
    ← mul_div_assoc, ← mul_div_mul_left _ _ (pow_ne_zero 2 htc)]
  congr 1
  push_cast
  ring

/-! ### The weights at fixed `(p⁺, k_T)` -/

/-- **[P4.h11.c3.g.h5]** Size of the masses. -/
theorem norm_ladMass_le {X p η s : ℝ} (hX : 0 < X) (hp : X < p) (hη : 0 < η) (hs : |s| = 1)
    (y : LF.Momentum) : ‖ladMass X η s p y‖ ≤ (1 + 2 * X + η) * legSize y := by
  have hp0 : 0 < p := hX.trans hp
  have hz0 : 0 < X / p := div_pos hX hp0
  have hz1 : X / p < 1 := (div_lt_one hp0).2 hp
  obtain ⟨h1, h2, h3, -⟩ := legSize_bounds y
  have ha : ‖((1 - X / p : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hb : ‖((X / p * ‖y.2‖ ^ 2 - 2 * X * y.1 : ℝ) : ℂ) - s * η * I‖ ≤ (1 + 2 * X + η) * legSize y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, hs, abs_of_pos hη]
    have h4 : |X / p * ‖y.2‖ ^ 2 - 2 * X * y.1| ≤ ‖y.2‖ ^ 2 + 2 * X * |y.1| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hz0, abs_of_nonneg (sq_nonneg ‖y.2‖), abs_of_pos (by positivity :
        0 < 2 * X)]
      nlinarith [sq_nonneg ‖y.2‖]
    nlinarith
  unfold ladMass
  rw [norm_mul]
  calc _ ≤ 1 * ((1 + 2 * X + η) * legSize y) := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **[P4.h11.c3.g.h6]** The masses keep the distance `η(1 − z)` to the real axis. -/
theorem ladMass_im (X η s p : ℝ) (y : LF.Momentum) :
    (ladMass X η s p y).im = -(s * η * (1 - X / p)) := by
  have h : ladMass X η s p y = (((1 - X / p) * (X / p * ‖y.2‖ ^ 2 - 2 * X * y.1) : ℝ) : ℂ) +
      ((-(s * η * (1 - X / p)) : ℝ) : ℂ) * I := by
    unfold ladMass; push_cast; ring
  rw [h, add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]

/-- **[P4.h11.c3.g.h7]** At fixed `(p⁺, k_T)` a weight and the masses form mixture data in `m`. -/
theorem LadderAmp.mixedMass {σ₀ X P p η s : ℝ} (hX : 0 < X) (hp : X < p) (hpP : p ≠ P) (hη : 0 < η)
    (hs : |s| = 1) {B : ℝ → LF.Momentum → ℂ} (hB : LadderAmp σ₀ X P B) (kT : EuclideanSpace ℝ (Fin 2)) :
    MixedMass (volume : Measure ℝ) (fun m => B p (m, kT)) (fun m => ladMass X η s p (m, kT))
      (η * (1 - X / p)) := by
  have hp0 : 0 < p := hX.trans hp
  have ht : 0 < 1 - X / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hmB : AEStronglyMeasurable (fun m : ℝ => B p (m, kT)) volume := by
    rcases lt_or_gt_of_ne hpP with h | h
    · have hc : Continuous fun m : ℝ => (((m, kT), p) : LF.Momentum × ℝ) := by fun_prop
      exact (hB.cont.comp_continuous hc fun m => ⟨mem_univ _, hp, h⟩).aestronglyMeasurable
    · simp only [hB.supp p h]
      exact aestronglyMeasurable_const
  have hmM : Measurable fun m : ℝ => ladMass X η s p (m, kT) := by
    unfold ladMass; fun_prop
  refine ⟨mul_pos hη ht, hmB, hmM, fun m => ?_, fun N => ?_⟩
  · rw [ladMass_im, abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_pos hη, abs_of_pos ht]
  · obtain ⟨C, hC0, hC⟩ := hB.decay_at hp hpP (N + 2)
    set K := 1 + 2 * X + η
    have hK : 0 ≤ K := by positivity
    refine (integrable_inv_one_add_sq.const_mul (K ^ N * C)).mono'
      (hmB.norm.mul (hmM.norm.pow_const N).aestronglyMeasurable) (Eventually.of_forall fun m => ?_)
    obtain ⟨h1, h2, -, -⟩ := legSize_bounds (m, kT)
    have hL : 0 < legSize (m, kT) := zero_lt_one.trans_le h1
    have h3 : 1 + m ^ 2 ≤ legSize (m, kT) ^ 2 := by
      have : |m| + 1 ≤ legSize (m, kT) := by unfold legSize; dsimp only; nlinarith [sq_nonneg ‖kT‖]
      nlinarith [abs_nonneg m, sq_abs m]
    have h4 := hC (m, kT)
    have h5 := norm_ladMass_le hX hp hη hs (m, kT)
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖B p (m, kT)‖ * ‖ladMass X η s p (m, kT)‖ ^ N * (1 + m ^ 2)
        ≤ ‖B p (m, kT)‖ * (K * legSize (m, kT)) ^ N * legSize (m, kT) ^ 2 := by gcongr
      _ = K ^ N * (‖B p (m, kT)‖ * legSize (m, kT) ^ (N + 2)) := by rw [mul_pow, pow_add]; ring
      _ ≤ K ^ N * C := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **[P4.h11.c3.g.d10]** The continued transverse integral of the ladder at fixed target leg. -/
noncomputable def ladPhi (X η : ℝ) (ε : ℂ) (B₀ B₂ : ℝ → LF.Momentum → ℂ)
    (B₁ : Fin 2 → ℝ → LF.Momentum → ℂ) (p : ℝ) (y : LF.Momentum) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * ((2 * η * I * ((1 - X / p : ℝ) : ℂ))⁻¹ *
    ((ladA0 X B₀ B₂ B₁ p y - ladA2 X B₂ p y * ladMass X η 1 p y) * ladMass X η 1 p y ^ (-ε) -
      (ladA0 X B₀ B₂ B₁ p y - ladA2 X B₂ p y * ladMass X η (-1) p y) * ladMass X η (-1) p y ^ (-ε)))

/-- **[P4.h11.c3.g.h8]** The split continuation of `0`. -/
theorem splitDR_two_zero {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    splitDR 2 (fun _ _ => (0 : ℂ)) (2 - 2 * ε) = 0 := by
  have h0 : MixedMass (Measure.dirac ()) (fun _ : Unit => (0 : ℂ)) (fun _ => I) 1 :=
    ⟨one_pos, aestronglyMeasurable_const, measurable_const, fun _ => by simp, fun N => by simp⟩
  have h := splitDR_mixPair_eps (r := 2) (κ := Unit) (S := ∅) (a₁ := fun _ _ => 0) one_le_two h0 h0
    (by simp) (δ := I) I_ne_zero (μ' := fun _ => 2 * I) (fun _ => by ring) (fun _ => by simp)
    (fun _ => 0) 0 hε hε1
  have e : mixPair 2 (Measure.dirac ()) (fun _ : Unit => (0 : ℂ)) (fun _ => 0) (∅ : Finset Unit)
      (fun _ _ => 0) (fun _ => 0) (fun _ => I) (fun _ => 2 * I) 0 = fun _ _ => 0 := by
    funext v ρ; simp [mixPair]
  rw [e] at h
  rw [h]
  simp

variable {σ₀ X P η : ℝ} {B₀ B₂ : ℝ → LF.Momentum → ℂ} {B₁ : Fin 2 → ℝ → LF.Momentum → ℂ}

/-- **[P4.h11.c3.g.h9]** Below the threshold the integrand and its integral vanish. -/
theorem lad_of_le {p : ℝ} (hp : p ≤ X) (m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (ε : ℂ)
    (y : LF.Momentum) :
    ladKer X η B₀ B₂ B₁ p m kT v ρ = 0 ∧ ladPhi X η ε B₀ B₂ B₁ p y = 0 := by
  have h : LF.cutFactor (p - X) = 0 := ite_eq_right (by linarith)
  constructor
  · simp [ladKer, h]
  · simp [ladPhi, ladA0, ladA2, h]

/-- **[P4.h11.c3.g.h10]** The two masses differ by `2iη(1 − z)`. -/
theorem ladMass_neg (p : ℝ) (y : LF.Momentum) :
    ladMass X η (-1) p y = ladMass X η 1 p y + 2 * η * I * ((1 - X / p : ℝ) : ℂ) := by
  unfold ladMass; push_cast; ring

/-- **[P4.h11.c3.g.h11] DIS side:** the continued integral over the gluon's transverse momentum at fixed
target leg. -/
theorem splitDR_ladKer (hX : 0 < X) (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) (p : ℝ)
    (y : LF.Momentum) :
    splitDR 2 (fun v ρ => ladKer X η B₀ B₂ B₁ p y.1 y.2 (y.2 - v) ρ) (2 - 2 * ε) =
      ladPhi X η ε B₀ B₂ B₁ p y := by
  rcases le_or_gt p X with hp | hp
  · simp only [(lad_of_le hp _ _ _ _ ε y).1, (lad_of_le hp 0 0 0 0 ε y).2]
    exact splitDR_two_zero hε hε1
  have hp0 : 0 < p := hX.trans hp
  have ht : 0 < 1 - X / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hM : ∀ a : ℂ, MixedMass (Measure.dirac ()) (fun _ : Unit => a) (fun _ => ladMass X η 1 p y)
      (η * (1 - X / p)) := fun a =>
    ⟨mul_pos hη ht, aestronglyMeasurable_const, measurable_const, fun _ => by
      rw [ladMass_im, abs_neg, one_mul, abs_of_pos (mul_pos hη ht)], fun N => integrable_const _⟩
  have hδ : (2 * η * I * ((1 - X / p : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hη.ne')) I_ne_zero)
      (by exact_mod_cast ht.ne')
  have h := splitDR_mixPair_eps (r := 2) (S := (Finset.univ : Finset (Option (Fin 2)))) one_le_two
    (hM (ladA0 X B₀ B₂ B₁ p y)) (hM (ladA2 X B₂ p y)) (a₁ := fun j _ => ladA1 X B₂ B₁ p y j)
    (fun j _ => hM _) hδ (μ' := fun _ => ladMass X η (-1) p y) (fun _ => ladMass_neg p y)
    (fun _ => by rw [ladMass_im, abs_neg, neg_one_mul, neg_mul, abs_neg, abs_of_pos (mul_pos hη ht)])
    (fun j => -ladDir y.2 j) (-((1 - X / p) • y.2)) hε hε1
  simp only [integral_dirac] at h
  refine Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) h
  funext v ρ
  rw [ladKer_eq hX hp B₀ B₂ B₁ y.1 y.2 _ (-(v + -((1 - X / p) • y.2))) ρ (by module)]
  simp only [mixPair, integral_dirac, norm_neg, inner_neg_left, inner_neg_right]

/-- **[P4.h11.c3.g.h12] PDF side:** the integral over the target leg's minus component inside the
continued transverse integral. -/
theorem splitDR_integral_ladKer (hX : 0 < X) (hη : 0 < η) (h₀ : LadderAmp σ₀ X P B₀)
    (h₂ : LadderAmp σ₀ X P B₂) (h₁ : ∀ j, LadderAmp σ₀ X P (B₁ j)) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1)
    {p : ℝ} (hpP : p ≠ P) (kT : EuclideanSpace ℝ (Fin 2)) :
    splitDR 2 (fun v ρ => ∫ m : ℝ, ladKer X η B₀ B₂ B₁ p (m + pdfGluonMinus X (p, kT) v ρ) kT v ρ)
      (2 - 2 * ε) = ∫ m : ℝ, ladPhi X η ε B₀ B₂ B₁ p (m, kT) := by
  rcases le_or_gt p X with hp | hp
  · simp only [(lad_of_le hp _ _ _ _ ε (0, 0)).1, fun y => (lad_of_le (η := η) (B₀ := B₀) (B₂ := B₂)
      (B₁ := B₁) hp 0 0 0 0 ε y).2, integral_zero]
    exact splitDR_two_zero hε hε1
  have hp0 : 0 < p := hX.trans hp
  have ht : 0 < 1 - X / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hδ : (2 * η * I * ((1 - X / p : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hη.ne')) I_ne_zero)
      (by exact_mod_cast ht.ne')
  have hB : ∀ s : ℝ, |s| = 1 → ∀ {B : ℝ → LF.Momentum → ℂ}, LadderAmp σ₀ X P B →
      MixedMass (volume : Measure ℝ) (fun m => B p (m, kT)) (fun m => ladMass X η s p (m, kT))
        (η * (1 - X / p)) := fun s hs B h => h.mixedMass hX hp hpP hη hs kT
  have hA2 : ∀ s : ℝ, |s| = 1 → MixedMass (volume : Measure ℝ) (fun m => ladA2 X B₂ p (m, kT))
      (fun m => ladMass X η s p (m, kT)) (η * (1 - X / p)) := fun s hs => (hB s hs h₂).const_mul _
  have hA0 : ∀ s : ℝ, |s| = 1 → MixedMass (volume : Measure ℝ) (fun m => ladA0 X B₀ B₂ B₁ p (m, kT))
      (fun m => ladMass X η s p (m, kT)) (η * (1 - X / p)) := fun s hs => by
    have := ((((hB s hs h₀).add ((hB s hs h₂).const_mul (((X / p) ^ 2 * ‖kT‖ ^ 2 : ℝ) : ℂ))).add
      (((hB s hs (h₁ 0)).const_mul ((X / p * kT 0 : ℝ) : ℂ)).add
        ((hB s hs (h₁ 1)).const_mul ((X / p * kT 1 : ℝ) : ℂ))))).const_mul
          ((LF.cutFactor (p - X) * (1 - X / p) ^ 2 : ℝ) : ℂ)
    simpa only [ladA0, Fin.sum_univ_two] using this
  have hA1 : ∀ j ∈ (Finset.univ : Finset (Option (Fin 2))), MixedMass (volume : Measure ℝ)
      (fun m => ladA1 X B₂ B₁ p (m, kT) j) (fun m => ladMass X η 1 p (m, kT)) (η * (1 - X / p)) := by
    intro j _
    cases j with
    | none => exact (hB 1 abs_one h₂).const_mul _
    | some j => exact (hB 1 abs_one (h₁ j)).const_mul _
  have hm1 : |(-1 : ℝ)| = 1 := by simp
  have h := splitDR_mixPair_eps (r := 2) (S := (Finset.univ : Finset (Option (Fin 2)))) one_le_two
    (hA0 1 abs_one) (hA2 1 abs_one) hA1 hδ (μ' := fun m => ladMass X η (-1) p (m, kT))
    (fun _ => ladMass_neg p _) (hA0 (-1) hm1).le_abs_im (fun j => ladDir kT j) (-((X / p) • kT)) hε hε1
  have hint : ∀ s : ℝ, |s| = 1 → Integrable fun m : ℝ =>
      (ladA0 X B₀ B₂ B₁ p (m, kT) - ladA2 X B₂ p (m, kT) * ladMass X η s p (m, kT)) *
        ladMass X η s p (m, kT) ^ (-ε) := fun s hs => by
    have := ((hA0 s hs).add ((hA2 s hs).mul_mass.const_mul (-1))).integrable_mul_cpow (-ε) 0
    refine this.congr (Eventually.of_forall fun m => ?_)
    simp only [ofReal_zero, zero_add]
    ring
  refine (Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) h).trans ?_
  · funext v ρ
    rw [integral_add_right_eq_self (fun m : ℝ => ladKer X η B₀ B₂ B₁ p m kT v ρ)]
    unfold mixPair
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    exact ladKer_eq hX hp B₀ B₂ B₁ m kT v _ ρ (sub_eq_add_neg _ _).symm
  · rw [← integral_sub (hint 1 abs_one) (hint (-1) hm1), ← integral_const_mul, ← integral_const_mul]
    rfl

end OrderTwo

end DISFact
