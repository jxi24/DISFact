import DISFact.Assembly.NonVacuityPdfWilson
import DISFact.Assembly.OrderTwoLadderIntegral
import DISFact.Assembly.OrderTwoAntiLadderSum
import DISFact.Assembly.HardKernelRegionRealRungTrace

/-!
# Chapter 8: the ladder graph of the quark PDF of the witness

`NOTES/plan-nonvacuity.md`, task P, step P2. For the witness [P5.V.1.W4] the amplitude is proportional to `γ⁻`, so of the
three weights of the ladder kernel [P4.h11.c3.g.d4] only `B₂` is not 0. The limit `i0 → 0` of the difference quotient
[P4.h11.c3.g.d10] is a derivative; with the bound by the mean value theorem the value is the integral [P5.V.1.P3.d4].
-/

namespace DISFact.NonVacuityPdf

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal CutGraph

variable {nf : ℕ} {X : ℝ}

/-! ### The weights -/

/-- **[P5.V.1.P2.h15]** `γ⁻` in the components of the evaluator. -/
theorem gamma_cvec_minus : DiracModel4.γ (cvec ⟨1, 0, 0⟩) = gammaMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaMinus, DiracModel4.γ, DiracModel4.slashM, DiracModel4.η, cvec, LC.toMink]

/-- **[P5.V.1.P2.h16]** The traces of the three matrices of the ladder with `γ⁻`: 0, 4, 0. -/
theorem ladder_traces (X : ℝ) (j : Fin 2) :
    (∑ s, ∑ r, gammaMinus s r * ladM0 X r s) = 0 ∧ (∑ s, ∑ r, gammaMinus s r * ladM2 r s) = 4 ∧
      (∑ s, ∑ r, gammaMinus s r * ladM1 X j r s) = 0 := by
  have key : ∀ (c : ℂ) (v : LC), (∑ s, ∑ r, gammaMinus s r * (c • DiracModel4.γ (cvec v)) r s) =
      c * (4 * DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec v)) := by
    intro c v
    rw [← trace_two, gamma_cvec_minus, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  have h2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  refine ⟨?_, ?_, ?_⟩
  · unfold ladM0
    rw [key]
    simp [DiracModel4.g, DiracModel4.η, cvec, LC.toMink]
  · have := key 1 ⟨0, 1, 0⟩
    rw [one_smul] at this
    unfold ladM2
    rw [this]
    simp [DiracModel4.g, DiracModel4.η, cvec, LC.toMink]
    field_simp
    linear_combination -h2
  · unfold ladM1
    rw [key]
    simp [DiracModel4.g, DiracModel4.η, cvec, LC.toMink]

/-- **[P5.V.1.P2.h17]** The amplitude of the witness on its leg pair, for `p > 0` and equal colours. -/
theorem edge_amp (f : Fin nf) {p : ℝ} (hp : 0 < p) (y : LF.Momentum) :
    ∃ w : ℂ, (p < 1 → w = ((1 - p) ^ 2 : ℝ) * (wG y : ℂ) / 6) ∧ (1 ≤ p → w = 0) ∧
      ∀ (i j : Fin 4) (c : Fin 3), (edgeQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
        ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) =
          w * gammaMinus i j := by
  have he : ∀ (i j : Fin 4) (c : Fin 3), (edgeQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
        ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) =
      ((spacelikeCutoff (p - 1) ^ 2 : ℝ) : ℂ) * (spacelikeQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
        ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) := by
    intro i j c
    have h : edgeWeight [(.quark f, true), (.antiquark f, false)] ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩]
        (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) = ((spacelikeCutoff (p - 1) ^ 2 : ℝ) : ℂ) := by
      simp [edgeWeight, Fin.prod_univ_two, sq]
    simp only [edgeQuarkTarget, TargetSubgraph.mulMomWeight] at h ⊢
    rw [h]
  rcases lt_or_ge p 1 with h | h
  · have hamp : ∀ (i j : Fin 4) (c : Fin 3),
        (spacelikeQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
          ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) =
          ((spacelikeCutoff y.1 ^ 2 * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) : ℝ) : ℂ) * gammaMinus i j := by
      intro i j c
      simp only [spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, spacelikeWeight,
        gaussQuarkTarget, TargetSubgraph.mulWeight, quarkPairWeight, gaussTarget, and_self,
        ite_true]
      split_ifs with hc hg
      · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, one_pow, div_one, mul_one]
        have e : Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) =
            Real.exp (-(|y.1| + ‖y.2‖ ^ 2)) * Real.exp (-(|y.1| + ‖y.2‖ ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]
        push_cast
        ring_nf
        rw [mul_right_comm]
        congr 1
      · exact absurd (by
          simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, gaussLegs_quarkPair, hp, h.le]
          exact abs_le.2 ⟨by linarith, h.le⟩) hg
      · exact absurd rfl hc
      · exact absurd rfl hc
    refine ⟨((1 - p) ^ 2 : ℝ) * (wG y : ℂ) / 6, fun _ => rfl, fun h' => absurd h (not_lt.2 h'), fun i j c => ?_⟩
    rw [he, hamp, spacelikeCutoff_sub_one hp.le h.le, wG]
    push_cast; ring
  · refine ⟨0, fun h' => absurd h' (not_lt.2 h), fun _ => rfl, fun i j c => ?_⟩
    have h0 : spacelikeCutoff (p - 1) = 0 := by
      unfold spacelikeCutoff
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [he, h0]; simp

/-- **[P5.V.1.P2.h18]** The colour and spin sum of the PDF ladder for the quark flow. -/
theorem ladWt_sum (T : TargetSubgraph nf) (f : Fin nf) (u : Term (pdfLit f false)) (κ : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (p : ℝ) (y : LF.Momentum) :
    ladWt T u κ M p y = 4 / 3 * ∑ s : Fin 4, ∑ r : Fin 4, ∑ i : Fin 3,
      T.amp [(.quark f, true), (.antiquark f, false)] ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩]
        (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i finZeroElim)) * (κ * M r s) := by
  set F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ := fun s r i j =>
    T.amp [(.quark f, true), (.antiquark f, false)] ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩]
        (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons j finZeroElim)) * (κ * M r s) with hF
  obtain ⟨R', -⟩ := exists_routing_ladder_rev (th := ⟨nf, fun _ => 0, 1⟩) f (Equiv.refl _) (Equiv.refl _)
  set R : MomentumRouting (ladderG f) := R'.unrelabel
  have h1 := colour_ladder f (Term.base u.kin R) F
  have h2 := sum_ladder_assign f false (Term.base u.kin R : Term (ladderLit f false)) u
    (fun σ => F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
        (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2))
  refine Eq.trans ?_ (h2.symm.trans h1)
  unfold ladWt
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hF]
  change ladAmp T f false τ p y * (κ * colorFactorD u τ * M (ladRow f false τ) (ladCol f false τ)) =
    colorFactorD u τ * (ladAmp T f false τ p y * (κ * M (ladRow f false τ) (ladCol f false τ)))
  ring

/-- **[P5.V.1.P2.h19]** The weights of the ladder kernel for the witness. -/
theorem ladWt_edge (f : Fin nf) (u : Term (pdfLit f false)) (κ : ℂ) {p : ℝ} (hp : 0 < p) (y : LF.Momentum) :
    (∀ X, ladWt (edgeQuarkTarget nf f) u κ (ladM0 X) p y = 0) ∧
      (∀ X j, ladWt (edgeQuarkTarget nf f) u κ (ladM1 X j) p y = 0) ∧
      (p < 1 → ladWt (edgeQuarkTarget nf f) u κ ladM2 p y = κ * (8 / 3) * (((1 - p) ^ 2 : ℝ) * (wG y : ℂ))) ∧
      (1 ≤ p → ladWt (edgeQuarkTarget nf f) u κ ladM2 p y = 0) := by
  obtain ⟨w, w1, w2, h⟩ := edge_amp f hp y
  have key : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, ladWt (edgeQuarkTarget nf f) u κ M p y =
      4 * κ * w * ∑ s, ∑ r, gammaMinus s r * M r s := by
    intro M
    rw [ladWt_sum]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring
  refine ⟨fun X => by rw [key, (ladder_traces X 0).1, mul_zero], fun X j => by rw [key, (ladder_traces X j).2.2, mul_zero],
    fun h1 => ?_, fun h1 => ?_⟩
  · rw [key, (ladder_traces 0 0).2.1, w1 h1]; ring
  · rw [key, w2 h1]; ring

/-! ### The limit `i0 → 0` -/

/-- **[P5.V.1.P2.d9]** The function whose difference quotient enters the ladder. -/
noncomputable def ladG (a : ℝ) (ε : ℂ) (m : ℂ) : ℂ := ((a : ℂ) - m) * m ^ (-ε)

/-- **[P5.V.1.P2.d10]** Minus its derivative. -/
noncomputable def ladD (a : ℝ) (ε : ℂ) (m : ℂ) : ℂ := ε * a * m ^ (-1 - ε) + (1 - ε) * m ^ (-ε)

/-- **[P5.V.1.P2.h19a]** The derivative of [P5.V.1.P2.d9] for `Re m > 0`. -/
theorem hasDerivAt_ladG (a : ℝ) (ε : ℂ) {m : ℂ} (hm : 0 < m.re) : HasDerivAt (ladG a ε) (-ladD a ε m) m := by
  have hm0 : m ≠ 0 := fun h => by rw [h] at hm; simp at hm
  have h1 : HasDerivAt (fun x : ℂ => x ^ (-ε)) (-ε * m ^ (-ε - 1)) m := by
    have := (hasDerivAt_id m).cpow_const (c := -ε) (.inl hm)
    simpa only [id_eq, mul_one] using this
  refine (((hasDerivAt_id m).const_sub (a : ℂ)).mul h1).congr_deriv ?_
  unfold ladD
  rw [id_eq, show (-ε - 1 : ℂ) = -1 - ε by ring]
  have : m * m ^ (-1 - ε) = m ^ (-ε) := by
    rw [show (-1 - ε : ℂ) = -ε + -1 by ring, cpow_add _ _ hm0, cpow_neg_one]; field_simp
  linear_combination ε * this

/-- **[P5.V.1.P2.h20]** Bound of the derivative for `Re ε < 0`. -/
theorem norm_ladD_le {a t v : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (hv : 0 < v) (hav : a ≤ v) {ε : ℂ} (hre : ε.re < 0)
    (hε : ‖ε‖ < 1) {m : ℂ} (hm : m.re = t * v) (hi : |m.im| ≤ 1) :
    ‖ladD a ε m‖ ≤ Real.exp Real.pi * (3 * (2 + v)) / t := by
  have h0 : 0 < m.re := by rw [hm]; positivity
  have hm0 : m ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hn : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hn1 : t * v ≤ ‖m‖ := hm ▸ (le_abs_self _).trans (abs_re_le_norm m)
  have hn2 : ‖m‖ ≤ 1 + v := by
    refine (norm_le_abs_re_add_abs_im m).trans ?_
    rw [hm, abs_of_pos (by positivity)]
    nlinarith
  have hre1 := (abs_le.1 (abs_re_le_norm ε)).1
  have hp : ‖m ^ (-ε)‖ ≤ (2 + v) * Real.exp Real.pi := by
    refine (norm_cpow_le _ _).trans ?_
    have h1 : ‖m‖ ^ (-ε).re ≤ 2 + v := by
      rw [neg_re]
      rcases le_total 1 ‖m‖ with h | h
      · refine (Real.rpow_le_rpow_of_exponent_le h (by linarith : -ε.re ≤ 1)).trans ?_
        rw [Real.rpow_one]; linarith
      · exact (Real.rpow_le_one hn.le h (by linarith)).trans (by linarith)
    rw [div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    calc _ ≤ Real.pi * 1 := mul_le_mul (abs_arg_le_pi m) ((abs_im_le_norm _).trans (by rw [norm_neg]; exact hε.le))
          (abs_nonneg _) Real.pi_pos.le
      _ = _ := mul_one _
  have hq : ‖(a : ℂ) * m ^ (-1 - ε)‖ ≤ t⁻¹ * ((2 + v) * Real.exp Real.pi) := by
    rw [show (-1 - ε : ℂ) = -1 + -ε by ring, cpow_add _ _ hm0, cpow_neg_one, ← mul_assoc, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg ha, norm_inv]
    refine mul_le_mul ?_ hp (norm_nonneg _) (by positivity)
    rw [← div_eq_mul_inv, div_le_iff₀ hn, ← div_eq_inv_mul, le_div_iff₀ ht]
    nlinarith
  have h1ε : ‖(1 - ε : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have ht2 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have hP : 0 ≤ (2 + v) * Real.exp Real.pi := by positivity
  unfold ladD
  rw [mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul ε, norm_mul (1 - ε)]
  have h5 := le_mul_of_one_le_left hP ht2
  have h6 : ‖ε‖ * ‖(a : ℂ) * m ^ (-1 - ε)‖ ≤ 1 * (t⁻¹ * ((2 + v) * Real.exp Real.pi)) :=
    mul_le_mul hε.le hq (norm_nonneg _) zero_le_one
  have h7 : ‖(1 - ε : ℂ)‖ * ‖m ^ (-ε)‖ ≤ 2 * ((2 + v) * Real.exp Real.pi) := mul_le_mul h1ε hp (norm_nonneg _) zero_le_two
  have h8 : Real.exp Real.pi * (3 * (2 + v)) / t = 3 * (t⁻¹ * ((2 + v) * Real.exp Real.pi)) := by
    rw [div_eq_mul_inv]; ring
  rw [h8]
  linarith

/-- **[P5.V.1.P2.h21]** The difference quotient: bound and limit. -/
theorem ladG_quotient {a t v : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (hv : 0 < v) (hav : a ≤ v) {ε : ℂ} (hre : ε.re < 0)
    (hε : ‖ε‖ < 1) :
    (∀ η : ℝ, 0 < η → η ≤ 1 → ‖(2 * η * I * (t : ℂ))⁻¹ * (ladG a ε ((t : ℂ) * ((v : ℂ) - (1 : ℝ) * η * I)) -
        ladG a ε ((t : ℂ) * ((v : ℂ) - (-1 : ℝ) * η * I)))‖ ≤ Real.exp Real.pi * (3 * (2 + v)) / t) ∧
      Tendsto (fun η : ℝ => (2 * η * I * (t : ℂ))⁻¹ * (ladG a ε ((t : ℂ) * ((v : ℂ) - (1 : ℝ) * η * I)) -
        ladG a ε ((t : ℂ) * ((v : ℂ) - (-1 : ℝ) * η * I)))) (𝓝[>] 0) (𝓝 (ladD a ε ((t * v : ℝ) : ℂ))) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hre' : ∀ s : ℝ, ((t : ℂ) * ((v : ℂ) + s * I)).re = t * v := fun s => by simp
  have him' : ∀ s : ℝ, ((t : ℂ) * ((v : ℂ) + s * I)).im = t * s := fun s => by simp
  set h : ℝ → ℂ := fun s => ladG a ε ((t : ℂ) * ((v : ℂ) + s * I)) with hh
  have hd : ∀ s : ℝ, HasDerivAt h (-ladD a ε ((t : ℂ) * ((v : ℂ) + s * I)) * ((t : ℂ) * I)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) * ((v : ℂ) + s * I)) ((t : ℂ) * I) s := by
      have := (((hasDerivAt_id s).ofReal_comp.mul_const I).const_add (v : ℂ)).const_mul (t : ℂ)
      simpa using this
    exact HasDerivAt.comp (h₂ := ladG a ε) s (hasDerivAt_ladG a ε (by rw [hre']; positivity)) h1
  have e : ∀ η : ℝ, (2 * η * I * (t : ℂ))⁻¹ * (ladG a ε ((t : ℂ) * ((v : ℂ) - (1 : ℝ) * η * I)) -
        ladG a ε ((t : ℂ) * ((v : ℂ) - (-1 : ℝ) * η * I))) = (2 * η * I * (t : ℂ))⁻¹ * (h (-η) - h η) := fun η => by
    simp only [hh]
    push_cast
    ring_nf
  simp only [e]
  refine ⟨fun η h0 h1 => ?_, ?_⟩
  · set C := Real.exp Real.pi * (3 * (2 + v)) / t with hC
    have hb : ∀ s ∈ Icc (-η) η, ‖-ladD a ε ((t : ℂ) * ((v : ℂ) + s * I)) * ((t : ℂ) * I)‖ ≤ C * t := by
      intro s hs
      rw [norm_mul, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le]
      refine mul_le_mul_of_nonneg_right (norm_ladD_le ha ht ht1 hv hav hre hε (hre' s) ?_) ht.le
      rw [him', abs_mul, abs_of_pos ht]
      have : |s| ≤ η := abs_le.2 hs
      nlinarith [abs_nonneg s]
    have h2 := (convex_Icc (-η) η).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (hd s).hasDerivWithinAt) hb
      (right_mem_Icc.2 (by linarith)) (left_mem_Icc.2 (by linarith))
    have h3 : ‖-η - η‖ = 2 * η := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    rw [h3] at h2
    rw [norm_mul, norm_inv]
    have h4 : ‖2 * (η : ℂ) * I * (t : ℂ)‖ = 2 * η * t := by simp [abs_of_pos h0, abs_of_pos ht]
    rw [h4, inv_mul_le_iff₀ (by positivity)]
    linarith
  · have h1 : HasDerivAt (fun s : ℝ => h (-s) - h s) (2 * (ladD a ε ((t * v : ℝ) : ℂ) * ((t : ℂ) * I))) 0 := by
      have d1 := hd 0
      have d2 : HasDerivAt (fun s : ℝ => h (-s)) (-(-ladD a ε ((t : ℂ) * ((v : ℂ) + (0 : ℝ) * I)) * ((t : ℂ) * I))) 0 := by
        have := hd 0
        rw [← neg_zero] at this
        exact (HasDerivAt.scomp (0 : ℝ) this (hasDerivAt_neg (0 : ℝ))).congr_deriv (by rw [neg_smul, one_smul, neg_zero])
      refine (d2.sub d1).congr_deriv ?_
      have : (t : ℂ) * ((v : ℂ) + (0 : ℝ) * I) = ((t * v : ℝ) : ℂ) := by push_cast; ring
      rw [this]; ring
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun x hx => ne_of_gt hx)
    have h3 := h2.const_mul (2 * I * (t : ℂ))⁻¹
    refine (h3.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have : (η : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hη : η ≠ 0)
      simp only [zero_add, neg_zero, sub_self, sub_zero, real_smul, ofReal_inv]
      field_simp
    · field_simp

/-! ### The integrated ladder -/

/-- **[P5.V.1.P2.d11]** The integrand [P4.h11.c3.g.d10] of the ladder for the witness. -/
noncomputable def edgePhi (f : Fin nf) (u : Term (pdfLit f false)) (κ : ℂ) (X η : ℝ) (ε : ℂ) (q : LF.Momentum × ℝ) : ℂ :=
  ladPhi X η ε (ladWt (edgeQuarkTarget nf f) u κ (ladM0 X)) (ladWt (edgeQuarkTarget nf f) u κ ladM2)
    (fun j => ladWt (edgeQuarkTarget nf f) u κ (ladM1 X j)) q.2 q.1

/-- **[P5.V.1.P2.h22]** It is 0 outside `X < p < 1`, and there it is a difference quotient of [P5.V.1.P2.d9]. -/
theorem edgePhi_eq (f : Fin nf) (u : Term (pdfLit f false)) (κ : ℂ) (hX : 0 < X) (η : ℝ) (ε : ℂ) (q : LF.Momentum × ℝ) :
    (q.2 ∉ Ioo X 1 → edgePhi f u κ X η ε q = 0) ∧ (q.2 ∈ Ioo X 1 → edgePhi f u κ X η ε q =
      ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * ((Real.pi * (1 - X / q.2) / q.2 : ℝ) : ℂ) *
        (κ * (8 / 3) * (((1 - q.2) ^ 2 : ℝ) * (wG q.1 : ℂ)))) *
        ((2 * η * I * ((1 - X / q.2 : ℝ) : ℂ))⁻¹ *
          (ladG ((X / q.2) ^ 2 * ‖q.1.2‖ ^ 2) ε (((1 - X / q.2 : ℝ) : ℂ) * (((wV X (X / q.2) q.1 : ℝ) : ℂ) - (1 : ℝ) * η * I)) -
            ladG ((X / q.2) ^ 2 * ‖q.1.2‖ ^ 2) ε
              (((1 - X / q.2 : ℝ) : ℂ) * (((wV X (X / q.2) q.1 : ℝ) : ℂ) - (-1 : ℝ) * η * I))))) := by
  constructor
  · intro hq
    rcases le_or_gt q.2 X with h | h
    · exact (lad_of_le h 0 0 0 0 ε q.1).2
    · have h1 : 1 ≤ q.2 := not_lt.1 fun h' => hq ⟨h, h'⟩
      obtain ⟨b0, b1, -, b2⟩ := ladWt_edge f u κ (hX.trans h) q.1
      unfold edgePhi ladPhi ladA0 ladA2
      simp only [b0, b1, b2 h1, mul_zero, Finset.sum_const_zero, add_zero, zero_mul, sub_zero]
  · intro hq
    obtain ⟨h0, -, -, -, h4, -, -, -, -, h9⟩ := z_facts hX hq
    obtain ⟨b0, b1, b2, -⟩ := ladWt_edge f u κ h0 q.1
    have hc : ((LF.cutFactor (q.2 - X) * (1 - X / q.2) ^ 2 : ℝ) : ℂ) = ((Real.pi * (1 - X / q.2) / q.2 : ℝ) : ℂ) := by
      have hc : LF.cutFactor (q.2 - X) = Real.pi / (q.2 - X) := ite_eq_left h9
      rw [hc]
      congr 1
      have e : 1 - X / q.2 = (q.2 - X) / q.2 := by field_simp
      rw [e]
      have := h9.ne'
      field_simp
    have hm : ∀ s : ℝ, ladMass X η s q.2 q.1 =
        ((1 - X / q.2 : ℝ) : ℂ) * (((wV X (X / q.2) q.1 : ℝ) : ℂ) - s * η * I) := fun s => rfl
    unfold edgePhi ladPhi ladA0 ladA2
    simp only [b0, b1, b2 hq.2, hm, hc, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    unfold ladG
    push_cast
    ring

/-- **[P5.V.1.P2.h23]** Bound uniform in the `i0`. -/
theorem norm_edgePhi_le (f : Fin nf) (u : Term (pdfLit f false)) (κ : ℂ) (hX : 0 < X) (hX1 : X ≤ 1) {ε : ℂ} (hre : ε.re < 0)
    (hε : ‖ε‖ < 1) : ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ q : LF.Momentum × ℝ,
      ‖edgePhi f u κ X η ε q‖ ≤ C * (legDom q.1 * (Ioo X 1).indicator (fun _ => (1 : ℝ)) q.2) := by
  refine ⟨‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (Real.pi * X⁻¹) * (‖κ‖ * (8 / 3)) * (Real.exp Real.pi * 3) * (2 * wK X),
    fun η h0 h1 q => ?_⟩
  obtain ⟨e1, e2⟩ := edgePhi_eq f u κ hX η ε q
  by_cases hq : q.2 ∈ Ioo X 1
  swap
  · rw [e1 hq, indicator_of_notMem hq, mul_zero, mul_zero, norm_zero]
  rw [e2 hq, indicator_of_mem hq, mul_one]
  have hK := wK_nonneg hX
  have hL := legDom_nonneg' q.1
  by_cases hG : wG q.1 = 0
  · simp only [hG, ofReal_zero, mul_zero, zero_mul, norm_zero]; positivity
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := z_facts hX hq
  have hk := wG_neg hG
  obtain ⟨v1, v2, v3, v4⟩ := wV_bounds hX hX1 z1 z3 hk
  have hav : (X / q.2) ^ 2 * ‖q.1.2‖ ^ 2 ≤ wV X (X / q.2) q.1 := by nlinarith [mul_nonneg z1.le (sq_nonneg ‖q.1.2‖)]
  have hb := (ladG_quotient (by positivity) z4 z6 v4 hav hre hε).1 η h0 h1
  have hg0 := wG_nonneg q.1
  have hw : wG q.1 * (2 + wV X (X / q.2) q.1) ≤ 2 * wK X * legDom q.1 := by
    have := wG_mul_le hX hk v1 v3
    have hi := inv_pos.2 v4
    nlinarith [mul_nonneg hg0 v4.le, mul_nonneg hg0 hi.le]
  have hs : (1 - q.2) ^ 2 ≤ 1 := by nlinarith [hq.2]
  rw [norm_mul, norm_mul _ (κ * (8 / 3) * _), norm_mul ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε), norm_mul (κ * (8 / 3)),
    norm_mul κ, ← ofReal_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h83 : ‖(8 / 3 : ℂ)‖ = 8 / 3 := by norm_num
  rw [h83]
  set P := ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  set v := wV X (X / q.2) q.1
  set t := 1 - X / q.2
  calc _ ≤ P * (Real.pi * t / q.2) * (‖κ‖ * (8 / 3) * ((1 - q.2) ^ 2 * wG q.1)) * (Real.exp Real.pi * (3 * (2 + v)) / t) := by
        gcongr
    _ = P * (Real.pi * (1 / q.2)) * (‖κ‖ * (8 / 3)) * (Real.exp Real.pi * 3) * ((1 - q.2) ^ 2 * (wG q.1 * (2 + v))) := by
        field_simp
    _ ≤ P * (Real.pi * X⁻¹) * (‖κ‖ * (8 / 3)) * (Real.exp Real.pi * 3) * (1 * (2 * wK X * legDom q.1)) := by
        gcongr
    _ = _ := by ring

/-- **[P5.V.1.P2.j] The limit `i0 → 0` of the integrand** is the ladder integrand [P5.V.1.P3.d4]. -/
theorem tendsto_edgePhi (f : Fin nf) (u : Term (pdfLit f false)) (κ : ℂ) (hX : 0 < X) (hX1 : X ≤ 1) {ε : ℂ} (hre : ε.re < 0)
    (hε : ‖ε‖ < 1) (q : LF.Momentum × ℝ) : Tendsto (fun η => edgePhi f u κ X η ε q) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (κ * (8 / 3) * Real.pi) * ladF X ε (q.2, q.1))) := by
  unfold ladF
  by_cases hq : q.2 ∈ Ioo X 1
  swap
  · simp only [fun η => (edgePhi_eq f u κ hX η ε q).1 hq, indicator_of_notMem hq, mul_zero]
    exact tendsto_const_nhds
  simp only [fun η => (edgePhi_eq f u κ hX η ε q).2 hq, indicator_of_mem hq]
  by_cases hG : wG q.1 = 0
  · simp only [wQ, wP, hG, ofReal_zero, mul_zero, zero_mul, add_zero]
    exact tendsto_const_nhds
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := z_facts hX hq
  have hk := wG_neg hG
  obtain ⟨v1, v2, v3, v4⟩ := wV_bounds hX hX1 z1 z3 hk
  have hav : (X / q.2) ^ 2 * ‖q.1.2‖ ^ 2 ≤ wV X (X / q.2) q.1 := by nlinarith [mul_nonneg z1.le (sq_nonneg ‖q.1.2‖)]
  have h := (ladG_quotient (by positivity) z4 z6 v4 hav hre hε).2.const_mul ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε *
    ((Real.pi * (1 - X / q.2) / q.2 : ℝ) : ℂ) * (κ * (8 / 3) * (((1 - q.2) ^ 2 : ℝ) * (wG q.1 : ℂ))))
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  have ht : ((1 - X / q.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast z4.ne'
  have hp0 : (q.2 : ℂ) ≠ 0 := by exact_mod_cast z0.ne'
  have ep : ((1 - X / q.2 : ℝ) : ℂ) ^ (-1 - ε) = (((1 - X / q.2 : ℝ) : ℂ))⁻¹ * ((1 - X / q.2 : ℝ) : ℂ) ^ (-ε) := by
    rw [show (-1 - ε : ℂ) = -1 + -ε from sub_eq_add_neg _ _, cpow_add _ _ ht, cpow_neg_one]
  have hr : ∀ r : ℝ, ((Real.pi * r / q.2 : ℝ) : ℂ) = Real.pi * r / q.2 := fun r => by push_cast; ring
  have hr2 : ∀ r : ℝ, ((r / q.2 : ℝ) : ℂ) = r / q.2 := fun r => by push_cast; ring
  unfold ladD wQ wP
  rw [ofReal_mul (1 - X / q.2), mul_cpow_ofReal_nonneg z4.le v4.le, mul_cpow_ofReal_nonneg z4.le v4.le, ep, hr, hr2]
  linear_combination ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * Real.pi / q.2 * κ * (8 / 3) * ((1 - q.2) ^ 2 : ℝ) * (wG q.1 : ℂ) *
    ε * (((X / q.2) ^ 2 * ‖q.1.2‖ ^ 2 : ℝ) : ℂ) * ((1 - X / q.2 : ℝ) : ℂ) ^ (-ε) *
    ((wV X (X / q.2) q.1 : ℝ) : ℂ) ^ (-1 - ε)) * mul_inv_cancel₀ ht

/-- **[P5.V.1.P2.h24]** The value [P4.h11.c2.d6] of the ladder as an integral over the target leg, for `Re ε < 0`. -/
theorem pdfValue_edge {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (hX : 0 < X) (μ : ℝ)
    {R : MomentumRouting (pdfLit f false)} {w s : Fin (pdfLit f false).g.loops} {a b : ℤ}
    {c : Fin (pdfLit f false).g.loops → ℤ} (h : PdfRoute R w s a b) (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * b) * c w)
    {η : ℝ} (hη : 0 < η) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (hεσ : ‖ε‖ < (edgeQuarkTarget_collinearScaling th.nf f).topPower - 3) :
    Integrable (edgePhi f (Term.base (OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ) R)
        (ladConst ε) X η ε) ∧
      pdfValue radialDimReg (OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ) X R w a b c η ε =
        ∫ q, edgePhi f (Term.base (OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ) R)
          (ladConst ε) X η ε q := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  have hε : ε ≠ 0 := by rintro rfl; simp at hre
  set K := OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ with hK
  set u : Term (pdfLit f false) := Term.base K R with hu
  have l0 := ladderAmp_ladWt hT hX u (ladConst ε) (ladM0 X)
  have l2 := ladderAmp_ladWt hT hX u (ladConst ε) ladM2
  have l1 := fun j => ladderAmp_ladWt hT hX u (ladConst ε) (ladM1 X j)
  have hI := integrable_ladPhi hX hη l0 l2 l1 hre.le hε1 hεσ
  refine ⟨hI, ?_⟩
  have e1 := integral_ladKer_exchange hX hη l0 l2 l1 hre hε1 hεσ
  have e2 : pdfValue radialDimReg K X R w a b c η ε = ∫ q : LF.Momentum, splitDR 2 (fun v ρ => ∫ m : ℝ,
      ladKer X η (ladWt (edgeQuarkTarget th.nf f) u (ladConst ε) (ladM0 X)) (ladWt (edgeQuarkTarget th.nf f) u (ladConst ε) ladM2)
        (fun j => ladWt (edgeQuarkTarget th.nf f) u (ladConst ε) (ladM1 X j)) q.1 (m + pdfGluonMinus X q v ρ) q.2 v ρ)
          (2 - 2 * ε) := by
    unfold pdfValue
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    refine congrArg (fun F : DRIntegrand 2 => splitDR 2 F (2 - 2 * ε)) (funext fun v => funext fun ρ => ?_)
    exact pdfInt_eq_ladK K rfl X h hc hcs η hε P v ρ
  rw [e2, ← e1]
  refine Eq.trans ?_ (integral_prod _ hI).symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [splitDR_ladKer hX hη hε hε1]
  exact integral_add_right_eq_self (fun p : ℝ => ladPhi X η ε _ _ _ p y) X

/-! ### The class -/

attribute [local irreducible] CtGraphs.labellings

/-- **[P5.V.1.P2.k] The ladder class.** If a function `G`, meromorphic at 0, equals `N (1-ε) Γ(ε) ∫ ladF` for `Re ε < 0`, the
class has the value `μ^{2ε} G` near `ε = 0`. -/
theorem lad_class {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (hX : 0 < X) (hX1 : X ≤ 1) (μ : ℝ) {G : ℂ → ℂ}
    (hG : MeromorphicAt G 0)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, G ε = wN ε * (1 - ε) * Gamma ε * ∫ y, ladF X ε y) :
    (fun ε => edgeClass ct f X μ ε .ladder) =ᶠ[𝓝[≠] 0] fun ε => FR.couplingFactor μ ε 2 * G ε := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  have hσ : 0 < min 1 (hT.topPower - 3) := lt_min one_pos (sub_pos.2 hT.three_lt_topPower)
  have hP : X * (edgeQuarkTarget th.nf f).Pplus = X := mul_one X
  obtain ⟨R, w, s, a, b, c, hR, hc, hcs, hval⟩ := pdfGraphValue_ladder_closed (f := f) (anti := false) radialDimReg ct
    (edgeQuarkTarget th.nf f) (Equiv.refl _) (Equiv.refl _) X μ
  rw [hP] at hval
  have hlim : limCont (pdfValue radialDimReg (OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ) X
      R w a b c) =ᶠ[𝓝[≠] 0] fun ε => wL⁻¹ * G ε := by
    refine limCont_eventuallyEq ((analyticAt_const.meromorphicAt).mul hG) ?_
    filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hσ)] with ε h1 hre hb
    have hb' := lt_min_iff.1 (mem_ball_zero_iff.1 hb)
    set u : Term (pdfLit f false) := Term.base (OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ) R
    obtain ⟨C, hC⟩ := norm_edgePhi_le f u (ladConst ε) hX hX1 hre hb'.1
    have hdom : Integrable fun q : LF.Momentum × ℝ => C * (legDom q.1 * (Ioo X 1).indicator (fun _ => (1 : ℝ)) q.2) := by
      refine (Integrable.mul_prod integrable_legDom ?_).const_mul C
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    have h01 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using hη
    have ht := tendsto_integral_filter_of_dominated_convergence _
      (h01.mono fun η hη => (pdfValue_edge ct f hX μ hR hc hcs hη.1 hre hb'.1 hb'.2).1.aestronglyMeasurable)
      (h01.mono fun η hη => .of_forall (hC η hη.1 hη.2)) hdom
      (.of_forall fun q => tendsto_edgePhi f u (ladConst ε) hX hX1 hre hb'.1 q)
    have hsw : ∫ q : LF.Momentum × ℝ, ladF X ε (q.2, q.1) = ∫ y, ladF X ε y :=
      integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure LF.Momentum)) (ladF X ε)
    rw [integral_const_mul, hsw] at ht
    have e : (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (ladConst ε * (8 / 3) * Real.pi) * (∫ y, ladF X ε y) = wL⁻¹ * G ε := by
      rw [h1]
      unfold ladConst wN wL loopNorm
      ring
    rw [e] at ht
    exact ht.congr' (h01.mono fun η hη => (pdfValue_edge ct f hX μ hR hc hcs hη.1 hre hb'.1 hb'.2).2.symm)
  filter_upwards [hlim] with ε h1
  refine (classSum_const ct _ _ _ X μ ε (FR.couplingFactor μ ε 2 * (wL⁻¹ * G ε)) (fun Γ hΓ => ?_)
    (card_labellings_pdfLadder f false)).trans ?_
  · obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    refine (pdfGraphValue_ladder_relabel_eq (f := f) (anti := false) radialDimReg ct (edgeQuarkTarget th.nf f) σV
      (Equiv.refl _) σH (Equiv.refl _) X μ ε).trans ?_
    rw [hval ε, h1]
    have c1 : ctCoeff (Term.base (OrderTwo.pdfKin th ct (edgeQuarkTarget th.nf f) (ladderParton f false) X μ) R) ε = 1 := by
      unfold ctCoeff
      refine Finset.prod_eq_one fun v _ => ?_
      change Fin 5 at v
      fin_cases v <;> rfl
    have c2 : FR.couplingFactor μ ε ((pdfLit f false).g.gPower - 2 * ctOrderSum (Γ := pdfLit f false)) =
        FR.couplingFactor μ ε 2 := rfl
    rw [c1, c2, one_mul]
  · field_simp [wL_ne]

end DISFact.NonVacuityPdf
