import DISFact.Assembly.NonVacuityVertexBoundBorn
import DISFact.Assembly.NonVacuityVertexBoundVar

/-!
# [P5.V.1.X11] The amplitude of the real vertex cut: bounds that are powers of `q⁻`

The constants of [P5.V.1.X7.7f] and [P5.V.1.X7.7] come from compactness. Here they are at most a power of `q⁻`, uniformly in `x`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L L' x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-- **[P5.V.1.X11.d1]** On the box `genBox q`, `q ≥ 1`, the function and its Lipschitz constant are at most a power of `q`. -/
def PolB (f : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ q, 1 ≤ q → ∀ a ∈ genBox q, |f x q a| ≤ C * q ^ k ∧
    ∀ b ∈ genBox q, |f x q a - f x q b| ≤ C * q ^ k * ‖a - b‖

/-- **[P5.V.1.X11.h1]** A larger power and a larger constant. -/
theorem pow_mono_bound {C D q : ℝ} {k l : ℕ} (hC : 0 ≤ C) (hq : 1 ≤ q) (h : C ≤ D) (hk : k ≤ l) : C * q ^ k ≤ D * q ^ l :=
  mul_le_mul h (pow_le_pow_right₀ hq hk) (by positivity) (hC.trans h)

/-- **[P5.V.1.X11.h2]** Constants, the parameters and the five coordinates. -/
theorem polB_basic : (∀ c : ℝ, PolB fun _ _ _ => c) ∧ (PolB fun x _ _ => x) ∧ (PolB fun _ q _ => q) ∧ (PolB fun _ _ a => a.1) ∧
    (PolB fun _ _ a => a.2.1) ∧ (PolB fun _ _ a => a.2.2.1) ∧ (PolB fun _ _ a => a.2.2.2.1) ∧ PolB fun _ _ a => a.2.2.2.2 := by
  have key : ∀ f : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ∀ q, 1 ≤ q → ∀ a ∈ genBox q, |f x q a| ≤ 2 * q ∧
      ∀ b ∈ genBox q, |f x q a - f x q b| ≤ ‖a - b‖) → PolB f := fun f h =>
    ⟨2, 1, zero_le_two, fun x hx q hq a ha => ⟨by rw [pow_one]; exact (h x hx q hq a ha).1, fun b hb =>
      ((h x hx q hq a ha).2 b hb).trans (le_mul_of_one_le_left (norm_nonneg _) (by rw [pow_one]; linarith))⟩⟩
  refine ⟨fun c => ⟨|c|, 0, abs_nonneg c, fun x hx q hq a ha => ⟨by simp, fun b hb => by simp; positivity⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact key _ fun x hx q hq a ha => ⟨by rw [abs_of_nonneg hx.1]; linarith [hx.2], fun b hb => by simp⟩
  · exact key _ fun x hx q hq a ha => ⟨by rw [abs_of_nonneg (by linarith)]; linarith, fun b hb => by simp⟩
  all_goals
    refine key _ fun x hx q hq a ha => ?_
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩, ⟨h5, h5'⟩⟩ := ha
    refine ⟨by rw [abs_of_nonneg (by assumption)]; linarith, fun b hb => ?_⟩
  · exact norm_fst_le (a - b)
  · exact (norm_fst_le (a - b).2).trans (norm_snd_le (a - b))
  · exact (norm_fst_le (a - b).2.2).trans ((norm_snd_le (a - b).2).trans (norm_snd_le (a - b)))
  · exact (norm_fst_le (a - b).2.2.2).trans ((norm_snd_le (a - b).2.2).trans ((norm_snd_le (a - b).2).trans (norm_snd_le (a - b))))
  · exact (norm_snd_le (a - b).2.2.2).trans ((norm_snd_le (a - b).2.2).trans ((norm_snd_le (a - b).2).trans (norm_snd_le (a - b))))

/-- **[P5.V.1.X11.h3]** Products. -/
theorem PolB.mul {f g : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hf : PolB f) (hg : PolB g) : PolB fun x q a => f x q a * g x q a := by
  obtain ⟨C, k, hC, h1⟩ := hf
  obtain ⟨D, l, hD, h2⟩ := hg
  refine ⟨2 * (C * D), k + l, by positivity, fun x hx q hq a ha => ?_⟩
  obtain ⟨a1, a2⟩ := h1 x hx q hq a ha
  obtain ⟨b1, b2⟩ := h2 x hx q hq a ha
  have hq0 : 0 < q := by linarith
  have e : C * q ^ k * (D * q ^ l) = C * D * q ^ (k + l) := by rw [pow_add]; ring
  have p0 : 0 ≤ C * D * q ^ (k + l) := by positivity
  refine ⟨?_, fun b hb => ?_⟩
  · rw [abs_mul]
    refine (mul_le_mul a1 b1 (abs_nonneg _) (by positivity)).trans ?_
    rw [e]; linarith
  · rw [show f x q a * g x q a - f x q b * g x q b = (f x q a - f x q b) * g x q a + f x q b * (g x q a - g x q b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (a2 b hb) b1 (abs_nonneg _) (by positivity))
      (mul_le_mul (h1 x hx q hq b hb).1 (b2 b hb) (abs_nonneg _) (by positivity))).trans (le_of_eq ?_)
    rw [pow_add]; ring

/-- **[P5.V.1.X11.h4]** Sums. -/
theorem PolB.add {f g : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hf : PolB f) (hg : PolB g) : PolB fun x q a => f x q a + g x q a := by
  obtain ⟨C, k, hC, h1⟩ := hf
  obtain ⟨D, l, hD, h2⟩ := hg
  refine ⟨C + D, k + l, by positivity, fun x hx q hq a ha => ?_⟩
  obtain ⟨a1, a2⟩ := h1 x hx q hq a ha
  obtain ⟨b1, b2⟩ := h2 x hx q hq a ha
  have m1 := pow_mono_bound hC hq le_rfl (Nat.le_add_right k l)
  have m2 := pow_mono_bound hD hq le_rfl (Nat.le_add_left l k)
  refine ⟨(abs_add_le _ _).trans (by linarith), fun b hb => ?_⟩
  rw [show f x q a + g x q a - (f x q b + g x q b) = (f x q a - f x q b) + (g x q a - g x q b) by ring]
  refine (abs_add_le _ _).trans ?_
  have c1 := (a2 b hb).trans (mul_le_mul_of_nonneg_right m1 (norm_nonneg _))
  have c2 := (b2 b hb).trans (mul_le_mul_of_nonneg_right m2 (norm_nonneg _))
  linarith

/-- **[P5.V.1.X11.h5]** Differences. -/
theorem PolB.sub {f g : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hf : PolB f) (hg : PolB g) : PolB fun x q a => f x q a - g x q a := by
  have h := hf.add ((polB_basic.1 (-1)).mul hg)
  have e : (fun x q a => f x q a + -1 * g x q a) = fun x q a => f x q a - g x q a := by funext x q a; ring
  exact e ▸ h

/-- **[P5.V.1.X11.1]** The virtuality and the six numerators of the real cut have this property. -/
theorem polB_real (Pp Pm : ℝ) : (PolB fun x q => realS x q) ∧ ∀ i, PolB fun x q => realN Pp Pm x q i := by
  obtain ⟨c, x, q, a, b, X, K, s⟩ := polB_basic
  have two : ∀ {f}, PolB f → PolB fun x q a => f x q a / 2 := fun {f} hf => by
    have e : (fun x q a => f x q a * 2⁻¹) = fun x q a => f x q a / 2 := by funext x q a; ring
    exact e ▸ hf.mul (c 2⁻¹)
  have D : PolB fun x q a => lkD x q a.1 a.2.1 := (x.mul b).sub (q.mul a)
  have KP := (X.mul (c Pm)).add (K.mul (c Pp))
  have ks := ((two s).sub (X.mul q)).add (x.mul K)
  have Ps := ((c Pp).mul (b.sub q)).add ((c Pm).mul (a.add x))
  have Pr := ((c Pp).mul b).add ((c Pm).mul a)
  refine ⟨(c (-2)).mul ((x.mul (q.sub b)).add (a.mul q)), fun i => ?_⟩
  fin_cases i
  · exact ((two s).mul (b.sub q)).add (D.mul K)
  · exact ks.mul b
  · exact (D.mul ((KP.mul (c Pm)).sub (two ((c (2 * Pp * Pm)).mul K)))).add ((K.mul Ps).mul Pr)
  · exact ((KP.mul Ps).mul b).add ((ks.mul (c Pm)).mul Pr)
  · exact ((KP.mul Pr).mul (b.sub q)).add (((two s).mul (c Pm)).mul Ps)
  · exact (c (2 * Pp * Pm)).mul ((ks.mul b).sub ((two s).mul (b.sub q)))

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.2]** The subtraction bound [P5.V.1.X7.7] with its constant, from bounds on the box. -/
theorem polA_sub_const (hG : StruckDens G M L) (hG' : QuadDens G L') (hL' : 0 ≤ L') (hx : 0 < x) (hq : 0 < qm)
    {Cn Cs Ln Ls : ℝ} (hCn : 0 ≤ Cn) (hCs : 0 ≤ Cs) (hLn : 0 ≤ Ln) (hLs : 0 ≤ Ls) (bn : ∀ q ∈ genBox qm, ‖n q‖ ≤ Cn)
    (bs : ∀ q ∈ genBox qm, ‖realS x qm q‖ ≤ Cs) (ln : ∀ q ∈ genBox qm, ∀ q' ∈ genBox qm, ‖n q - n q'‖ ≤ Ln * ‖q - q'‖)
    (ls : ∀ q ∈ genBox qm, ∀ q' ∈ genBox qm, ‖realS x qm q - realS x qm q'‖ ≤ Ls * ‖q - q'‖)
    {p : LF.Momentum} {y σ : ℝ} (θ : ℝ) (hX : 0 < p.1 - x) (hy : y ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ) (hσq : σ ≤ qm) :
    ‖polA G n x qm p y σ θ - polA G n x qm p y 0 θ‖ ≤ (2 * L' * (Cn / (2 * x)) * Real.sqrt qm +
      L' / (4 * x ^ 2) * ((Ln * Cs + Cn * Ls) * (3 * Real.sqrt qm))) * Real.sqrt σ := by
  set a := Real.sqrt qm with ha
  set C₁ := 2 * L' * (Cn / (2 * x)) * a with hC₁
  set C₂ := L' / (4 * x ^ 2) * ((Ln * Cs + Cn * Ls) * (3 * a)) with hC₂
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have c1 : 0 ≤ C₁ := by positivity
  have c2 : 0 ≤ C₂ := by positivity
  have ea : 2 * L' * (Cn / (2 * x)) * a + L' / (4 * x ^ 2) * ((Ln * Cs + Cn * Ls) * (3 * a)) = C₁ + C₂ := by rw [hC₁, hC₂]
  rw [ea]
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt σ := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
  have hσab : σ ≤ a * b := by
    have h1 : b ^ 2 = σ := by rw [hb]; exact Real.sq_sqrt hσ
    have h2 : b ≤ a := by rw [hb]; exact Real.sqrt_le_sqrt hσq
    nlinarith
  rw [← hb]
  set u₀ := polU x qm p 0 with hu₀
  have hu : polU x qm p σ = u₀ + σ := polU_eq hX σ
  by_cases h0 : p.1 < 1 ∧ u₀ < 0
  swap
  · have h0' : ¬ (p.1 < 1 ∧ polU x qm p σ < 0) := fun h => h0 ⟨h.1, by linarith [h.2]⟩
    unfold polA
    rw [polG_zero hG h0, polG_zero hG h0', zero_mul, zero_mul, sub_zero, norm_zero]
    positivity
  obtain ⟨m1, m2, m3⟩ := polPt_mem hx hq hX h0.1 hy le_rfl θ h0.2
  rw [← hu₀] at m2
  set q₀ := polPt x p y 0 θ with hq₀
  have hu0 : 0 < |u₀| := abs_pos.2 h0.2.ne
  set S₀ := realS x qm q₀ with hS₀
  have hS0 : 0 < |S₀| := abs_pos.2 m3
  -- the value at `σ = 0` with one factor of the density
  have key : ∀ g : ℂ, ‖g‖ ≤ 2 * L' * (|u₀| * σ) → ‖g * ((S₀ : ℂ)⁻¹ * n q₀)‖ ≤ C₁ * b := fun g hg => by
    rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
    calc _ ≤ 2 * L' * (|u₀| * σ) * ((2 * x * |u₀|)⁻¹ * Cn) :=
          mul_le_mul hg (mul_le_mul (inv_anti₀ (by positivity) m2) (bn _ m1) (norm_nonneg _) (by positivity)) (by positivity)
            (by positivity)
      _ = 2 * L' * (Cn / (2 * x)) * σ := by field_simp
      _ ≤ 2 * L' * (Cn / (2 * x)) * (a * b) := mul_le_mul_of_nonneg_left hσab (by positivity)
      _ = C₁ * b := by rw [hC₁]; ring
  by_cases h : polU x qm p σ < 0
  swap
  · have h' : ¬ (p.1 < 1 ∧ polU x qm p σ < 0) := fun h2 => h h2.2
    have e : polA G n x qm p y σ θ = 0 := by unfold polA; rw [polG_zero hG h', zero_mul]
    have hσu : |u₀| ≤ σ := by rw [abs_of_neg h0.2]; linarith [not_lt.1 h]
    have hg : ‖G p.1 u₀ p.2‖ ≤ 2 * L' * (|u₀| * σ) := by
      have h3 := hG' p.1 u₀ 0 p.2 h0.2.le le_rfl
      rw [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero, abs_zero, add_zero] at h3
      refine h3.trans ?_
      have : |u₀| * |u₀| ≤ |u₀| * σ := mul_le_mul_of_nonneg_left hσu hu0.le
      nlinarith [mul_nonneg hL' (mul_nonneg hu0.le hσ), mul_le_mul_of_nonneg_left this hL']
    rw [e, zero_sub, norm_neg]
    refine (key _ hg).trans ?_
    nlinarith [mul_nonneg c2 b0]
  obtain ⟨n1, n2, n3⟩ := polPt_mem hx hq hX h0.1 hy hσ θ h
  have hd := polPt_dist hq hX h0.1 hx hy hσ θ h
  rw [← hb, ← ha, ← hq₀] at hd
  unfold polA
  rw [← hq₀, ← hu₀, ← hS₀]
  set u := polU x qm p σ with hud
  set q := polPt x p y σ θ with hqd
  set S := realS x qm q with hS
  have huu : |u| ≤ |u₀| := by rw [abs_of_neg h, abs_of_neg h0.2]; linarith
  have hup : 0 < |u| := abs_pos.2 h.ne
  have hSp : 0 < |S| := abs_pos.2 n3
  have hg1 : ‖G p.1 u p.2 - G p.1 u₀ p.2‖ ≤ 2 * L' * (|u₀| * σ) := by
    refine (hG' p.1 u u₀ p.2 h.le h0.2.le).trans ?_
    rw [show u - u₀ = σ by rw [hu]; ring, abs_of_nonneg hσ]
    have : (|u| + |u₀|) * σ ≤ 2 * |u₀| * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
    nlinarith [mul_le_mul_of_nonneg_left this hL']
  have hg2 : ‖G p.1 u p.2‖ ≤ L' * (|u| * |u₀|) := by
    have h3 := hG' p.1 u 0 p.2 h.le le_rfl
    rw [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero, abs_zero, add_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huu hup.le) hL')
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast n3
  have hS0c : (S₀ : ℂ) ≠ 0 := by exact_mod_cast m3
  have hdiff : ‖n q * S₀ - n q₀ * S‖ ≤ (Ln * Cs + Cn * Ls) * (3 * a) * b := by
    have e : n q * S₀ - n q₀ * S = (n q - n q₀) * S₀ - n q₀ * ((S - S₀ : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real]
    have t1 := mul_le_mul ((ln q n1 q₀ m1).trans (mul_le_mul_of_nonneg_left hd hLn)) (bs _ m1) (norm_nonneg _) (by positivity)
    have t2 := mul_le_mul (bn _ m1) ((ls q n1 q₀ m1).trans (mul_le_mul_of_nonneg_left hd hLs)) (norm_nonneg _) hCn
    refine (add_le_add t1 t2).trans (le_of_eq (by ring))
  have e : G p.1 u p.2 * ((S : ℂ)⁻¹ * n q) - G p.1 u₀ p.2 * ((S₀ : ℂ)⁻¹ * n q₀) =
      (G p.1 u p.2 - G p.1 u₀ p.2) * ((S₀ : ℂ)⁻¹ * n q₀) + G p.1 u p.2 * ((S : ℂ)⁻¹ * (S₀ : ℂ)⁻¹ * (n q * S₀ - n q₀ * S)) := by
    field_simp; ring
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (key _ hg1) ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ L' * (|u| * |u₀|) * ((2 * x * |u|)⁻¹ * (2 * x * |u₀|)⁻¹ * ((Ln * Cs + Cn * Ls) * (3 * a) * b)) := by
        refine mul_le_mul hg2 (mul_le_mul (mul_le_mul (inv_anti₀ (by positivity) n2) (inv_anti₀ (by positivity) m2) (by positivity)
          (by positivity)) hdiff (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = C₂ * b := by rw [hC₂]; field_simp; ring

/-- **[P5.V.1.X11.3]** The bound [P5.V.1.X7.7f] with its constant. -/
theorem polA_bound_const (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) {Cn : ℝ} (hCn : 0 ≤ Cn)
    (bn : ∀ q ∈ genBox qm, ‖n q‖ ≤ Cn) {p : LF.Momentum} {y σ : ℝ} (θ : ℝ) (hX : 0 < p.1 - x) (hy : y ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ) :
    ‖polA G n x qm p y σ θ‖ ≤ L / (2 * x) * Cn := by
  by_cases h : p.1 < 1 ∧ polU x qm p σ < 0
  swap
  · unfold polA; rw [polG_zero hG h, zero_mul, norm_zero]; positivity
  obtain ⟨m1, m2, m3⟩ := polPt_mem hx hq hX h.1 hy hσ θ h.2
  have hu := abs_pos.2 h.2.ne
  have hg : ‖G p.1 (polU x qm p σ) p.2‖ ≤ L * |polU x qm p σ| := by
    have := hG.lip p.1 (polU x qm p σ) 0 p.2
    rwa [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero] at this
  unfold polA
  rw [norm_mul, norm_mul, ← mul_assoc, norm_inv, norm_real, Real.norm_eq_abs]
  refine mul_le_mul ?_ (bn _ m1) (norm_nonneg _) (by positivity)
  calc _ ≤ (L * |polU x qm p σ|) * (2 * x * |polU x qm p σ|)⁻¹ :=
        mul_le_mul hg (inv_anti₀ (by positivity) m2) (by positivity) (by positivity)
    _ = L / (2 * x) := by field_simp

/-- **[P5.V.1.X11.4] The amplitude is at most a power of `q⁻`**, and so is the constant of the subtraction bound, for `x ≥ x₀`. -/
theorem polA_grow (nf : ℕ) (f : Fin nf) (Pp Pm : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (i : Fin 6) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ x q, x₀ ≤ x → x ≤ 1 → 1 ≤ q → ∀ (p : LF.Momentum) (y σ θ : ℝ), 0 < p.1 - x → y ∈ Ioo (0 : ℝ) 1 → 0 ≤ σ →
      ‖polA (edgeDens nf f) (fun z => (realN Pp Pm x q i z : ℂ)) x q p y σ θ‖ ≤ C * q ^ k ∧ (σ ≤ q →
        ‖polA (edgeDens nf f) (fun z => (realN Pp Pm x q i z : ℂ)) x q p y σ θ -
          polA (edgeDens nf f) (fun z => (realN Pp Pm x q i z : ℂ)) x q p y 0 θ‖ ≤ C * q ^ k * Real.sqrt σ) := by
  obtain ⟨⟨S, a, hS, h1⟩, h⟩ := polB_real Pp Pm
  obtain ⟨N, b, hN, h2⟩ := h i
  refine ⟨24 / (2 * x₀) * N + (2 * 18 * (N / (2 * x₀)) + 18 / (4 * x₀ ^ 2) * (6 * (N * S))), a + b + 1, by positivity,
    fun x q hx hx1 hq p y σ θ hX hy hσ => ?_⟩
  have x0 : 0 < x := hx₀.trans_le hx
  have q0 : 0 < q := by linarith
  have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨x0.le, hx1⟩
  have g1 := struckDens_edge nf f
  have bn : ∀ z ∈ genBox q, ‖((realN Pp Pm x q i z : ℝ) : ℂ)‖ ≤ N * q ^ b := fun z hz => by
    rw [norm_real]; exact (h2 x hmem q hq z hz).1
  constructor
  · refine (polA_bound_const g1 (by norm_num) x0 q0 (by positivity) bn θ hX hy hσ).trans ?_
    calc 24 / (2 * x) * (N * q ^ b) ≤ 24 / (2 * x₀) * (N * q ^ b) := by gcongr
      _ = 24 / (2 * x₀) * N * q ^ b := by ring
      _ ≤ _ := pow_mono_bound (by positivity) hq (le_add_of_nonneg_right (by positivity)) (by omega)
  · intro hσq
    have h3 := polA_sub_const (Cn := N * q ^ b) (Cs := S * q ^ a) (Ln := N * q ^ b) (Ls := S * q ^ a) g1 (quadDens_edge nf f) (by norm_num)
      x0 q0 (by positivity) (by positivity) (by positivity) (by positivity) bn (fun z hz => (h1 x hmem q hq z hz).1)
      (fun z hz z' hz' => by rw [← ofReal_sub, norm_real]; exact (h2 x hmem q hq z hz).2 z' hz')
      (fun z hz z' hz' => (h1 x hmem q hq z hz).2 z' hz') θ hX hy hσ hσq
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have sq : Real.sqrt q ≤ q := Real.sqrt_le_iff.2 ⟨q0.le, by nlinarith⟩
    calc _ ≤ 2 * 18 * (N * q ^ b / (2 * x₀)) * q + 18 / (4 * x₀ ^ 2) * ((N * q ^ b * (S * q ^ a) + N * q ^ b * (S * q ^ a)) * (3 * q)) := by
          gcongr
      _ = 2 * 18 * (N / (2 * x₀)) * q ^ (b + 1) + 18 / (4 * x₀ ^ 2) * (6 * (N * S)) * q ^ (a + b + 1) := by ring
      _ ≤ 2 * 18 * (N / (2 * x₀)) * q ^ (a + b + 1) + 18 / (4 * x₀ ^ 2) * (6 * (N * S)) * q ^ (a + b + 1) :=
          add_le_add (pow_mono_bound (by positivity) hq le_rfl (by omega)) le_rfl
      _ = (2 * 18 * (N / (2 * x₀)) + 18 / (4 * x₀ ^ 2) * (6 * (N * S))) * q ^ (a + b + 1) := by ring
      _ ≤ _ := pow_mono_bound (by positivity) hq (le_add_of_nonneg_left (by positivity)) le_rfl

end DISFact.NonVac
