import DISFact.Assembly.UVCatEarsN1Eta
import DISFact.Assembly.ShellAverage

/-!
# [R.15a.3.E.h2y31] N1c-tt: the coefficient of `1/t` of a three-line loop

Three lines `n = a, b, g` with momenta `l + (rₙ, Mₙ, ρₙ)`; `yₙ = l⁻ + Mₙ`, `xₙ = S yₙ`, `Eₙ = S|v + ρₙ|²`, `S = ±1`.
The numerator is bilinear in the momenta of `a` and `b`: `Σ_{μν} P_μ Q_ν m_{μν}`, components
`μ = (plus, minus, 1, 2)`, for any numbers `m`. The angle average of `loneValue` [R.15a.3.E.h2y19f] at
`|v|² = t` is `G₀ + A₀(r)/t + O(1/t²)`, uniformly for `|rₙ| ≤ R`, `G₀` free of `r` (B67, closed form).
-/

namespace DISFact.LF

open Finset

/-- **[R.15a.3.E.h2y31a]** The line `k` is alone on its side of the real axis. -/
def Lone (y : Fin 3 → ℝ) (k : Fin 3) : Prop := y (k + 1) * y k < 0 ∧ y (k + 2) * y k < 0

/-- **[R.15a.3.E.h2y31b]** Components of a line momentum: plus, minus, transverse. -/
def lineVec (p m : ℝ) (t : Fin 2 → ℝ) : Fin 4 → ℝ := ![p, m, t 0, t 1]

/-- **[R.15a.3.E.h2y31c]** The coefficients in `z` of `Σ_{μν} (P + z e₊)_μ (Q + z e₊)_ν m_{μν}`. -/
noncomputable def quadCoeff (m : Fin 4 → Fin 4 → ℂ) (P Q : Fin 4 → ℝ) : Fin 3 → ℂ :=
  ![∑ μ, ∑ ν, (P μ * Q ν : ℂ) * m μ ν, ∑ ν, (Q ν : ℂ) * m 0 ν + ∑ μ, (P μ : ℂ) * m μ 0, m 0 0]

/-- **[R.15a.3.E.h2y31d]** The Dirac bracket of the closed form for the lone line `k` (B67), in terms of
the bilinear numerator `m` (`m_{μν} = M_μ V M_ν`, `M = (n̸, n̸', T₁, T₂)`). -/
noncomputable def loneBracket (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ)
    (k : Fin 3) : ℂ :=
  let G : Fin 3 → Fin 2 → ℝ := fun j i => (ρ j i - ρ k i) / (y j - y k)
  let W : Fin 3 → Fin 2 → ℝ := fun c i => ρ c i - ρ k i + y k * (G (k + 1) i + G (k + 2) i)
  let e : ℝ := r 0 + r 1 - 2 * r k +
    (((ρ (k + 1) 0 - ρ k 0) ^ 2 + (ρ (k + 1) 1 - ρ k 1) ^ 2) / 2 - y (k + 1) * (r (k + 1) - r k)) /
      (y (k + 1) - y k) +
    (((ρ (k + 2) 0 - ρ k 0) ^ 2 + (ρ (k + 2) 1 - ρ k 1) ^ 2) / 2 - y (k + 2) * (r (k + 2) - r k)) /
      (y (k + 2) - y k) +
    y k * ((G (k + 1) 0 ^ 2 + G (k + 1) 1 ^ 2) + (G (k + 2) 0 ^ 2 + G (k + 2) 1 ^ 2) +
      (G (k + 1) 0 * G (k + 2) 0 + G (k + 1) 1 * G (k + 2) 1))
  (e : ℂ) * m 0 0 + (y 1 : ℂ) * m 0 1 + (y 0 : ℂ) * m 1 0 +
    ((W 1 0 : ℝ) : ℂ) * m 0 2 + ((W 1 1 : ℝ) : ℂ) * m 0 3 +
    ((W 0 0 : ℝ) : ℂ) * m 2 0 + ((W 0 1 : ℝ) : ℂ) * m 3 0 + (y k : ℂ) * (m 2 2 + m 3 3)

/-- **[R.15a.3.E.h2y31e]** The factor `sgn(y_k)/∏ⱼ (yⱼ − y_k)`. -/
noncomputable def lonePref (y : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  (if y k < 0 then -1 else 1) / ((y (k + 1) - y k) * (y (k + 2) - y k))

open Classical in
/-- **[R.15a.3.E.h2y31f] The closed form of `A₀`** (B67), for the numerator `−2 Σ P_μ Q_ν m_{μν}`: `iπ` times
the bracket of the line that is alone on its side; `0` if all `yₙ` have one sign. -/
noncomputable def loopA0 (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ k, if Lone y k then Real.pi * Complex.I * (lonePref y k * loneBracket y r ρ m k) else 0

/-! ### The loop value as a sum over lone lines -/

/-- **[R.15a.3.E.h2y32a]** -/
theorem eval_quadCoeff (m : Fin 4 → Fin 4 → ℂ) (P Q : Fin 4 → ℝ) (z : ℂ) :
    (numPoly (quadCoeff m P Q)).eval z =
      ∑ μ, ∑ ν, ((P μ + if μ = 0 then z else 0) * (Q ν + if ν = 0 then z else 0)) * m μ ν := by
  rw [eval_numPoly]
  simp [quadCoeff, Fin.sum_univ_succ]
  ring

/-- **[R.15a.3.E.h2y32b]** -/
theorem residue_three (z : Fin 3 → ℂ) (P : Polynomial ℂ) (k : Fin 3) :
    residue z P k = P.eval (z k) * ((z k - z (k + 1))⁻¹ * (z k - z (k + 2))⁻¹) := by
  have h : univ.erase k = {k + 1, k + 2} := by revert k; decide
  have h' : k + 1 ≠ k + 2 := by revert k; decide
  rw [residue, h, Finset.prod_pair h', div_eq_mul_inv, mul_inv]

open Classical in
/-- **[R.15a.3.E.h2y32c]** `loneValue` for three lines: a constant and the residues of the lone lines. -/
theorem loneValue_three {x : Fin 3 → ℝ} (hx : ∀ n, x n ≠ 0) (r E : Fin 3 → ℝ) (c : Fin 3 → ℂ) (η : ℝ) :
    loneValue x r E c η = (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
      ((if (univ.filter fun j => x j < 0).card ≤ 1 then 0 else c 2) +
        ∑ k, if Lone x k then (if x k < 0 then 1 else -1) *
          residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) k else 0)) := by
  have hc : (numPoly c).coeff 2 = c 2 := by
    simp [numPoly, Fin.sum_univ_three, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C]
  unfold loneValue
  congr 2
  have hs : ∀ i j, x i * x j < 0 ↔ ¬(x i < 0 ↔ x j < 0) := fun i j => by
    rcases lt_or_gt_of_ne (hx i) with h | h <;> rcases lt_or_gt_of_ne (hx j) with h' | h' <;>
      simp [mul_neg_iff, h, h', h.le, h'.le, not_lt.2 h.le, not_lt.2 h'.le]
  simp only [Finset.card_filter, Finset.sum_filter, Fin.sum_univ_three, Lone]
  rw [show (3 - 1 : ℕ) = 2 from rfl, hc]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rcases lt_or_gt_of_ne (hx 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hx 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hx 2) with h2 | h2 <;>
    simp [hs, h0, h1, h2, not_lt.2 h0.le, not_lt.2 h1.le, not_lt.2 h2.le, sub_eq_add_neg] <;> ring

/-! ### The scaled residue of the lone line -/

/-- **[R.15a.3.E.h2y33a]** A quadratic polynomial in `δ` whose linear coefficient is linear in `(cos φ, sin φ)`. -/
noncomputable def angQuad (a : ℝ) (α : Fin 2 → ℝ) (c : (Fin 3 → ℝ) → ℝ) (δ : ℝ) (p : ℝ × (Fin 3 → ℝ)) : ℝ :=
  a + (α 0 * Real.cos p.1 + α 1 * Real.sin p.1) * δ + c p.2 * δ ^ 2

/-- **[R.15a.3.E.h2y33a]** -/
theorem parityExp_angQuad (K : Set (ℝ × (Fin 3 → ℝ))) (a : ℝ) (α : Fin 2 → ℝ) {c : (Fin 3 → ℝ) → ℝ}
    (hc : Continuous c) : ParityExp angleRefl K (angQuad a α c) (fun _ => a)
      (fun p => α 0 * Real.cos p.1 + α 1 * Real.sin p.1) (fun p => c p.2) :=
  ParityExp.quadratic (by fun_prop) (by fun_prop) (hc.comp continuous_snd)
    (fun p => ⟨rfl, by simp only [angleRefl, Real.cos_add_pi, Real.sin_add_pi]; ring, rfl⟩) fun _ _ => rfl

/-- **[R.15a.3.E.h2y33b]** The `δ²` coefficient, averaged over the angle, of
`(a + α·ω δ + a₂δ²)(b + β·ω δ + b₂δ²)/((d + g·ω δ + d₂δ²)(e + h·ω δ + e₂δ²))`. -/
noncomputable def avgFour (a b d e : ℝ) (α β g h : Fin 2 → ℝ) (a₂ b₂ d₂ e₂ : ℝ) : ℝ :=
  (a₂ * b + a * b₂) / (d * e) + (α 0 * β 0 + α 1 * β 1) / (2 * (d * e)) -
    ((a * β 0 + b * α 0) * (g 0 / d + h 0 / e) + (a * β 1 + b * α 1) * (g 1 / d + h 1 / e)) / (2 * (d * e)) +
    a * b / (d * e) * ((g 0 ^ 2 + g 1 ^ 2) / (2 * d ^ 2) - d₂ / d + (h 0 ^ 2 + h 1 ^ 2) / (2 * e ^ 2) - e₂ / e +
      (g 0 * h 0 + g 1 * h 1) / (2 * (d * e)))

/-- **[R.15a.3.E.h2y33c]** -/
theorem avgExp_four (R : ℝ) (a b : ℝ) {d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (α β g h : Fin 2 → ℝ)
    {a₂ b₂ d₂ e₂ : (Fin 3 → ℝ) → ℝ} (ha : Continuous a₂) (hb : Continuous b₂) (hd₂ : Continuous d₂)
    (he₂ : Continuous e₂) :
    AvgExp R (fun tt φ r => ((angQuad a α a₂ (Real.sqrt tt)⁻¹ (φ, r) * angQuad b β b₂ (Real.sqrt tt)⁻¹ (φ, r) *
        ((angQuad d g d₂ (Real.sqrt tt)⁻¹ (φ, r))⁻¹ * (angQuad e h e₂ (Real.sqrt tt)⁻¹ (φ, r))⁻¹) : ℝ) : ℂ))
      ((a * b * (d⁻¹ * e⁻¹) : ℝ) : ℂ)
      fun r => (avgFour a b d e α β g h (a₂ r) (b₂ r) (d₂ r) (e₂ r) : ℂ) := by
  have hK : IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ rBox (ι := Fin 3) R) := isCompact_Icc.prod (isCompact_rBox R)
  have hm : ∀ {a : ℝ} {α : Fin 2 → ℝ} {c : (Fin 3 → ℝ) → ℝ} (_ : Continuous c) (δ : ℝ),
      Measurable (angQuad a α c δ) := fun hc δ => by
    have := hc.measurable
    unfold angQuad
    fun_prop
  refine (((parityExp_angQuad _ a α ha).mul hK (parityExp_angQuad _ b β hb)).mul hK
    (((parityExp_angQuad _ d g hd₂).inv hK hd).mul hK ((parityExp_angQuad _ e h he₂).inv hK he))).avgExp
    (f := fun δ p => angQuad a α a₂ δ p * angQuad b β b₂ δ p * ((angQuad d g d₂ δ p)⁻¹ * (angQuad e h e₂ δ p)⁻¹))
    (fun δ => ((hm ha δ).mul (hm hb δ)).mul ((hm hd₂ δ).inv.mul (hm he₂ δ).inv))
    (fun p => rfl) (by unfold avgFour; fun_prop) fun r => ?_
  let Q : ℝ → ℝ → ℝ := fun x s =>
    a * b * (d⁻¹ * ((h 0 * x + h 1 * s) ^ 2 / e ^ 3 - e₂ r / e ^ 2) +
      -(g 0 * x + g 1 * s) / d ^ 2 * (-(h 0 * x + h 1 * s) / e ^ 2) +
      ((g 0 * x + g 1 * s) ^ 2 / d ^ 3 - d₂ r / d ^ 2) * e⁻¹) +
    (a * (β 0 * x + β 1 * s) + (α 0 * x + α 1 * s) * b) *
      (d⁻¹ * (-(h 0 * x + h 1 * s) / e ^ 2) + -(g 0 * x + g 1 * s) / d ^ 2 * e⁻¹) +
    (a * b₂ r + (α 0 * x + α 1 * s) * (β 0 * x + β 1 * s) + a₂ r * b) * (d⁻¹ * e⁻¹)
  have hQ : ∀ x s, Q x s = Q 0 0 + (Q 1 0 - Q 0 0) * x ^ 2 + (Q 1 1 - Q 1 0 - Q 0 1 + Q 0 0) * (s * x) +
      (Q 0 1 - Q 0 0) * s ^ 2 := fun x s => by simp only [Q]; ring
  refine (congrArg _ (intervalIntegral.integral_congr fun φ _ => hQ (Real.cos φ) (Real.sin φ))).trans
    ((average_quadratic _ _ _ _).trans ?_)
  simp only [Q, avgFour]
  field_simp
  ring

/-- **[R.15a.3.E.h2y33d]** Coefficients of the scaled momentum of the line `c` at the pole of the line `k`. -/
noncomputable def vec0 (y : Fin 3 → ℝ) (k : Fin 3) : Fin 4 → ℝ := ![1 / (2 * y k), 0, 0, 0]

/-- **[R.15a.3.E.h2y33d]** -/
noncomputable def vec1 (y : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k : Fin 3) : Fin 4 → Fin 2 → ℝ :=
  ![fun i => ρ k i / y k, fun _ => 0, ![1, 0], ![0, 1]]

/-- **[R.15a.3.E.h2y33d]** -/
noncomputable def vec2 (y : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k c : Fin 3) (r : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(ρ k 0 ^ 2 + ρ k 1 ^ 2) / (2 * y k) + r c - r k, y c, ρ c 0, ρ c 1]

/-- **[R.15a.3.E.h2y33d]** Coefficients of the scaled pole difference `z_k − z_j`. -/
noncomputable def gap1 (y : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j : Fin 3) (i : Fin 2) : ℝ :=
  ρ k i / y k - ρ j i / y j

/-- **[R.15a.3.E.h2y33d]** -/
noncomputable def gap2 (y : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j : Fin 3) (r : Fin 3 → ℝ) : ℝ :=
  (ρ k 0 ^ 2 + ρ k 1 ^ 2) / (2 * y k) - (ρ j 0 ^ 2 + ρ j 1 ^ 2) / (2 * y j) - r k + r j

/-- **[R.15a.3.E.h2y33d]** -/
theorem continuous_vec2 (y : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k c : Fin 3) (μ : Fin 4) :
    Continuous fun r => vec2 y ρ k c r μ := by
  fin_cases μ <;> simp only [vec2] <;> simp <;> fun_prop

/-- **[R.15a.3.E.h2y33e]** The bracket coefficients as a matrix; `k` the lone line, `j`, `l` the others. -/
noncomputable def brMat (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j l : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  let G : Fin 3 → Fin 2 → ℝ := fun j i => (ρ j i - ρ k i) / (y j - y k)
  let W : Fin 3 → Fin 2 → ℝ := fun c i => ρ c i - ρ k i + y k * (G j i + G l i)
  !![r 0 + r 1 - 2 * r k +
    (((ρ j 0 - ρ k 0) ^ 2 + (ρ j 1 - ρ k 1) ^ 2) / 2 - y j * (r j - r k)) / (y j - y k) +
    (((ρ l 0 - ρ k 0) ^ 2 + (ρ l 1 - ρ k 1) ^ 2) / 2 - y l * (r l - r k)) / (y l - y k) +
    y k * ((G j 0 ^ 2 + G j 1 ^ 2) + (G l 0 ^ 2 + G l 1 ^ 2) + (G j 0 * G l 0 + G j 1 * G l 1)),
    y 1, W 1 0, W 1 1;
    y 0, 0, 0, 0; W 0 0, 0, y k, 0; W 0 1, 0, 0, y k]

/-- **[R.15a.3.E.h2y33e]** -/
theorem brMat_comm (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j l : Fin 3) :
    brMat y r ρ k j l = brMat y r ρ k l j := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [brMat] <;> first | ring1 | exact Or.inl (by ring)

/-- **[R.15a.3.E.h2y33e]** -/
theorem loneBracket_eq (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) (k : Fin 3) :
    loneBracket y r ρ m k = ∑ μ, ∑ ν, (brMat y r ρ k (k + 1) (k + 2) μ ν : ℂ) * m μ ν := by
  simp [loneBracket, brMat, Fin.sum_univ_four]
  ring

/-- **[R.15a.3.E.h2y33f]** One transverse component of the coefficient `(0, 0)`; `D = y_j − p`, `F = y_l − p`. -/
theorem coeff00_perp {p D F : ℝ} (hp : p ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (h1 : p + D ≠ 0) (h2 : p + F ≠ 0)
    (u v w : ℝ) :
    (u ^ 2 / (2 * p) * (1 / (2 * p)) + 1 / (2 * p) * (u ^ 2 / (2 * p))) /
        (D / (2 * p * (p + D)) * (F / (2 * p * (p + F)))) +
      u / p * (u / p) / (2 * (D / (2 * p * (p + D)) * (F / (2 * p * (p + F))))) -
      (1 / (2 * p) * (u / p) + 1 / (2 * p) * (u / p)) *
        ((u / p - v / (p + D)) / (D / (2 * p * (p + D))) + (u / p - w / (p + F)) / (F / (2 * p * (p + F)))) /
        (2 * (D / (2 * p * (p + D)) * (F / (2 * p * (p + F))))) +
      1 / (2 * p) * (1 / (2 * p)) / (D / (2 * p * (p + D)) * (F / (2 * p * (p + F)))) *
        ((u / p - v / (p + D)) ^ 2 / (2 * (D / (2 * p * (p + D))) ^ 2) -
          (u ^ 2 / (2 * p) - v ^ 2 / (2 * (p + D))) / (D / (2 * p * (p + D))) +
          (u / p - w / (p + F)) ^ 2 / (2 * (F / (2 * p * (p + F))) ^ 2) -
          (u ^ 2 / (2 * p) - w ^ 2 / (2 * (p + F))) / (F / (2 * p * (p + F))) +
          (u / p - v / (p + D)) * (u / p - w / (p + F)) /
            (2 * (D / (2 * p * (p + D)) * (F / (2 * p * (p + F)))))) =
    2 * (p * (p + D) * (p + F)) / (D * F) * ((v - u) ^ 2 / 2 / D + (w - u) ^ 2 / 2 / F +
      p * (((v - u) / D) ^ 2 + ((w - u) / F) ^ 2 + (v - u) / D * ((w - u) / F))) := by
  field_simp
  ring

/-- **[R.15a.3.E.h2y33f]** The plus components in the coefficient `(0, 0)`. -/
theorem coeff00_plus {p D F : ℝ} (hp : p ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (h1 : p + D ≠ 0) (h2 : p + F ≠ 0)
    (a b k j l : ℝ) :
    ((a - k) * (1 / (2 * p)) + 1 / (2 * p) * (b - k)) / (D / (2 * p * (p + D)) * (F / (2 * p * (p + F)))) +
      1 / (2 * p) * (1 / (2 * p)) / (D / (2 * p * (p + D)) * (F / (2 * p * (p + F)))) *
        (-(j - k) / (D / (2 * p * (p + D))) - (l - k) / (F / (2 * p * (p + F)))) =
    2 * (p * (p + D) * (p + F)) / (D * F) *
      (a + b - 2 * k - (p + D) * (j - k) / D - (p + F) * (l - k) / F) := by
  field_simp
  ring

/-- **[R.15a.3.E.h2y33f]** The coefficient `(0, 0)`. -/
theorem coeff00 {p D F : ℝ} (hp : p ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (h1 : p + D ≠ 0) (h2 : p + F ≠ 0)
    (a b k j l u v w u' v' w' : ℝ) :
    avgFour (1 / (2 * p)) (1 / (2 * p)) (D / (2 * p * (p + D))) (F / (2 * p * (p + F)))
      ![u / p, u' / p] ![u / p, u' / p] ![u / p - v / (p + D), u' / p - v' / (p + D)]
      ![u / p - w / (p + F), u' / p - w' / (p + F)]
      ((u ^ 2 + u' ^ 2) / (2 * p) + a - k) ((u ^ 2 + u' ^ 2) / (2 * p) + b - k)
      ((u ^ 2 + u' ^ 2) / (2 * p) - (v ^ 2 + v' ^ 2) / (2 * (p + D)) - k + j)
      ((u ^ 2 + u' ^ 2) / (2 * p) - (w ^ 2 + w' ^ 2) / (2 * (p + F)) - k + l) =
    2 * (p * (p + D) * (p + F)) / (D * F) * (a + b - 2 * k +
      (((v - u) ^ 2 + (v' - u') ^ 2) / 2 - (p + D) * (j - k)) / D +
      (((w - u) ^ 2 + (w' - u') ^ 2) / 2 - (p + F) * (l - k)) / F +
      p * ((((v - u) / D) ^ 2 + ((v' - u') / D) ^ 2) + (((w - u) / F) ^ 2 + ((w' - u') / F) ^ 2) +
        ((v - u) / D * ((w - u) / F) + (v' - u') / D * ((w' - u') / F)))) := by
  have e := coeff00_perp hp hD hF h1 h2 u v w
  have e' := coeff00_perp hp hD hF h1 h2 u' v' w'
  have e'' := coeff00_plus hp hD hF h1 h2 a b k j l
  simp only [avgFour, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize D / (2 * p * (p + D)) = d at *
  generalize F / (2 * p * (p + F)) = f at *
  linear_combination e + e' + e''

/-- **[R.15a.3.E.h2y33f]** The coefficient `(0, i)`: one transverse component `α = e_i`, `x = ρ_i` of the other line. -/
theorem coeff0i {p D F : ℝ} (hp : p ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (h1 : p + D ≠ 0) (h2 : p + F ≠ 0)
    (x u v w : ℝ) :
    1 / (2 * p) * x / (D / (2 * p * (p + D)) * (F / (2 * p * (p + F)))) +
      u / p / (2 * (D / (2 * p * (p + D)) * (F / (2 * p * (p + F))))) -
      1 / (2 * p) * ((u / p - v / (p + D)) / (D / (2 * p * (p + D))) +
        (u / p - w / (p + F)) / (F / (2 * p * (p + F)))) / (2 * (D / (2 * p * (p + D)) * (F / (2 * p * (p + F))))) =
    2 * (p * (p + D) * (p + F)) / (D * F) * (x - u + p * ((v - u) / D + (w - u) / F)) := by
  field_simp
  ring

/-- **[R.15a.3.E.h2y33f]** The averaged residue coefficients are the bracket coefficients. -/
theorem avgFour_eq_brCoeff {y : Fin 3 → ℝ} (r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k : Fin 3)
    (hk : y k ≠ 0) (h1 : y (k + 1) ≠ 0) (h2 : y (k + 2) ≠ 0) (d1 : y (k + 1) - y k ≠ 0)
    (d2 : y (k + 2) - y k ≠ 0) (μ ν : Fin 4) :
    avgFour (vec0 y k μ) (vec0 y k ν) (1 / (2 * y k) - 1 / (2 * y (k + 1))) (1 / (2 * y k) - 1 / (2 * y (k + 2)))
      (vec1 y ρ k μ) (vec1 y ρ k ν) (gap1 y ρ k (k + 1)) (gap1 y ρ k (k + 2))
      (vec2 y ρ k 0 r μ) (vec2 y ρ k 1 r ν) (gap2 y ρ k (k + 1) r) (gap2 y ρ k (k + 2) r) =
    2 * (y k * y (k + 1) * y (k + 2)) / ((y (k + 1) - y k) * (y (k + 2) - y k)) *
      brMat y r ρ k (k + 1) (k + 2) μ ν := by
  have e1 : 1 / (2 * y k) - 1 / (2 * y (k + 1)) = (y (k + 1) - y k) / (2 * y k * (y k + (y (k + 1) - y k))) := by
    rw [add_sub_cancel]; field_simp
  have e2 : 1 / (2 * y k) - 1 / (2 * y (k + 2)) = (y (k + 2) - y k) / (2 * y k * (y k + (y (k + 2) - y k))) := by
    rw [add_sub_cancel]; field_simp
  have hj : y k + (y (k + 1) - y k) = y (k + 1) := add_sub_cancel _ _
  have hl : y k + (y (k + 2) - y k) = y (k + 2) := add_sub_cancel _ _
  have c00 := coeff00 hk d1 d2 (by rwa [hj]) (by rwa [hl]) (r 0) (r 1) (r k) (r (k + 1)) (r (k + 2))
    (ρ k 0) (ρ (k + 1) 0) (ρ (k + 2) 0) (ρ k 1) (ρ (k + 1) 1) (ρ (k + 2) 1)
  have c0i := fun (c : Fin 3) (i : Fin 2) => coeff0i hk d1 d2 (by rwa [hj]) (by rwa [hl]) (ρ c i) (ρ k i) (ρ (k + 1) i)
    (ρ (k + 2) i)
  rw [e1, e2]
  rw [hj, hl] at c00 c0i ⊢
  have g1 : ∀ j, gap1 y ρ k j = ![ρ k 0 / y k - ρ j 0 / y j, ρ k 1 / y k - ρ j 1 / y j] := fun j => by
    ext i; fin_cases i <;> rfl
  have g3 : vec1 y ρ k 0 = ![ρ k 0 / y k, ρ k 1 / y k] := by ext i; fin_cases i <;> rfl
  have b0 : ∀ i : Fin 4, i ≠ 0 → vec0 y k i = 0 := by
    intro i hi; fin_cases i <;> first | exact absurd rfl hi | rfl
  have v1 : vec1 y ρ k 1 = fun _ => 0 := rfl
  have v2 : vec1 y ρ k 2 = ![1, 0] := rfl
  have v3 : vec1 y ρ k 3 = ![0, 1] := rfl
  have v0 : vec0 y k 0 = 1 / (2 * y k) := rfl
  have w2 : ∀ c, vec2 y ρ k c r 2 = ρ c 0 := fun c => rfl
  have w3 : ∀ c, vec2 y ρ k c r 3 = ρ c 1 := fun c => rfl
  have w1 : ∀ c, vec2 y ρ k c r 1 = y c := fun c => rfl
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have bz : (∀ i : Fin 4, i ≠ 0 → brMat y r ρ k (k + 1) (k + 2) 1 i = 0 ∧ brMat y r ρ k (k + 1) (k + 2) i 1 = 0) ∧
      brMat y r ρ k (k + 1) (k + 2) 2 3 = 0 ∧ brMat y r ρ k (k + 1) (k + 2) 3 2 = 0 ∧
      brMat y r ρ k (k + 1) (k + 2) 2 2 = y k ∧ brMat y r ρ k (k + 1) (k + 2) 3 3 = y k ∧
      brMat y r ρ k (k + 1) (k + 2) 0 1 = y 1 ∧ brMat y r ρ k (k + 1) (k + 2) 1 0 = y 0 := by
    refine ⟨fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    fin_cases i <;> first | exact absurd rfl hi | exact ⟨rfl, rfl⟩
  obtain ⟨bz, b23, b32, b22, b33, b01, b10⟩ := bz
  generalize hd : (y (k + 1) - y k) / (2 * y k * y (k + 1)) = d at *
  generalize hf : (y (k + 2) - y k) / (2 * y k * y (k + 2)) = f at *
  have hdf : 1 / (2 * (d * f)) = 2 * (y k * y (k + 1) * y (k + 2)) /
      ((y (k + 1) - y k) * (y (k + 2) - y k)) * y k := by
    rw [← hd, ← hf]; field_simp
  have hdf' : 1 / (2 * y k) / (d * f) = 2 * (y k * y (k + 1) * y (k + 2)) /
      ((y (k + 1) - y k) * (y (k + 2) - y k)) := by
    rw [← hd, ← hf]; field_simp
  match μ, ν with
  | 0, 0 => rw [g1, g1, g3, v0]; exact c00
  | 0, 1 => rw [b01, b0 1 h10, v0, v1, w1, ← hdf']; simp only [avgFour]; ring
  | 1, 0 => rw [b10, b0 1 h10, v0, v1, w1, ← hdf']; simp only [avgFour]; ring
  | 0, 2 =>
    rw [b0 2 h20, v0, v2, w2, g1, g1, g3]
    simp only [avgFour, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Eq.trans (by ring) (c0i 1 0)
  | 0, 3 =>
    rw [b0 3 h30, v0, v3, w3, g1, g1, g3]
    simp only [avgFour, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Eq.trans (by ring) (c0i 1 1)
  | 2, 0 =>
    rw [b0 2 h20, v0, v2, w2, g1, g1, g3]
    simp only [avgFour, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Eq.trans (by ring) (c0i 0 0)
  | 3, 0 =>
    rw [b0 3 h30, v0, v3, w3, g1, g1, g3]
    simp only [avgFour, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Eq.trans (by ring) (c0i 0 1)
  | 1, 1 => rw [(bz 1 h10).1, b0 1 h10, v1]; simp [avgFour]
  | 1, 2 => rw [(bz 2 h20).1, b0 1 h10, b0 2 h20, v1]; simp [avgFour]
  | 1, 3 => rw [(bz 3 h30).1, b0 1 h10, b0 3 h30, v1]; simp [avgFour]
  | 2, 1 => rw [(bz 2 h20).2, b0 1 h10, b0 2 h20, v1]; simp [avgFour]
  | 3, 1 => rw [(bz 3 h30).2, b0 1 h10, b0 3 h30, v1]; simp [avgFour]
  | 2, 3 => rw [b23, b0 2 h20, b0 3 h30, v2, v3]; simp [avgFour]
  | 3, 2 => rw [b32, b0 2 h20, b0 3 h30, v2, v3]; simp [avgFour]
  | 2, 2 => rw [b22, b0 2 h20, v2, ← hdf]; simp [avgFour]
  | 3, 3 => rw [b33, b0 3 h30, v3, ← hdf]; simp [avgFour]

/-- **[R.15a.3.E.h2y34a]** The residue of the lone line at `|v|² = t` in the scaled variables, `δ = 1/√t`. -/
theorem residue_scaled {y : Fin 3 → ℝ} (hy : ∀ n, y n ≠ 0) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ)
    {S : ℝ} (hS : S = 1 ∨ S = -1) {tt : ℝ} (ht : 1 ≤ tt) (φ : ℝ) (r : Fin 3 → ℝ) (k : Fin 3)
    (v : Fin 2 → ℝ) (hv : v = ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ]) :
    residue (fun j => lfPole (S * y j) (r j) (S * ((v 0 + ρ j 0) ^ 2 + (v 1 + ρ j 1) ^ 2)) 0)
      (numPoly (quadCoeff m (lineVec (r 0) (y 0) fun i => v i + ρ 0 i)
        (lineVec (r 1) (y 1) fun i => v i + ρ 1 i))) k =
    ∑ μ, ∑ ν, m μ ν * ((angQuad (vec0 y k μ) (vec1 y ρ k μ) (fun r => vec2 y ρ k 0 r μ) (Real.sqrt tt)⁻¹ (φ, r) *
      angQuad (vec0 y k ν) (vec1 y ρ k ν) (fun r => vec2 y ρ k 1 r ν) (Real.sqrt tt)⁻¹ (φ, r) *
      ((angQuad (1 / (2 * y k) - 1 / (2 * y (k + 1))) (gap1 y ρ k (k + 1)) (gap2 y ρ k (k + 1))
          (Real.sqrt tt)⁻¹ (φ, r))⁻¹ *
        (angQuad (1 / (2 * y k) - 1 / (2 * y (k + 2))) (gap1 y ρ k (k + 2)) (gap2 y ρ k (k + 2))
          (Real.sqrt tt)⁻¹ (φ, r))⁻¹) : ℝ) : ℂ) := by
  have hτ : 0 < Real.sqrt tt := Real.sqrt_pos.2 (by linarith)
  have hτ2 : tt = Real.sqrt tt ^ 2 := (Real.sq_sqrt (by linarith)).symm
  set τ := Real.sqrt tt
  have hcs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  let Z : Fin 3 → ℝ := fun j => -r j + ((v 0 + ρ j 0) ^ 2 + (v 1 + ρ j 1) ^ 2) / (2 * y j)
  have hz : ∀ j, lfPole (S * y j) (r j) (S * ((v 0 + ρ j 0) ^ 2 + (v 1 + ρ j 1) ^ 2)) 0 = (Z j : ℂ) := by
    intro j
    have h1 : (y j : ℂ) ≠ 0 := by exact_mod_cast hy j
    simp only [lfPole, Z]
    push_cast
    rcases hS with rfl | rfl <;> push_cast <;> field_simp <;> ring
  have hvec : ∀ (c : Fin 3) (μ : Fin 4), lineVec (r c) (y c) (fun i => v i + ρ c i) μ +
      (if μ = 0 then Z k else 0) =
      tt * angQuad (vec0 y k μ) (vec1 y ρ k μ) (fun r => vec2 y ρ k c r μ) τ⁻¹ (φ, r) := by
    intro c μ
    have hk := hy k
    rw [hτ2]
    fin_cases μ <;> simp [lineVec, angQuad, vec0, vec1, vec2, Z, hv] <;> field_simp
    linear_combination (τ ^ 2 : ℝ) * hcs
  have hgap : ∀ j, Z k - Z j = tt * angQuad (1 / (2 * y k) - 1 / (2 * y j)) (gap1 y ρ k j) (gap2 y ρ k j)
      τ⁻¹ (φ, r) := by
    intro j
    have hk := hy k
    have hj := hy j
    rw [hτ2]
    simp [angQuad, gap1, gap2, Z, hv]
    field_simp
    linear_combination (τ ^ 2 * (y j - y k) : ℝ) * hcs
  have ht0 : (tt : ℂ) ≠ 0 := by exact_mod_cast (by linarith : tt ≠ 0)
  rw [residue_three, eval_quadCoeff]
  simp only [hz]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hgap, hgap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e1 := congrArg (fun x : ℝ => (x : ℂ)) (hvec 0 μ)
  have e2 := congrArg (fun x : ℝ => (x : ℂ)) (hvec 1 ν)
  have i1 : ∀ μ : Fin 4, ((if μ = 0 then Z k else 0 : ℝ) : ℂ) = if μ = 0 then (Z k : ℂ) else 0 := fun μ => by
    split_ifs <;> simp
  simp only [Complex.ofReal_add, i1] at e1 e2
  rw [e1, e2]
  have key : ∀ a b g h u t m : ℂ, t * u = 1 →
      t * a * (t * b) * m * (u * g * (u * h)) = m * (a * b * (g * h)) := fun a b g h u t m e => by
    linear_combination (m * a * b * g * h * (t * u + 1)) * e
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_inv]
  exact key _ _ _ _ _ _ _ (mul_inv_cancel₀ ht0)

open Classical in
/-- **[R.15a.3.E.h2y34b]** The averaged expansion of one term of [R.15a.3.E.h2y32c]. -/
theorem avgExp_loneTerm {y : Fin 3 → ℝ} (hy : ∀ n, y n ≠ 0) (ρ : Fin 3 → Fin 2 → ℝ)
    (m : Fin 4 → Fin 4 → ℂ) {S : ℝ} (hS : S = 1 ∨ S = -1) (R : ℝ) (k : Fin 3)
    (hk1 : y (k + 1) ≠ y k) (hk2 : y (k + 2) ≠ y k) :
    ∃ G : ℂ, AvgExp R (fun tt φ r => residue (fun j => lfPole (S * y j) (r j)
        (S * ((![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 0 + ρ j 0) ^ 2 +
          (![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 1 + ρ j 1) ^ 2)) 0)
      (numPoly (quadCoeff m
        (lineVec (r 0) (y 0) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 0 i)
        (lineVec (r 1) (y 1) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 1 i))) k)
      G fun r => 2 * (y k * y (k + 1) * y (k + 2)) / ((y (k + 1) - y k) * (y (k + 2) - y k)) *
        ∑ μ, ∑ ν, (brMat y r ρ k (k + 1) (k + 2) μ ν : ℂ) * m μ ν := by
  have g0 : ∀ j, y j ≠ y k → 1 / (2 * y k) - 1 / (2 * y j) ≠ 0 := fun j hj h => by
    have hk := hy k
    have hj' := hy j
    field_simp at h
    exact hj (by linarith)
  have h := AvgExp.sum (R := R) univ fun μ _ => AvgExp.sum (R := R) univ fun ν _ =>
    (avgExp_four R (vec0 y k μ) (vec0 y k ν) (g0 _ hk1) (g0 _ hk2) (vec1 y ρ k μ) (vec1 y ρ k ν)
      (gap1 y ρ k (k + 1)) (gap1 y ρ k (k + 2)) (continuous_vec2 y ρ k 0 μ) (continuous_vec2 y ρ k 1 ν)
      (d₂ := gap2 y ρ k (k + 1)) (e₂ := gap2 y ρ k (k + 2)) (by unfold gap2; fun_prop)
      (by unfold gap2; fun_prop)).const_mul (m μ ν)
  refine ⟨_, h.congr (fun tt ht φ r => residue_scaled hy ρ m hS ht φ r k _ rfl) rfl fun r => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [avgFour_eq_brCoeff r ρ k (hy _) (hy _) (hy _) (sub_ne_zero.2 hk1) (sub_ne_zero.2 hk2)]
  push_cast
  ring

/-- **[R.15a.3.E.h2y34c]** A lone line has a pole different from the two others. -/
theorem Lone.ne {y : Fin 3 → ℝ} {k : Fin 3} (h : Lone y k) : y (k + 1) ≠ y k ∧ y (k + 2) ≠ y k :=
  ⟨fun e => (mul_self_nonneg (y k)).not_gt (by simpa only [e] using h.1),
    fun e => (mul_self_nonneg (y k)).not_gt (by simpa only [e] using h.2)⟩

open Classical in
/-- **[R.15a.3.E.h2y34c] N1c-tt:** for all `yₙ ≠ 0` (two lines on the same side may have equal `yₙ`; the lone line
differs from both by its sign, [R.15a.3.E.h2y34c] `Lone.ne`), the angle average of the loop value
[R.15a.3.E.h2y19f] at `|v|² = t`, numerator `−2 Σ P_μ Q_ν m_{μν}`, is `G₀ + A₀(r)/t + O(1/t²)`, uniformly for
`|rₙ| ≤ R`; `G₀` does not depend on `r`, and `A₀` is the closed form [R.15a.3.E.h2y31f]. -/
theorem avgExp_loneValue {y : Fin 3 → ℝ} (hy : ∀ n, y n ≠ 0)
    (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) {S : ℝ} (hS : S = 1 ∨ S = -1) (R : ℝ) :
    ∃ G₀ : ℂ, AvgExp R (fun tt φ r => loneValue (fun n => S * y n) r
      (fun n => S * ((![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 0 + ρ n 0) ^ 2 +
        (![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 1 + ρ n 1) ^ 2))
      (quadCoeff (fun μ ν => -2 * m μ ν)
        (lineVec (r 0) (y 0) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 0 i)
        (lineVec (r 1) (y 1) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 1 i)) 0)
      G₀ fun r => loopA0 y r ρ m := by
  have hS0 : S ≠ 0 := by rcases hS with rfl | rfl <;> norm_num
  have hSS : S * S = 1 := by rcases hS with rfl | rfl <;> norm_num
  have hx : ∀ n, S * y n ≠ 0 := fun n => mul_ne_zero hS0 (hy n)
  have hL : ∀ k, Lone (fun n => S * y n) k ↔ Lone y k := fun k => by
    have : ∀ a b : ℝ, S * a * (S * b) = a * b := fun a b => by linear_combination a * b * hSS
    simp only [Lone, this]
  have hk : ∀ k, ∃ G' : ℂ, AvgExp R (fun tt φ r => if Lone (fun n => S * y n) k then
      (if S * y k < 0 then 1 else -1) * residue (fun j => lfPole (S * y j) (r j)
        (S * ((![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 0 + ρ j 0) ^ 2 +
          (![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 1 + ρ j 1) ^ 2)) 0)
      (numPoly (quadCoeff (fun μ ν => -2 * m μ ν)
        (lineVec (r 0) (y 0) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 0 i)
        (lineVec (r 1) (y 1) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 1 i))) k
      else 0) G' fun r => if Lone y k then (if S * y k < 0 then 1 else -1) *
        (2 * (y k * y (k + 1) * y (k + 2)) / ((y (k + 1) - y k) * (y (k + 2) - y k)) *
        ∑ μ, ∑ ν, (brMat y r ρ k (k + 1) (k + 2) μ ν : ℂ) * (-2 * m μ ν)) else 0 := fun k => by
    simp only [hL]
    by_cases h : Lone y k
    · simp only [h, ite_true]
      obtain ⟨G, hG⟩ := avgExp_loneTerm hy ρ (fun μ ν => -2 * m μ ν) hS R k h.ne.1 h.ne.2
      exact ⟨_, hG.const_mul _⟩
    · simp only [h, ite_false]
      exact ⟨0, AvgExp.const 0⟩
  choose G' hG' using hk
  refine ⟨_, ((((AvgExp.const (ι := Fin 3) (R := R)
    (if (univ.filter fun j => S * y j < 0).card ≤ 1 then 0 else -2 * m 0 0)).add
    (AvgExp.sum univ fun k _ => hG' k)).const_mul (2 * Real.pi * Complex.I)).const_mul
    (∏ j, (2 * ((S * y j : ℝ) : ℂ)))⁻¹).congr (fun tt _ φ r => loneValue_three hx _ _ _ _) rfl fun r => ?_⟩
  rw [zero_add, loopA0, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Lone y k
  swap
  · simp [h]
  simp only [h, ite_true]
  have hp : (∏ j, (2 * ((S * y j : ℝ) : ℂ))) = 8 * S * (y k * y (k + 1) * y (k + 2)) := by
    have hc : (S : ℂ) * S = 1 := by exact_mod_cast hSS
    rw [Fin.prod_univ_three]
    push_cast
    fin_cases k <;> simp <;> linear_combination (8 * S * y 0 * y 1 * y 2 : ℂ) * hc
  have hsum : ∑ μ, ∑ ν, (brMat y r ρ k (k + 1) (k + 2) μ ν : ℂ) * (-2 * m μ ν) = -2 * loneBracket y r ρ m k := by
    rw [loneBracket_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by ring
  rw [hp, hsum, lonePref]
  have c0 : (y k : ℂ) ≠ 0 := by exact_mod_cast hy k
  have c1 : (y (k + 1) : ℂ) ≠ 0 := by exact_mod_cast hy _
  have c2 : (y (k + 2) : ℂ) ≠ 0 := by exact_mod_cast hy _
  have c3 : (y (k + 1) : ℂ) - y k ≠ 0 := by exact_mod_cast sub_ne_zero.2 h.ne.1
  have c4 : (y (k + 2) : ℂ) - y k ≠ 0 := by exact_mod_cast sub_ne_zero.2 h.ne.2
  rcases hS with rfl | rfl <;> rcases lt_or_gt_of_ne (hy k) with hk | hk <;>
    simp [hk, not_lt.2 hk.le] <;> field_simp <;> ring

end DISFact.LF
