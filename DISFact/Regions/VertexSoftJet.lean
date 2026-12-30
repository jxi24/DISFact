import DISFact.Foundations.CutSum
import DISFact.Foundations.LightCone
import DISFact.Foundations.Residue

/-!
# Chapter 5 — Regions: the vertex graph on its two cuts, with the soft and jet approximators

**What this file is.** A scalar model of the one-loop vertex graph (issue #378,
`NOTES/plan-soft-jet-regions.md` §3) at fixed `(k⁻, k_T, l⁻, l_T)`, before any integration over them.
A parton `k` leaves the target, emits the gluon `l`, absorbs the photon `q` (with `q_T = 0`) and takes
the gluon back: the propagators are `l²`, `(k − l)²`, `(K − l)²` with `K = k + q`. The two cuts are

* `V` (virtual): `K` is on shell, and the loop variable `l⁺` is integrated;
* `R` (real): `K − l` and `l` are on shell.

**What is derived here:** the values of `k⁺` and `l⁺` on each cut from the on-shell conditions
([VSJ.3]–[VSJ.5]), the factors in the terms as propagator denominators at these points times the
Jacobians of the on-shell conditions, and the virtual terms as limits `ε → 0+` of `l⁺` integrals with
the `+iε` prescription ([VSJ.8], [VSJ.12], [VSJ.17]).

**What is an input:** the numerator `N` (Dirac trace, colour, target weight `φ(k⁺)`) is an arbitrary
function of `(k, l)`. A condition on it is an explicit hypothesis. The overall relative sign and
weight of the two cuts is the one of `scripts/soft_jet_regions_check.py`.

**What is not linked:** nothing here refers to the graph evaluator (`GE.eval`, `sumCuts`). The
agreement of these terms with the evaluated cuts of the vertex graph [ER.11] is open (stage S4).
Integrals over `(k⁻, k_T, l⁻, l_T)` are not discussed; a single cut of the approximated terms need not
be integrable.
-/

namespace DISFact

open Filter Topology Finset
open scoped RealInnerProductSpace

/-- **[VSJ.1a] Invariant square** `v² = 2 v⁺ v⁻ − v_T²`. -/
theorem LC.dot_self (v : LC) : LC.dot v v = 2 * v.plus * v.minus - ‖v.perp‖ ^ 2 := by
  rw [LC.dot, real_inner_self_eq_norm_sq]; ring

/-- **[VSJ.1] Fixed variables of the vertex graph:** the photon momentum `(q⁺, q⁻, 0)`, and the
components of `k` and `l` that are the same on both cuts. The plus components `k⁺`, `l⁺` are not
listed: each cut fixes them. -/
structure VertexPoint where
  /-- `q⁺` -/
  qPlus : ℝ
  /-- `q⁻` -/
  qMinus : ℝ
  /-- `k⁻` -/
  kMinus : ℝ
  /-- `k_T` -/
  kPerp : EuclideanSpace ℝ (Fin 2)
  /-- `l⁻` -/
  lMinus : ℝ
  /-- `l_T` -/
  lPerp : EuclideanSpace ℝ (Fin 2)

namespace VertexPoint

variable (p : VertexPoint)

/-- **[VSJ.2a]** Minus momentum of the struck quark, `K⁻ = k⁻ + q⁻`. -/
def KMinus : ℝ := p.kMinus + p.qMinus

/-- **[VSJ.2b]** Parton momentum `k` at `k⁺ = s`. -/
def k (s : ℝ) : LC := ⟨s, p.kMinus, p.kPerp⟩

/-- **[VSJ.2c]** Struck quark `K = k + q` at `k⁺ = s`. -/
def K (s : ℝ) : LC := ⟨s + p.qPlus, p.KMinus, p.kPerp⟩

/-- **[VSJ.2d]** Gluon `l` at `l⁺ = z`. -/
def l (z : ℝ) : LC := ⟨z, p.lMinus, p.lPerp⟩

/-- **[VSJ.2e]** Struck line inside the loop, `K − l`. -/
def Kl (s z : ℝ) : LC := ⟨s + p.qPlus - z, p.KMinus - p.lMinus, p.kPerp - p.lPerp⟩

/-- **[VSJ.2f]** Target-side line inside the loop, `k − l`. -/
def kl (s z : ℝ) : LC := ⟨s - z, p.kMinus - p.lMinus, p.kPerp - p.lPerp⟩

/-- **[VSJ.2] Physical range of the struck system:** `0 < l⁻ < K⁻`. Both lines of the real cut then
have positive energy. -/
structure Physical : Prop where
  /-- `0 < l⁻` -/
  l_pos : 0 < p.lMinus
  /-- `l⁻ < K⁻` -/
  l_lt : p.lMinus < p.KMinus

variable {p}

/-- **[VSJ.2g]** `K⁻ > 0` in the physical range. -/
theorem Physical.K_pos (h : p.Physical) : 0 < p.KMinus := h.l_pos.trans h.l_lt

/-- **[VSJ.2h]** `K⁻ − l⁻ > 0` in the physical range. -/
theorem Physical.sub_pos (h : p.Physical) : 0 < p.KMinus - p.lMinus := _root_.sub_pos.mpr h.l_lt

variable (p)

/-! ### Kinematics of the two cuts -/

/-- **[VSJ.3a]** `k⁺` on the virtual cut. -/
noncomputable def eV : ℝ := ‖p.kPerp‖ ^ 2 / (2 * p.KMinus) - p.qPlus

/-- **[VSJ.3b]** `l⁺` of an on-shell gluon. -/
noncomputable def lR : ℝ := ‖p.lPerp‖ ^ 2 / (2 * p.lMinus)

/-- **[VSJ.3c]** Plus momentum of an on-shell quark `K − l`. -/
noncomputable def rPlus : ℝ := ‖p.kPerp - p.lPerp‖ ^ 2 / (2 * (p.KMinus - p.lMinus))

/-- **[VSJ.3d]** `k⁺` on the real cut. -/
noncomputable def eR : ℝ := p.lR + p.rPlus - p.qPlus

/-- **[VSJ.3e]** `l⁺` at the pole of `(K − l)²` for `K` on shell. -/
noncomputable def lV : ℝ := p.eV + p.qPlus - p.rPlus

variable {p}

/-- **[VSJ.3]** `K²` as a function of `k⁺`: linear, zero on the virtual cut only. -/
theorem sq_K (h : p.Physical) (s : ℝ) :
    LC.dot (p.K s) (p.K s) = 2 * p.KMinus * (s - p.eV) := by
  have := h.K_pos.ne'
  rw [LC.dot_self]; simp only [K, eV]; field_simp; ring

/-- **[VSJ.4a]** `l²` as a function of `l⁺`. -/
theorem sq_l (h : p.Physical) (z : ℝ) :
    LC.dot (p.l z) (p.l z) = 2 * p.lMinus * (z - p.lR) := by
  have := h.l_pos.ne'
  rw [LC.dot_self]; simp only [l, lR]; field_simp

/-- **[VSJ.4b]** `(K − l)²` as a function of `k⁺` and `l⁺`. -/
theorem sq_Kl (h : p.Physical) (s z : ℝ) :
    LC.dot (p.Kl s z) (p.Kl s z) =
      2 * (p.KMinus - p.lMinus) * (s + p.qPlus - z - p.rPlus) := by
  have := h.sub_pos.ne'
  rw [LC.dot_self]; simp only [Kl, rPlus]; field_simp

/-- **[VSJ.4] The real cut:** `l² = 0` and `(K − l)² = 0` hold exactly at `l⁺ = lR`, `k⁺ = eR`. -/
theorem real_cut_iff (h : p.Physical) (s z : ℝ) :
    (LC.dot (p.l z) (p.l z) = 0 ∧ LC.dot (p.Kl s z) (p.Kl s z) = 0) ↔ z = p.lR ∧ s = p.eR := by
  have h1 := h.l_pos.ne'
  have h2 := h.sub_pos.ne'
  rw [sq_l h, sq_Kl h, mul_eq_zero, mul_eq_zero, eR]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, h1, h2, or_self, false_or, sub_eq_zero]
  constructor
  · rintro ⟨rfl, h3⟩; exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩

/-- **[VSJ.5a] The virtual cut:** `K² = 0` holds exactly at `k⁺ = eV`, and then the pole of the
propagator `(K − l)²` is at `l⁺ = lV`. -/
theorem virtual_cut_iff (h : p.Physical) (s z : ℝ) :
    (LC.dot (p.K s) (p.K s) = 0 ∧ LC.dot (p.Kl s z) (p.Kl s z) = 0) ↔ s = p.eV ∧ z = p.lV := by
  have h1 := h.K_pos.ne'
  have h2 := h.sub_pos.ne'
  rw [sq_K h, sq_Kl h, mul_eq_zero, mul_eq_zero, lV]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, h1, h2, or_self, false_or, sub_eq_zero]
  constructor
  · rintro ⟨rfl, h3⟩; exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩

/-- **[VSJ.5b]** `l⁺` changes between the cuts by the same amount as `k⁺`. -/
theorem lR_sub_lV : p.lR - p.lV = p.eR - p.eV := by simp only [lV, eR]; ring

/-- **[VSJ.5c]** The struck line `K − l` has the same momentum on the two cuts. -/
theorem Kl_eq : p.Kl p.eR p.lR = p.Kl p.eV p.lV := by
  simp only [Kl, LC.mk.injEq, and_true]; linarith [p.lR_sub_lV]

/-- **[VSJ.5] The target-side line `k − l` has the same momentum on the two cuts**, so its propagator is
a common factor of `V` and `R`. -/
theorem kl_eq : p.kl p.eR p.lR = p.kl p.eV p.lV := by
  simp only [kl, LC.mk.injEq, and_true]; linarith [p.lR_sub_lV]

/-- **[VSJ.6] The energy difference is the jet mass:** `2 K⁻ (k⁺_R − k⁺_V) = K²|_R = M²` with
`M² = (l_T − y k_T)² / (y (1 − y))`, `y = l⁻/K⁻`. It vanishes where the gluon is collinear to the
struck quark. -/
theorem jet_mass (h : p.Physical) :
    2 * p.KMinus * (p.eR - p.eV) =
      ‖p.lPerp - (p.lMinus / p.KMinus) • p.kPerp‖ ^ 2 /
        (p.lMinus / p.KMinus * (1 - p.lMinus / p.KMinus)) := by
  have h1 := h.K_pos.ne'
  have h2 := h.sub_pos.ne'
  have h3 := h.l_pos.ne'
  have h4 : (1 - p.lMinus / p.KMinus) = (p.KMinus - p.lMinus) / p.KMinus := by field_simp
  rw [h4, norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [eR, eV, lR, rPlus]
  rw [norm_sub_sq_real, real_inner_comm p.lPerp p.kPerp]
  field_simp
  ring

/-- **[VSJ.6a]** The energy of the real cut is not below the one of the virtual cut. -/
theorem eV_le_eR (h : p.Physical) : p.eV ≤ p.eR := by
  have h1 : 0 ≤ 2 * p.KMinus * (p.eR - p.eV) := by
    rw [jet_mass h]
    have : 0 ≤ 1 - p.lMinus / p.KMinus := by
      rw [sub_nonneg, div_le_one h.K_pos]; exact h.l_lt.le
    have := div_pos h.l_pos h.K_pos
    positivity
  have := nonneg_of_mul_nonneg_right h1 (by linarith [h.K_pos])
  linarith

/-! ### The virtual loop integral -/

/-- **[VSJ.7] One pole above the axis.** Denominators `a j t + b j + iε` that are linear in the loop
variable, with one negative coefficient `a j₀` and all others positive and different: for `ε → 0+`

  `i/(2π) ∫ dt P(t) / ∏ⱼ (a j t + b j + iε) → − P(z₀) / (a j₀ ∏_{j ≠ j₀} (a j z₀ + b j))`,

with `z₀ = −b j₀ / a j₀`, provided no other denominator vanishes at `z₀`. The integral is evaluated with
[G.35b] at finite `ε`. -/
theorem tendsto_loop_integral {n : ℕ} (a b : Fin n → ℝ) (j₀ : Fin n) (h₀ : a j₀ < 0)
    (hpos : ∀ j, j ≠ j₀ → 0 < a j) (hinj : Function.Injective a)
    (hne : ∀ j, j ≠ j₀ → a j * (-b j₀ / a j₀) + b j ≠ 0) (P : Polynomial ℂ)
    (hP : P.natDegree + 2 ≤ n) :
    Tendsto (fun ε : ℝ => Complex.I / (2 * Real.pi) *
        ∫ t : ℝ, P.eval (t : ℂ) / ∏ j, ((a j : ℂ) * t + b j + ε * Complex.I))
      (𝓝[>] 0) (𝓝 (-(P.eval ((-b j₀ / a j₀ : ℝ) : ℂ) /
        ((a j₀ * ∏ j ∈ univ.erase j₀, (a j * (-b j₀ / a j₀) + b j) : ℝ) : ℂ)))) := by
  have ha : ∀ j, a j ≠ 0 := fun j => by
    by_cases hj : j = j₀
    · rw [hj]; exact h₀.ne
    · exact (hpos j hj).ne'
  have hac : ∀ j, (a j : ℂ) ≠ 0 := fun j => by exact_mod_cast ha j
  let z : ℝ → Fin n → ℂ := fun ε j => -((b j : ℂ) + ε * Complex.I) / a j
  have him : ∀ ε j, (z ε j).im = -ε / a j := fun ε j => by
    simp only [z]; rw [Complex.div_ofReal_im]; simp
  let G : ℝ → ℂ := fun ε => -(P.eval (z ε j₀) /
    ((a j₀ : ℂ) * ∏ j ∈ univ.erase j₀, ((a j : ℂ) * z ε j₀ + b j + ε * Complex.I)))
  have hz0 : z 0 j₀ = ((-b j₀ / a j₀ : ℝ) : ℂ) := by simp [z]
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
    have hzc : Continuous fun ε => z ε j₀ := by simp only [z]; fun_prop
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    refine ((P.continuous.comp hzc).continuousAt.div (by fun_prop) ?_).neg
    refine mul_ne_zero (hac _) (prod_ne_zero_iff.mpr fun j hj => ?_)
    have := hne j (mem_erase.mp hj).1
    rw [hz0]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact_mod_cast this
  have hG0 : G 0 = -(P.eval ((-b j₀ / a j₀ : ℝ) : ℂ) /
        ((a j₀ * ∏ j ∈ univ.erase j₀, (a j * (-b j₀ / a j₀) + b j) : ℝ) : ℂ)) := by
    simp only [G, hz0, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast; rfl
  rw [← hG0]
  refine hG.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hzinj : Function.Injective (z ε) := fun i j hij => by
    have h := congrArg Complex.im hij
    rw [him, him, div_eq_div_iff (ha i) (ha j)] at h
    exact (hinj (mul_left_cancel₀ (neg_ne_zero.mpr hε.ne') h)).symm
  have himne : ∀ j, (z ε j).im ≠ 0 := fun j => by
    rw [him]; exact div_ne_zero (neg_ne_zero.mpr hε.ne') (ha j)
  have hden : ∀ (t : ℂ) (j : Fin n), (a j : ℂ) * t + b j + ε * Complex.I = a j * (t - z ε j) :=
    fun t j => by simp only [z]; field_simp [hac j]; ring
  have hfil : univ.filter (fun j => 0 < (z ε j).im) = {j₀} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, him]
    constructor
    · intro h; by_contra hj
      exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (hpos j hj).le))
    · rintro rfl; exact div_pos_of_neg_of_neg (by linarith) h₀
  have hprod : (∏ j, (a j : ℂ)) = a j₀ * ∏ j ∈ univ.erase j₀, (a j : ℂ) :=
    (mul_prod_erase univ _ (mem_univ j₀)).symm
  have hfun : ∀ t : ℝ, P.eval (t : ℂ) / ∏ j, ((a j : ℂ) * t + b j + ε * Complex.I) =
      (∏ j, (a j : ℂ))⁻¹ * (P.eval (t : ℂ) / ∏ j, ((t : ℂ) - z ε j)) := fun t => by
    simp only [hden, prod_mul_distrib]
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  simp only [hfun]
  rw [MeasureTheory.integral_const_mul, LF.integral_rational_eq_residue_sum hzinj himne P hP, hfil,
    sum_singleton]
  simp only [G, hden, prod_mul_distrib, LF.residue, hprod]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I / (2 * Real.pi) * (2 * Real.pi * Complex.I) = -1 := by
    field_simp; exact Complex.I_sq
  rw [show ∀ x y w : ℂ, Complex.I / (2 * Real.pi) * (x * (2 * Real.pi * Complex.I * (y / w))) =
    Complex.I / (2 * Real.pi) * (2 * Real.pi * Complex.I) * (x * (y / w)) by intros; ring, hI]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **[VSJ.8a]** The loop integral with three propagators, `l²`, a struck line `2c (r − l⁺)`, and
`(k − l)²`, for `k⁻ < l⁻`: only the pole `l⁺ = r` of the struck line is above the axis. The case
`k⁻ = 0`, where the other two poles have the same imaginary part, is left out. -/
theorem tendsto_loop3 (hl : 0 < p.lMinus) (hk : p.kMinus < p.lMinus) (hk0 : p.kMinus ≠ 0)
    {c r : ℝ} (hc : 0 < c) (s : ℝ) (h1 : LC.dot (p.l r) (p.l r) ≠ 0)
    (h2 : LC.dot (p.kl s r) (p.kl s r) ≠ 0) (P : Polynomial ℂ) (hP : P.natDegree ≤ 1) :
    Tendsto (fun ε : ℝ => Complex.I / (2 * Real.pi) * ∫ t : ℝ, P.eval (t : ℂ) /
        ((((2 * c * (r - t) : ℝ) : ℂ) + ε * Complex.I) *
          ((LC.dot (p.l t) (p.l t) : ℂ) + ε * Complex.I) *
          ((LC.dot (p.kl s t) (p.kl s t) : ℂ) + ε * Complex.I)))
      (𝓝[>] 0) (𝓝 (((2 * c)⁻¹ / (LC.dot (p.l r) (p.l r) * LC.dot (p.kl s r) (p.kl s r)) : ℝ) •
        P.eval (r : ℂ))) := by
  have e1 : ∀ t, LC.dot (p.l t) (p.l t) = 2 * p.lMinus * t + -‖p.lPerp‖ ^ 2 := fun t => by
    rw [LC.dot_self]; simp only [l]; ring
  have e2 : ∀ t, LC.dot (p.kl s t) (p.kl s t) = 2 * (p.lMinus - p.kMinus) * t +
      (2 * (p.kMinus - p.lMinus) * s - ‖p.kPerp - p.lPerp‖ ^ 2) := fun t => by
    rw [LC.dot_self]; simp only [kl]; ring
  have hr : -(2 * c * r) / (-(2 * c)) = r := by field_simp
  have key := tendsto_loop_integral
    ![-(2 * c), 2 * p.lMinus, 2 * (p.lMinus - p.kMinus)]
    ![2 * c * r, -‖p.lPerp‖ ^ 2, 2 * (p.kMinus - p.lMinus) * s - ‖p.kPerp - p.lPerp‖ ^ 2] 0
    (by simpa using hc)
    (by intro j hj; fin_cases j <;> simp_all)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | (exact absurd hij (by intro h; linarith)) | (exact hk0 (by linarith)))
    (by
      intro j hj
      simp only [Matrix.cons_val_zero, hr]
      fin_cases j
      · exact absurd rfl hj
      · simpa [e1] using h1
      · simpa [e2] using h2)
    P (by omega)
  have her : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  simp only [Matrix.cons_val_zero, hr, her, prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Fin.prod_univ_three, Matrix.cons_val_one, Matrix.cons_val] at key
  rw [← e1, ← e2] at key
  have hlim : -(P.eval (r : ℂ) / ((-(2 * c) *
      (LC.dot (p.l r) (p.l r) * LC.dot (p.kl s r) (p.kl s r)) : ℝ) : ℂ)) =
      ((2 * c)⁻¹ / (LC.dot (p.l r) (p.l r) * LC.dot (p.kl s r) (p.kl s r)) : ℝ) • P.eval (r : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, inv_neg]
    ring
  rw [← hlim]
  refine key.congr fun ε => ?_
  refine congrArg (fun x => Complex.I / (2 * Real.pi) * x)
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
  have h3 : ((2 * c * (r - t) : ℝ) : ℂ) =
      ((-(2 * c) : ℝ) : ℂ) * t + ((2 * c * r : ℝ) : ℂ) := by push_cast; ring
  have h4 : ((LC.dot (p.l t) (p.l t) : ℝ) : ℂ) =
      ((2 * p.lMinus : ℝ) : ℂ) * t + ((-‖p.lPerp‖ ^ 2 : ℝ) : ℂ) := by rw [e1]; push_cast; ring
  have h5 : ((LC.dot (p.kl s t) (p.kl s t) : ℝ) : ℂ) =
      ((2 * (p.lMinus - p.kMinus) : ℝ) : ℂ) * t +
        ((2 * (p.kMinus - p.lMinus) * s - ‖p.kPerp - p.lPerp‖ ^ 2 : ℝ) : ℂ) := by
    rw [e2]; push_cast; ring
  beta_reduce
  rw [h3, h4, h5]

/-- **[VSJ.8b]** The loop integral with two propagators, `l²` and a struck line `2c (r − l⁺)`, and a
constant numerator. -/
theorem tendsto_loop2 (hl : 0 < p.lMinus) {c r : ℝ} (hc : 0 < c)
    (h1 : LC.dot (p.l r) (p.l r) ≠ 0) (N₀ : ℂ) :
    Tendsto (fun ε : ℝ => Complex.I / (2 * Real.pi) * ∫ t : ℝ, N₀ /
        ((((2 * c * (r - t) : ℝ) : ℂ) + ε * Complex.I) *
          ((LC.dot (p.l t) (p.l t) : ℂ) + ε * Complex.I)))
      (𝓝[>] 0) (𝓝 (((2 * c)⁻¹ / LC.dot (p.l r) (p.l r) : ℝ) • N₀)) := by
  have e1 : ∀ t, LC.dot (p.l t) (p.l t) = 2 * p.lMinus * t + -‖p.lPerp‖ ^ 2 := fun t => by
    rw [LC.dot_self]; simp only [l]; ring
  have hr : -(2 * c * r) / (-(2 * c)) = r := by field_simp
  have key := tendsto_loop_integral ![-(2 * c), 2 * p.lMinus] ![2 * c * r, -‖p.lPerp‖ ^ 2] 0
    (by simpa using hc)
    (by intro j hj; fin_cases j <;> simp_all)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    (by
      intro j hj
      simp only [Matrix.cons_val_zero, hr]
      fin_cases j
      · exact absurd rfl hj
      · simpa [e1] using h1)
    (Polynomial.C N₀) (by simp)
  have her : (univ.erase (0 : Fin 2)) = {1} := by decide
  simp only [Matrix.cons_val_zero, hr, her, prod_singleton, Fin.prod_univ_two, Matrix.cons_val_one,
    Polynomial.eval_C] at key
  rw [← e1] at key
  have hlim : -(N₀ / ((-(2 * c) * LC.dot (p.l r) (p.l r) : ℝ) : ℂ)) =
      ((2 * c)⁻¹ / LC.dot (p.l r) (p.l r) : ℝ) • N₀ := by
    rw [Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, inv_neg]
    ring
  rw [← hlim]
  refine key.congr fun ε => ?_
  refine congrArg (fun x => Complex.I / (2 * Real.pi) * x)
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
  have h3 : ((2 * c * (r - t) : ℝ) : ℂ) =
      ((-(2 * c) : ℝ) : ℂ) * t + ((2 * c * r : ℝ) : ℂ) := by push_cast; ring
  have h4 : ((LC.dot (p.l t) (p.l t) : ℝ) : ℂ) =
      ((2 * p.lMinus : ℝ) : ℂ) * t + ((-‖p.lPerp‖ ^ 2 : ℝ) : ℂ) := by rw [e1]; push_cast; ring
  beta_reduce
  rw [h3, h4]

/-! ### The exact graph -/

section Terms

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit p in
/-- **[VSJ.9a]** Two terms with opposite coefficients. -/
theorem smul_add_smul_eq {A B c : ℝ} (hA : A = c) (hB : B = -c) (x y : W) :
    A • x + B • y = c • (x - y) := by
  rw [hA, hB, neg_smul, smul_sub, sub_eq_add_neg]

variable (p) in
/-- **[VSJ.9V] Exact graph, virtual cut.** `1/(2K⁻)` from `δ(K²)`, `1/(2(K⁻ − l⁻))` from the pole of
`(K − l)²`, and the other two propagators at `k⁺ = eV`, `l⁺ = lV`. [VSJ.8] obtains it from the loop
integral. `N k l` is the numerator with the target weight. -/
noncomputable def exactV (N : LC → LC → W) : W :=
  ((2 * p.KMinus)⁻¹ * ((2 * (p.KMinus - p.lMinus))⁻¹ /
    (LC.dot (p.l p.lV) (p.l p.lV) * LC.dot (p.kl p.eV p.lV) (p.kl p.eV p.lV)))) •
      N (p.k p.eV) (p.l p.lV)

variable (p) in
/-- **[VSJ.9R] Exact graph, real cut.** `1/(2l⁻ · 2(K⁻ − l⁻))` is the Jacobian of `δ(l²) δ((K − l)²)`
in `(l⁺, k⁺)` ([VSJ.4a], [VSJ.4b]); the propagators `K²` and `(k − l)²` are taken at `k⁺ = eR`,
`l⁺ = lR`. -/
noncomputable def exactR (N : LC → LC → W) : W :=
  ((2 * p.lMinus * (2 * (p.KMinus - p.lMinus)))⁻¹ /
    (LC.dot (p.K p.eR) (p.K p.eR) * LC.dot (p.kl p.eR p.lR) (p.kl p.eR p.lR))) •
      N (p.k p.eR) (p.l p.lR)

/-- **[VSJ.8] The virtual term is the loop integral.** For `k⁻ < l⁻`, `k⁻ ≠ 0`, away from the jet
point (`eV ≠ eR`) and from `(k − l)² = 0`, and a numerator at most linear in `l⁺`: `1/(2K⁻)` times
the `l⁺` integral of the three propagators with `+iε` tends to [VSJ.9V] for `ε → 0+`. -/
theorem tendsto_exactV (h : p.Physical) (hk : p.kMinus < p.lMinus) (hk0 : p.kMinus ≠ 0)
    (hE : p.eV ≠ p.eR) (hD : LC.dot (p.kl p.eV p.lV) (p.kl p.eV p.lV) ≠ 0) (N : LC → LC → ℂ)
    (P : Polynomial ℂ) (hP : P.natDegree ≤ 1) (hN : ∀ t : ℝ, N (p.k p.eV) (p.l t) = P.eval (t : ℂ)) :
    Tendsto (fun ε : ℝ => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) *
        ∫ t : ℝ, N (p.k p.eV) (p.l t) /
          (((LC.dot (p.Kl p.eV t) (p.Kl p.eV t) : ℂ) + ε * Complex.I) *
            ((LC.dot (p.l t) (p.l t) : ℂ) + ε * Complex.I) *
            ((LC.dot (p.kl p.eV t) (p.kl p.eV t) : ℂ) + ε * Complex.I))))
      (𝓝[>] 0) (𝓝 (p.exactV N)) := by
  have h1 : LC.dot (p.l p.lV) (p.l p.lV) ≠ 0 := by
    rw [sq_l h]
    refine mul_ne_zero (by linarith [h.l_pos]) fun h0 => hE ?_
    linarith [p.lR_sub_lV]
  have key := (tendsto_loop3 h.l_pos hk hk0 h.sub_pos p.eV h1 hD P hP).const_smul (2 * p.KMinus)⁻¹
  rw [smul_smul, ← hN] at key
  rw [exactV]
  refine key.congr fun ε => ?_
  refine congrArg (fun x => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) * x))
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
  have h3 : 2 * (p.KMinus - p.lMinus) * (p.lV - t) = LC.dot (p.Kl p.eV t) (p.Kl p.eV t) := by
    rw [sq_Kl h, lV]; ring
  simp only [h3, hN]

variable (p) in
/-- **[VSJ.10a]** The common factor of the two cuts, `1/(8 K⁻ l⁻ (K⁻ − l⁻) (k − l)²)`. -/
noncomputable def exactFactor : ℝ :=
  (8 * p.KMinus * p.lMinus * (p.KMinus - p.lMinus) *
    LC.dot (p.kl p.eV p.lV) (p.kl p.eV p.lV))⁻¹

variable (p) in
/-- **[VSJ.10b] Numerator as a function of `k⁺` alone:** with `K − l` fixed at its common value
[VSJ.5c], `l⁺ = k⁺ − (eV − lV)`. -/
noncomputable def weight (N : LC → LC → W) (s : ℝ) : W := N (p.k s) (p.l (s - (p.eV - p.lV)))

/-- **[VSJ.10c]** The virtual cut has the energy denominator `eV − eR`. -/
theorem exactV_eq (h : p.Physical) (N : LC → LC → W) :
    p.exactV N = p.exactFactor • (p.eV - p.eR)⁻¹ • p.weight N p.eV := by
  have e : p.lV - p.lR = p.eV - p.eR := by linarith [p.lR_sub_lV]
  rw [exactV, sq_l h, e, weight, sub_sub_cancel, smul_smul, exactFactor]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **[VSJ.10d]** The real cut has the opposite energy denominator and the same factor. -/
theorem exactR_eq (h : p.Physical) (N : LC → LC → W) :
    p.exactR N = p.exactFactor • (p.eR - p.eV)⁻¹ • p.weight N p.eR := by
  have e : p.eR - (p.eV - p.lV) = p.lR := by linarith [p.lR_sub_lV]
  rw [exactR, sq_K h, kl_eq, weight, e, smul_smul, exactFactor]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **[VSJ.10] The exact cut sum is the two-state sum** [CS.1]: the states have the energies `eV`
(struck quark) and `eR` (quark and gluon), and the weight is one function of `k⁺`. -/
theorem exact_cutSum (h : p.Physical) (N : LC → LC → W) :
    p.exactV N + p.exactR N = p.exactFactor •
      CutSum.cutSum univ ![p.eV, p.eR] (fun b => p.weight N (![p.eV, p.eR] b)) := by
  rw [exactV_eq h, exactR_eq h, show (univ : Finset (Fin 2)) = {0, 1} from rfl,
    CutSum.cutSum_pair (by decide), smul_add]
  rfl

/-- **[VSJ.11] Hölder bound of the exact cut sum.** If the numerator with the target weight, as a
function of `k⁺`, changes between the two cuts by at most `H |eV − eR|^α`, then the sum of the cuts is
at most `|factor| H |eV − eR|^(α − 1)`. By [VSJ.6] `|eV − eR| = M²/(2K⁻)`. Pointwise statement: no
integral is taken. -/
theorem norm_exact_cutSum_le (h : p.Physical) (hE : p.eV ≠ p.eR) (N : LC → LC → W) {H α : ℝ}
    (hN : ‖p.weight N p.eV - p.weight N p.eR‖ ≤ H * |p.eV - p.eR| ^ α) :
    ‖p.exactV N + p.exactR N‖ ≤ |p.exactFactor| * (H * |p.eV - p.eR| ^ (α - 1)) := by
  rw [exact_cutSum h, norm_smul, Real.norm_eq_abs, show (univ : Finset (Fin 2)) = {0, 1} from rfl]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact CutSum.norm_cutSum_pair_le (by decide) hE hN

/-- **[VSJ.11a]** One cut alone has the full singularity `|eV − eR|⁻¹` (compare [VSJ.11]). -/
theorem norm_exactV (h : p.Physical) (N : LC → LC → W) :
    ‖p.exactV N‖ = |p.exactFactor| * (‖p.weight N p.eV‖ / |p.eV - p.eR|) := by
  rw [exactV_eq h, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    div_eq_inv_mul]

/-! ### The jet approximator -/

variable (p) in
/-- **[VSJ.13V] Jet approximator, virtual cut:** the target-side propagator `(k − l)²` is replaced by
the Wilson line `w · l` of direction `w`; the struck side is exact. -/
noncomputable def jetV (w : LC) (N : LC → LC → W) : W :=
  ((2 * p.KMinus)⁻¹ * ((2 * (p.KMinus - p.lMinus))⁻¹ / LC.dot (p.l p.lV) (p.l p.lV)) *
    (LC.dot w (p.l p.lV))⁻¹) • N (p.k p.eV) (p.l p.lV)

variable (p) in
/-- **[VSJ.13R] Jet approximator, real cut.** -/
noncomputable def jetR (w : LC) (N : LC → LC → W) : W :=
  ((2 * p.lMinus * (2 * (p.KMinus - p.lMinus)))⁻¹ / LC.dot (p.K p.eR) (p.K p.eR) *
    (LC.dot w (p.l p.lR))⁻¹) • N (p.k p.eR) (p.l p.lR)

/-- **[VSJ.12a]** For a Wilson line with `w⁻ = 0` (light-like along plus, up to transverse
components) the denominator `w · l` does not depend on `l⁺`. -/
theorem dot_wilson_of_minus_eq_zero {w : LC} (hw : w.minus = 0) (z z' : ℝ) :
    LC.dot w (p.l z) = LC.dot w (p.l z') := by simp [LC.dot, l, hw]

/-- **[VSJ.12] The virtual jet term is the loop integral** of `l²` and `(K − l)²` with `+iε`, for
`w⁻ = 0` and a numerator `N₀` that does not depend on `l⁺`. For `w⁻ ≠ 0` the Wilson line has a pole of
its own, and [VSJ.13V] is only the residue at the struck line. -/
theorem tendsto_jetV (h : p.Physical) (hE : p.eV ≠ p.eR) {w : LC} (hw : w.minus = 0)
    (N : LC → LC → ℂ) (N₀ : ℂ) (hN : ∀ t : ℝ, N (p.k p.eV) (p.l t) = N₀) :
    Tendsto (fun ε : ℝ => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) *
        ∫ t : ℝ, ((LC.dot w (p.l t))⁻¹ • N (p.k p.eV) (p.l t)) /
          (((LC.dot (p.Kl p.eV t) (p.Kl p.eV t) : ℂ) + ε * Complex.I) *
            ((LC.dot (p.l t) (p.l t) : ℂ) + ε * Complex.I))))
      (𝓝[>] 0) (𝓝 (p.jetV w N)) := by
  have h1 : LC.dot (p.l p.lV) (p.l p.lV) ≠ 0 := by
    rw [sq_l h]
    refine mul_ne_zero (by linarith [h.l_pos]) fun h0 => hE ?_
    linarith [p.lR_sub_lV]
  have key := (tendsto_loop2 h.l_pos h.sub_pos h1
    ((LC.dot w (p.l p.lV))⁻¹ • N₀)).const_smul (2 * p.KMinus)⁻¹
  rw [smul_smul, smul_smul] at key
  rw [jetV, hN]
  refine key.congr fun ε => ?_
  refine congrArg (fun x => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) * x))
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
  have h3 : 2 * (p.KMinus - p.lMinus) * (p.lV - t) = LC.dot (p.Kl p.eV t) (p.Kl p.eV t) := by
    rw [sq_Kl h, lV]; ring
  simp only [h3, hN, dot_wilson_of_minus_eq_zero hw t p.lV]

/-- **[VSJ.14a] Jet approximator, cut sum for `w⁻ = 0`:** the difference of the numerators on the two
cuts over the energy difference. -/
theorem jet_cutSum_eq (h : p.Physical) {w : LC} (hw : w.minus = 0) (N : LC → LC → W) :
    p.jetV w N + p.jetR w N =
      ((8 * p.KMinus * p.lMinus * (p.KMinus - p.lMinus) * LC.dot w (p.l p.lV))⁻¹ *
        (p.eV - p.eR)⁻¹) • (N (p.k p.eV) (p.l p.lV) - N (p.k p.eR) (p.l p.lR)) := by
  have e : p.lV - p.lR = p.eV - p.eR := by linarith [p.lR_sub_lV]
  rw [jetV, jetR, sq_l h, sq_K h, e, dot_wilson_of_minus_eq_zero hw p.lR p.lV,
    ← neg_sub p.eV p.eR]
  refine smul_add_smul_eq ?_ ?_ _ _ <;>
    simp only [div_eq_mul_inv, mul_inv, mul_neg, inv_neg, neg_mul] <;>
    ring

/-- **[VSJ.14] The jet approximator cancels in the sum over the two cuts**, for a Wilson line with
`w⁻ = 0` and a numerator that is the same on both cuts (`hN`). The hypothesis `hN` holds for the frozen
target weight and a numerator that sees only minus and transverse components, see [VSJ.14b]. The two
terms are opposite because `l²` on the virtual cut and `K²` on the real cut are opposite multiples of
`eR − eV`. -/
theorem jet_cutSum (h : p.Physical) {w : LC} (hw : w.minus = 0) (N : LC → LC → W)
    (hN : N (p.k p.eV) (p.l p.lV) = N (p.k p.eR) (p.l p.lR)) : p.jetV w N + p.jetR w N = 0 := by
  rw [jet_cutSum_eq h hw, hN, sub_self, smul_zero]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- **[VSJ.14b]** A numerator that sees only the minus and transverse components of `k` and `l` has the
same value at all `k⁺`, `l⁺`, in particular on both cuts. For the vertex graph the traces of the soft
and jet approximators are of this form (by hand and numerically, not proved here). -/
theorem numerator_same (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → W)
    (s s' z z' : ℝ) :
    (fun k l : LC => g k.minus k.perp l.minus l.perp) (p.k s) (p.l z) =
      (fun k l : LC => g k.minus k.perp l.minus l.perp) (p.k s') (p.l z') := rfl

/-- **[VSJ.14c] The condition on the numerator is necessary:** for `w⁻ = 0`, away from the jet point,
the jet terms cancel only if the numerator is the same on both cuts. -/
theorem jet_cutSum_eq_zero_iff (h : p.Physical) (hE : p.eV ≠ p.eR) {w : LC} (hw : w.minus = 0)
    (hwl : LC.dot w (p.l p.lV) ≠ 0) (N : LC → LC → W) :
    p.jetV w N + p.jetR w N = 0 ↔ N (p.k p.eV) (p.l p.lV) = N (p.k p.eR) (p.l p.lR) := by
  have h1 := h.K_pos.ne'
  have h2 := h.l_pos.ne'
  have h3 := h.sub_pos.ne'
  rw [jet_cutSum_eq h hw, smul_eq_zero, sub_eq_zero, or_iff_right]
  exact mul_ne_zero (inv_ne_zero (by positivity)) (inv_ne_zero (sub_ne_zero.mpr hE))

/-- **[VSJ.15] Wilson line of any direction.** For `w⁻ ≠ 0` the two residues do **not** add to zero,
because `l⁺` differs between the cuts. The sum is regular where the gluon becomes collinear to the
struck quark (no factor `(eR − eV)⁻¹` is left), and it is proportional to `w⁻`. Only the residue at
the struck line is included for the virtual cut. -/
theorem jet_cutSum_wilson (h : p.Physical) (hE : p.eV ≠ p.eR) (w : LC)
    (hV : LC.dot w (p.l p.lV) ≠ 0) (hR : LC.dot w (p.l p.lR) ≠ 0) (N : LC → LC → W)
    (hN : N (p.k p.eV) (p.l p.lV) = N (p.k p.eR) (p.l p.lR)) :
    p.jetV w N + p.jetR w N =
      (-w.minus / (8 * p.KMinus * p.lMinus * (p.KMinus - p.lMinus) *
        (LC.dot w (p.l p.lV) * LC.dot w (p.l p.lR)))) • N (p.k p.eV) (p.l p.lV) := by
  have h1 := h.K_pos.ne'
  have h2 := h.l_pos.ne'
  have h3 := h.sub_pos.ne'
  have h4 : p.eR - p.eV ≠ 0 := sub_ne_zero.mpr hE.symm
  have e : p.lV - p.lR = -(p.eR - p.eV) := by linarith [p.lR_sub_lV]
  have ew : LC.dot w (p.l p.lR) = LC.dot w (p.l p.lV) + w.minus * (p.eR - p.eV) := by
    rw [← p.lR_sub_lV]; simp only [LC.dot, l]; ring
  rw [jetV, jetR, ← hN, ← add_smul, sq_l h, sq_K h, e]
  congr 1
  field_simp
  rw [ew]
  ring

/-! ### The soft approximator -/

variable (p) in
/-- **[VSJ.16a] Eikonal struck line:** `K² − 2 K⁻ l⁺`, the soft form of `(K − l)²`. -/
noncomputable def eik (s z : ℝ) : ℝ := LC.dot (p.K s) (p.K s) - 2 * p.KMinus * z

/-- **[VSJ.16b]** What the soft approximation of the struck line drops: terms without the large
component `K⁻`. -/
theorem sq_Kl_eq_eik (s z : ℝ) : LC.dot (p.Kl s z) (p.Kl s z) = p.eik s z +
    (2 * p.lMinus * (z - (s + p.qPlus)) + 2 * ⟪p.kPerp, p.lPerp⟫ - ‖p.lPerp‖ ^ 2) := by
  rw [eik, LC.dot_self, LC.dot_self]
  simp only [Kl, K, norm_sub_sq_real]
  ring

variable (p) in
/-- **[VSJ.16c]** `k⁺` on the real cut with the eikonal struck line. -/
noncomputable def eS : ℝ := p.eV + p.lR

/-- **[VSJ.16d]** Virtual cut with the eikonal line: `K² = 0` and pole at `l⁺ = 0`. -/
theorem soft_virtual_cut_iff (h : p.Physical) (s z : ℝ) :
    (LC.dot (p.K s) (p.K s) = 0 ∧ p.eik s z = 0) ↔ s = p.eV ∧ z = 0 := by
  have h1 := h.K_pos.ne'
  constructor
  · rintro ⟨hs, hz⟩
    rw [eik, hs] at hz
    rw [sq_K h] at hs
    exact ⟨by simpa [h1, sub_eq_zero] using hs, by simpa [h1] using hz⟩
  · rintro ⟨rfl, rfl⟩
    simp [eik, sq_K h]

/-- **[VSJ.16e]** Real cut with the eikonal line: `l² = 0` and `K² = 2 K⁻ l⁺` hold exactly at
`l⁺ = lR`, `k⁺ = eS`. -/
theorem soft_real_cut_iff (h : p.Physical) (s z : ℝ) :
    (LC.dot (p.l z) (p.l z) = 0 ∧ p.eik s z = 0) ↔ z = p.lR ∧ s = p.eS := by
  have h1 := h.K_pos.ne'
  have h2 := h.l_pos.ne'
  have e : p.eik s z = 2 * p.KMinus * (s - p.eV - z) := by rw [eik, sq_K h]; ring
  rw [sq_l h, e, eS]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, h1, h2, or_self, false_or, sub_eq_zero]
  constructor
  · rintro ⟨rfl, h3⟩; exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩

variable (p) in
/-- **[VSJ.17V] Soft approximator, virtual cut:** eikonal struck line (pole at `l⁺ = 0`), Wilson line
`w · l` on the target side. -/
noncomputable def softV (w : LC) (N : LC → LC → W) : W :=
  ((2 * p.KMinus)⁻¹ * ((2 * p.KMinus)⁻¹ / LC.dot (p.l 0) (p.l 0)) *
    (LC.dot w (p.l 0))⁻¹) • N (p.k p.eV) (p.l 0)

variable (p) in
/-- **[VSJ.17R] Soft approximator, real cut:** `1/(2l⁻ · 2K⁻)` is the Jacobian of
`δ(l²) δ(K² − 2K⁻l⁺)`, and the propagator `K²` is taken at `k⁺ = eS`. -/
noncomputable def softR (w : LC) (N : LC → LC → W) : W :=
  ((2 * p.lMinus * (2 * p.KMinus))⁻¹ / LC.dot (p.K p.eS) (p.K p.eS) *
    (LC.dot w (p.l p.lR))⁻¹) • N (p.k p.eS) (p.l p.lR)

/-- **[VSJ.17] The virtual soft term is the loop integral** of `l²` and the eikonal line with `+iε`,
for `w⁻ = 0`, `l_T ≠ 0` and a numerator that does not depend on `l⁺`. -/
theorem tendsto_softV (h : p.Physical) (hT : p.lPerp ≠ 0) {w : LC} (hw : w.minus = 0)
    (N : LC → LC → ℂ) (N₀ : ℂ) (hN : ∀ t : ℝ, N (p.k p.eV) (p.l t) = N₀) :
    Tendsto (fun ε : ℝ => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) *
        ∫ t : ℝ, ((LC.dot w (p.l t))⁻¹ • N (p.k p.eV) (p.l t)) /
          (((p.eik p.eV t : ℂ) + ε * Complex.I) *
            ((LC.dot (p.l t) (p.l t) : ℂ) + ε * Complex.I))))
      (𝓝[>] 0) (𝓝 (p.softV w N)) := by
  have h1 : LC.dot (p.l 0) (p.l 0) ≠ 0 := by
    rw [LC.dot_self]; simpa [l] using hT
  have key := (tendsto_loop2 h.l_pos h.K_pos h1
    ((LC.dot w (p.l 0))⁻¹ • N₀)).const_smul (2 * p.KMinus)⁻¹
  rw [smul_smul, smul_smul] at key
  rw [softV, hN]
  refine key.congr fun ε => ?_
  refine congrArg (fun x => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) * x))
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
  have h3 : 2 * p.KMinus * (0 - t) = p.eik p.eV t := by rw [eik, sq_K h]; ring
  simp only [h3, hN, dot_wilson_of_minus_eq_zero hw t 0]

/-- **[VSJ.18a] Soft approximator, cut sum for `w⁻ = 0`.** The energy difference is now
`eV − eS = −l_T²/(2l⁻)`. -/
theorem soft_cutSum_eq (h : p.Physical) {w : LC} (hw : w.minus = 0) (N : LC → LC → W) :
    p.softV w N + p.softR w N =
      ((8 * p.KMinus ^ 2 * p.lMinus * LC.dot w (p.l 0))⁻¹ * (p.eV - p.eS)⁻¹) •
        (N (p.k p.eV) (p.l 0) - N (p.k p.eS) (p.l p.lR)) := by
  have e1 : p.eS - p.eV = p.lR := by rw [eS]; ring
  have e2 : p.eV - p.eS = -p.lR := by rw [eS]; ring
  rw [softV, softR, sq_l h, sq_K h, e1, e2, dot_wilson_of_minus_eq_zero hw p.lR 0]
  refine smul_add_smul_eq ?_ ?_ _ _ <;>
    simp only [div_eq_mul_inv, mul_inv, zero_sub, mul_neg, inv_neg, neg_mul, neg_neg] <;>
    ring

/-- **[VSJ.18] The soft approximator cancels in the sum over the two cuts**, for a Wilson line with
`w⁻ = 0` and a numerator that is the same on both cuts (see [VSJ.14b]). -/
theorem soft_cutSum (h : p.Physical) {w : LC} (hw : w.minus = 0) (N : LC → LC → W)
    (hN : N (p.k p.eV) (p.l 0) = N (p.k p.eS) (p.l p.lR)) : p.softV w N + p.softR w N = 0 := by
  rw [soft_cutSum_eq h hw, hN, sub_self, smul_zero]

/-- **[VSJ.18b] Soft approximator, Wilson line of any direction:** as [VSJ.15], the residues add to a
term proportional to `w⁻`. -/
theorem soft_cutSum_wilson (h : p.Physical) (hT : p.lPerp ≠ 0) (w : LC)
    (hV : LC.dot w (p.l 0) ≠ 0) (hR : LC.dot w (p.l p.lR) ≠ 0) (N : LC → LC → W)
    (hN : N (p.k p.eV) (p.l 0) = N (p.k p.eS) (p.l p.lR)) :
    p.softV w N + p.softR w N =
      (-w.minus / (8 * p.KMinus ^ 2 * p.lMinus *
        (LC.dot w (p.l 0) * LC.dot w (p.l p.lR)))) • N (p.k p.eV) (p.l 0) := by
  have h1 := h.K_pos.ne'
  have h2 := h.l_pos.ne'
  have h4 : p.lR ≠ 0 := by
    rw [lR]; exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)) (by positivity)
  have e1 : p.eS - p.eV = p.lR := by rw [eS]; ring
  have ew : LC.dot w (p.l p.lR) = LC.dot w (p.l 0) + w.minus * p.lR := by
    simp only [LC.dot, l]; ring
  rw [softV, softR, ← hN, ← add_smul, sq_l h, sq_K h, e1, zero_sub]
  congr 1
  field_simp
  rw [ew]
  ring

/-! ### The target-collinear term does not cancel -/

variable (p) in
/-- **[VSJ.19V] Target-collinear approximator, virtual cut:** K gluon at the hard end (the struck line
is `−2K⁻l⁺`, pole at `l⁺ = 0`), exact target-side propagator `(k − l)²`. -/
noncomputable def targetV (N : LC → LC → W) : W :=
  ((2 * p.KMinus)⁻¹ * ((2 * p.KMinus)⁻¹ /
    (LC.dot (p.l 0) (p.l 0) * LC.dot (p.kl p.eV 0) (p.kl p.eV 0)))) • N (p.k p.eV) (p.l 0)

variable (p) in
/-- **[VSJ.19R] Target-collinear approximator, real cut.** The target gives `k⁺ = eS`, which is
larger than on the virtual cut by the `l⁺` of the gluon. -/
noncomputable def targetR (N : LC → LC → W) : W :=
  ((2 * p.lMinus * (2 * p.KMinus))⁻¹ /
    (LC.dot (p.K p.eS) (p.K p.eS) * LC.dot (p.kl p.eS p.lR) (p.kl p.eS p.lR))) •
      N (p.k p.eS) (p.l p.lR)

/-- **[VSJ.19] The virtual target-collinear term is the loop integral** (conditions as in
[VSJ.8]). -/
theorem tendsto_targetV (h : p.Physical) (hk : p.kMinus < p.lMinus) (hk0 : p.kMinus ≠ 0)
    (hT : p.lPerp ≠ 0) (hD : LC.dot (p.kl p.eV 0) (p.kl p.eV 0) ≠ 0) (N : LC → LC → ℂ)
    (P : Polynomial ℂ) (hP : P.natDegree ≤ 1) (hN : ∀ t : ℝ, N (p.k p.eV) (p.l t) = P.eval (t : ℂ)) :
    Tendsto (fun ε : ℝ => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) *
        ∫ t : ℝ, N (p.k p.eV) (p.l t) /
          (((p.eik p.eV t : ℂ) + ε * Complex.I) *
            ((LC.dot (p.l t) (p.l t) : ℂ) + ε * Complex.I) *
            ((LC.dot (p.kl p.eV t) (p.kl p.eV t) : ℂ) + ε * Complex.I))))
      (𝓝[>] 0) (𝓝 (p.targetV N)) := by
  have h1 : LC.dot (p.l 0) (p.l 0) ≠ 0 := by
    rw [LC.dot_self]; simpa [l] using hT
  have key := (tendsto_loop3 h.l_pos hk hk0 h.K_pos p.eV h1 hD P hP).const_smul (2 * p.KMinus)⁻¹
  rw [smul_smul, ← hN] at key
  rw [targetV]
  refine key.congr fun ε => ?_
  refine congrArg (fun x => ((2 * p.KMinus)⁻¹ : ℝ) • (Complex.I / (2 * Real.pi) * x))
    (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
  have h3 : 2 * p.KMinus * (0 - t) = p.eik p.eV t := by rw [eik, sq_K h]; ring
  simp only [h3, hN]

/-- **[VSJ.20a] Target-collinear approximator, cut sum.** The propagator `(k − l)²` is common, so the
sum is the difference of the numerators, which contain the target weight at two different `k⁺`. -/
theorem target_cutSum_eq (h : p.Physical) (N : LC → LC → W) :
    p.targetV N + p.targetR N =
      ((8 * p.KMinus ^ 2 * p.lMinus * LC.dot (p.kl p.eV 0) (p.kl p.eV 0))⁻¹ *
        (p.eV - p.eS)⁻¹) • (N (p.k p.eV) (p.l 0) - N (p.k p.eS) (p.l p.lR)) := by
  have e1 : p.eS - p.eV = p.lR := by rw [eS]; ring
  have e2 : p.eV - p.eS = -p.lR := by rw [eS]; ring
  have e3 : p.kl p.eS p.lR = p.kl p.eV 0 := by simp [kl, eS]
  rw [targetV, targetR, sq_l h, sq_K h, e1, e2, e3]
  refine smul_add_smul_eq ?_ ?_ _ _ <;>
    simp only [div_eq_mul_inv, mul_inv, zero_sub, mul_neg, inv_neg, neg_mul, neg_neg] <;>
    ring

end Terms

/-- **[VSJ.21a] Target-collinear ray** with `k` on shell: `k⁻ = 0`, `k_T = 0`, `q⁺ = −x`,
`l⁻ = a t²`, `l_T = t u`. The gluon becomes collinear to the target for `t → 0`, with
`l⁺ = u²/(2a)` fixed. -/
noncomputable def targetRay (x Qm a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : VertexPoint :=
  ⟨-x, Qm, 0, 0, a * t ^ 2, t • u⟩

/-- **[VSJ.21] The target-collinear term does not cancel at leading power.** On the ray [VSJ.21a] with
a numerator `φ(k⁺)`, the sum of the two cuts times the scaling `t⁴` of the measure `dl⁻ d²l_T` does not
depend on `t`, and it is proportional to `φ(x + u²/(2a)) − φ(x)`. -/
theorem target_cutSum_ray {x Qm a t : ℝ} {u : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x) (ha : 0 < a)
    (hu : u ≠ 0) (ht : 0 < t) (htQ : a * t ^ 2 < Qm) (φ : ℝ → ℂ) :
    ((t ^ 4 : ℝ) : ℂ) * ((targetRay x Qm a u t).targetV (fun k _ => φ k.plus) +
        (targetRay x Qm a u t).targetR (fun k _ => φ k.plus)) =
      ((-(4 * Qm ^ 2 * ‖u‖ ^ 2 * (2 * a * x + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        (φ (x + ‖u‖ ^ 2 / (2 * a)) - φ x) := by
  have hQ : 0 < Qm := lt_trans (by positivity) htQ
  have hK : (targetRay x Qm a u t).KMinus = Qm := by simp [targetRay, KMinus]
  have hP : (targetRay x Qm a u t).Physical := ⟨by simp only [targetRay]; positivity, by
    rw [hK]; exact htQ⟩
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have heV : (targetRay x Qm a u t).eV = x := by simp [targetRay, eV]
  have hlR : (targetRay x Qm a u t).lR = ‖u‖ ^ 2 / (2 * a) := by
    simp only [targetRay, lR, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have heS : (targetRay x Qm a u t).eS = x + ‖u‖ ^ 2 / (2 * a) := by rw [eS, heV, hlR]
  have hD : LC.dot ((targetRay x Qm a u t).kl x 0) ((targetRay x Qm a u t).kl x 0) =
      -(t ^ 2 * (2 * a * x + ‖u‖ ^ 2)) := by
    rw [LC.dot_self]
    simp only [targetRay, kl, zero_sub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h1 : 2 * a * x + ‖u‖ ^ 2 ≠ 0 := by positivity
  have hc : t ^ 4 * ((8 * Qm ^ 2 * (targetRay x Qm a u t).lMinus *
      -(t ^ 2 * (2 * a * x + ‖u‖ ^ 2)))⁻¹ * (x - (x + ‖u‖ ^ 2 / (2 * a)))⁻¹) =
      (4 * Qm ^ 2 * ‖u‖ ^ 2 * (2 * a * x + ‖u‖ ^ 2))⁻¹ := by
    simp only [targetRay]
    rw [show x - (x + ‖u‖ ^ 2 / (2 * a)) = -(‖u‖ ^ 2 / (2 * a)) by ring]
    field_simp
    ring
  rw [target_cutSum_eq hP, hK, heV, heS, hD, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    hc]
  simp only [k]
  push_cast
  ring

/-- **[VSJ.22] Explicit example.** For the smooth weight `φ(s) = 1/(1 + s²)` the scaled target-collinear
cut sum is a nonzero constant along the ray, while the soft approximator with the weight frozen at the
virtual point cancels at every point of the same ray (any Wilson line with `w⁻ = 0`). -/
theorem target_not_cancel {x Qm a : ℝ} {u : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x) (ha : 0 < a)
    (hu : u ≠ 0) (hQ : 0 < Qm) {w : LC} (hw : w.minus = 0) :
    let φ : ℝ → ℂ := fun s => ((1 + s ^ 2)⁻¹ : ℝ)
    ∃ L : ℂ, L ≠ 0 ∧ ∀ t : ℝ, 0 < t → a * t ^ 2 < Qm →
      ((t ^ 4 : ℝ) : ℂ) * ((targetRay x Qm a u t).targetV (fun k _ => φ k.plus) +
        (targetRay x Qm a u t).targetR (fun k _ => φ k.plus)) = L ∧
      (targetRay x Qm a u t).softV w (fun _ _ => φ (targetRay x Qm a u t).eV) +
        (targetRay x Qm a u t).softR w (fun _ _ => φ (targetRay x Qm a u t).eV) = 0 := by
  intro φ
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨_, ?_, fun t ht htQ => ⟨target_cutSum_ray hx ha hu ht htQ φ, ?_⟩⟩
  · refine mul_ne_zero ?_ ?_
    · have : 0 < 4 * Qm ^ 2 * ‖u‖ ^ 2 * (2 * a * x + ‖u‖ ^ 2) := by positivity
      exact_mod_cast neg_ne_zero.mpr (inv_ne_zero this.ne')
    · have h0 : 0 < ‖u‖ ^ 2 / (2 * a) := by positivity
      have h1 : (1 + (x + ‖u‖ ^ 2 / (2 * a)) ^ 2)⁻¹ < (1 + x ^ 2)⁻¹ :=
        inv_strictAnti₀ (by positivity) (by nlinarith)
      simp only [φ]
      rw [← Complex.ofReal_sub]
      exact_mod_cast (sub_neg.mpr h1).ne
  · refine soft_cutSum ⟨by simp only [targetRay]; positivity, ?_⟩ hw _ rfl
    simpa [targetRay, KMinus] using htQ

end VertexPoint

end DISFact
