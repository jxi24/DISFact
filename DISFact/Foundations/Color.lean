import Mathlib

/-!
# Chapter 1 — Foundations: SU(N) color factors

Generators `t^a` of the fundamental representation of `su(N)` are traceless Hermitian `N × N`
matrices normalized by `tr(t^a t^b) = T_F δ^{ab}` with `T_F = 1/2`. The structure constants are
`f^{abc} = −2i tr([t^a, t^b] t^c)`, so that `[t^a, t^b] = i f^{abc} t^c`.
(The matrices `i t^a` span the Lie algebra of `Matrix.specialUnitaryGroup`; the link to Mathlib's
Lie algebra library is part of the Chapter 1 work.)
-/

namespace DISFact

open Matrix BigOperators

/-- **[F1.C1]** Fundamental Casimir `C_F = (N² − 1)/(2N)`. -/
def colorCF (N : ℕ) : ℚ := ((N : ℚ) ^ 2 - 1) / (2 * N)

/-- **[F1.C2]** Adjoint Casimir `C_A = N`. -/
def colorCA (N : ℕ) : ℚ := N

/-- **[F1.C3]** Fundamental index `T_F = 1/2`. -/
def colorTF : ℚ := 1 / 2

/-- **[F1.C4]** `C_F = 4/3` for SU(3). -/
theorem colorCF_three : colorCF 3 = 4 / 3 := by
  norm_num [colorCF]

/-- **[F1.C5]** `C_A = 3` for SU(3). -/
theorem colorCA_three : colorCA 3 = 3 := by
  norm_num [colorCA]

/-- **[F1.C6] Normalized generators of `su(N)` in the fundamental representation.** -/
structure SUNGenerators (N : ℕ) where
  /-- the generators `t^a`, `a = 1, …, N² − 1` -/
  t : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ
  /-- Hermitian -/
  herm : ∀ a, (t a).IsHermitian
  /-- traceless -/
  traceless : ∀ a, (t a).trace = 0
  /-- `tr(t^a t^b) = T_F δ^{ab}` -/
  normalized : ∀ a b, (t a * t b).trace = if a = b then (colorTF : ℂ) else 0

/-! ### Completeness of normalized generators -/

section Completeness

variable {N d : ℕ}

/-- **[F1.C8.aux]** The family `(1, t¹, …, t^d)` indexed by `Option (Fin d)`. -/
def withOne (t : Fin d → Matrix (Fin N) (Fin N) ℂ) : Option (Fin d) → Matrix (Fin N) (Fin N) ℂ :=
  fun o => o.elim 1 t

/-- **[F1.C8.aux]** Gram weights: `tr(1·1) = N`, `tr(tᵃtᵃ) = T_F`. -/
def gramWeight (N d : ℕ) : Option (Fin d) → ℂ := fun o => o.elim (N : ℂ) fun _ => (colorTF : ℂ)

/-- **[F1.C8.aux]** The Gram weights are nonzero. -/
theorem gramWeight_ne_zero (hN : N ≠ 0) (o : Option (Fin d)) : gramWeight N d o ≠ 0 := by
  cases o <;> simp [gramWeight, colorTF, hN]

/-- **[F1.C8.aux]** `(1, tᵃ)` is orthogonal for the trace form. -/
theorem withOne_gram (t : Fin d → Matrix (Fin N) (Fin N) ℂ) (htr : ∀ a, (t a).trace = 0)
    (hnorm : ∀ a b, (t a * t b).trace = if a = b then (colorTF : ℂ) else 0)
    (o o' : Option (Fin d)) :
    (withOne t o * withOne t o').trace = if o = o' then gramWeight N d o else 0 := by
  cases o <;> cases o' <;> simp [withOne, gramWeight, htr, hnorm]

/-- **[F1.C8.aux]** `(1, tᵃ)` is linearly independent over `ℂ`. -/
theorem withOne_linearIndependent (hN : N ≠ 0) (t : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (htr : ∀ a, (t a).trace = 0)
    (hnorm : ∀ a b, (t a * t b).trace = if a = b then (colorTF : ℂ) else 0) :
    LinearIndependent ℂ (withOne t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc o
  have h := congrArg (fun X => (X * withOne t o).trace) hc
  simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
    withOne_gram t htr hnorm, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zero_mul, Matrix.trace_zero] at h
  exact (mul_eq_zero.1 h).resolve_right (gramWeight_ne_zero hN o)

/-- **[F1.C8.aux]** Completeness: with `N² − 1` normalized traceless generators, every matrix
expands as `X = ∑ₐ 2 tr(X tᵃ) tᵃ + (tr X / N) 1`. -/
theorem expand_of_normalized (hN : 1 ≤ N) (t : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ)
    (htr : ∀ a, (t a).trace = 0)
    (hnorm : ∀ a b, (t a * t b).trace = if a = b then (colorTF : ℂ) else 0)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    X = (∑ a, (2 * (X * t a).trace) • t a) + (X.trace / N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hN0 : N ≠ 0 := by omega
  have hli := withOne_linearIndependent hN0 t htr hnorm
  have hcard : Fintype.card (Option (Fin (N ^ 2 - 1))) =
      Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) := by
    simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_matrix,
      Module.finrank_self, mul_one]
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [sq] at this ⊢; omega
  have hX : X ∈ Submodule.span ℂ (Set.range (withOne t)) := by
    rw [hli.span_eq_top_of_card_eq_finrank hcard]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
  have hcoef : ∀ o, c o = (X * withOne t o).trace / gramWeight N _ o := by
    intro o
    rw [eq_div_iff (gramWeight_ne_zero hN0 o), ← hc]
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
      withOne_gram t htr hnorm, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc X = ∑ o, c o • withOne t o := hc.symm
    _ = _ := by
      rw [Fintype.sum_option, add_comm]
      simp only [hcoef, withOne, gramWeight, Option.elim, mul_one, colorTF]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      push_cast
      ring

end Completeness

namespace SUNGenerators

variable {N : ℕ} (G : SUNGenerators N)

/-- **[F1.C8.aux]** Completeness relation `X = ∑ₐ 2 tr(X tᵃ) tᵃ + (tr X / N) 1`. -/
theorem expand (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin N) ℂ) :
    X = (∑ a, (2 * (X * G.t a).trace) • G.t a) + (X.trace / N) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  expand_of_normalized hN G.t G.traceless G.normalized X

/-- **[F1.C8.aux]** `∑ₐ tr(X tᵃ) tr(tᵃ Y) = ½ (tr(XY) − tr X tr Y / N)`. -/
theorem sum_trace_mul_trace (hN : 1 ≤ N) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, (X * G.t a).trace * (G.t a * Y).trace =
      ((X * Y).trace - X.trace * Y.trace / N) / 2 := by
  have h := congrArg (fun Z => (Z * Y).trace) (G.expand hN X)
  simp only [add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul, one_mul] at h
  rw [h]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- **[F1.C8.aux]** Fierz identity in components:
`∑ₐ (tᵃ)ᵢⱼ (tᵃ)ₖₘ = ½ (δᵢₘ δⱼₖ − δᵢⱼ δₖₘ / N)`. -/
theorem fierz (hN : 1 ≤ N) (i j k m : Fin N) :
    ∑ a, G.t a i j * G.t a k m =
      ((if i = m then 1 else 0) * (if j = k then 1 else 0)
        - (if i = j then 1 else 0) * (if k = m then 1 else 0) / N) / 2 := by
  have h := G.sum_trace_mul_trace hN (Matrix.single j i 1) (Matrix.single m k 1)
  simp only [Matrix.trace_single_mul, Matrix.trace_mul_single, one_smul,
    MulOpposite.op_one] at h
  have htr : ∀ p q : Fin N, (Matrix.single p q (1 : ℂ)).trace = if p = q then 1 else 0 := by
    intro p q; by_cases hpq : p = q <;> simp [hpq]
  rw [h, htr, htr]
  by_cases hij : i = j <;> by_cases hkm : k = m <;> by_cases him : i = m <;>
    by_cases hjk : j = k <;> simp [Matrix.single_apply, hij, hkm, him, hjk, eq_comm]

/-- **[F1.C8.aux]** `∑ₐ tᵃ X tᵃ = ½ (tr X · 1 − X / N)`. -/
theorem sum_mul_mul (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, G.t a * X * G.t a = (1 / 2 : ℂ) • (X.trace • 1 - (1 / N : ℂ) • X) := by
  ext i m
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ k, ∑ a, ∑ j, G.t a i j * X j k * G.t a k m =
      ∑ j, X j k * ∑ a, G.t a i j * G.t a k m := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [this, G.fierz hN]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul, sub_div, mul_sub, Finset.sum_sub_distrib, div_div,
    mul_div_assoc', ite_div, zero_div, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases him : i = m
  · subst him; simp [Finset.mul_sum]; ring_nf
  · simp [him]; ring

/-- **[F1.C7] Structure constants** `f^{abc} = −2i tr([t^a, t^b] t^c)`. -/
noncomputable def structConst (a b c : Fin (N ^ 2 - 1)) : ℂ :=
  -2 * Complex.I * ((G.t a * G.t b - G.t b * G.t a) * G.t c).trace

/-- **[F1.C8]** Fundamental Casimir: `∑_a t^a t^a = C_F · 1`. -/
theorem casimir_fundamental (hN : 2 ≤ N) : ∑ a, G.t a * G.t a = ((colorCF N : ℚ) : ℂ) • 1 := by
  have h := G.sum_mul_mul (by omega) 1
  simp only [mul_one, Matrix.trace_one, Fintype.card_fin] at h
  rw [h, ← sub_smul, smul_smul]
  congr 1
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [colorCF]
  push_cast
  field_simp

/-- **[F1.C9.aux]** `∑_b tr([tᵃ, tᵇ][tᵉ, tᵇ]) = −N tr(tᵃ tᵉ)`. -/
theorem sum_trace_comm_mul_comm (hN : 2 ≤ N) (a e : Fin (N ^ 2 - 1)) :
    ∑ b, ((G.t a * G.t b - G.t b * G.t a) * (G.t e * G.t b - G.t b * G.t e)).trace =
      -(N : ℂ) * (G.t a * G.t e).trace := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsplit : ∀ b, ((G.t a * G.t b - G.t b * G.t a) * (G.t e * G.t b - G.t b * G.t e)).trace =
      (G.t a * (G.t b * G.t e * G.t b)).trace - (G.t a * (G.t b * G.t b) * G.t e).trace
        - ((G.t b * G.t b) * G.t a * G.t e).trace + ((G.t b * G.t a * G.t b) * G.t e).trace := by
    intro b
    have hc : (G.t b * (G.t a * (G.t e * G.t b))).trace =
        (G.t b * (G.t b * (G.t a * G.t e))).trace := by
      rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm]; simp only [mul_assoc]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc, hc]
    ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ b, (G.t a * (G.t b * G.t e * G.t b)).trace =
      (G.t a * ∑ b, G.t b * G.t e * G.t b).trace := by
    rw [Finset.mul_sum, Matrix.trace_sum]
  have e2 : ∑ b, (G.t a * (G.t b * G.t b) * G.t e).trace =
      (G.t a * (∑ b, G.t b * G.t b) * G.t e).trace := by
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  have e3 : ∑ b, ((G.t b * G.t b) * G.t a * G.t e).trace =
      ((∑ b, G.t b * G.t b) * G.t a * G.t e).trace := by
    rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  have e4 : ∑ b, ((G.t b * G.t a * G.t b) * G.t e).trace =
      ((∑ b, G.t b * G.t a * G.t b) * G.t e).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
  rw [e1, e2, e3, e4, G.sum_mul_mul hN1, G.sum_mul_mul hN1, G.casimir_fundamental hN,
    G.traceless, G.traceless]
  simp only [zero_smul, zero_sub, smul_neg, mul_neg, neg_mul, Matrix.trace_neg, mul_smul_comm,
    smul_mul_assoc, Matrix.trace_smul, mul_one, one_mul, smul_eq_mul, colorCF]
  push_cast
  field_simp
  ring

/-- **[F1.C9]** Adjoint Casimir: `∑_{b,c} f^{abc} f^{ebc} = C_A δ^{ae}`. -/
theorem casimir_adjoint (hN : 2 ≤ N) (a e : Fin (N ^ 2 - 1)) :
    ∑ b, ∑ c, G.structConst a b c * G.structConst e b c =
      if a = e then ((colorCA N : ℚ) : ℂ) else 0 := by
  have hN1 : 1 ≤ N := by omega
  have hcomm : ∀ x y, (G.t x * G.t y - G.t y * G.t x).trace = 0 := by
    intro x y; rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hb : ∀ b, ∑ c, G.structConst a b c * G.structConst e b c =
      -2 * ((G.t a * G.t b - G.t b * G.t a) * (G.t e * G.t b - G.t b * G.t e)).trace := by
    intro b
    have h := G.sum_trace_mul_trace hN1 (G.t a * G.t b - G.t b * G.t a)
      (G.t e * G.t b - G.t b * G.t e)
    rw [hcomm, hcomm, zero_mul, zero_div, sub_zero] at h
    have hsc : ∀ c, G.structConst a b c * G.structConst e b c =
        -4 * (((G.t a * G.t b - G.t b * G.t a) * G.t c).trace *
          (G.t c * (G.t e * G.t b - G.t b * G.t e)).trace) := by
      intro c
      simp only [structConst]
      rw [Matrix.trace_mul_comm (G.t c)]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [hsc, ← Finset.mul_sum, h]
    ring
  simp only [hb, ← Finset.mul_sum, G.sum_trace_comm_mul_comm hN, G.normalized, colorCA, colorTF]
  split_ifs <;> push_cast <;> ring

end SUNGenerators

/-! ### Existence of normalized generators -/

section Existence

open scoped ComplexOrder

variable (N : ℕ)

/-- **[F1.C10.aux]** The real vector space of traceless Hermitian `N × N` matrices. -/
def tracelessHerm : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | Xᴴ = X ∧ X.trace = 0}
  add_mem' {X Y} hX hY := ⟨by rw [conjTranspose_add, hX.1, hY.1], by rw [trace_add, hX.2, hY.2,
    add_zero]⟩
  zero_mem' := ⟨conjTranspose_zero, trace_zero _ _⟩
  smul_mem' c X hX := ⟨by rw [conjTranspose_smul, star_trivial, hX.1], by
    rw [trace_smul, hX.2, smul_zero]⟩

variable {N}

/-- **[F1.C10.aux]** The trace of a product of Hermitian matrices is real. -/
theorem trace_mul_im_eq_zero {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (X * Y).trace.im = 0 := by
  have h : star (X * Y).trace = (X * Y).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hX, hY, trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h

/-- **[F1.C10.aux]** For Hermitian `X, Y`, `tr(XY) = Re tr(XY)`. -/
theorem trace_mul_eq_re {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (X * Y).trace = ((X * Y).trace.re : ℂ) :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero hX hY])

/-- **[F1.C10.aux]** The real trace form `B(X, Y) = Re tr(XY)` on traceless Hermitian matrices. -/
noncomputable def traceForm : LinearMap.BilinForm ℝ (tracelessHerm N) :=
  LinearMap.mk₂ ℝ (fun X Y => ((X : Matrix (Fin N) (Fin N) ℂ) * Y).trace.re)
    (fun X X' Y => by simp [add_mul])
    (fun c X Y => by simp)
    (fun X Y Y' => by simp [mul_add])
    (fun c X Y => by simp)

/-- **[F1.C10.aux]** The trace form is positive definite. -/
theorem traceForm_pos {X : tracelessHerm N} (hX : X ≠ 0) : 0 < traceForm X X := by
  have hH : (X : Matrix (Fin N) (Fin N) ℂ)ᴴ = X := X.2.1
  have hnn : 0 ≤ ((X : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace :=
    (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hne : ((X : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace ≠ 0 := by
    rw [Ne, trace_conjTranspose_mul_self_eq_zero_iff]
    exact fun h => hX (Subtype.ext h)
  rw [hH] at hnn hne
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hnn
  change 0 < ((X : Matrix (Fin N) (Fin N) ℂ) * X).trace.re
  refine lt_of_le_of_ne hre fun h => hne (Complex.ext h.symm him.symm)

/-- **[F1.C10.aux]** Normalized generators indexed by `Fin d`, `d = dim_ℝ` of the traceless
Hermitian matrices, from an orthogonal basis of the trace form. -/
theorem exists_normalized_family :
    ∃ t : Fin (Module.finrank ℝ (tracelessHerm N)) → tracelessHerm N,
      (∀ a b, ((t a : Matrix (Fin N) (Fin N) ℂ) * t b).trace =
        if a = b then (colorTF : ℂ) else 0) ∧
      Submodule.span ℝ (Set.range t) = ⊤ := by
  have hsymm : LinearMap.IsSymm (traceForm (N := N)) :=
    ⟨fun X Y => by
      simp only [traceForm, LinearMap.mk₂_apply, RingHom.id_apply]
      rw [trace_mul_comm]⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hpos : ∀ i, 0 < traceForm (v i) (v i) := fun i => traceForm_pos (v.ne_zero i)
  let s : Fin _ → ℝ := fun i => 1 / √(2 * traceForm (v i) (v i))
  have hs : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]; have := hpos i; positivity
  refine ⟨fun i => s i • v i, fun a b => ?_, ?_⟩
  · simp only [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, trace_smul, smul_smul]
    rw [trace_mul_eq_re (v a).2.1 (v b).2.1]
    split_ifs with hab
    · subst hab
      have hp := hpos a
      have hsq : s a * s a * traceForm (v a) (v a) = 1 / 2 := by
        simp only [s]
        rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity)]
        field_simp
      change (s a * s a) • (((traceForm (v a) (v a)) : ℝ) : ℂ) = _
      rw [Complex.real_smul, ← Complex.ofReal_mul, hsq]
      simp [colorTF]
    · have h0 : traceForm (v a) (v b) = 0 := hv hab
      change (s b * s a) • (((traceForm (v a) (v b)) : ℝ) : ℂ) = 0
      rw [h0]; simp
  · rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : v i = (s i)⁻¹ • (s i • v i) := by rw [smul_smul, inv_mul_cancel₀ (hs i), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **[F1.C10.aux]** The real dimension of the traceless Hermitian matrices is `N² − 1`. -/
theorem finrank_tracelessHerm (hN : 1 ≤ N) :
    Module.finrank ℝ (tracelessHerm N) = N ^ 2 - 1 := by
  obtain ⟨t, ht, hspan⟩ := exists_normalized_family (N := N)
  let t' : Fin (Module.finrank ℝ (tracelessHerm N)) → Matrix (Fin N) (Fin N) ℂ := fun i => t i
  have hN0 : N ≠ 0 := by omega
  have hli := withOne_linearIndependent hN0 t' (fun i => (t i).2.2) ht
  have hfin : Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) = N * N := by
    simp [Module.finrank_matrix]
  -- upper bound from linear independence
  have hle : Module.finrank ℝ (tracelessHerm N) + 1 ≤ N * N := by
    have := hli.fintype_card_le_finrank
    simpa [hfin] using this
  -- lower bound from spanning
  set S := Submodule.span ℂ (Set.range (withOne t'))
  have hS1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ S := Submodule.subset_span ⟨none, rfl⟩
  have hH : ∀ h : tracelessHerm N, (h : Matrix (Fin N) (Fin N) ℂ) ∈ S := by
    intro h
    have hh : h ∈ Submodule.span ℝ (Set.range t) := hspan ▸ Submodule.mem_top
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨some i, rfl⟩
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_of_tower_mem S c hx
  have hHerm : ∀ A : Matrix (Fin N) (Fin N) ℂ, Aᴴ = A → A ∈ S := by
    intro A hA
    have him : A.trace.im = 0 := by
      have h : star A.trace = A.trace := by rw [← trace_conjTranspose, hA]
      exact Complex.conj_eq_iff_im.1 h
    have hre : A.trace = (A.trace.re : ℂ) := Complex.ext rfl (by simp [him])
    set r := A.trace.re
    have hA0 : A - (r / N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ tracelessHerm N := by
      refine ⟨?_, ?_⟩
      · rw [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one, hA]
      · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, hre, Complex.real_smul]
        have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
        push_cast
        field_simp
        ring
    have := S.add_mem (hH ⟨_, hA0⟩) (Submodule.smul_of_tower_mem S (r / N : ℝ) hS1)
    simpa using this
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro X _
    set A := (1 / 2 : ℂ) • (X + Xᴴ)
    set B := (-Complex.I / 2) • (X - Xᴴ)
    have hA : Aᴴ = A := by
      simp only [A, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      rw [add_comm]; congr 1; simp
    have hB : Bᴴ = B := by
      simp only [B, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      rw [← neg_sub, smul_neg, ← neg_smul]
      congr 1
      simp [Complex.conj_I]
      ring
    have hX : X = A + Complex.I • B := by
      simp only [A, B, smul_smul, smul_add, smul_sub]
      have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
      rw [this]
      module
    rw [hX]
    exact S.add_mem (hHerm A hA) (S.smul_mem _ (hHerm B hB))
  have hge : N * N ≤ Module.finrank ℝ (tracelessHerm N) + 1 := by
    have h1 := finrank_range_le_card (R := ℂ) (withOne t')
    rw [Set.finrank, ← hfin] at *
    simp only [S] at htop
    rw [htop, finrank_top] at h1
    simpa using h1
  rw [sq]
  omega

end Existence

/-- **[F1.C10]** Normalized generators exist for every `N ≥ 2` (non-vacuity). -/
theorem sunGenerators_nonempty (N : ℕ) (hN : 2 ≤ N) : Nonempty (SUNGenerators N) := by
  obtain ⟨t, ht, -⟩ := exists_normalized_family (N := N)
  have hd := finrank_tracelessHerm (N := N) (by omega)
  exact ⟨{
    t := fun a => (t (Fin.cast hd.symm a) : Matrix (Fin N) (Fin N) ℂ)
    herm := fun a => (t _).2.1
    traceless := fun a => (t _).2.2
    normalized := fun a b => by
      rw [ht]
      simp only [(Fin.cast_injective hd.symm).eq_iff] }⟩

end DISFact
