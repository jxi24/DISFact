import DISFact.DimReg.SplitHardLoop
import DISFact.DimReg.SplitUVTerms

/-!
# Chapter 2 — Massive propagator products with arbitrary powers are good (P0.G2 helpers)

Helpers for [P0.G2] / [P0.G2a] (`OpenTasks.lean`, issue #44). Route
(`NOTES/plan-dimreg-open-tasks.md` §T2):

* polynomial numerators: the span `polyNum r` of the monomials `∏ₗ⟨eₗ, v⟩ · ρ^{2k}` is closed under
  multiplication by `ρ² + ‖v + x‖² + m`;
* a polynomial numerator times `∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` with `μᵢ ∈ lowerSlit`, `Re bᵢ > 0`
  is good, monomial by monomial from [P0.Ha] `splitGood_hardLoop`;
* any powers: `Bᵢ^{−bᵢ} = Bᵢ^{Nᵢ} Bᵢ^{−(bᵢ+Nᵢ)}` with `Re(bᵢ + Nᵢ) > 0`;
* translation and rescaling by `c > 0` give a constant times a product with shifted momenta and
  masses `μᵢ / c²`.
-/

namespace DISFact.DR

open Complex

variable {r : ℕ}

/-- **[P0.G2.h1]** `linProd` of `Fin.cons x e` splits off the factor `⟨x, v⟩`. -/
theorem linProd_cons {K : ℕ} (x : EuclideanSpace ℝ (Fin r))
    (e : Fin K → EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin r)) :
    linProd (Fin.cons x e : Fin (K + 1) → EuclideanSpace ℝ (Fin r)) v =
      ((inner ℝ x v : ℝ) : ℂ) * linProd e v := by
  simp [linProd, Fin.prod_univ_succ]

/-- **[P0.G2.h2]** `‖v‖² = Σⱼ ⟨εⱼ, v⟩²` in the standard basis. -/
theorem norm_sq_eq_sum_basisFun (v : EuclideanSpace ℝ (Fin r)) :
    ‖v‖ ^ 2 = ∑ j, inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ j) v *
      inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ j) v := by
  rw [← real_inner_self_eq_norm_sq,
    ← (EuclideanSpace.basisFun (Fin r) ℝ).sum_inner_mul_inner v v]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]

/-- **[P0.G2.h3] Polynomial numerators:** the span of the monomials `∏ₗ⟨eₗ, v⟩ · ρ^{2k}`. -/
noncomputable def polyNum (r : ℕ) : Submodule ℂ (DRIntegrand r) :=
  Submodule.span ℂ {m | ∃ (K : ℕ) (e : Fin K → EuclideanSpace ℝ (Fin r)) (k : ℕ),
    m = fun v (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ (2 * k)}

/-- **[P0.G2.h4]** Monomials are polynomial numerators. -/
theorem monomial_mem_polyNum {K : ℕ} (e : Fin K → EuclideanSpace ℝ (Fin r)) (k : ℕ) :
    (fun v (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ (2 * k)) ∈ polyNum r :=
  Submodule.subset_span ⟨K, e, k, rfl⟩

/-- **[P0.G2.h5]** `1` is a polynomial numerator. -/
theorem one_mem_polyNum : (fun _ _ => (1 : ℂ)) ∈ polyNum r := by
  have h := monomial_mem_polyNum (r := r) (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin r)) 0
  convert h using 2 with v ρ
  simp [linProd]

/-- **[P0.G2.h6]** Polynomial numerators are closed under multiplication by
`ρ² + ‖v + x‖² + m`. -/
theorem mul_mem_polyNum {P : DRIntegrand r} (hP : P ∈ polyNum r) (x : EuclideanSpace ℝ (Fin r))
    (m : ℂ) :
    (fun v (ρ : ℝ) => P v ρ * ((ρ : ℂ) ^ 2 + (((‖v + x‖ ^ 2 : ℝ) : ℂ) + m))) ∈ polyNum r := by
  set B : DRIntegrand r := fun v ρ => (ρ : ℂ) ^ 2 + (((‖v + x‖ ^ 2 : ℝ) : ℂ) + m)
  change P * B ∈ polyNum r
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨K, e, k, rfl⟩ := hf
    set ε := EuclideanSpace.basisFun (Fin r) ℝ
    have key : (fun v (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ (2 * k)) * B =
        (fun v (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ (2 * (k + 1))) +
        (∑ j, fun v (ρ : ℝ) =>
          linProd (Fin.cons (ε j) (Fin.cons (ε j) e) : Fin (K + 1 + 1) → _) v *
            (ρ : ℂ) ^ (2 * k)) +
        (2 : ℂ) • (fun v (ρ : ℝ) =>
          linProd (Fin.cons x e : Fin (K + 1) → _) v * (ρ : ℂ) ^ (2 * k)) +
        (((‖x‖ ^ 2 : ℝ) : ℂ) + m) • (fun v (ρ : ℝ) => linProd e v * (ρ : ℂ) ^ (2 * k)) := by
      funext v ρ
      simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        linProd_cons, B]
      have hs : ∑ j, ((inner ℝ (ε j) v : ℝ) : ℂ) * (((inner ℝ (ε j) v : ℝ) : ℂ) * linProd e v) *
          (ρ : ℂ) ^ (2 * k) = linProd e v * (ρ : ℂ) ^ (2 * k) * (((‖v‖ ^ 2 : ℝ)) : ℂ) := by
        rw [norm_sq_eq_sum_basisFun, ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hs, norm_add_sq_real v x, real_inner_comm x v]
      push_cast
      ring
    rw [key]
    exact add_mem (add_mem (add_mem (monomial_mem_polyNum _ _)
      (Submodule.sum_mem _ fun j _ => monomial_mem_polyNum _ _))
      (Submodule.smul_mem _ _ (monomial_mem_polyNum _ _)))
      (Submodule.smul_mem _ _ (monomial_mem_polyNum _ _))
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [add_mul]; exact add_mem hf hg
  | smul a f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hf

/-- **[P0.G2.h7]** Polynomial numerators are closed under multiplication by
`(ρ² + ‖v + x‖² + m)^N`. -/
theorem pow_mul_mem_polyNum {Q : DRIntegrand r} (hQ : Q ∈ polyNum r)
    (x : EuclideanSpace ℝ (Fin r)) (m : ℂ) (N : ℕ) :
    (fun v (ρ : ℝ) => Q v ρ * ((ρ : ℂ) ^ 2 + (((‖v + x‖ ^ 2 : ℝ) : ℂ) + m)) ^ N) ∈
      polyNum r := by
  induction N with
  | zero => simpa using hQ
  | succ N ih =>
    have e : (fun v (ρ : ℝ) => Q v ρ * ((ρ : ℂ) ^ 2 + (((‖v + x‖ ^ 2 : ℝ) : ℂ) + m)) ^ (N + 1)) =
        fun v (ρ : ℝ) => (Q v ρ * ((ρ : ℂ) ^ 2 + (((‖v + x‖ ^ 2 : ℝ) : ℂ) + m)) ^ N) *
          ((ρ : ℂ) ^ 2 + (((‖v + x‖ ^ 2 : ℝ) : ℂ) + m)) := by
      funext v ρ; ring
    rw [e]
    exact mul_mem_polyNum ih x m

/-- **[P0.G2.h8]** `∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{Nᵢ}` is a polynomial numerator. -/
theorem prod_pow_mem_polyNum {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) (μ : Fin n → ℂ)
    (N : Fin n → ℕ) :
    (fun v (ρ : ℝ) => ∏ i, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ N i) ∈
      polyNum r := by
  classical
  suffices h : ∀ s : Finset (Fin n), (fun v (ρ : ℝ) =>
      ∏ i ∈ s, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ N i) ∈ polyNum r from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_polyNum
  | insert j s hj ih =>
    have e : (fun v (ρ : ℝ) =>
        ∏ i ∈ insert j s, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ N i) =
        fun v (ρ : ℝ) =>
          (∏ i ∈ s, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ N i) *
            ((ρ : ℂ) ^ 2 + (((‖v + p j‖ ^ 2 : ℝ) : ℂ) + μ j)) ^ N j := by
      funext v ρ; rw [Finset.prod_insert hj, mul_comm]
    rw [e]
    exact pow_mul_mem_polyNum ih (p j) (μ j) (N j)

/-- **[P0.G2.h9]** For `r ≥ 1`, `μᵢ ∈ lowerSlit` and `Re bᵢ > 0`, a polynomial numerator times
`∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` is good: each monomial gives a [P0.Ha] hard-loop integrand. -/
theorem splitGood_polyNum_mul {n : ℕ} (hr : 1 ≤ r) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {P : DRIntegrand r} (hP : P ∈ polyNum r) :
    SplitGood r (fun v ρ => P v ρ * ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)) := by
  set D : DRIntegrand r := fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)
  have hle : polyNum r ≤ (goodSubmodule r).comap (LinearMap.mulRight ℂ D) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨K, e, k, rfl⟩
    change SplitGood r (_ * D)
    have h := splitGood_hardLoop hr ((2 * k : ℕ) : ℂ) p hμ hb e
    convert h using 1
    funext v ρ
    simp only [Pi.mul_apply, D, hardLoopIntegrand, radialProductC, cpow_natCast]
    ring
  exact hle hP

/-- **[P0.G2.h10]** For `r ≥ 1` and `μᵢ ∈ lowerSlit`, `∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` is good for
all powers `bᵢ ∈ ℂ`: `Bᵢ^{−bᵢ} = Bᵢ^{Nᵢ} Bᵢ^{−(bᵢ+Nᵢ)}` with `Nᵢ = ⌈‖bᵢ‖⌉ + 1`. -/
theorem splitGood_massiveDen {n : ℕ} (hr : 1 ≤ r) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (b : Fin (n + 1) → ℂ) :
    SplitGood r (fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)) := by
  set N : Fin (n + 1) → ℕ := fun i => ⌈‖b i‖⌉₊ + 1
  set b' : Fin (n + 1) → ℂ := fun i => b i + N i
  have hb' : ∀ i, 0 < (b' i).re := by
    intro i
    have h1 : -‖b i‖ ≤ (b i).re := by
      have := abs_re_le_norm (b i); linarith [neg_abs_le (b i).re]
    have h2 : ‖b i‖ ≤ ⌈‖b i‖⌉₊ := Nat.le_ceil _
    simp only [b', N, add_re, natCast_re]
    push_cast
    linarith
  have h := splitGood_polyNum_mul hr p hμ hb' (prod_pow_mem_polyNum (r := r) p μ N)
  convert h using 1
  funext v ρ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : (ρ : ℂ) ^ 2 + massAt p μ v i ≠ 0 := ne_zero_of_mem_lowerSlit (by
    rw [← ofReal_pow]; exact ofReal_add_mem_lowerSlit (massAt_mem_lowerSlit p hμ v i) (sq_nonneg ρ))
  simp only [massAt] at hne ⊢
  generalize (ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i) = X at hne ⊢
  rw [← cpow_natCast X (N i), ← cpow_add _ _ hne]
  congr 1
  simp only [b']
  ring

/-- **[P0.G2.h11]** For every `r` and every finite family with `μᵢ ∈ lowerSlit`,
`∏ᵢ (ρ² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}` is good (empty family: the constant `1`; `r = 0`: radial
admissibility of the profile). -/
theorem splitGood_massiveDen_fin {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin r))
    {μ : Fin m → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (b : Fin m → ℂ) :
    SplitGood r
      (fun v ρ => ∏ i, ((ρ : ℂ) ^ 2 + (((‖v + p i‖ ^ 2 : ℝ) : ℂ) + μ i)) ^ (-b i)) := by
  cases m with
  | zero => simpa using splitGood_const r 1
  | succ n =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · apply splitGood_zero_dim
      obtain ⟨A⟩ := nonempty_radialAdmissible_radialProductC 0 (massAt_mem_lowerSlit p hμ 0) b
      exact ⟨A.congr fun ρ _ => by simp [radialProductC, massAt]⟩
    · exact splitGood_massiveDen hr p hμ b

/-- **[P0.G2.h12]** A complex-mass propagator product with all masses in `lowerSlit` is good, for
all powers. -/
theorem splitGood_propagatorProductC_lowerSlit (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ lowerSlit) : SplitGood r (propagatorProductC r l) := by
  have h := splitGood_massiveDen_fin (r := r) (fun i : Fin l.length => l[i.1].1)
    (μ := fun i => l[i.1].2.1) (fun i => hl _ (List.getElem_mem _)) (fun i => l[i.1].2.2)
  convert h using 1
  funext v ρ
  simp only [propagatorProductC]
  rw [← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [propagatorIntegrandC]
  congr 1
  push_cast
  ring

/-- **[P0.G2.h13]** Dividing by a positive real keeps `lowerSlit`. -/
theorem div_ofReal_mem_lowerSlit {z : ℂ} (hz : z ∈ lowerSlit) {c : ℝ} (hc : 0 < c) :
    z / (c : ℂ) ∈ lowerSlit := by
  rcases hz with h | ⟨h1, h2⟩
  · left; rw [div_ofReal_im]; exact div_neg_of_neg_of_pos h hc
  · right; rw [div_ofReal_im, div_ofReal_re, h1]; exact ⟨zero_div _, div_pos h2 hc⟩

/-- **[P0.G2.h14] Translation and rescaling of a complex-mass product:** for `c > 0`,
`f(c(v + q), cρ)` is `∏ᵢ (c²)^{−bᵢ}` times the product with momenta `q + pᵢ/c` and masses
`μᵢ/c²`. -/
theorem translate_rescale_propagatorProductC (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ lowerSlit) {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    translate (rescale (propagatorProductC r l) c) q =
      (l.map fun t => ((c ^ 2 : ℝ) : ℂ) ^ (-t.2.2)).prod •
        propagatorProductC r
          (l.map fun t => (q + c⁻¹ • t.1, t.2.1 / ((c ^ 2 : ℝ) : ℂ), t.2.2)) := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  funext v ρ
  simp only [translate, rescale, propagatorProductC, Pi.smul_apply, smul_eq_mul, List.map_map]
  rw [← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_def, propagatorIntegrandC]
  have hsm : c • (v + q) + t.1 = c • (v + (q + c⁻¹ • t.1)) := by
    rw [smul_add, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_assoc]
  have hnorm : ‖c • (v + q) + t.1‖ ^ 2 + (c * ρ) ^ 2 =
      c ^ 2 * (‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2) := by
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hc]; ring
  rw [hnorm]
  have hX : ((‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + t.2.1 / ((c ^ 2 : ℝ) : ℂ) ∈
      lowerSlit :=
    ofReal_add_mem_lowerSlit (div_ofReal_mem_lowerSlit (hl t ht) hc2) (by positivity)
  have hsplit : ((c ^ 2 * (‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) + t.2.1 =
      ((c ^ 2 : ℝ) : ℂ) *
        (((‖v + (q + c⁻¹ • t.1)‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + t.2.1 / ((c ^ 2 : ℝ) : ℂ)) := by
    have : ((c ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc2.ne'
    rw [ofReal_mul, mul_add, mul_div_cancel₀ _ this]
  rw [hsplit, mul_cpow_of_mem_lowerSlit (by rw [ofReal_re]; exact hc2.le) (by rw [ofReal_im])
    (ofReal_ne_zero.mpr hc2.ne') hX]

/-- **[P0.G2.h15]** Translated, rescaled complex-mass products with masses in `lowerSlit` are good,
for all powers. -/
theorem splitGood_translate_rescale_propagatorProductC_lowerSlit
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ lowerSlit)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q) := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  rw [translate_rescale_propagatorProductC l hl hc q]
  refine (goodSubmodule r).smul_mem _ (splitGood_propagatorProductC_lowerSlit _ ?_)
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  exact div_ofReal_mem_lowerSlit (hl t ht) hc2

/-- **[P0.G2.h16]** Positive real squared masses lie in `lowerSlit`. -/
theorem ofReal_sq_mem_lowerSlit {M : ℝ} (hM : 0 < M) : (M : ℂ) ^ 2 ∈ lowerSlit := by
  right
  rw [← ofReal_pow, ofReal_im, ofReal_re]
  exact ⟨rfl, by positivity⟩

end DISFact.DR
