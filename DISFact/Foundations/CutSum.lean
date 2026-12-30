import Mathlib

/-!
# Chapter 1 — Foundations: the sum over the cuts of a finite list of states

A system passes through finitely many states with distinct energies `E a`. The cut on the state `b`
puts that state on shell, and every other state `a` leaves the energy denominator `E b − E a`. With a
weight `w b` on the cut `b`, the sum over the cuts is

  `cutSum s E w = ∑_{b ∈ s} (∏_{a ∈ s, a ≠ b} (E b − E a))⁻¹ • w b`.

If the weight is a function of the energy only, `w b = φ (E b)`, this is the divided difference of `φ`
at the energies (Collins 2011, eqs. (12.50)–(12.53), at the level of residues; issue #378).

* The sum over the cuts vanishes for a weight that does not depend on the cut (two or more states),
  and for a polynomial weight of degree at most `n − 2` for `n` states.
* It stays bounded when states become degenerate, if `φ` is smooth: `n!⁻¹ sup ‖φ⁽ⁿ⁾‖` for `n + 1`
  states. For two states and a Hölder weight of exponent `α` it is at most `C |E₁ − E₂|^(α − 1)`.
* It is **not** bounded for a weight that tells the cuts apart. This is a hypothesis on the
  measurement, so it is always written out.

Nothing in this file refers to a process. The weights take values in any real vector space
(for example `ℂ`, or matrices).
-/

namespace DISFact.CutSum

open Finset Polynomial

variable {ι V : Type*} [DecidableEq ι]

section Algebra

variable [AddCommGroup V] [Module ℝ V]

/-- **[CS.1] Sum over the cuts** of the states in `s` with energies `E`: the cut on `b` has the
weight `w b` and one energy denominator `E b − E a` for every other state `a`. The weight may depend
on the cut in any way. -/
noncomputable def cutSum (s : Finset ι) (E : ι → ℝ) (w : ι → V) : V :=
  ∑ b ∈ s, (∏ a ∈ s.erase b, (E b - E a))⁻¹ • w b

/-- **[CS.1a]** The sum over the cuts sees only the weights and energies of the states in `s`. -/
theorem cutSum_congr {s : Finset ι} {E E' : ι → ℝ} {w w' : ι → V} (hE : ∀ b ∈ s, E b = E' b)
    (hw : ∀ b ∈ s, w b = w' b) : cutSum s E w = cutSum s E' w' := by
  refine sum_congr rfl fun b hb => ?_
  rw [hw b hb, prod_congr rfl fun a ha => by rw [hE b hb, hE a (mem_of_mem_erase ha)]]

/-- **[CS.1b]** One state: there is no denominator, the sum is the weight. -/
theorem cutSum_singleton (b : ι) (E : ι → ℝ) (w : ι → V) : cutSum {b} E w = w b := by
  simp [cutSum]

/-- **[CS.1c]** Two states: `w₁/(E₁ − E₂) + w₂/(E₂ − E₁)`. -/
theorem cutSum_pair {i j : ι} (hij : i ≠ j) (E : ι → ℝ) (w : ι → V) :
    cutSum {i, j} E w = (E i - E j)⁻¹ • w i + (E j - E i)⁻¹ • w j := by
  have h1 : ({i, j} : Finset ι).erase i = {j} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have h2 : ({i, j} : Finset ι).erase j = {i} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  rw [cutSum, sum_pair hij, h1, h2, prod_singleton, prod_singleton]

/-- **[CS.1d]** The sum over the cuts of two states is the difference quotient of the weight. -/
theorem cutSum_pair_eq {i j : ι} (hij : i ≠ j) (E : ι → ℝ) (w : ι → V) :
    cutSum {i, j} E w = (E i - E j)⁻¹ • (w i - w j) := by
  rw [cutSum_pair hij, ← neg_sub (E i) (E j), inv_neg, neg_smul, smul_sub, ← sub_eq_add_neg]

/-- **[CS.2] Divided-difference recursion.** For two further states `a`, `b` with distinct energies,
`(E a − E b) · (sum over s ∪ {a, b}) = (sum over s ∪ {a}) − (sum over s ∪ {b})`. Together with [CS.1b]
this is the recursive definition of the divided difference `w[E₁, …, E_n]`. -/
theorem smul_cutSum_insert_insert {s : Finset ι} {a b : ι} (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    {E : ι → ℝ} (hE : Set.InjOn E (insert a (insert b s) : Finset ι)) (w : ι → V) :
    (E a - E b) • cutSum (insert a (insert b s)) E w =
      cutSum (insert a s) E w - cutSum (insert b s) E w := by
  have hEab : E a - E b ≠ 0 := sub_ne_zero.mpr fun h => hab (hE (by simp) (by simp) h)
  have hEba : E b - E a ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hEab
  have habs : a ∉ insert b s := by simp [hab, ha]
  have e1 : (insert a (insert b s)).erase a = insert b s := erase_insert habs
  have e2 : (insert a (insert b s)).erase b = insert a s := by
    rw [insert_comm, erase_insert (by simp [hab.symm, hb])]
  unfold cutSum
  rw [sum_insert habs, sum_insert hb, sum_insert ha, sum_insert hb, e1, e2, erase_insert ha,
    erase_insert hb, prod_insert hb, prod_insert ha, smul_add, smul_add, smul_sum]
  have hs : ∑ c ∈ s, (E a - E b) • (∏ x ∈ (insert a (insert b s)).erase c, (E c - E x))⁻¹ • w c =
      ∑ c ∈ s, (∏ x ∈ (insert a s).erase c, (E c - E x))⁻¹ • w c -
        ∑ c ∈ s, (∏ x ∈ (insert b s).erase c, (E c - E x))⁻¹ • w c := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c hc => ?_
    have hca : a ≠ c := fun h => ha (h ▸ hc)
    have hcb : b ≠ c := fun h => hb (h ▸ hc)
    have h1 : E c - E a ≠ 0 :=
      sub_ne_zero.mpr fun h => hca (hE (by simp) (by simp [hc]) h.symm)
    have h2 : E c - E b ≠ 0 :=
      sub_ne_zero.mpr fun h => hcb (hE (by simp) (by simp [hc]) h.symm)
    rw [erase_insert_of_ne hca, erase_insert_of_ne hcb, erase_insert_of_ne hca,
      prod_insert (by simp [hab, ha]), prod_insert (fun h => hb (mem_of_mem_erase h)),
      prod_insert (fun h => ha (mem_of_mem_erase h)),
      smul_smul, ← sub_smul]
    congr 1
    simp only [mul_inv]
    field_simp
    ring
  rw [hs, smul_smul, smul_smul, mul_inv, mul_inv, mul_inv_cancel_left₀ hEab]
  have h3 : (E a - E b) * ((E b - E a)⁻¹ * (∏ x ∈ s, (E b - E x))⁻¹) =
      -(∏ x ∈ s, (E b - E x))⁻¹ := by
    rw [← neg_sub (E b) (E a), neg_mul, mul_inv_cancel_left₀ hEba]
  rw [h3, neg_smul]
  abel

/-- **[CS.3] Polynomial weight.** For `n` states with distinct energies and a real polynomial weight
of degree less than `n − 1`, the sum over the cuts is zero. From the Lagrange formula for the
coefficient of `X^(n−1)` (Mathlib `Lagrange.coeff_eq_sum`). -/
theorem cutSum_polynomial_eq_zero {s : Finset ι} {E : ι → ℝ} (hE : Set.InjOn E s) (P : ℝ[X])
    (hP : P.natDegree + 1 < #s) : cutSum s E (fun b => P.eval (E b)) = 0 := by
  have h := Lagrange.coeff_eq_sum hE (P := P)
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : P.natDegree < #s)))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h
  rw [cutSum, h]
  exact sum_congr rfl fun b _ => by rw [smul_eq_mul, div_eq_inv_mul]

/-- **[CS.3a] Polynomial weight with vector coefficients:** `w b = ∑_{j < m} (E b)^j • c j` with
`m < n`, that is degree at most `n − 2`, gives zero. The coefficients `c j` are the same on all cuts. -/
theorem cutSum_vector_polynomial_eq_zero {s : Finset ι} {E : ι → ℝ} (hE : Set.InjOn E s) {m : ℕ}
    (hm : m < #s) (c : ℕ → V) : cutSum s E (fun b => ∑ j ∈ range m, E b ^ j • c j) = 0 := by
  simp only [cutSum, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have h := cutSum_polynomial_eq_zero hE (X ^ j : ℝ[X])
    (by rw [natDegree_X_pow]; have := mem_range.mp hj; omega)
  rw [← sum_smul]
  simp only [cutSum, eval_pow, eval_X, smul_eq_mul] at h
  rw [h, zero_smul]

/-- **[CS.4] Frozen weight.** If the weight has the same value `v` on all cuts, and there are at least
two states, the sum over the cuts is zero. Here `hw` is the condition on the measurement: it does not
see which state is cut. -/
theorem cutSum_frozen_eq_zero {s : Finset ι} {E : ι → ℝ} (hE : Set.InjOn E s) (hs : 2 ≤ #s)
    {w : ι → V} {v : V} (hw : ∀ b ∈ s, w b = v) : cutSum s E w = 0 := by
  have h := cutSum_vector_polynomial_eq_zero hE (m := 1) (by omega) (fun _ => v)
  rw [← h]
  exact cutSum_congr (fun _ _ => rfl) fun b hb => by simp [hw b hb]

/-- **[CS.5] Counterexample: a weight that selects one cut.** If the weight is `v ≠ 0` on the state
`b` and zero on the others, the sum over the cuts is not zero, for any number of states. So the
hypothesis `hw` of [CS.4] cannot be dropped. -/
theorem cutSum_single_ne_zero {s : Finset ι} {E : ι → ℝ} (hE : Set.InjOn E s) {b : ι} (hb : b ∈ s)
    {v : V} (hv : v ≠ 0) : cutSum s E (Pi.single b v) ≠ 0 := by
  rw [cutSum, sum_eq_single_of_mem b hb fun c _ hc => by rw [Pi.single_eq_of_ne hc, smul_zero],
    Pi.single_eq_same]
  refine smul_ne_zero (inv_ne_zero (prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => ?_)) hv
  exact (mem_erase.mp ha).1 (hE hb (mem_erase.mp ha).2 h).symm

end Algebra

section Bounds

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **[CS.6]** Norm of the sum over the cuts of two states. -/
theorem norm_cutSum_pair {i j : ι} (hij : i ≠ j) (E : ι → ℝ) (w : ι → V) :
    ‖cutSum {i, j} E w‖ = ‖w i - w j‖ / |E i - E j| := by
  rw [cutSum_pair_eq hij, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]

/-- **[CS.6a] Two-state Hölder bound.** If the weights of the two cuts differ by at most
`C |E₁ − E₂|^α`, the sum over the cuts is at most `C |E₁ − E₂|^(α − 1)`. Each of the two terms alone
is of order `|E₁ − E₂|⁻¹`. -/
theorem norm_cutSum_pair_le {i j : ι} (hij : i ≠ j) {E : ι → ℝ} (hE : E i ≠ E j) {w : ι → V}
    {C α : ℝ} (h : ‖w i - w j‖ ≤ C * |E i - E j| ^ α) :
    ‖cutSum {i, j} E w‖ ≤ C * |E i - E j| ^ (α - 1) := by
  have h0 : 0 < |E i - E j| := abs_pos.mpr (sub_ne_zero.mpr hE)
  rw [norm_cutSum_pair hij, Real.rpow_sub_one h0.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h h0.le

/-- **[CS.6b] Two-state Hölder bound for a function of the energy**, written out. -/
theorem norm_two_states_le {φ : ℝ → V} {C α : ℝ} (h : ∀ s t, ‖φ s - φ t‖ ≤ C * |s - t| ^ α)
    {E₁ E₂ : ℝ} (hne : E₁ ≠ E₂) :
    ‖(E₁ - E₂)⁻¹ • φ E₁ + (E₂ - E₁)⁻¹ • φ E₂‖ ≤ C * |E₁ - E₂| ^ (α - 1) := by
  have := norm_cutSum_pair_le (i := (0 : Fin 2)) (j := 1) (by decide) (E := ![E₁, E₂])
    (w := fun b => φ (![E₁, E₂] b)) (C := C) (α := α) hne (h _ _)
  rw [cutSum_pair (by decide)] at this
  exact this

/-- **[CS.7] Counterexample: a weight that tells the cuts apart gives an unbounded sum.** Two states,
weights `v₁ ≠ v₂` that do not change while the energy difference `δ` goes to zero: the norm of the
sum over the cuts tends to infinity. This is the case of a measurement that vetoes one of the cuts. -/
theorem tendsto_norm_cutSum_distinguishing {v₁ v₂ : V} (hv : v₁ ≠ v₂) (E₀ : ℝ) :
    Filter.Tendsto (fun δ : ℝ => ‖cutSum univ ![E₀ + δ, E₀] ![v₁, v₂]‖)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  have h : ∀ δ : ℝ, ‖cutSum univ ![E₀ + δ, E₀] ![v₁, v₂]‖ = ‖v₁ - v₂‖ * ‖δ⁻¹‖ := fun δ => by
    rw [show (univ : Finset (Fin 2)) = {0, 1} from rfl, norm_cutSum_pair (by decide), norm_inv,
      Real.norm_eq_abs, div_eq_mul_inv]
    simp
  simp only [h]
  exact (tendsto_norm_inv_nhdsNE_zero_atTop).const_mul_atTop
    (norm_pos_iff.mpr (sub_ne_zero.mpr hv))

/-- **[CS.8a] Iterated Rolle.** If `f` has `n` derivatives `F 1, …, F n` and vanishes at `n + 1`
points of `[a, b]`, then `F n` vanishes at a point of `[a, b]`. -/
theorem exists_iterated_deriv_eq_zero {a b : ℝ} : ∀ (n : ℕ) (F : ℕ → ℝ → ℝ)
    (_ : ∀ j < n, ∀ t, HasDerivAt (F j) (F (j + 1) t) t) (z : Fin (n + 1) → ℝ) (_ : StrictMono z)
    (_ : ∀ i, z i ∈ Set.Icc a b) (_ : ∀ i, F 0 (z i) = 0), ∃ ξ ∈ Set.Icc a b, F n ξ = 0
  | 0, _, _, z, _, hab, h0 => ⟨z 0, hab 0, h0 0⟩
  | n + 1, F, hF, z, hz, hab, h0 => by
    have hR : ∀ i : Fin (n + 1), ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), F 1 c = 0 := fun i =>
      exists_hasDerivAt_eq_zero (hz i.castSucc_lt_succ)
        (fun t _ => (hF 0 (by omega) t).continuousAt.continuousWithinAt)
        ((h0 _).trans (h0 _).symm) fun t _ => hF 0 (by omega) t
    choose c hc hc0 using hR
    refine exists_iterated_deriv_eq_zero n (fun j => F (j + 1)) (fun j hj t => hF (j + 1) (by omega) t)
      c (Fin.strictMono_iff_lt_succ.mpr fun i => ?_) (fun i => ?_) hc0
    · have h1 := (hc i.castSucc).2
      have h2 := (hc i.succ).1
      rw [← Fin.succ_castSucc] at h2
      exact h1.trans h2
    · exact ⟨(hab _).1.trans (hc i).1.le, (hc i).2.le.trans (hab _).2⟩

/-- **[CS.8b] Mean value form.** For `n + 1` states with distinct energies in `[a, b]` and a real
weight `φ` with derivatives `F 1, …, F n` (`F 0 = φ`), the sum over the cuts is `F n ξ / n!` for some
`ξ ∈ [a, b]`. -/
theorem exists_cutSum_eq {s : Finset ι} {E : ι → ℝ} (hE : Set.InjOn E s) {n : ℕ} (hs : #s = n + 1)
    {a b : ℝ} (hab : ∀ i ∈ s, E i ∈ Set.Icc a b) (F : ℕ → ℝ → ℝ)
    (hF : ∀ j < n, ∀ t, HasDerivAt (F j) (F (j + 1) t) t) :
    ∃ ξ ∈ Set.Icc a b, cutSum s E (fun i => F 0 (E i)) = F n ξ / n.factorial := by
  set P := Lagrange.interpolate s E (fun i => F 0 (E i)) with hP
  have hcard : #(s.image E) = n + 1 := by rw [card_image_of_injOn hE, hs]
  let z := (s.image E).orderEmbOfFin hcard
  have hz : ∀ i, ∃ j ∈ s, E j = z i := fun i =>
    mem_image.mp ((s.image E).orderEmbOfFin_mem hcard i)
  obtain ⟨ξ, hξ, h⟩ := exists_iterated_deriv_eq_zero (a := a) (b := b) n
    (fun j t => F j t - (derivative^[j] P).eval t)
    (fun j hj t => by
      have := (hF j hj t).sub ((derivative^[j] P).hasDerivAt t)
      rwa [← Function.iterate_succ_apply' (f := ⇑derivative)] at this)
    z z.strictMono
    (fun i => by obtain ⟨j, hj, h⟩ := hz i; rw [← h]; exact hab j hj)
    (fun i => by
      obtain ⟨j, hj, h⟩ := hz i
      rw [← h, Function.iterate_zero_apply, hP, Lagrange.eval_interpolate_at_node _ hE hj, sub_self])
  refine ⟨ξ, hξ, ?_⟩
  have hd : P.degree < #s := Lagrange.degree_interpolate_lt _ hE
  have hnat : P.natDegree ≤ n := by
    rcases eq_or_ne P 0 with h0 | h0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).mpr hd
      omega
  have hc := Lagrange.coeff_eq_sum hE hd
  have hder : (derivative^[n] P).eval ξ = n.factorial * P.coeff n := by
    have hdeg : (derivative^[n] P).natDegree ≤ 0 :=
      (natDegree_iterate_derivative P n).trans (by omega)
    rw [eq_C_of_natDegree_le_zero hdeg, eval_C, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  have hsum : cutSum s E (fun i => F 0 (E i)) = P.coeff n := by
    rw [show n = #s - 1 by omega, hc, cutSum]
    refine sum_congr rfl fun i hi => ?_
    rw [Lagrange.eval_interpolate_at_node _ hE hi, smul_eq_mul, div_eq_inv_mul]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [hsum, eq_div_iff hf, sub_eq_zero.mp h, hder, mul_comm]

/-- **[CS.8] Bound for a smooth weight.** For `n + 1` states with distinct energies in `[a, b]` and a
weight `F 0` with derivatives `F 1, …, F n` and `‖F n‖ ≤ C` on `[a, b]`, the sum over the cuts is at
most `C / n!`. The bound does not depend on the energy differences, so the sum stays bounded when any
number of states become degenerate. -/
theorem norm_cutSum_le {s : Finset ι} {E : ι → ℝ} (hE : Set.InjOn E s) {n : ℕ} (hs : #s = n + 1)
    {a b : ℝ} (hab : ∀ i ∈ s, E i ∈ Set.Icc a b) (F : ℕ → ℝ → V)
    (hF : ∀ j < n, ∀ t, HasDerivAt (F j) (F (j + 1) t) t) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc a b, ‖F n t‖ ≤ C) :
    ‖cutSum s E (fun i => F 0 (E i))‖ ≤ C / n.factorial := by
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (cutSum s E (fun i => F 0 (E i)))
  obtain ⟨ξ, hξ, h⟩ := exists_cutSum_eq hE hs hab (fun j t => g (F j t))
    (fun j hj t => g.hasFDerivAt.comp_hasDerivAt t (hF j hj t))
  have hlin : g (cutSum s E (fun i => F 0 (E i))) = cutSum s E (fun i => g (F 0 (E i))) := by
    simp [cutSum]
  have hgv' : g (cutSum s E (fun i => F 0 (E i))) = ‖cutSum s E (fun i => F 0 (E i))‖ := hgv
  rw [← hgv', hlin, h]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc g (F n ξ) ≤ ‖g (F n ξ)‖ := Real.le_norm_self _
    _ ≤ ‖g‖ * ‖F n ξ‖ := g.le_opNorm _
    _ ≤ 1 * ‖F n ξ‖ := by gcongr
    _ ≤ C := by rw [one_mul]; exact hC ξ hξ

end Bounds

end DISFact.CutSum
