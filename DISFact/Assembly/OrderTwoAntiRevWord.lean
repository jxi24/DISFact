import DISFact.Assembly.UVCrossedRev
import DISFact.Assembly.LowOrderChain
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# [P4.h13.anti.v.w] Charge conjugation of a flat line in `d` dimensions

The reduction [N.U8] of a word read backwards is the image of the reduction of the word under `M ↦ -C Mᵀ C`, in every dimension `d` and also
for crossed pairs. For `d = 4 + n` the reduction is a genuine index sum in the Clifford algebra of `4 + n` dimensions, where reading backwards
is an anti-automorphism; both sides are polynomials in `d` ([R.15c.1.h92]).
-/

namespace DISFact.RevWord

open Chain DiracModel4 Polynomial

/-! ### Index sums in `4 + n` dimensions -/

section Sem

variable {J E A : Type*} [Fintype J] [DecidableEq J] [AddCommGroup E] [Module ℂ E] [Ring A] [Algebra ℂ A]

/-- **[P4.h13.anti.v.w1]** The index sum over the labels `ls`, with signs `s` and basis `b`. As [N.U9]. -/
noncomputable def semG (s : J → ℂ) (b : J → E) : List ℕ → ((ℕ → E) → A) → (ℕ → E) → A
  | [], F, x => F x
  | a :: ls, F, x => ∑ j : J, s j • semG s b ls F (Function.update x a (b j))

variable (s : J → ℂ) (b : J → E)

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w1]** Two labels can be summed in either order. -/
theorem semG_swap (a c : ℕ) (ls : List ℕ) (F : (ℕ → E) → A) (x : ℕ → E) (hac : a ≠ c) :
    semG s b (a :: c :: ls) F x = semG s b (c :: a :: ls) F x := by
  simp only [semG, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [Function.update_comm hac, mul_comm]

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w1]** The index sum does not depend on the order of the labels. -/
theorem semG_perm {ls ls' : List ℕ} (h : ls.Perm ls') : ∀ (F : (ℕ → E) → A) x, semG s b ls F x = semG s b ls' F x := by
  induction h with
  | nil => intros; rfl
  | cons a _ ih => intro F x; simp only [semG, ih]
  | swap a c ls =>
    intro F x
    by_cases hac : c = a
    · subst hac; rfl
    · exact semG_swap s b c a ls F x hac
  | trans _ _ ih1 ih2 => intro F x; rw [ih1, ih2]

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w1]** Summing a label first. -/
theorem semG_cons (a : ℕ) (ls : List ℕ) (F : (ℕ → E) → A) (x : ℕ → E) (ha : a ∉ ls) :
    semG s b (a :: ls) F x = semG s b ls (fun y => ∑ j, s j • F (Function.update y a (b j))) x := by
  induction ls generalizing x with
  | nil => rfl
  | cons c ls ih =>
    have hac : a ≠ c := fun h => ha (h ▸ List.mem_cons_self ..)
    rw [semG_swap s b a c ls F x hac]
    show ∑ ν, s ν • semG s b (a :: ls) F (Function.update x c (b ν)) = _
    simp only [semG]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← ih _ (fun h => ha (List.mem_cons_of_mem _ h))]
    rfl

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w1]** A linear map passes through the index sum. -/
theorem semG_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₗ[ℂ] B) (ls : List ℕ) (F : (ℕ → E) → A) (x : ℕ → E) :
    f (semG s b ls F x) = semG s b ls (fun y => f (F y)) x := by
  induction ls generalizing x with
  | nil => rfl
  | cons a ls ih => simp only [semG, map_sum, map_smul, ih]

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w1]** The index sum of a list sum. -/
theorem semG_sum {K : Type*} (ls : List ℕ) (ts : List K) (f : K → (ℕ → E) → A) (x : ℕ → E) :
    semG s b ls (fun y => (ts.map fun t => f t y).sum) x = (ts.map fun t => semG s b ls (f t) x).sum := by
  induction ls generalizing x with
  | nil => rfl
  | cons a ls ih =>
    simp only [semG, ih]
    clear ih
    induction ts with
    | nil => simp
    | cons t ts iht => simp only [List.map_cons, List.sum_cons, smul_add, Finset.sum_add_distrib, iht]

variable (i4 : (Fin 4 → ℂ) → E) (g : E →ₗ[ℂ] A)

/-- **[P4.h13.anti.v.w2]** The vector of an atom; `l̸_T` is not used and gets `0`. -/
def vo (x : ℕ → E) : Atom (Fin 4 → ℂ) → E
  | .vec v => i4 v
  | .idx k => x k
  | .lT => 0

/-- **[P4.h13.anti.v.w2]** The value of a word. -/
def wv (x : ℕ → E) (w : List (Atom (Fin 4 → ℂ))) : A := (w.map fun a => g (vo i4 x a)).prod

/-- **[P4.h13.anti.v.w2]** The value of a list of terms. -/
def fs (x : ℕ → E) (ts : List (FTerm (Fin 4 → ℂ))) : A := (ts.map fun t => t.1 • wv i4 g x t.2).sum

/-- **[P4.h13.anti.v.w2]** The value of a product of words. -/
theorem wv_append (x : ℕ → E) (w w' : List (Atom (Fin 4 → ℂ))) : wv i4 g x (w ++ w') = wv i4 g x w * wv i4 g x w' := by
  simp [wv]

/-- **[P4.h13.anti.v.w2]** The value of a word with a first atom. -/
theorem wv_cons (x : ℕ → E) (a : Atom (Fin 4 → ℂ)) (w : List (Atom (Fin 4 → ℂ))) :
    wv i4 g x (a :: w) = g (vo i4 x a) * wv i4 g x w := by
  simp [wv]

/-- **[P4.h13.anti.v.w2]** A label that does not occur. -/
theorem wv_update (x : ℕ → E) (a : ℕ) (v : E) (w : List (Atom (Fin 4 → ℂ))) (h : labelCount a w = 0) :
    wv i4 g (Function.update x a v) w = wv i4 g x w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have ht : t.hasLabel a = false := by
      by_contra h'
      simp only [Bool.not_eq_false] at h'
      simp [labelCount, List.countP_cons, h'] at h
    have hw : labelCount a w = 0 := by simpa [labelCount, List.countP_cons, ht] using h
    rw [wv_cons, wv_cons, ih hw]
    congr 2
    cases t with
    | idx k =>
      have : k ≠ a := by simpa [Atom.hasLabel] using ht
      simp [vo, Function.update_of_ne this]
    | vec v => rfl
    | lT => rfl

/-- **[P4.h13.anti.v.w2]** A frame around a list of terms. -/
theorem fs_frame (x : ℕ → E) (c : ℂ) (L R : List (Atom (Fin 4 → ℂ))) (ts : List (FTerm (Fin 4 → ℂ))) :
    fs i4 g x (ts.map fun t' => (c * t'.1, L ++ t'.2 ++ R)) = c • (wv i4 g x L * fs i4 g x ts * wv i4 g x R) := by
  induction ts with
  | nil => simp [fs]
  | cons t ts ih =>
    simp only [fs, List.map_cons, List.sum_cons, wv_append] at ih ⊢
    rw [ih]
    simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]

/-- **[P4.h13.anti.v.w3]** The contraction of one pair of indices. -/
def ctr (X : A) : A := ∑ j, s j • (g (b j) * X * g (b j))

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w3] One reduced pair [N.U3]** is the contraction. As [N.U4]. -/
theorem fs_cpair {D : ℂ} (h1 : ctr s b g (1 : A) = algebraMap ℂ A D)
    (h2 : ∀ Y v, ctr s b g (Y * g v) = (2 : ℂ) • (g v * Y) - ctr s b g Y * g v) (x : ℕ → E) (M : List (Atom (Fin 4 → ℂ))) :
    fs i4 g x (cpair D M) = ctr s b g (wv i4 g x M) := by
  rw [cpair, ← List.reverse_reverse M]
  generalize M.reverse = R
  rw [List.reverse_reverse]
  induction R with
  | nil => simp [cpairRev, fs, wv, h1, Algebra.algebraMap_eq_smul_one]
  | cons t R ih =>
    have hn : ∀ ts : List (FTerm (Fin 4 → ℂ)), fs i4 g x (ts.map fun t' => (-t'.1, t'.2 ++ [t])) = -(fs i4 g x ts * g (vo i4 x t)) := by
      intro ts
      induction ts with
      | nil => simp [fs]
      | cons a ts ih =>
        simp only [fs, List.map_cons, List.sum_cons, wv_append] at ih ⊢
        rw [ih]
        simp [wv, add_mul, smul_mul_assoc]
        abel
    have h3 : wv i4 g x (t :: R).reverse = wv i4 g x R.reverse * g (vo i4 x t) := by
      rw [List.reverse_cons, wv_append]; simp [wv]
    rw [h3, h2, ← ih, cpairRev]
    have h4 : fs i4 g x ((2, t :: R.reverse) :: (cpairRev D R).map fun t' => (-t'.1, t'.2 ++ [t])) =
        (2 : ℂ) • wv i4 g x (t :: R.reverse) + fs i4 g x ((cpairRev D R).map fun t' => (-t'.1, t'.2 ++ [t])) := by simp [fs]
    rw [h4, hn, wv_cons]
    abel

omit [DecidableEq J] in
/-- **[P4.h13.anti.v.w4] The reduction is the index sum** in every algebra with the contraction rules of dimension `D`. As [N.U10]. -/
theorem elimN_sem {D : ℂ} (h1 : ctr s b g (1 : A) = algebraMap ℂ A D)
    (h2 : ∀ Y v, ctr s b g (Y * g v) = (2 : ℂ) • (g v * Y) - ctr s b g Y * g v) (n : ℕ) : ∀ (t : FTerm (Fin 4 → ℂ)) (ls : List ℕ) (x : ℕ → E),
    ls.Nodup → (∀ k, labelCount k t.2 = if k ∈ ls then 2 else 0) → ls.length ≤ n →
    semG s b ls (fun y => t.1 • wv i4 g y t.2) x = fs i4 g x (elimN D n t) := by
  induction n with
  | zero =>
    intro t ls x _ _ hlen
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)]
    simp [semG, elimN, fs]
  | succ n ih =>
    intro t ls x hnd hc hlen
    cases hp : pickLabel t.2 with
    | none =>
      have hnil : ls = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro k hk
        have := hc k
        rw [pickLabel_none hp k, ite_eq_left hk] at this
        omega
      subst hnil
      simp [semG, elimN, hp, fs]
    | some a =>
      have hpos := pickLabel_pos hp
      have ha : a ∈ ls := by
        by_contra h'
        have := hc a; rw [ite_eq_right h'] at this; omega
      have hc2 : labelCount a t.2 = 2 := by rw [hc a, ite_eq_left ha]
      obtain ⟨L, M, R, hsp, hw, hL, hM, hR⟩ := splitPair_spec a hc2
      have hna : a ∉ ls.erase a := hnd.not_mem_erase
      rw [semG_perm s b (List.perm_cons_erase ha), semG_cons s b a _ _ _ hna]
      have hpt : ∀ y, ∑ j, s j • (t.1 • wv i4 g (Function.update y a (b j)) t.2) =
          ((elimTerm D a t).map fun t' => t'.1 • wv i4 g y t'.2).sum := by
        intro y
        have e : ((elimTerm D a t).map fun t' => t'.1 • wv i4 g y t'.2).sum = fs i4 g y ((cpair D M).map fun t' => (t.1 * t'.1, L ++ t'.2 ++ R)) := by
          simp only [elimTerm, hsp, fs]
        rw [e, fs_frame, fs_cpair s b i4 g h1 h2, hw]
        simp only [wv_append, wv_cons, wv_update i4 g y a _ _ hL, wv_update i4 g y a _ _ hM, wv_update i4 g y a _ _ hR, vo,
          Function.update_self, ctr]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm]
      simp only [hpt]
      rw [semG_sum]
      have e2 : fs i4 g x (elimN D (n + 1) t) = ((elimTerm D a t).map fun t' => fs i4 g x (elimN D n t')).sum := by
        simp only [elimN, hp, fs]
        generalize elimTerm D a t = l
        induction l with
        | nil => rfl
        | cons u l il => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, il]
      rw [e2]
      refine congrArg List.sum (List.map_congr_left fun t' ht' => ?_)
      simp only [elimTerm, hsp, List.mem_map] at ht'
      obtain ⟨t'', ht'', rfl⟩ := ht'
      refine ih _ _ x (hnd.erase a) ?_ ?_
      · intro k
        have hperm := cpair_perm D M t'' ht''
        have hck := hc k
        rw [hw] at hck
        simp only [labelCount, List.countP_append, List.countP_cons] at hck ⊢
        rw [hperm.countP_eq]
        by_cases hk : k = a
        · subst hk
          simp only [labelCount] at hL hM hR
          rw [hL, hM, hR, ite_eq_right hna]
        · have hk' : (Atom.idx a : Atom (Fin 4 → ℂ)).hasLabel k = false := by simp [Atom.hasLabel, Ne.symm hk]
          rw [hk'] at hck
          simp only [Bool.false_eq_true, ite_false, add_zero] at hck
          simp only [List.mem_erase_of_ne hk]
          omega
      · rw [List.length_erase_of_mem ha]; omega

end Sem

/-! ### The Clifford algebra of `4 + n` dimensions -/

section Cliff

variable (n : ℕ)

/-- **[P4.h13.anti.v.w5]** The metric of `4 + n` dimensions; the sign of the extra ones is a convention. -/
def sg : Fin 4 ⊕ Fin n → ℂ := Sum.elim η fun _ => 1

/-- **[P4.h13.anti.v.w5]** The quadratic form. -/
noncomputable def qf : QuadraticForm ℂ (Fin 4 ⊕ Fin n → ℂ) := QuadraticMap.weightedSumSquares ℂ (sg n)

/-- **[P4.h13.anti.v.w5]** A four-vector in `4 + n` dimensions. -/
def emb (v : Fin 4 → ℂ) : Fin 4 ⊕ Fin n → ℂ := Sum.elim v 0

/-- **[P4.h13.anti.v.w5]** The basis. -/
def bs (j : Fin 4 ⊕ Fin n) : Fin 4 ⊕ Fin n → ℂ := Pi.single j 1

/-- **[P4.h13.anti.v.w5]** The signs are `±1`. -/
theorem sg_sq (j : Fin 4 ⊕ Fin n) : sg n j * sg n j = 1 := by
  rcases j with μ | i
  · fin_cases μ <;> simp [sg, η]
  · simp [sg]

/-- **[P4.h13.anti.v.w5]** The Clifford relation with a basis vector. -/
theorem swap_bs (j : Fin 4 ⊕ Fin n) (v : Fin 4 ⊕ Fin n → ℂ) : CliffordAlgebra.ι (qf n) v * CliffordAlgebra.ι (qf n) (bs n j) =
    algebraMap ℂ _ (2 * (sg n j * v j)) - CliffordAlgebra.ι (qf n) (bs n j) * CliffordAlgebra.ι (qf n) v := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := qf n) v (bs n j)
  rw [eq_sub_iff_add_eq, h]
  congr 1
  simp only [QuadraticMap.polar, qf, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_sub_distrib, Pi.add_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [bs]; ring
  · intro k _ hk; simp [bs, Pi.single_apply, hk]
  · simp

/-- **[P4.h13.anti.v.w5]** The contraction rules. -/
theorem ctr_cliff : ctr (sg n) (bs n) (CliffordAlgebra.ι (qf n)) 1 = algebraMap ℂ _ (4 + n : ℂ) ∧
    ∀ Y v, ctr (sg n) (bs n) (CliffordAlgebra.ι (qf n)) (Y * CliffordAlgebra.ι (qf n) v) =
      (2 : ℂ) • (CliffordAlgebra.ι (qf n) v * Y) - ctr (sg n) (bs n) (CliffordAlgebra.ι (qf n)) Y * CliffordAlgebra.ι (qf n) v := by
  constructor
  · have h : ∀ j, sg n j • (CliffordAlgebra.ι (qf n) (bs n j) * 1 * CliffordAlgebra.ι (qf n) (bs n j)) = 1 := by
      intro j
      have e : qf n (bs n j) = sg n j := by
        simp only [qf, QuadraticMap.weightedSumSquares_apply, bs, Pi.single_apply, smul_eq_mul]
        simp
      rw [mul_one, CliffordAlgebra.ι_sq_scalar, e, Algebra.algebraMap_eq_smul_one, smul_smul, sg_sq, one_smul]
    simp only [ctr, h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, mul_one, map_add, map_natCast, map_ofNat]
    push_cast; rfl
  · intro Y v
    have hv : v = ∑ j, (sg n j * (sg n j * v j)) • bs n j := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, bs, Pi.single_apply, smul_eq_mul, ← mul_assoc, sg_sq, one_mul]
      simp
    have e : (2 : ℂ) • (CliffordAlgebra.ι (qf n) v * Y) =
        ∑ j, sg n j • ((2 * (sg n j * v j)) • (CliffordAlgebra.ι (qf n) (bs n j) * Y)) := by
      conv_lhs => rw [hv]
      rw [map_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_mul_assoc, smul_smul, smul_smul]
      congr 1; ring
    rw [e, ctr, ctr, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, swap_bs, smul_mul_assoc, ← smul_sub]
    congr 1
    rw [mul_sub, mul_sub, ← Algebra.commutes, ← mul_assoc, ← Algebra.commutes, Algebra.smul_def]
    simp only [mul_assoc]

/-- **[P4.h13.anti.v.w6]** The Clifford algebra of the `n` extra dimensions. -/
abbrev Ex : Type := CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun _ : Fin n => (1 : ℂ)))

/-- **[P4.h13.anti.v.w6]** Four-dimensional matrices with entries in the extra algebra. -/
noncomputable def up : Matrix (Fin 4) (Fin 4) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) (Ex n) := (Algebra.ofId ℂ (Ex n)).mapMatrix

/-- **[P4.h13.anti.v.w6]** The scalar matrix of an extra vector. -/
noncomputable def xt : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) (Ex n) where
  toFun u := Matrix.diagonal fun _ => CliffordAlgebra.ι _ u
  map_add' a c := by rw [map_add, Matrix.diagonal_add]
  map_smul' r a := by rw [map_smul, RingHom.id_apply, ← Matrix.diagonal_smul]; rfl

/-- **[P4.h13.anti.v.w6]** Extra scalars commute with the four-dimensional matrices. -/
theorem xt_comm (u : Fin n → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : xt n u * up n M = up n M * xt n u := by
  ext i j
  have e : xt n u = Matrix.diagonal fun _ => CliffordAlgebra.ι _ u := rfl
  rw [e, Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact (Algebra.commutes (M i j) _).symm

/-- **[P4.h13.anti.v.w6]** The Dirac matrices of `4 + n` dimensions. -/
noncomputable def gm : (Fin 4 ⊕ Fin n → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) (Ex n) :=
  (up n).toLinearMap ∘ₗ DiracModel4.γ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl +
    (LinearMap.mulLeft ℂ (up n γ5)) ∘ₗ xt n ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr

/-- **[P4.h13.anti.v.w6]** They satisfy the Clifford relation. -/
theorem gm_sq (v : Fin 4 ⊕ Fin n → ℂ) : gm n v * gm n v = algebraMap ℂ _ (qf n v) := by
  set a : Fin 4 → ℂ := v ∘ Sum.inl with ha
  set c : Fin n → ℂ := v ∘ Sum.inr with hc
  have hg : gm n v = up n (γ a) + up n γ5 * xt n c := rfl
  have h1 : γ a * γ a = algebraMap ℂ _ (DiracModel4.g a a) := by
    have h := DiracModel4.anticomm a a
    have h2 : (2 : ℂ) • (γ a * γ a) = (2 : ℂ) • algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (DiracModel4.g a a) := by
      rw [two_smul, h, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
    exact smul_right_injective _ (two_ne_zero) h2
  have h5 : γ5 * γ5 = 1 := γ5_mul_self
  have h3 : xt n c * xt n c = algebraMap ℂ _ (∑ i, c i * c i) := by
    have e : xt n c = Matrix.diagonal fun _ => CliffordAlgebra.ι _ c := rfl
    ext i j
    rw [e, Matrix.diagonal_mul_diagonal, CliffordAlgebra.ι_sq_scalar, Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    simp [QuadraticMap.weightedSumSquares_apply]
  have hq : qf n v = DiracModel4.g a a + ∑ i, c i * c i := by
    simp only [qf, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type, sg, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, one_mul]
    congr 1
    simp only [DiracModel4.g, ha, Function.comp]
    simp [Fin.sum_univ_four, η]
    ring
  rw [hg, hq, map_add, ← h3]
  have h4 : up n (γ a) * up n γ5 = -(up n γ5 * up n (γ a)) := by
    rw [← map_mul, slash_mul_γ5, map_neg, map_mul]
  calc (up n (γ a) + up n γ5 * xt n c) * (up n (γ a) + up n γ5 * xt n c)
      = up n (γ a) * up n (γ a) + up n (γ a) * up n γ5 * xt n c + up n γ5 * (xt n c * up n (γ a)) +
          up n γ5 * (xt n c * up n γ5) * xt n c := by noncomm_ring
    _ = up n (γ a * γ a) + up n (γ5 * γ5) * (xt n c * xt n c) := by
        rw [xt_comm, xt_comm, h4, map_mul, map_mul]; noncomm_ring
    _ = _ := by rw [h1, h5, map_one, one_mul, AlgHom.commutes]

/-- **[P4.h13.anti.v.w6]** The representation of the Clifford algebra. -/
noncomputable def rep : CliffordAlgebra (qf n) →ₐ[ℂ] Matrix (Fin 4) (Fin 4) (Ex n) := CliffordAlgebra.lift _ ⟨gm n, gm_sq n⟩

/-- **[P4.h13.anti.v.w6]** A four-vector. -/
theorem rep_emb (v : Fin 4 → ℂ) : rep n (CliffordAlgebra.ι (qf n) (emb n v)) = up n (γ v) := by
  rw [rep, CliffordAlgebra.lift_ι_apply]
  change up n (γ v) + up n γ5 * xt n 0 = _
  rw [map_zero, mul_zero, add_zero]

/-- **[P4.h13.anti.v.w6]** No information is lost. -/
theorem up_injective : Function.Injective (up n) := by
  intro A B h
  ext i j
  have h1 := congrFun (congrFun h i) j
  exact (algebraMap ℂ (Ex n)).injective h1

end Cliff


/-! ### Signs of slashed vectors -/

/-- **[P4.h13.anti.v.w7]** `NegW s w w'`: `w'` is `w` with some slashed vectors replaced by their opposites, `s` the product of the signs. -/
inductive NegW : ℂ → List (Atom (Fin 4 → ℂ)) → List (Atom (Fin 4 → ℂ)) → Prop
  | nil : NegW 1 [] []
  | keep {s w w'} (a : Atom (Fin 4 → ℂ)) : NegW s w w' → NegW s (a :: w) (a :: w')
  | neg {s w w'} (v : Fin 4 → ℂ) : NegW s w w' → NegW (-s) (.vec v :: w) (.vec ((-1 : ℂ) • v) :: w')

namespace NegW

variable {s s' : ℂ} {w w' u u' : List (Atom (Fin 4 → ℂ))}

/-- **[P4.h13.anti.v.w7]** The sign squares to one. -/
theorem sq (h : NegW s w w') : s * s = 1 := by
  induction h with
  | nil => simp
  | keep _ _ ih => exact ih
  | neg _ _ ih => rw [neg_mul_neg, ih]

/-- **[P4.h13.anti.v.w7]** Joined words. -/
theorem append (h : NegW s w w') (h' : NegW s' u u') : NegW (s * s') (w ++ u) (w' ++ u') := by
  induction h with
  | nil => simpa using h'
  | keep a _ ih => exact ih.keep a
  | neg v _ ih => rw [neg_mul]; exact ih.neg v

/-- **[P4.h13.anti.v.w7]** Counts of atoms other than slashed vectors, and the list of labels, agree. -/
theorem data (h : NegW s w w') : w'.length = w.length ∧ (∀ k, labelCount k w' = labelCount k w) ∧ ltCount w' = ltCount w ∧
    w'.filterMap Atom.label? = w.filterMap Atom.label? := by
  induction h with
  | nil => exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
  | keep a _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by simp [h1], fun k => ?_, ?_, ?_⟩
    · have := h2 k; simp only [labelCount, List.countP_cons] at this ⊢; rw [this]
    · simp only [ltCount, List.countP_cons] at h3 ⊢; rw [h3]
    · simp only [List.filterMap_cons, h4]
  | neg v _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by simp [h1], fun k => ?_, ?_, ?_⟩
    · have := h2 k; simp only [labelCount, List.countP_cons] at this ⊢; rw [this]; rfl
    · simp only [ltCount, List.countP_cons] at h3 ⊢; rw [h3]; rfl
    · simp only [List.filterMap_cons, h4]; rfl

/-- **[P4.h13.anti.v.w7]** The two `l̸_T` split both words in the same way. -/
theorem split (h : NegW s w w') : ∀ {L M : List (Atom (Fin 4 → ℂ))}, w = L ++ .lT :: M →
    ∃ s1 s2 L' M', w' = L' ++ .lT :: M' ∧ NegW s1 L L' ∧ NegW s2 M M' ∧ s = s1 * s2 := by
  induction h with
  | nil => intro L M h; simp at h
  | keep a h1 ih =>
    intro L M h
    cases L with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨1, _, [], _, rfl, .nil, h1, (one_mul _).symm⟩
    | cons b L =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨s1, s2, L', M', rfl, k1, k2, rfl⟩ := ih h
      exact ⟨s1, s2, _ :: L', M', rfl, k1.keep _, k2, rfl⟩
  | neg v h1 ih =>
    intro L M h
    cases L with
    | nil => simp at h
    | cons b L =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨s1, s2, L', M', rfl, k1, k2, rfl⟩ := ih h
      exact ⟨-s1, s2, _ :: L', M', rfl, k1.neg _, k2, by ring⟩

/-- **[P4.h13.anti.v.w7]** The value changes by the sign. -/
theorem wv_eq {n : ℕ} (h : NegW s w w') (x : ℕ → Fin 4 ⊕ Fin n → ℂ) :
    wv (emb n) (CliffordAlgebra.ι (qf n)) x w' = s • wv (emb n) (CliffordAlgebra.ι (qf n)) x w := by
  induction h with
  | nil => simp
  | keep a _ ih => rw [wv_cons, wv_cons, ih, mul_smul_comm]
  | neg v _ ih =>
    rw [wv_cons, wv_cons, ih, mul_smul_comm]
    have e : vo (emb n) x (.vec ((-1 : ℂ) • v)) = -vo (emb n) x (.vec v) := by
      funext j; rcases j with j | j <;> simp [vo, emb]
    rw [e, map_neg, neg_mul, smul_neg, ← neg_smul]

end NegW

/-! ### The reduction read backwards -/

/-- **[P4.h13.anti.v.w8]** `M ↦ -C Mᵀ C`. -/
noncomputable def tau : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ := -cjM

/-- **[P4.h13.anti.v.w8]** `tau` is an anti-automorphism with `v̸ ↦ -v̸`. -/
theorem tau_rules : tau 1 = 1 ∧ (∀ A B, tau (A * B) = tau B * tau A) ∧ ∀ v, tau (γ v) = -γ v := by
  refine ⟨?_, fun A B => ?_, fun v => ?_⟩
  · change -(C * (1 : Matrix (Fin 4) (Fin 4) ℂ).transpose * C) = 1
    rw [Matrix.transpose_one, mul_one, C_mul_C_eq, neg_neg]
  · change -cjM (A * B) = (-cjM B) * (-cjM A)
    rw [cjM_mul, neg_neg, neg_mul_neg]
  · change -cjM (γ v) = _
    rw [cjM_slash]

/-- **[P4.h13.anti.v.w8]** The value of a word of slashes. -/
noncomputable def wd (u : List (Atom (Fin 4 → ℂ))) : Matrix (Fin 4) (Fin 4) ℂ := (u.map fun a => γ (a.vecOf (fun _ => 0) 0)).prod

/-- **[P4.h13.anti.v.w8]** A word of slashes read backwards. -/
theorem wd_reverse (u : List (Atom (Fin 4 → ℂ))) : wd u.reverse = (-1 : ℂ) ^ u.length • tau (wd u) := by
  obtain ⟨t1, t2, t3⟩ := tau_rules
  induction u with
  | nil => simp [wd, t1]
  | cons a u ih =>
    have e1 : wd (a :: u).reverse = wd u.reverse * γ (a.vecOf (fun _ => 0) 0) := by simp [wd]
    have e2 : wd (a :: u) = γ (a.vecOf (fun _ => 0) 0) * wd u := by simp [wd]
    rw [e1, e2, ih, t2, t3, List.length_cons, pow_succ, mul_neg, smul_mul_assoc]
    simp

/-- **[P4.h13.anti.v.w8]** Every label occurs twice or not at all. -/
def PairedW (w : List (Atom (Fin 4 → ℂ))) : Prop := ∀ k, labelCount k w = 0 ∨ labelCount k w = 2

/-- **[P4.h13.anti.v.w8]** The labels of a paired word. -/
theorem PairedW.labels {w : List (Atom (Fin 4 → ℂ))} (h : PairedW w) :
    ∃ ls : List ℕ, ls.Nodup ∧ (∀ k, labelCount k w = if k ∈ ls then 2 else 0) ∧ ls.length ≤ w.length := by
  have hm : ∀ k (w : List (Atom (Fin 4 → ℂ))), k ∈ w.filterMap Atom.label? ↔ labelCount k w ≠ 0 := by
    intro k w
    constructor
    · intro hk; have := labelCount_pos_of_mem hk; omega
    · intro hk
      obtain ⟨t, ht, hl⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hk)
      exact List.mem_filterMap.2 ⟨t, ht, by rw [(Atom.hasLabel_iff k t).1 hl]; rfl⟩
  refine ⟨(w.filterMap Atom.label?).dedup, List.nodup_dedup _, fun k => ?_,
    (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)⟩
  have hk := (List.mem_dedup (a := k) (l := w.filterMap Atom.label?)).trans (hm k w)
  rcases h k with h | h
  · rw [ite_eq_right fun x => hk.1 x h, h]
  · rw [ite_eq_left (hk.2 (by omega)), h]

/-- **[P4.h13.anti.v.w8]** The reduction keeps the parity of the number of atoms. -/
theorem elimN_parity (d : ℂ) (n : ℕ) : ∀ t : FTerm (Fin 4 → ℂ), ∀ u ∈ elimN d n t, (-1 : ℂ) ^ u.2.length = (-1) ^ t.2.length := by
  induction n with
  | zero => intro t u hu; simp only [elimN, List.mem_singleton] at hu; rw [hu]
  | succ n ih =>
    intro t u hu
    cases hp : pickLabel t.2 with
    | none => simp only [elimN, hp, List.mem_singleton] at hu; rw [hu]
    | some a =>
      simp only [elimN, hp, List.mem_flatMap] at hu
      obtain ⟨t', ht', hu⟩ := hu
      rw [ih t' u hu]
      unfold elimTerm at ht'
      cases hs : splitPair a t.2 with
      | none => rw [hs] at ht'; simp only [List.mem_singleton] at ht'; rw [ht']
      | some x =>
        obtain ⟨L, M, R⟩ := x
        rw [hs] at ht'
        simp only [List.mem_map] at ht'
        obtain ⟨z, hz, rfl⟩ := ht'
        have hw : t.2 = L ++ Atom.idx a :: (M ++ Atom.idx a :: R) := by
          unfold splitPair at hs
          cases h1 : splitAux a t.2 with
          | none => rw [h1] at hs; simp at hs
          | some y =>
            obtain ⟨L', S⟩ := y
            rw [h1] at hs
            simp only [Option.map_eq_some_iff] at hs
            obtain ⟨⟨M', R'⟩, h2, he⟩ := hs
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            rw [(splitAux_spec a h1).1, (splitAux_spec a h2).1]
        rw [hw]
        simp only [List.length_append, List.length_cons, (cpair_perm d M z hz).length_eq]
        rw [show L.length + (M.length + (R.length + 1) + 1) = L.length + M.length + R.length + 2 by ring, pow_add _ _ 2]
        norm_num

/-- **[P4.h13.anti.v.w9]** The value of a list of words of slashes. -/
noncomputable def fv (ts : List (FTerm (Fin 4 → ℂ))) : Matrix (Fin 4) (Fin 4) ℂ := (ts.map fun t => t.1 • wd t.2).sum

/-- **[P4.h13.anti.v.w9]** In `4 + n` dimensions the reduced words represent the index sum. -/
theorem rep_fs (n : ℕ) (ts : List (FTerm (Fin 4 → ℂ))) (h : ∀ t ∈ ts, labelFree t.2 = true) :
    rep n (fs (emb n) (CliffordAlgebra.ι (qf n)) 0 ts) = up n (fv ts) ∧
    rep n (CliffordAlgebra.reverse (fs (emb n) (CliffordAlgebra.ι (qf n)) 0 ts)) = up n ((ts.map fun t => t.1 • wd t.2.reverse).sum) := by
  have hw : ∀ w : List (Atom (Fin 4 → ℂ)), labelFree w = true → rep n (wv (emb n) (CliffordAlgebra.ι (qf n)) 0 w) = up n (wd w) := by
    intro w
    induction w with
    | nil => intro _; simp [wv, wd]
    | cons a w ih =>
      intro hf
      simp only [labelFree, List.all_cons, Bool.and_eq_true] at hf
      have e2 : wd (a :: w) = γ (a.vecOf (fun _ => 0) 0) * wd w := by simp [wd]
      rw [wv_cons, map_mul, ih hf.2, e2, map_mul]
      cases a with
      | vec v => rw [vo, rep_emb]; rfl
      | idx k => simp at hf
      | lT => simp at hf
  have hr : ∀ w : List (Atom (Fin 4 → ℂ)), CliffordAlgebra.reverse (wv (emb n) (CliffordAlgebra.ι (qf n)) 0 w) =
      wv (emb n) (CliffordAlgebra.ι (qf n)) 0 w.reverse := by
    intro w
    induction w with
    | nil => simp [wv]
    | cons a w ih => rw [wv_cons, CliffordAlgebra.reverse.map_mul, ih, CliffordAlgebra.reverse_ι, List.reverse_cons, wv_append]; simp [wv]
  have hf : ∀ w : List (Atom (Fin 4 → ℂ)), labelFree w = true → labelFree w.reverse = true := by
    intro w h; simpa [labelFree] using h
  induction ts with
  | nil => simp [fs, fv]
  | cons t ts ih =>
    obtain ⟨i1, i2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    simp only [fs, fv, List.map_cons, List.sum_cons, map_add, map_smul] at i1 i2 ⊢
    rw [i1, i2, hw _ ht, hr, hw _ (hf _ ht)]
    exact ⟨rfl, rfl⟩

/-- **[P4.h13.anti.v.w9]** Two reductions that agree in all dimensions `4 + n` agree for every `d`. -/
theorem eq_of_nat (m : ℕ) (c c' : ℂ) (w w' : List (Atom (Fin 4 → ℂ)))
    (h : ∀ n : ℕ, fv (elimN (4 + n : ℂ) m (c', w')) = tau (fv (elimN (4 + n : ℂ) m (c, w)))) (d : ℂ) :
    fv (elimN d m (c', w')) = tau (fv (elimN d m (c, w))) := by
  have key : ∀ (W : List (PTerm (Fin 4 → ℂ))) (i j : Fin 4), ∃ P : ℂ[X], ∀ d, (fv (W.map (PTerm.eval d))) i j = P.eval d := by
    intro W i j
    induction W with
    | nil => exact ⟨0, fun d => by simp [fv]⟩
    | cons t W ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨t.1 * Polynomial.C (wd t.2 i j) + P, fun d => ?_⟩
      rw [eval_add, eval_mul, eval_C, ← hP]
      simp [fv, PTerm.eval, Matrix.add_apply]
  have keyT : ∀ (W : List (PTerm (Fin 4 → ℂ))) (i j : Fin 4), ∃ P : ℂ[X], ∀ d, (tau (fv (W.map (PTerm.eval d)))) i j = P.eval d := by
    intro W i j
    induction W with
    | nil => exact ⟨0, fun d => by simp [fv]⟩
    | cons t W ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨t.1 * Polynomial.C (tau (wd t.2) i j) + P, fun d => ?_⟩
      rw [eval_add, eval_mul, eval_C, ← hP]
      simp [fv, PTerm.eval, Matrix.add_apply]
  ext i j
  obtain ⟨P, hP⟩ := key (elimNP m ((Polynomial.C c', w') : PTerm _)) i j
  obtain ⟨R, hR⟩ := keyT (elimNP m ((Polynomial.C c, w) : PTerm _)) i j
  have hPR : P = R := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := Set.range fun n : ℕ => (4 + n : ℂ)) ?_ ?_)
    · rintro _ ⟨n, rfl⟩
      have h1 := congrFun (congrFun (h n) i) j
      rw [elimN_const, elimN_const, hP, hR] at h1
      exact h1
    · refine Set.infinite_range_of_injective fun a b hab => ?_
      simpa using hab
  rw [elimN_const, elimN_const, hP, hR, hPR]

/-- **[P4.h13.anti.v.w10] The reduction of a word read backwards**, in every dimension and for crossed pairs. -/
theorem elim_rev {s : ℂ} {w w' : List (Atom (Fin 4 → ℂ))} (hN : NegW s w w') (hp : PairedW w) (h0 : ltCount w = 0) (d c : ℂ) :
    fv (elimN d w.length (s * (-1) ^ w.length * c, w'.reverse)) = tau (fv (elimN d w.length (c, w))) := by
  obtain ⟨ls, l1, l2, l3⟩ := hp.labels
  obtain ⟨d1, d2, d3, -⟩ := hN.data
  have l2' : ∀ k, labelCount k w'.reverse = if k ∈ ls then 2 else 0 := fun k => by
    rw [← l2 k, ← d2 k, labelCount, labelCount, List.countP_reverse]
  have h0' : ltCount w'.reverse = 0 := by rw [← h0, ← d3, ltCount, ltCount, List.countP_reverse]
  refine eq_of_nat _ _ _ _ _ (fun n => up_injective n ?_) d
  set D : ℂ := 4 + n with hD
  obtain ⟨r1, r2⟩ := ctr_cliff n
  have f1 := elimN_labelFree_of_paired D w.length (c, w) ls l1 l3 h0 l2
  have f2 := elimN_labelFree_of_paired D w.length (s * (-1) ^ w.length * c, w'.reverse) ls l1 l3 h0' l2'
  have g1 := elimN_sem (sg n) (bs n) (emb n) (CliffordAlgebra.ι (qf n)) r1 r2 w.length (c, w) ls 0 l1 l2 l3
  have g2 := elimN_sem (sg n) (bs n) (emb n) (CliffordAlgebra.ι (qf n)) r1 r2 w.length (s * (-1) ^ w.length * c, w'.reverse) ls 0 l1 l2' l3
  have hr : ∀ (y : ℕ → Fin 4 ⊕ Fin n → ℂ) (w : List (Atom (Fin 4 → ℂ))), CliffordAlgebra.reverse (wv (emb n) (CliffordAlgebra.ι (qf n)) y w) =
      wv (emb n) (CliffordAlgebra.ι (qf n)) y w.reverse := by
    intro y w
    induction w with
    | nil => simp [wv]
    | cons a w ih => rw [wv_cons, CliffordAlgebra.reverse.map_mul, ih, CliffordAlgebra.reverse_ι, List.reverse_cons, wv_append]; simp [wv]
  have g3 : fs (emb n) (CliffordAlgebra.ι (qf n)) 0 (elimN D w.length (s * (-1) ^ w.length * c, w'.reverse)) =
      (-1 : ℂ) ^ w.length • CliffordAlgebra.reverse (fs (emb n) (CliffordAlgebra.ι (qf n)) 0 (elimN D w.length (c, w))) := by
    rw [← g1, ← g2, semG_map]
    refine Eq.trans ?_ (semG_map (sg n) (bs n) (((-1 : ℂ) ^ w.length) • (LinearMap.id : CliffordAlgebra (qf n) →ₗ[ℂ] _)) ls _ 0).symm
    refine congrArg (fun F => semG (sg n) (bs n) ls F 0) (funext fun y => ?_)
    dsimp only
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← hr, hN.wv_eq, map_smul, map_smul, smul_smul, smul_smul]
    congr 1
    linear_combination ((-1 : ℂ) ^ w.length * c) * hN.sq
  rw [← (rep_fs n _ f2).1, g3, map_smul, (rep_fs n _ f1).2, ← map_smul]
  congr 1
  rw [fv, map_list_sum, List.map_map, List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [Function.comp, map_smul]
  rw [wd_reverse, elimN_parity D _ _ u hu, smul_comm u.1, smul_smul, ← mul_pow]
  norm_num

end DISFact.RevWord
