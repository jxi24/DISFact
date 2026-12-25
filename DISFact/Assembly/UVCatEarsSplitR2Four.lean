import DISFact.Assembly.UVCatEarsSplitR2
import DISFact.Graphs.BoostEquivariance

/-!
# [R.15a.3.E.h2y13i] The `l_ε²` part of the `r = 2` pipeline vanishes at `d = 4` (B67, N1c-poly)

[N.E3]/[N.E4] at word level: for a term `t` with two `l̸_ε` and labels `ℓs` (each twice), the five
terms of [N.E1] at the reference coefficient `t₁` (CDR at `d = 5`, [R.15a.3.E.h2y13a]), eliminated
at `d = 4` ([N.U10] `elimN_four`), sum to `semF ℓs (t₁ · W_L (S₄ W_M − n̸ W_M n̸̄ − n̸̄ W_M n̸ +
ê̸₁ W_M ê̸₁ + ê̸₂ W_M ê̸₂) W_R) = 0` (`S4_transverse`). This is the vanishing of `Σₛ Qₛ(4) γ(…)` in
[R.15a.3.E.h2y13d], needed to remove the `(d − 4)⁻¹` of the `r = 2` split.
-/

namespace DISFact

namespace Chain

open DiracModel4

variable {V : Type*}

/-- **[R.15a.3.E.h2y13i]** Every element of a list of naturals is at most its `foldr max 0`. -/
theorem le_foldr_max : ∀ (l : List ℕ), ∀ k ∈ l, k ≤ l.foldr max 0
  | [], k, hk => by simp at hk
  | b :: l, k, hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · exact le_max_left _ _
    · exact (le_foldr_max l k hk).trans (le_max_right _ _)

/-- **[R.15a.3.E.h2y13i]** The fresh label of [N.E1] does not occur in the word. -/
theorem labelCount_freshLabel (w : List (Atom V)) : labelCount (freshLabel w) w = 0 := by
  unfold labelCount
  rw [List.countP_eq_zero]
  intro t ht h
  rw [Atom.hasLabel_iff] at h
  subst h
  have hm : freshLabel w ∈ w.filterMap Atom.label? := List.mem_filterMap.2 ⟨_, ht, rfl⟩
  have := le_foldr_max _ _ hm
  unfold freshLabel at this
  omega

/-- **[R.15a.3.E.h2y13i]** [N.U9] is additive in the integrand. -/
theorem semF_add (ℓs : List ℕ) (F G : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (x : ℕ → Fin 4 → ℂ) : semF ℓs (fun y => F y + G y) x = semF ℓs F x + semF ℓs G x := by
  induction ℓs generalizing x with
  | nil => rfl
  | cons a ℓs ih => simp only [semF, ih, smul_add, Finset.sum_add_distrib]

/-- **[R.15a.3.E.h2y13i]** [N.U9] of a vanishing integrand is `0`. -/
theorem semF_eq_zero (ℓs : List ℕ) (F : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (x : ℕ → Fin 4 → ℂ) (hF : ∀ y, F y = 0) : semF ℓs F x = 0 := by
  induction ℓs generalizing x with
  | nil => exact hF x
  | cons a ℓs ih => simp only [semF, ih, smul_zero, Finset.sum_const_zero]

/-- **[R.15a.3.E.h2y13i] The `l_ε²` part of [N.E1] vanishes at `d = 4` (word level):** for a
term `t` whose labels are exactly `ℓs`, each twice, the `l_ε²` terms of CDR at the reference
`d = 5` (coefficient `t₁`), eliminated at `d = 4`, evaluate to `0`. -/
theorem fsum_elimN_cdrTermEps_snd_four (t : FTerm (Fin 4 → ℂ))
    {p : List (FTerm (Fin 4 → ℂ)) × List (FTerm (Fin 4 → ℂ))}
    (h : cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 5 t = some p) (ℓs : List ℕ)
    (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) (hnd : ℓs.Nodup)
    (hc : ∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0) (hlen : ℓs.length + 1 ≤ t.2.length) :
    fsum (DiracModelD.rules 4) x l (p.2.flatMap fun s => elimN 4 s.2.length s) = 0 := by
  unfold cdrTermEps at h
  split_ifs at h
  · cases h; simp [fsum]
  · cases h; simp [fsum]
  · rcases h2 : splitLT2 t.2 with _ | ⟨L, M, R⟩ <;> rw [h2] at h
    · cases h
    · cases h
      have hw := splitLT2_spec h2
      have ha0 := labelCount_freshLabel t.2
      generalize freshLabel t.2 = a at ha0 ⊢
      have haℓ : a ∉ ℓs := fun hm => by have := hc a; rw [if_pos hm] at this; omega
      have cnt : ∀ (X Y : Atom (Fin 4 → ℂ)) k, labelCount k (L ++ X :: (M ++ Y :: R)) =
          labelCount k L + labelCount k M + labelCount k R + (if X.hasLabel k then 1 else 0) +
            (if Y.hasLabel k then 1 else 0) := by
        intro X Y k
        simp only [labelCount, List.countP_append, List.countP_cons]
        split_ifs <;> omega
      have hLMR : ∀ k, labelCount k L + labelCount k M + labelCount k R =
          if k ∈ ℓs then 2 else 0 := fun k => by
        have := hc k
        rw [hw, cnt] at this
        simpa [Atom.hasLabel] using this
      have hLa : labelCount a L = 0 := by have := hLMR a; rw [if_neg haℓ] at this; omega
      have hMa : labelCount a M = 0 := by have := hLMR a; rw [if_neg haℓ] at this; omega
      have hRa : labelCount a R = 0 := by have := hLMR a; rw [if_neg haℓ] at this; omega
      have hlenw : (L ++ Atom.lT :: (M ++ Atom.lT :: R)).length = t.2.length := by rw [← hw]
      have hvec : ∀ (u v : Fin 4 → ℂ) (c : ℂ),
          fsum (DiracModelD.rules 4) x l
            (elimN 4 (L ++ Atom.vec u :: (M ++ Atom.vec v :: R)).length
              (c, L ++ Atom.vec u :: (M ++ Atom.vec v :: R))) =
            semF ℓs (fun y => c • wordEnv (DiracModelD.rules 4) y l
              (L ++ Atom.vec u :: (M ++ Atom.vec v :: R))) x := fun u v c => by
        refine (elimN_four _ _ ℓs x l hnd (fun k => ?_) ?_).symm
        · rw [cnt]; simpa [Atom.hasLabel] using hLMR k
        · simp only [List.length_append, List.length_cons] at hlenw ⊢; omega
      have hidx : ∀ c : ℂ,
          fsum (DiracModelD.rules 4) x l
            (elimN 4 (L ++ Atom.idx a :: (M ++ Atom.idx a :: R)).length
              (c, L ++ Atom.idx a :: (M ++ Atom.idx a :: R))) =
            semF (a :: ℓs) (fun y => c • wordEnv (DiracModelD.rules 4) y l
              (L ++ Atom.idx a :: (M ++ Atom.idx a :: R))) x := fun c => by
        refine (elimN_four _ _ (a :: ℓs) x l (List.nodup_cons.2 ⟨haℓ, hnd⟩) (fun k => ?_) ?_).symm
        · rw [cnt]
          by_cases hk : k = a
          · subst hk; simp [Atom.hasLabel, hLa, hMa, hRa]
          · have := hLMR k
            simp only [List.mem_cons, hk, false_or] at ⊢
            simp [Atom.hasLabel, Ne.symm hk, this]
        · simp only [List.length_append, List.length_cons] at hlenw ⊢; omega
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fsum_append, hvec, hidx,
        semF_cons a ℓs _ x haℓ]
      rw [← semF_add, ← semF_add, ← semF_add, ← semF_add]
      refine semF_eq_zero ℓs _ x fun y => ?_
      have hT := S4_transverse (wordEnv (DiracModelD.rules 4) y l M)
      simp only [wordEnv_append, wordEnv_cons, wordEnv_update _ a _ y l _ hLa,
        wordEnv_update _ a _ y l _ hMa, wordEnv_update _ a _ y l _ hRa, Atom.vecOf,
        Function.update_self, rules_γ] at hT ⊢
      have hS : ∑ μ : Fin 4, η μ • ((t.1 / (5 - 4)) • (wordEnv (DiracModelD.rules 4) y l L *
          (DiracModel4.γ (Pi.single μ 1) * (wordEnv (DiracModelD.rules 4) y l M *
            (DiracModel4.γ (Pi.single μ 1) * wordEnv (DiracModelD.rules 4) y l R))))) =
          (t.1 / (5 - 4)) • (wordEnv (DiracModelD.rules 4) y l L *
            S4 (wordEnv (DiracModelD.rules 4) y l M) * wordEnv (DiracModelD.rules 4) y l R) := by
        unfold S4
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm]
      rw [hS, eq_neg_iff_add_eq_zero] at *
      rw [sub_eq_add_neg, sub_eq_add_neg] at hT
      have h0 := congrArg (fun X => (t.1 / (5 - 4)) • (wordEnv (DiracModelD.rules 4) y l L * X *
        wordEnv (DiracModelD.rules 4) y l R)) hT
      simp only [mul_add, add_mul, mul_neg, neg_mul, smul_add, smul_neg, mul_zero, zero_mul,
        smul_zero] at h0
      rw [← h0]
      simp only [neg_smul, mul_assoc]
      abel

end Chain

end DISFact
