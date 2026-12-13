import DISFact.Graphs.BoostScaling
import DISFact.Graphs.FlatMatPoly

/-!
# The `d = 4` value of the flat-line reduction ([R.15c.1], layer (b4), B61)

In the scheme `r = 2` ([GE.E24g] with `H.extra = true`) at `d = 4`, the `l_ε²` part of the
pipeline [N.E2] has the coefficients `c/(d − 4) = c/0 = 0`, so [GE.E24g] is the value of the
degree-`0` part: the Lorentz-pair elimination [N.U8] of the terms without `l̸_ε`. By [N.U10]
(`elimN_four`) that is the genuine four-dimensional index sum of each such term.
-/

namespace DISFact

namespace Chain

variable {V : Type*}

/-- **[R.15c.1.h146]** At `d = 4` every term of the `l_ε²` part of [N.E1] has coefficient `0`. -/
theorem cdrTermEps_snd_four {n nb e₁ e₂ : V} {t : FTerm V}
    {p : List (FTerm V) × List (FTerm V)} (h : cdrTermEps n nb e₁ e₂ 4 t = some p) :
    ∀ s ∈ p.2, s.1 = 0 := by
  unfold cdrTermEps at h
  split_ifs at h with h0 h1 h2
  · cases h; simp
  · cases h; simp
  · split at h
    · cases h; simp
    · cases h

/-- **[R.15c.1.h146]** The same for a list of terms. -/
theorem mapM_cdrTermEps_snd_four {n nb e₁ e₂ : V} :
    ∀ {ts : List (FTerm V)} {parts : List (List (FTerm V) × List (FTerm V))},
      ts.mapM (cdrTermEps n nb e₁ e₂ 4) = some parts →
        ∀ s ∈ (parts.map Prod.snd).flatten, s.1 = 0
  | [], parts, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | t :: ts, parts, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    rcases h1 : cdrTermEps n nb e₁ e₂ 4 t with _ | p
    · rw [h1] at h; simp at h
    · rcases h2 : ts.mapM (cdrTermEps n nb e₁ e₂ 4) with _ | qs
      · rw [h1, h2] at h; simp at h
      · rw [h1, h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        intro s hs
        simp only [List.map_cons, List.flatten_cons, List.mem_append] at hs
        rcases hs with hs | hs
        · exact cdrTermEps_snd_four h1 s hs
        · exact mapM_cdrTermEps_snd_four h2 s hs

/-- **[R.15c.1.h147]** Pair elimination [N.U8] keeps a zero coefficient. -/
theorem elimN_zero_coeff (d : ℂ) (n : ℕ) (s : FTerm V) (hs : s.1 = 0) :
    ∀ u ∈ elimN d n s, u.1 = 0 := by
  have e : s = fscale 0 s := by
    rw [fscale, zero_mul, ← hs]
  rw [e, elimN_fscale]
  intro u hu
  obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
  simp [fscale]

/-- **[R.15c.1.h148]** A Dirac word of terms with zero coefficients evaluates to `0`. -/
theorem eval_toWord_zero [AddCommGroup V] [Module ℂ V] {d : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
    (D : DiracTraceRules d V A) (ts : List (FTerm V)) (h : ∀ t ∈ ts, t.1 = 0) :
    (toWord ts).eval D = 0 := by
  induction ts with
  | nil => simp [toWord, wsum, LPoly.zeroW]
  | cons t ts ih =>
    have ht : t.1 = 0 := h t (List.mem_cons_self ..)
    have ih' := ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    simp only [toWord, List.map_cons, wsum, DiracWord.eval_add, DiracWord.eval_smul] at ih' ⊢
    rw [ih', ht, zero_smul, add_zero]

/-- **[R.15c.1.h149]** The output of [N.E2] is label-free. -/
theorem uncrossSplitEps_labelFree {n nb e₁ e₂ : V} {d : ℂ} {ts w₀ w₁ : List (FTerm V)}
    (h : uncrossSplitEps n nb e₁ e₂ d ts = some (w₀, w₁)) :
    (∀ t ∈ w₀, labelFree t.2 = true) ∧ ∀ t ∈ w₁, labelFree t.2 = true := by
  unfold uncrossSplitEps at h
  rcases h3 : ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | parts <;> rw [h3] at h
  · cases h
  · simp only at h
    split_ifs at h with hl
    cases h
    simp only [List.all_append, Bool.and_eq_true, List.all_eq_true] at hl
    exact hl

/-- **[R.15c.1.h149]** At `d = 4` the `l_ε²` part of [N.E2] has zero coefficients. -/
theorem uncrossSplitEps_snd_four {n nb e₁ e₂ : V} {ts w₀ w₁ : List (FTerm V)}
    (h : uncrossSplitEps n nb e₁ e₂ 4 ts = some (w₀, w₁)) : ∀ t ∈ w₁, t.1 = 0 := by
  unfold uncrossSplitEps at h
  rcases h3 : ts.mapM (cdrTermEps n nb e₁ e₂ 4) with _ | parts <;> rw [h3] at h
  · cases h
  · simp only at h
    split_ifs at h
    cases h
    intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    exact elimN_zero_coeff 4 _ s (mapM_cdrTermEps_snd_four h3 s hs) t ht

end Chain

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

open Chain

/-- **[R.15c.1.h150] [GE.E24g] at `d = 4`, scheme `r = 2`:** when the pipeline succeeds, the
flat-line reduction is the value of the pair elimination of the terms without `l̸_ε`; the
`l_ε²` part drops out whatever `H.lsq`. -/
theorem flatMatD_four_extra (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ))) {w₀ w₁ : List (FTerm (Fin 4 → ℂ))}
    (h : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4 ts = some (w₀, w₁)) :
    flatMatD H 4 ts = (toWord ((ts.filter fun t => ltCount t.2 = 0).flatMap
      fun t => elimN 4 t.2.length t)).eval (DiracModelD.rules 4) := by
  simp only [flatMatD, hx, ↓reduceIte, h]
  rw [eval_toWord_zero _ w₁ (uncrossSplitEps_snd_four h), smul_zero, add_zero,
    uncrossSplitEps_fst h]

/-- **[R.15c.1.h151] [GE.E24g] at `d = 4` is the four-dimensional index sum:** in the scheme
`r = 2`, if the pipeline succeeds and every term without `l̸_ε` carries the labels `ℓs t`, each
exactly twice, then the flat-line reduction is the sum over these terms of the genuine
four-dimensional contraction [N.U9] of their labels (for any `l` and label vectors `x`). -/
theorem flatMatD_four_extra_semF (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ))) {w₀ w₁ : List (FTerm (Fin 4 → ℂ))}
    (h : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4 ts = some (w₀, w₁))
    (ℓs : FTerm (Fin 4 → ℂ) → List ℕ) (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ)
    (hnd : ∀ t ∈ ts, ltCount t.2 = 0 → (ℓs t).Nodup)
    (hc : ∀ t ∈ ts, ltCount t.2 = 0 →
      ∀ k, labelCount k t.2 = if k ∈ ℓs t then 2 else 0)
    (hlen : ∀ t ∈ ts, ltCount t.2 = 0 → (ℓs t).length ≤ t.2.length) :
    flatMatD H 4 ts = ((ts.filter fun t => ltCount t.2 = 0).map fun t =>
      semF (ℓs t) (fun y => t.1 • wordEnv (DiracModelD.rules 4) y l t.2) x).sum := by
  rw [flatMatD_four_extra H hx ts h]
  have hw := uncrossSplitEps_fst h
  rw [eval_toWord (DiracModelD.rules 4) x l _ (hw ▸ (uncrossSplitEps_labelFree h).1)]
  have key : ∀ us : List (FTerm (Fin 4 → ℂ)), (∀ t ∈ us, t ∈ ts ∧ ltCount t.2 = 0) →
      fsum (DiracModelD.rules 4) x l (us.flatMap fun t => elimN 4 t.2.length t) =
        (us.map fun t =>
          semF (ℓs t) (fun y => t.1 • wordEnv (DiracModelD.rules 4) y l t.2) x).sum := by
    intro us hus
    induction us with
    | nil => simp [fsum]
    | cons t us ih =>
      obtain ⟨ht, h0⟩ := hus t (List.mem_cons_self ..)
      rw [List.flatMap_cons, List.map_cons, List.sum_cons,
        ← ih (fun t' ht' => hus t' (List.mem_cons_of_mem _ ht')),
        elimN_four t.2.length t (ℓs t) x l (hnd t ht h0) (hc t ht h0) (hlen t ht h0)]
      simp [fsum, List.map_append, List.sum_append]
  exact key _ fun t ht => by simpa using (List.mem_filter.1 ht)

end GE

end DISFact
