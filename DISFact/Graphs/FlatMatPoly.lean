import DISFact.Graphs.ElimPoly
import DISFact.Graphs.GraphExpr

/-!
# [R.15c.1] helpers: the flat-line reduction is polynomial in `d` at `l_reg² = 0`

Continuation of `Graphs/ElimPoly.lean`: in the scheme `r = 2` with `l_reg² = 0` (the tree terms of
[R.15c.1], [GE.E29] with `dir = 0`, `lsq = 0`), the reduction [GE.E24g] `flatMatD` of a flat line
whose coefficients do not depend on `d` is `∑ₛ Pₛ(d) γ(v₁) ⋯ γ(vₖ)` with polynomials `Pₛ` and
Dirac products that do not depend on `d` ([R.15c.1.h98]). Whether the pipeline [N.E2] succeeds
does not depend on `d` either ([R.15c.1.h97]).
-/

namespace DISFact

namespace Chain

open Polynomial

variable {V : Type*}

/-- **[R.15c.1.h94] The atoms of `elimNP` do not depend on the coefficient.** -/
theorem elimNP_shape : ∀ (n : ℕ) (P Q : ℂ[X]) (w : List (Atom V)),
    (elimNP n (P, w)).map Prod.snd = (elimNP n (Q, w)).map Prod.snd
  | 0, P, Q, w => by simp [elimNP]
  | n + 1, P, Q, w => by
    simp only [elimNP]
    rcases h : pickLabel w with _ | a
    · simp
    · simp only [List.map_flatMap, elimTermP]
      rcases hs : splitPair a w with _ | ⟨L, M, R⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact elimNP_shape n P Q w
      · simp only [List.flatMap_map]
        exact congrArg (fun f => List.flatMap f (cpairRevP M.reverse))
          (funext fun s => elimNP_shape n _ _ _)

/-- **[R.15c.1.h95] The atoms of `elimN d n t` depend only on the atoms of `t`**, not on `d` or
on the coefficient. -/
theorem elimN_shape (d d' : ℂ) (n : ℕ) (t t' : FTerm V) (h : t.2 = t'.2) :
    (elimN d n t).map Prod.snd = (elimN d' n t').map Prod.snd := by
  obtain ⟨c, w⟩ := t
  obtain ⟨c', w'⟩ := t'
  simp only at h
  subst h
  rw [elimN_const, elimN_const, List.map_map, List.map_map]
  have hs : ∀ e : ℂ, Prod.snd ∘ PTerm.eval (V := V) e = Prod.snd := fun _ => rfl
  rw [hs, hs]
  exact elimNP_shape n _ _ w

/-- **[R.15c.1.h96] Shape of a list after elimination:** the atoms of
`L.flatMap (fun t => elimN d t.2.length t)` depend only on the atoms of `L`. -/
theorem flatMap_elimN_shape (d d' : ℂ) (L L' : List (FTerm V))
    (h : L.map Prod.snd = L'.map Prod.snd) :
    (L.flatMap fun t => elimN d t.2.length t).map Prod.snd =
      (L'.flatMap fun t => elimN d' t.2.length t).map Prod.snd := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons t L ih =>
    cases L' with
    | nil => simp at h
    | cons t' L' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.flatMap_cons, List.map_append]
      rw [ih L' h.2, elimN_shape d d' t.2.length t t' h.1, h.1]

/-- **[R.15c.1.h96] CDR over the extra dimensions [N.E1] changes only coefficients with `d`:**
the degree-`0` part is `[t]` or `[]`, and the atoms of the `l_ε²` part do not depend on `d`. -/
theorem cdrTermEps_shape (n nb e₁ e₂ : V) (d d' : ℂ) (t : FTerm V) :
    Option.map (fun p => (p.1, p.2.map Prod.snd)) (cdrTermEps n nb e₁ e₂ d t) =
      Option.map (fun p => (p.1, p.2.map Prod.snd)) (cdrTermEps n nb e₁ e₂ d' t) := by
  unfold cdrTermEps
  split_ifs
  · rfl
  · rfl
  · split <;> simp
  · rfl

/-- **[R.15c.1.h96]** The same for a list of terms (`List.mapM`). -/
theorem mapM_cdrTermEps_shape (n nb e₁ e₂ : V) (d d' : ℂ) (ts : List (FTerm V)) :
    Option.map (List.map fun p => (p.1, p.2.map Prod.snd)) (ts.mapM (cdrTermEps n nb e₁ e₂ d)) =
      Option.map (List.map fun p => (p.1, p.2.map Prod.snd))
        (ts.mapM (cdrTermEps n nb e₁ e₂ d')) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := cdrTermEps_shape n nb e₁ e₂ d d' t
    simp only [List.mapM_cons]
    rcases h1 : cdrTermEps n nb e₁ e₂ d t with _ | p <;>
      rcases h2 : cdrTermEps n nb e₁ e₂ d' t with _ | p' <;>
      rw [h1, h2] at ht <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at ht
    · simp
    · rcases h3 : ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | qs <;>
        rcases h4 : ts.mapM (cdrTermEps n nb e₁ e₂ d') with _ | qs' <;>
        rw [h3, h4] at ih <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq] at ih
      · simp
      · simp only [Option.bind_some, Option.map_some, List.map_cons, Option.pure_def,
          Option.bind_eq_bind, Option.some.injEq, List.cons.injEq]
        exact ⟨Prod.ext ht.1 ht.2, ih⟩

/-- **[R.15c.1.h97] The degree-`0` part of [N.E1]** is `[t]` without `l̸_ε`, else `[]`. -/
theorem cdrTermEps_fst {n nb e₁ e₂ : V} {d : ℂ} {t : FTerm V} {p : List (FTerm V) × List (FTerm V)}
    (h : cdrTermEps n nb e₁ e₂ d t = some p) :
    p.1 = if ltCount t.2 = 0 then [t] else [] := by
  unfold cdrTermEps at h
  split_ifs at h with h0 h1 h2
  · cases h; simp [h0]
  · cases h; simp [h0]
  · split at h
    · cases h; simp [h0]
    · cases h

/-- **[R.15c.1.h97]** The degree-`0` parts of a list: the terms without `l̸_ε`. -/
theorem mapM_cdrTermEps_fst {n nb e₁ e₂ : V} {d : ℂ} :
    ∀ {ts : List (FTerm V)} {parts : List (List (FTerm V) × List (FTerm V))},
      ts.mapM (cdrTermEps n nb e₁ e₂ d) = some parts →
        (parts.map Prod.fst).flatten = ts.filter fun t => ltCount t.2 = 0
  | [], parts, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | t :: ts, parts, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    rcases h1 : cdrTermEps n nb e₁ e₂ d t with _ | p
    · rw [h1] at h; simp at h
    · rcases h2 : ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | qs
      · rw [h1, h2] at h; simp at h
      · rw [h1, h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        rw [List.map_cons, List.flatten_cons, mapM_cdrTermEps_fst h2, cdrTermEps_fst h1,
          List.filter_cons]
        split_ifs with h0 <;> simp_all

/-- **[R.15c.1.h97] Success of the pipeline [N.E2] does not depend on `d`.** -/
theorem uncrossSplitEps_isSome (n nb e₁ e₂ : V) (d d' : ℂ) (ts : List (FTerm V)) :
    (uncrossSplitEps n nb e₁ e₂ d ts).isSome = (uncrossSplitEps n nb e₁ e₂ d' ts).isSome := by
  have hsh := mapM_cdrTermEps_shape n nb e₁ e₂ d d' ts
  have key : ∀ l : List (FTerm V),
      l.all (fun t => labelFree t.2) = (l.map Prod.snd).all labelFree :=
    fun l => by simp [List.all_map, Function.comp_def]
  unfold uncrossSplitEps
  rcases h3 : ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | parts <;>
    rcases h4 : ts.mapM (cdrTermEps n nb e₁ e₂ d') with _ | parts' <;>
    rw [h3, h4] at hsh <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hsh
  · have h1 : parts.map Prod.fst = parts'.map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hsh
    have h2 : parts.map (fun p => p.2.map Prod.snd) = parts'.map (fun p => p.2.map Prod.snd) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hsh
    have hs0 := flatMap_elimN_shape d d' (parts.map Prod.fst).flatten (parts'.map Prod.fst).flatten
      (by rw [h1])
    have hs1 := flatMap_elimN_shape d d' (parts.map Prod.snd).flatten (parts'.map Prod.snd).flatten
      (by
        rw [List.map_flatten, List.map_flatten, List.map_map, List.map_map]
        exact congrArg List.flatten (by simpa [Function.comp_def] using h2))
    dsimp only
    simp only [key, List.map_append, hs0, hs1]
    split_ifs <;> rfl

/-- **[R.15c.1.h97] Output of the pipeline [N.E2]:** the degree-`0` part is the elimination of the
terms without `l̸_ε`, and it is label-free. -/
theorem uncrossSplitEps_fst {n nb e₁ e₂ : V} {d : ℂ} {ts w₀ w₁ : List (FTerm V)}
    (h : uncrossSplitEps n nb e₁ e₂ d ts = some (w₀, w₁)) :
    w₀ = (ts.filter fun t => ltCount t.2 = 0).flatMap (fun t => elimN d t.2.length t) := by
  unfold uncrossSplitEps at h
  rcases h3 : ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | parts <;> rw [h3] at h
  · cases h
  · simp only at h
    split_ifs at h
    cases h
    rw [mapM_cdrTermEps_fst h3]

end Chain

open Chain Polynomial in
/-- **[R.15c.1.h98] The flat-line reduction is polynomial in `d` at `l_reg² = 0`:** in the scheme
`r = 2` with `l_reg² = 0`, [GE.E24g] `flatMatD H d ts` is `∑ₛ Pₛ(d) γ(v₁) ⋯ γ(vₖ)` for one list
of polynomials `Pₛ` and label-free atom lists that do not depend on `d`, each `Pₛ` of degree at
most the length of a term of `ts`. -/
theorem GE.flatMatD_eq_poly {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ)
    (hx : H.extra = true) (hl : H.lsq = 0) (ts : List (FTerm (Fin 4 → ℂ))) :
    ∃ W : List (PTerm (Fin 4 → ℂ)), (∀ s ∈ W, ∃ t ∈ ts, s.1.natDegree ≤ t.2.length) ∧
      ∀ d, GE.flatMatD H d ts = (W.map fun s => s.1.eval d •
        (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum := by
  classical
  unfold GE.flatMatD
  generalize hn : ts.filter (fun t => decide (t.1 ≠ 0)) = nonzero
  by_cases h0 : (uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 0 nonzero).isSome
  · refine ⟨(nonzero.filter fun t => ltCount t.2 = 0).flatMap
        fun t => elimNP t.2.length ((C t.1, t.2) : PTerm _), ?_, fun d => ?_⟩
    · intro s hs
      simp only [List.mem_flatMap, List.mem_filter] at hs
      obtain ⟨t, ⟨ht, -⟩, hs⟩ := hs
      refine ⟨t, List.mem_of_mem_filter (hn.symm ▸ ht), ?_⟩
      simpa using natDegree_elimNP_le _ _ s hs
    · have hd : (uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d nonzero).isSome :=
        (uncrossSplitEps_isSome _ _ _ _ d 0 nonzero).trans h0
      obtain ⟨⟨w₀, w₁⟩, hw⟩ := Option.isSome_iff_exists.1 hd
      have hw0 := uncrossSplitEps_fst hw
      have hlf : ∀ t ∈ w₀, labelFree t.2 = true := by
        unfold uncrossSplitEps at hw
        rcases h3 : (nonzero.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d)) with _ | parts <;>
          rw [h3] at hw
        · cases hw
        · simp only at hw
          split_ifs at hw with hc
          cases hw
          intro t ht
          exact (List.all_eq_true.1 hc) t (List.mem_append_left _ ht)
      simp only [hx, ↓reduceIte, hw, hl, Complex.ofReal_zero, zero_smul, add_zero]
      rw [eval_toWord (DiracModelD.rules d) (fun _ => 0) 0 w₀ hlf, hw0]
      simp only [fsum, wordEnv, rules_γ]
      congr 1
      rw [List.map_flatMap, List.map_flatMap]
      refine congrArg (fun F => List.flatMap F _) (funext fun t => ?_)
      obtain ⟨c, w⟩ := t
      rw [elimN_const, List.map_map]
      rfl
  · refine ⟨[], by simp, fun d => ?_⟩
    have hd : (uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d nonzero) = none := by
      rw [← Option.not_isSome_iff_eq_none, uncrossSplitEps_isSome _ _ _ _ d 0 nonzero]
      exact h0
    simp [hx, hd]

end DISFact
