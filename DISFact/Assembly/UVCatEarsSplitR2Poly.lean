import DISFact.Assembly.UVCatEarsSplitR2Four

/-!
# [R.15a.3.E.h2y13j–m] The `r = 2` reduction is polynomial in `d` off `d = 4` (B67, N1c-poly)

Lift of [R.15a.3.E.h2y13i] from one term to the whole flat-line reduction [GE.E24g] and the chain
matrix [GE.E24l]: if every nonzero term with two `l̸_ε` carries labels occurring exactly twice,
the `l_ε²` part `∑ₛ Qₛ(4) γ(…)` of [R.15a.3.E.h2y13d] vanishes ([R.15a.3.E.h2y13j]), so
`(d − 4)⁻¹ ∑ₛ Qₛ(d) γ(…) = ∑ₛ (Qₛ /ₘ (X − 4))(d) γ(…)` for `d ≠ 4` ([R.15a.3.E.h2y13k]) and the
`r = 2` reduction is a polynomial in `d` with `d`-free matrix coefficients for every `d ≠ 4`
([R.15a.3.E.h2y13l], [R.15a.3.E.h2y13m]). The label hypothesis is the input of step (ii) of B67's
N1c-poly plan (label facts for the chain terms with `l̸_ε`).
-/

namespace DISFact

namespace Chain

open Polynomial

/-- **[R.15a.3.E.h2y13j]** [R.15a.3.E.h2y13i] for any term: only terms with exactly two `l̸_ε`
have an `l_ε²` part, and for those the labels must occur exactly twice. -/
theorem fsum_elimN_cdrTermEps_snd_four_of (t : FTerm (Fin 4 → ℂ))
    {p : List (FTerm (Fin 4 → ℂ)) × List (FTerm (Fin 4 → ℂ))}
    (h : cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 5 t = some p)
    (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ)
    (hlab : ltCount t.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      (∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0) ∧ ℓs.length + 1 ≤ t.2.length) :
    fsum (DiracModelD.rules 4) x l (p.2.flatMap fun s => elimN 4 s.2.length s) = 0 := by
  by_cases h2 : ltCount t.2 = 2
  · obtain ⟨ℓs, hnd, hc, hlen⟩ := hlab h2
    exact fsum_elimN_cdrTermEps_snd_four t h ℓs x l hnd hc hlen
  · unfold cdrTermEps at h
    split_ifs at h
    all_goals first
      | (cases h; simp [fsum])
      | exact absurd ‹ltCount t.2 = 2› h2
      | cases h

/-- **[R.15a.3.E.h2y13j] `∑ₛ Qₛ(4) γ(…) = 0` at word level:** if CDR at `d = 5` succeeds on `ts`
and every term of `ts` with two `l̸_ε` has paired labels, the `l_ε²` parts of all terms,
eliminated at `d = 4`, evaluate to `0`. -/
theorem fsum_elimN_snd_parts_four {ts : List (FTerm (Fin 4 → ℂ))}
    {parts : List (List (FTerm (Fin 4 → ℂ)) × List (FTerm (Fin 4 → ℂ)))}
    (h5 : ts.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 5) = some parts)
    (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ)
    (hlab : ∀ t ∈ ts, ltCount t.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      (∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0) ∧ ℓs.length + 1 ≤ t.2.length) :
    fsum (DiracModelD.rules 4) x l
      ((parts.map Prod.snd).flatten.flatMap fun s => elimN 4 s.2.length s) = 0 := by
  have key : ∀ qs : List (List (FTerm (Fin 4 → ℂ)) × List (FTerm (Fin 4 → ℂ))),
      (∀ q ∈ qs, q ∈ parts) → fsum (DiracModelD.rules 4) x l
        ((qs.map Prod.snd).flatten.flatMap fun s => elimN 4 s.2.length s) = 0 := by
    intro qs
    induction qs with
    | nil => intro _; simp [fsum]
    | cons q qs ih =>
      intro hq
      rw [List.map_cons, List.flatten_cons, List.flatMap_append, fsum_append,
        ih fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')]
      obtain ⟨t, ht, e⟩ := mem_of_mapM_some h5 q (hq q (List.mem_cons_self ..))
      rw [fsum_elimN_cdrTermEps_snd_four_of t e x l (hlab t ht), add_zero]
  exact key parts fun _ h => h

/-- **[R.15a.3.E.h2y13k] Division by `d − 4` at matrix level:** if `∑ₛ Pₛ(4) Mₛ = 0`, then for
`d ≠ 4`, `∑ₛ (d − 4)⁻¹ Pₛ(d) Mₛ = ∑ₛ (Pₛ /ₘ (X − 4))(d) Mₛ`. -/
theorem list_sum_inv_sub_four_smul {α : Type*} (M : α → Matrix (Fin 4) (Fin 4) ℂ)
    (P : α → ℂ[X]) (W : List α) (h0 : (W.map fun s => (P s).eval 4 • M s).sum = 0) {d : ℂ}
    (hd : d ≠ 4) :
    (W.map fun s => ((d - 4)⁻¹ * (P s).eval d) • M s).sum =
      (W.map fun s => (P s /ₘ (X - C 4)).eval d • M s).sum := by
  have hd' : d - 4 ≠ 0 := sub_ne_zero.2 hd
  have hP : ∀ s, (d - 4)⁻¹ * (P s).eval d =
      (d - 4)⁻¹ * (P s).eval 4 + (P s /ₘ (X - C 4)).eval d := by
    intro s
    have e := congrArg (eval d) (modByMonic_add_div (P s) (X - C 4))
    simp only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_C, eval_sub, eval_X] at e
    rw [← e, mul_add, ← mul_assoc, inv_mul_cancel₀ hd', one_mul]
  have hW : (W.map fun s => ((d - 4)⁻¹ * (P s).eval d) • M s) =
      (W.map fun s => (d - 4)⁻¹ • ((P s).eval 4 • M s) + (P s /ₘ (X - C 4)).eval d • M s) :=
    List.map_congr_left fun s _ => by rw [hP, add_smul, mul_smul]
  have h1 : (W.map fun s => (d - 4)⁻¹ • ((P s).eval 4 • M s)).sum =
      (d - 4)⁻¹ • (W.map fun s => (P s).eval 4 • M s).sum := by
    rw [List.smul_sum, List.map_map]; rfl
  rw [hW, List.sum_map_add, h1, h0, smul_zero, zero_add]

/-- **[R.15a.3.E.h2y13n]** Summing an indicator over a list of naturals counts the occurrences. -/
theorem sum_map_ite_eq_count (j : ℕ) : ∀ ℓs : List ℕ,
    (ℓs.map fun k => if j = k then 1 else 0).sum = ℓs.count j
  | [] => rfl
  | k :: ℓs => by
    rw [List.map_cons, List.sum_cons, sum_map_ite_eq_count j ℓs, List.count_cons]
    by_cases h : j = k
    · subst h; simp; omega
    · simp [h, Ne.symm h]

/-- **[R.15a.3.E.h2y13n]** Distinct labels and `l̸_ε` atoms occupy distinct places of a word:
`∑_{k ∈ ℓs} #k + #l̸_ε ≤ |w|` for `ℓs` without repetition. -/
theorem sum_labelCount_add_ltCount_le {V : Type*} (ℓs : List ℕ) (hnd : ℓs.Nodup) :
    ∀ w : List (Atom V), (ℓs.map fun k => labelCount k w).sum + ltCount w ≤ w.length
  | [] => by simp [labelCount, ltCount]
  | a :: w => by
    have ih := sum_labelCount_add_ltCount_le ℓs hnd w
    have ha : (ℓs.map fun k => if a.hasLabel k = true then 1 else 0).sum +
        (if a.isLT = true then 1 else 0) ≤ 1 := by
      cases a with
      | vec v => simp [Atom.hasLabel, Atom.isLT]
      | lT => simp [Atom.hasLabel, Atom.isLT]
      | idx j =>
        have h1 := List.nodup_iff_count_le_one.1 hnd j
        have h2 := sum_map_ite_eq_count j ℓs
        simp only [Atom.hasLabel, Atom.isLT, beq_iff_eq] at h2 ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
    have hs : (ℓs.map fun k => labelCount k (a :: w)) = (ℓs.map fun k =>
        labelCount k w + if a.hasLabel k = true then 1 else 0) :=
      List.map_congr_left fun k _ => by simp [labelCount, List.countP_cons]
    rw [hs, List.sum_map_add]
    simp only [ltCount, List.countP_cons, List.length_cons] at ih ⊢
    omega

/-- **[R.15a.3.E.h2y13n]** The length condition of [R.15a.3.E.h2y13i] follows from the pairing:
a word with two `l̸_ε` and the labels `ℓs`, each twice, has length at least `|ℓs| + 1`. -/
theorem length_of_paired_lt_two {V : Type*} (w : List (Atom V)) (ℓs : List ℕ) (hnd : ℓs.Nodup)
    (hc : ∀ k, labelCount k w = if k ∈ ℓs then 2 else 0) (h2 : ltCount w = 2) :
    ℓs.length + 1 ≤ w.length := by
  have hle := sum_labelCount_add_ltCount_le ℓs hnd w
  have hl : ℓs.length ≤ (ℓs.map fun k => labelCount k w).sum := by
    have := List.length_le_sum_of_one_le (ℓs.map fun k => labelCount k w) (fun i hi => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
      rw [hc k, if_pos hk]; omega)
    simpa using this
  omega

end Chain

open Chain Polynomial in
/-- **[R.15a.3.E.h2y13l] The `r = 2` flat-line reduction is polynomial in `d` off `d = 4`:** in the
scheme `r = 2` (`H.extra = true`), if every nonzero term of `ts` with two `l̸_ε` has labels
occurring exactly twice, then for every `d ≠ 4`, [GE.E24g] `flatMatD H d ts` is
`∑ₛ Pₛ(d) γ(v₁)⋯γ(vₖ) + l_reg² ∑ₛ Rₛ(d) γ(v₁)⋯γ(vₖ)` with `d`-free polynomials and label-free atom
lists, each polynomial of degree at most the length of a term of `ts` (`Rₛ = Qₛ /ₘ (X − 4)` of
[R.15a.3.E.h2y13d], by [R.15a.3.E.h2y13j], [R.15a.3.E.h2y13k]). -/
theorem GE.flatMatD_eq_poly_r2 {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ)
    (hx : H.extra = true) (ts : List (FTerm (Fin 4 → ℂ)))
    (hlab : ∀ t ∈ ts, t.1 ≠ 0 → ltCount t.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      (∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0) ∧ ℓs.length + 1 ≤ t.2.length) :
    ∃ W₀ W₂ : List (PTerm (Fin 4 → ℂ)),
      (∀ s ∈ W₀ ++ W₂, ∃ t ∈ ts, s.1.natDegree ≤ t.2.length) ∧
      ∀ d, d ≠ 4 → GE.flatMatD H d ts = (W₀.map fun s => s.1.eval d •
        (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum +
        (H.lsq : ℂ) • (W₂.map fun s => s.1.eval d •
          (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum := by
  classical
  unfold GE.flatMatD
  generalize hn : ts.filter (fun t => decide (t.1 ≠ 0)) = nonzero
  have hlab' : ∀ t ∈ nonzero, ltCount t.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      (∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0) ∧ ℓs.length + 1 ≤ t.2.length := by
    intro t ht
    rw [← hn] at ht
    have := List.mem_filter.1 ht
    exact hlab t this.1 (by simpa using this.2)
  simp only [hx, ↓reduceIte]
  rcases h5 : nonzero.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 5) with _ | parts
  · refine ⟨[], [], by simp, fun d _ => ?_⟩
    rw [show uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d nonzero = none by
      unfold uncrossSplitEps; rw [mapM_cdrTermEps_eq_map_five, h5]; rfl]
    simp
  have h0 := fsum_elimN_snd_parts_four h5 (fun _ => 0) 0 hlab'
  set L₀ := (parts.map Prod.fst).flatten with hL₀
  set L₁ := (parts.map Prod.snd).flatten with hL₁
  have hlen : ∀ s ∈ L₀ ++ L₁, ∃ t ∈ ts, s.2.length = t.2.length := by
    intro s hs
    have hs' : ∃ q ∈ parts, s ∈ q.1 ++ q.2 := by
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨l, hl, hsl⟩ := List.mem_flatten.1 hs
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        exact ⟨q, hq, List.mem_append_left _ hsl⟩
      · obtain ⟨l, hl, hsl⟩ := List.mem_flatten.1 hs
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        exact ⟨q, hq, List.mem_append_right _ hsl⟩
    obtain ⟨q, hq, hsq⟩ := hs'
    obtain ⟨t, ht, e⟩ := mem_of_mapM_some h5 q hq
    refine ⟨t, ?_, cdrTermEps_length e s hsq⟩
    rw [← hn] at ht
    exact List.mem_of_mem_filter ht
  set W₁ := L₁.flatMap fun t => elimNP t.2.length ((C t.1, t.2) : PTerm _) with hW₁
  set M : PTerm (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun s =>
    (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod with hM
  have hQ4 : (W₁.map fun s => s.1.eval 4 • M s).sum = 0 := by
    rw [flatMap_elimN_eval 4 L₁] at h0
    simpa [fsum, wordEnv, rules_γ, List.map_map, Function.comp_def, PTerm.eval, M] using h0
  by_cases hc : (L₀.flatMap (fun t => elimN 5 t.2.length t) ++
      L₁.flatMap (fun t => elimN 5 t.2.length t)).all (fun t => labelFree t.2) = true
  · refine ⟨L₀.flatMap fun t => elimNP t.2.length ((C t.1, t.2) : PTerm _),
      W₁.map fun s => (s.1 /ₘ (X - C 4), s.2), ?_, fun d hd => ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
        obtain ⟨t', ht', e⟩ := hlen t (by simp [ht])
        refine ⟨t', ht', ?_⟩
        have := natDegree_elimNP_le _ _ s hst
        simp only [natDegree_C, zero_add] at this
        omega
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
        obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs'
        obtain ⟨t', ht', e⟩ := hlen t (by simp [ht])
        refine ⟨t', ht', ?_⟩
        have := natDegree_elimNP_le _ _ s' hst
        simp only [natDegree_C, zero_add] at this
        rw [natDegree_divByMonic _ (monic_X_sub_C 4)]
        omega
    · rw [uncrossSplitEps_eq_of_five h5 d, ← hL₀, ← hL₁, if_pos hc]
      simp only [List.all_append, Bool.and_eq_true, List.all_eq_true] at hc
      have hlf0 := labelFree_of_shape (flatMap_elimN_shape d 5 L₀ L₀ rfl) hc.1
      have hlf1 := labelFree_of_shape (flatMap_elimN_shape d 5
        (L₁.map fun s => ((d - 4)⁻¹ * s.1, s.2)) L₁
        (by simp [List.map_map, Function.comp_def])) hc.2
      dsimp only
      rw [eval_toWord _ (fun _ => 0) 0 _ hlf0, eval_toWord _ (fun _ => 0) 0 _ hlf1,
        flatMap_elimN_eval, flatMap_elimN_scale]
      have hdiv := list_sum_inv_sub_four_smul M (fun s => s.1) W₁ hQ4 hd
      simp only [M, W₁, List.map_map, Function.comp_def, PTerm.eval] at hdiv
      simp only [fsum, wordEnv, rules_γ, List.map_map, Function.comp_def, PTerm.eval, hdiv]
      rfl
  · refine ⟨[], [], by simp, fun d _ => ?_⟩
    rw [uncrossSplitEps_eq_of_five h5 d, ← hL₀, ← hL₁, if_neg hc]
    simp

namespace GE

open Chain Polynomial

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y13m] The `r = 2` chain matrix [GE.E24l] is polynomial in `d` off `d = 4`:**
in the scheme `r = 2`, if every nonzero chain term with two `l̸_ε` has labels occurring exactly
twice, then for `d ≠ 4`, `chainMatTD = ∑_{k ≤ 18|hs|} d^k A₀ₖ + l_reg² ∑_{k ≤ 18|hs|} d^k A₁ₖ`
with `Aₚₖ` free of `d` (the `(d − 4)⁻¹` of [R.15a.3.E.h2y13e] is divided out). -/
theorem chainMatTD_eq_poly_r2 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (hlab : ∀ s ∈ ((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)),
      s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        (∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) ∧ ℓs.length + 1 ≤ s.2.length) :
    ∃ A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ, ∀ d : ℂ, d ≠ 4 →
      chainMatTD t H η d pm hs μT =
        ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A true k := by
  have hlen := len_chainMatTD_line t H η pm hs μT
  obtain ⟨W₀, W₂, hW, hd⟩ := flatMatD_eq_poly_r2 H hx _ hlab
  set M : PTerm (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun s =>
    (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod with hM
  refine ⟨fun p k => ((if p then W₂ else W₀).map fun s => s.1.coeff k • M s).sum,
    fun d hd4 => ?_⟩
  have hdeg : ∀ s ∈ W₀ ++ W₂, (s.1 : ℂ[X]).natDegree ≤ 18 * hs.length := fun s hs' => by
    obtain ⟨u, hu, hdeg⟩ := hW s hs'
    exact hdeg.trans (hlen u hu)
  rw [chainMatTD_eq_flat, hd d hd4,
    list_sum_eval_smul M (fun s => s.1) _ d W₀ fun s hs' => hdeg s (List.mem_append_left _ hs'),
    list_sum_eval_smul M (fun s => s.1) _ d W₂ fun s hs' => hdeg s (List.mem_append_right _ hs')]
  rfl

/-- **[R.15a.3.E.h2y13n]** [R.15a.3.E.h2y13m] with the pairing alone (the length condition by
[R.15a.3.E.h2y13n]): the remaining input of step (ii) is that every nonzero chain term with two
`l̸_ε` carries labels occurring exactly twice. -/
theorem chainMatTD_eq_poly_r2_of_paired (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true)
    (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (hlab : ∀ s ∈ ((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)),
      s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) :
    ∃ A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ, ∀ d : ℂ, d ≠ 4 →
      chainMatTD t H η d pm hs μT =
        ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A true k :=
  chainMatTD_eq_poly_r2 t H hx η pm hs μT fun s hs' h0 h2 => by
    obtain ⟨ℓs, hnd, hc⟩ := hlab s hs' h0 h2
    exact ⟨ℓs, hnd, hc, length_of_paired_lt_two s.2 ℓs hnd hc h2⟩

end GE

end DISFact
