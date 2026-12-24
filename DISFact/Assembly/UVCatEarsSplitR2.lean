import DISFact.Assembly.UVCatEarsSplitR0

/-!
# [R.15a.3.E.h2y13] The `r = 2` flat-line reduction at `l_reg² ≠ 0` is separable in `d` (B67, N1c)

The shell average [GE.E30c] of the UV input [GE.E30a] evaluates [GE.E30b] in the `r = 2` pipeline
[N.E2] (`H.extra = true`) with `l_reg² = l_ε² = −σ tt ≠ 0`. There the extra-dimension CDR [N.E1]
gives the `l_ε²` part the word-level coefficient `1/(d − 4)`, so (like the `r = 0` case
[R.15a.3.E.h2k2d], with `(d − 2)⁻¹` there) the reduction is separable:
`flatMatD H d ts = ∑ₛ Pₛ(d) γ(v₁)⋯γ(vₖ) + l_reg² · (d − 4)⁻¹ ∑ₛ Qₛ(d) γ(v₁)⋯γ(vₖ)`
with polynomials `Pₛ`, `Qₛ` and atom lists that do not depend on `d` ([R.15a.3.E.h2y13d]).
The `(d − 4)⁻¹ = (−2ε)⁻¹` factor is not differentiable at `ε = 0`; in [GE.E30a] it always comes with
`l_reg² ∝ σ`, hence with a factor `sepFactor j`, `j ≥ 1`, which carries an `ε`
([R.15a.3.E.h2y13h]). By [N.E3] the matrix sum `∑ₛ Qₛ(4) γ(…)` should vanish (open, B67).

The gluon terms [GE.E23a] enter only through the (`d`-free) coefficients of `ts`, so every lemma
here holds for every gauge parameter `ξ`.
-/

namespace DISFact

namespace Chain

open Polynomial

variable {V : Type*}

/-- **[R.15a.3.E.h2y13a] Extra-dimension CDR [N.E1] at `d` is CDR at `d = 5` with the `l_ε²` part
rescaled by `(d − 4)⁻¹`.** -/
theorem cdrTermEps_eq_map_five (n nb e₁ e₂ : V) (d : ℂ) (t : FTerm V) :
    cdrTermEps n nb e₁ e₂ d t = (cdrTermEps n nb e₁ e₂ 5 t).map
      (fun p => (p.1, p.2.map fun s => ((d - 4)⁻¹ * s.1, s.2))) := by
  unfold cdrTermEps
  split_ifs
  · rfl
  · rfl
  · split
    · norm_num [div_eq_inv_mul, mul_neg]
    · rfl
  · rfl

/-- **[R.15a.3.E.h2y13a]** The same for a list of terms (`List.mapM`). -/
theorem mapM_cdrTermEps_eq_map_five (n nb e₁ e₂ : V) (d : ℂ) : ∀ ts : List (FTerm V),
    ts.mapM (cdrTermEps n nb e₁ e₂ d) = (ts.mapM (cdrTermEps n nb e₁ e₂ 5)).map
      (List.map fun p => (p.1, p.2.map fun s => ((d - 4)⁻¹ * s.1, s.2)))
  | [] => rfl
  | t :: ts => by
    simp only [List.mapM_cons, cdrTermEps_eq_map_five n nb e₁ e₂ d t,
      mapM_cdrTermEps_eq_map_five n nb e₁ e₂ d ts]
    rcases cdrTermEps n nb e₁ e₂ 5 t with _ | p <;>
      rcases ts.mapM (cdrTermEps n nb e₁ e₂ 5) with _ | qs <;> rfl

/-- **[R.15a.3.E.h2y13b] Output of the `r = 2` pipeline [N.E2] in terms of `d = 5`:** if CDR at
`d = 5` succeeds with parts `parts`, the pipeline at `d` is the elimination at `d` of the
degree-`0` parts and of the `(d − 4)⁻¹`-rescaled `l_ε²` parts, under one label-free check whose
outcome does not depend on `d`. -/
theorem uncrossSplitEps_eq_of_five {n nb e₁ e₂ : V} {ts : List (FTerm V)}
    {parts : List (List (FTerm V) × List (FTerm V))}
    (h5 : ts.mapM (cdrTermEps n nb e₁ e₂ 5) = some parts) (d : ℂ) :
    uncrossSplitEps n nb e₁ e₂ d ts =
      if ((parts.map Prod.fst).flatten.flatMap (fun t => elimN 5 t.2.length t) ++
          (parts.map Prod.snd).flatten.flatMap (fun t => elimN 5 t.2.length t)).all
            (fun t => labelFree t.2) then
        some ((parts.map Prod.fst).flatten.flatMap (fun t => elimN d t.2.length t),
          ((parts.map Prod.snd).flatten.map fun s => ((d - 4)⁻¹ * s.1, s.2)).flatMap
            (fun t => elimN d t.2.length t))
      else none := by
  have key : ∀ l : List (FTerm V),
      l.all (fun t => labelFree t.2) = (l.map Prod.snd).all labelFree :=
    fun l => by simp [List.all_map, Function.comp_def]
  have hfst : ((parts.map fun p => (p.1, p.2.map fun s => ((d - 4)⁻¹ * s.1, s.2))).map
      Prod.fst).flatten = (parts.map Prod.fst).flatten := by
    simp [List.map_map, Function.comp_def]
  have hsnd : ((parts.map fun p => (p.1, p.2.map fun s => ((d - 4)⁻¹ * s.1, s.2))).map
      Prod.snd).flatten = (parts.map Prod.snd).flatten.map fun s => ((d - 4)⁻¹ * s.1, s.2) := by
    simp [List.map_map, Function.comp_def, List.map_flatten]
  have hs0 := flatMap_elimN_shape d 5 (parts.map Prod.fst).flatten (parts.map Prod.fst).flatten rfl
  have hs1 := flatMap_elimN_shape d 5
    ((parts.map Prod.snd).flatten.map fun s => ((d - 4)⁻¹ * s.1, s.2))
    (parts.map Prod.snd).flatten (by simp [List.map_map, Function.comp_def])
  unfold uncrossSplitEps
  rw [mapM_cdrTermEps_eq_map_five, h5]
  simp only [Option.map_some]
  rw [hfst, hsnd, key, key, List.map_append, List.map_append, hs0, hs1]

/-- **[R.15a.3.E.h2y13c]** Extra-dimension CDR [N.E1] keeps the length of every term. -/
theorem cdrTermEps_length {n nb e₁ e₂ : V} {d : ℂ} {t : FTerm V}
    {p : List (FTerm V) × List (FTerm V)}
    (h : cdrTermEps n nb e₁ e₂ d t = some p) : ∀ s ∈ p.1 ++ p.2, s.2.length = t.2.length := by
  unfold cdrTermEps at h
  split_ifs at h
  · cases h; simp
  · cases h; simp
  · rcases h2 : splitLT2 t.2 with _ | ⟨L, M, R⟩ <;> rw [h2] at h
    · cases h
    · cases h
      unfold splitLT2 at h2
      rcases h3 : splitLT t.2 with _ | ⟨A, B⟩ <;> rw [h3] at h2
      · cases h2
      · rcases h4 : splitLT B with _ | ⟨C', D'⟩ <;>
          simp only [h4, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
            Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        have e1 := splitLT_length h3
        have e2 := splitLT_length h4
        intro s hs
        simp at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- **[R.15a.3.E.h2y13c]** Every part of a successful `List.mapM` comes from a term. -/
theorem mem_of_mapM_some {α β : Type*} {f : α → Option β} : ∀ {ts : List α} {parts : List β},
    ts.mapM f = some parts → ∀ q ∈ parts, ∃ t ∈ ts, f t = some q
  | [], parts, h, q, hq => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hq
  | t :: ts, parts, h, q, hq => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    rcases h1 : f t with _ | p
    · rw [h1] at h; simp at h
    · rcases h2 : ts.mapM f with _ | qs
      · rw [h1, h2] at h; simp at h
      · rw [h1, h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨t, List.mem_cons_self .., h1⟩
        · obtain ⟨t', ht', e⟩ := mem_of_mapM_some h2 q hq
          exact ⟨t', List.mem_cons_of_mem _ ht', e⟩

end Chain

open Chain Polynomial in
/-- **[R.15a.3.E.h2y13d] The `r = 2` flat-line reduction is separable in `d`:** in the scheme
`r = 2` ([N.E2], `H.extra = true`) and any `l_reg²`, [GE.E24g] `flatMatD H d ts` is
`∑ₛ Pₛ(d) γ(v₁)⋯γ(vₖ) + l_reg² ∑ₛ (d − 4)⁻¹ Qₛ(d) γ(v₁)⋯γ(vₖ)` for lists of polynomials and
label-free atom lists that do not depend on `d`, each polynomial of degree at most the length of
a term of `ts`. Holds for every `d` (at `d = 4` both sides use `(0 : ℂ)⁻¹ = 0`). -/
theorem GE.flatMatD_eq_sep_r2 {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ)
    (hx : H.extra = true) (ts : List (FTerm (Fin 4 → ℂ))) :
    ∃ W₀ W₁ : List (PTerm (Fin 4 → ℂ)),
      (∀ s ∈ W₀ ++ W₁, ∃ t ∈ ts, s.1.natDegree ≤ t.2.length) ∧
      ∀ d, GE.flatMatD H d ts = (W₀.map fun s => s.1.eval d •
        (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum +
        (H.lsq : ℂ) • (W₁.map fun s => ((d - 4)⁻¹ * s.1.eval d) •
          (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum := by
  classical
  unfold GE.flatMatD
  generalize hn : ts.filter (fun t => decide (t.1 ≠ 0)) = nonzero
  simp only [hx, ↓reduceIte]
  rcases h5 : nonzero.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 5) with _ | parts
  · refine ⟨[], [], by simp, fun d => ?_⟩
    rw [show uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d nonzero = none by
      unfold uncrossSplitEps; rw [mapM_cdrTermEps_eq_map_five, h5]; rfl]
    simp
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
  by_cases hc : (L₀.flatMap (fun t => elimN 5 t.2.length t) ++
      L₁.flatMap (fun t => elimN 5 t.2.length t)).all (fun t => labelFree t.2) = true
  · refine ⟨L₀.flatMap fun t => elimNP t.2.length ((C t.1, t.2) : PTerm _),
      L₁.flatMap fun t => elimNP t.2.length ((C t.1, t.2) : PTerm _), ?_, fun d => ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs <;>
      · obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
        obtain ⟨t', ht', e⟩ := hlen t (by simp [ht])
        refine ⟨t', ht', ?_⟩
        have := natDegree_elimNP_le _ _ s hst
        simp only [natDegree_C, zero_add] at this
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
      simp only [fsum, wordEnv, rules_γ, List.map_map, Function.comp_def, PTerm.eval]
  · refine ⟨[], [], by simp, fun d => ?_⟩
    rw [uncrossSplitEps_eq_of_five h5 d, ← hL₀, ← hL₁, if_neg hc]
    simp

namespace GE

open Chain Polynomial

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y13e] The `r = 2` chain matrix [GE.E24l] is separable in `d`:** in the scheme
`r = 2` (`H.extra = true`), for every hard split, loop momentum, `η` and `ξ`,
`chainMatTD = ∑_{k ≤ 18|hs|} d^k A₀ₖ + l_reg² (d − 4)⁻¹ ∑_{k ≤ 18|hs|} d^k A₁ₖ` with `Aₚₖ` free
of `d` (`p = false`: degree-`0` part, `p = true`: `l_ε²` part of [N.E2]). -/
theorem chainMatTD_eq_sep_r2 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    ∃ A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ, ∀ d : ℂ,
      chainMatTD t H η d pm hs μT =
        ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ((d - 4)⁻¹ • ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A true k) := by
  have hlen := len_chainMatTD_line t H η pm hs μT
  obtain ⟨W₀, W₁, hW, hd⟩ := flatMatD_eq_sep_r2 H hx
    (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))
  set M : PTerm (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun s =>
    (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod with hM
  refine ⟨fun p k => ((if p then W₁ else W₀).map fun s => s.1.coeff k • M s).sum, fun d => ?_⟩
  have hdeg : ∀ s ∈ W₀ ++ W₁, (s.1 : ℂ[X]).natDegree ≤ 18 * hs.length := fun s hs' => by
    obtain ⟨u, hu, hdeg⟩ := hW s hs'
    exact hdeg.trans (hlen u hu)
  have h1 : (W₁.map fun s => ((d - 4)⁻¹ * s.1.eval d) • M s).sum =
      (d - 4)⁻¹ • (W₁.map fun s => s.1.eval d • M s).sum := by
    rw [List.smul_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun s _ => by simp [mul_smul])
  rw [chainMatTD_eq_flat, hd d, h1,
    list_sum_eval_smul M (fun s => s.1) _ d W₀ fun s hs' => hdeg s (List.mem_append_left _ hs'),
    list_sum_eval_smul M (fun s => s.1) _ d W₁ fun s hs' => hdeg s (List.mem_append_right _ hs')]
  rfl

/-- **[R.15a.3.E.h2y13e]** Coefficient matrices of [R.15a.3.E.h2y13e] (a choice). -/
noncomputable def chainCoeffR2 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ :=
  Classical.choose (chainMatTD_eq_sep_r2 t H hx η pm hs μT)

/-- **[R.15a.3.E.h2y13e]** The defining property of `chainCoeffR2`. -/
theorem chainMatTD_eq_chainCoeffR2 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (d : ℂ) :
    chainMatTD t H η d pm hs μT =
      ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • chainCoeffR2 t H hx η pm hs μT false k +
        (H.lsq : ℂ) • ((d - 4)⁻¹ • ∑ k ∈ Finset.range (18 * hs.length + 1),
          d ^ k • chainCoeffR2 t H hx η pm hs μT true k) :=
  Classical.choose_spec (chainMatTD_eq_sep_r2 t H hx η pm hs μT) d

/-- **[R.15a.3.E.h2y13f] Coefficients of the `r = 2` `ε`-split**, index `j = (b, p, k)`: the
coefficient [R.15c.1.h109] of `(b, k)` (projector part × `d^k`), times `(d − 4)⁻¹` for the
`l_ε²` part `p = true`, at `d = 4 − 2ε`. -/
noncomputable def splitCoeffR2 (t : Term Γ) (j : Bool × Bool × ℕ) (ε : ℂ) : ℂ :=
  splitCoeff t (j.1, j.2.2) ε * (if j.2.1 then ((4 - 2 * ε) - 4)⁻¹ else 1)

/-- **[R.15a.3.E.h2y13f] Pieces of the `r = 2` `ε`-split** of [GE.E26]: as [R.15c.1.h112] with the
coefficient matrix [R.15a.3.E.h2y13e] of `(p, k)`, times `l_reg²` for `p = true`. -/
noncomputable def splitPieceR2 (t : Term Γ) (hs : List (Fin Γ.g.nH)) (j : Bool × Bool × ℕ)
    (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) : ℂ :=
  let tE := t
  let t := t.factorTerm
  match (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target), hs.head?, hs.getLast? with
  | some vT, some h0, some hk =>
    (if j.2.1 then (H.lsq : ℂ) else 1) *
    ((1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t σ * targetFactor tE σ H.loops vT *
            chainCoeffR2 t H hx η (if j.1 then .momenta else .metric) hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) j.2.1 j.2.2
              (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1)
              (spin4 (Γ.g.field h0) (σ h0).1))
  | _, _, _ => 0

/-- **[R.15a.3.E.h2y13g] The `r = 2` pre-integrand of a single-chain term is a finite `ε`-split:**
for a DIS term (no PDF operator) with open chain `hs` and any hard split in the scheme `r = 2`
(the [GE.E30b] input, `l_reg² = −σ tt`), [GE.E26] at `d = 4 − 2ε` is `∑ⱼ cⱼ(ε) pⱼ(H, η)` over
`j ∈ Bool × Bool × {0, …, 18|hs|}` with the coefficients [R.15a.3.E.h2y13f] and pieces that do
not depend on `ε`. Every gauge parameter `ξ`. -/
theorem preIntegrandD_eq_split_r2 (t : Term Γ) (hpdf : t.kin.pdf = none)
    {hs : List (Fin Γ.g.nH)} (hoc : openChain t = some hs) (ε : ℂ) (H : HardSplit Γ)
    (hx : H.extra = true) (η : ℝ) :
    preIntegrandD t H η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
          Finset.range (18 * hs.length + 1)),
        splitCoeffR2 t j ε * splitPieceR2 t hs j H hx η := by
  classical
  rcases hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · exfalso
    unfold openChain at hoc
    simp [hv] at hoc
  rcases hh0 : hs.head? with _ | h0
  · simp [preIntegrandD, splitPieceR2, hpdf, hoc, hv, hh0]
  rcases hhk : hs.getLast? with _ | hk
  · simp [preIntegrandD, splitPieceR2, hpdf, hoc, hv, hh0, hhk]
  simp only [preIntegrandD, splitPieceR2, hpdf, hoc, hv, hh0, hhk, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, chainMatTD_eq_chainCoeffR2 (hx := hx), Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_product, Fintype.sum_bool,
    splitCoeffR2, splitCoeff, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.range (18 * hs.length + 1)),
    Finset.sum_comm (s := Finset.range (18 * hs.length + 1)),
    Finset.sum_comm (s := Finset.range (18 * hs.length + 1)),
    Finset.sum_comm (s := Finset.range (18 * hs.length + 1))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **[R.15a.3.E.h2y13h] The degree-`0` coefficients of the `r = 2` split are complex
differentiable at `ε = 0`.** -/
theorem differentiableAt_splitCoeffR2_false (t : Term Γ) (b : Bool) (k : ℕ) :
    DifferentiableAt ℂ (splitCoeffR2 t (b, false, k)) 0 := by
  have h : splitCoeffR2 t (b, false, k) = splitCoeffR0 t (b, false, k) := by
    funext ε; simp [splitCoeffR2, splitCoeffR0]
  rw [h]; exact differentiableAt_splitCoeffR0 t _

/-- **[R.15a.3.E.h2y13h] The `l_ε²` coefficients of the `r = 2` split times `ε`:** for `ε ≠ 0`,
`ε · c_{(b, true, k)}(ε) = −½ c_{(b, false, k)}(ε)`, a function differentiable at `ε = 0`
([R.15a.3.E.h2y13h]). So `sepFactor j · c_{(b, true, k)}` (`j ≥ 1`) extends differentiably. -/
theorem mul_splitCoeffR2_true (t : Term Γ) (b : Bool) (k : ℕ) {ε : ℂ} (hε : ε ≠ 0) :
    ε * splitCoeffR2 t (b, true, k) ε = -(1 / 2) * splitCoeffR2 t (b, false, k) ε := by
  simp only [splitCoeffR2, ↓reduceIte, Bool.false_eq_true, mul_one]
  rw [show (4 - 2 * ε) - 4 = -2 * ε by ring]
  field_simp

end GE

end DISFact
