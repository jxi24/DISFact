import DISFact.Graphs.ChainMatPoly
import DISFact.DimReg.UVSubtraction

/-!
# [R.15a.3.E.h2k2] The `r = 0` flat-line reduction is separable in `d` (B67, "E.h2 h2k/h2l")

The UV input [GE.E30a] `uvBarInput` evaluates the chain in the `r = 0` pipeline [N.U12]
(`H.extra = false`) with `l_reg² = −t ≠ 0`. There the CDR [N.U11] of a term with two `l̸_T` carries
the coefficient `c/(d − 2)`, so the reduction is not polynomial in `d` (unlike the `r = 2`,
`l_reg² = 0` case [R.15c.1.h98]) but it is separable:
`flatMatD H d ts = ∑ₛ Pₛ(d) γ(v₁)⋯γ(vₖ) + l_reg² · (d − 2)⁻¹ ∑ₛ Qₛ(d) γ(v₁)⋯γ(vₖ)`
with polynomials `Pₛ`, `Qₛ` and atom lists that do not depend on `d` ([R.15a.3.E.h2k2d]).

The gluon terms [GE.E23a] enter only through the (`d`-free) coefficients of `ts`, so every lemma
here holds for every gauge parameter `ξ`.
-/

namespace DISFact

namespace Chain

open Polynomial

variable {V : Type*}

/-- **[R.15a.3.E.h2k2a] CDR [N.U11] at `d` is CDR at `d = 3` with the `l_T²` part rescaled by
`(d − 2)⁻¹`.** -/
theorem cdrTerm_eq_map_three (n nb : V) (d : ℂ) (t : FTerm V) :
    cdrTerm n nb d t = (cdrTerm n nb 3 t).map
      (fun p => (p.1, p.2.map fun s => ((d - 2)⁻¹ * s.1, s.2))) := by
  unfold cdrTerm
  split_ifs
  · rfl
  · rfl
  · split
    · norm_num [div_eq_inv_mul, mul_neg]
    · rfl
  · rfl

/-- **[R.15a.3.E.h2k2a]** The same for a list of terms (`List.mapM`). -/
theorem mapM_cdrTerm_eq_map_three (n nb : V) (d : ℂ) : ∀ ts : List (FTerm V),
    ts.mapM (cdrTerm n nb d) = (ts.mapM (cdrTerm n nb 3)).map
      (List.map fun p => (p.1, p.2.map fun s => ((d - 2)⁻¹ * s.1, s.2)))
  | [] => rfl
  | t :: ts => by
    simp only [List.mapM_cons, cdrTerm_eq_map_three n nb d t, mapM_cdrTerm_eq_map_three n nb d ts]
    rcases cdrTerm n nb 3 t with _ | p <;> rcases ts.mapM (cdrTerm n nb 3) with _ | qs <;> rfl

/-- **[R.15a.3.E.h2k2b] Elimination [N.U8] with polynomial coefficients is linear in the
coefficient.** -/
theorem elimNP_mul (a : ℂ[X]) : ∀ (n : ℕ) (t : PTerm V),
    elimNP n ((a * t.1, t.2) : PTerm V) = (elimNP n t).map fun s => (a * s.1, s.2)
  | 0, t => by simp [elimNP]
  | n + 1, t => by
    simp only [elimNP]
    rcases pickLabel t.2 with _ | b
    · simp
    · have h : elimTermP b ((a * t.1, t.2) : PTerm V) =
          (elimTermP b t).map fun s => (a * s.1, s.2) := by
        unfold elimTermP
        rcases splitPair b t.2 with _ | ⟨L, M, R⟩
        · simp
        · simp [mul_assoc]
      simp only [h, List.flatMap_map, List.map_flatMap]
      exact congrArg (fun f => List.flatMap f (elimTermP b t)) (funext fun s => elimNP_mul a n s)

/-- **[R.15a.3.E.h2k2b]** Elimination at `d` of a list rescaled by `k`: the polynomial
elimination of the unscaled list, evaluated at `d` and rescaled. -/
theorem flatMap_elimN_scale (d k : ℂ) (L : List (FTerm V)) :
    (L.map fun s => (k * s.1, s.2)).flatMap (fun t => elimN d t.2.length t) =
      (L.flatMap fun t => elimNP t.2.length ((C t.1, t.2) : PTerm V)).map
        fun s => (k * s.1.eval d, s.2) := by
  simp only [List.flatMap_map, List.map_flatMap]
  refine congrArg (fun f => List.flatMap f L) (funext fun t => ?_)
  rw [elimN_const, show C (k * t.1) = C k * (C t.1, t.2).1 by simp [C_mul],
    elimNP_mul (C k) t.2.length ((C t.1, t.2) : PTerm V), List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp [PTerm.eval]

/-- **[R.15a.3.E.h2k2b]** Elimination at `d` of a `d`-free list: the polynomial elimination
evaluated at `d`. -/
theorem flatMap_elimN_eval (d : ℂ) (L : List (FTerm V)) :
    L.flatMap (fun t => elimN d t.2.length t) =
      (L.flatMap fun t => elimNP t.2.length ((C t.1, t.2) : PTerm V)).map (PTerm.eval d) := by
  simp only [List.map_flatMap]
  exact congrArg (fun f => List.flatMap f L) (funext fun t => elimN_const d t.1 t.2.length t.2)

/-- **[R.15a.3.E.h2k2c] Output of the `r = 0` pipeline [N.U12] in terms of `d = 3`:** if CDR at
`d = 3` succeeds with parts `parts₃`, the pipeline at `d` is the elimination at `d` of the
degree-`0` parts and of the `(d − 2)⁻¹`-rescaled `l_T²` parts of `parts₃`, under one label-free
check whose outcome does not depend on `d`. -/
theorem uncrossSplit_eq_of_three {n nb : V} {ts : List (FTerm V)}
    {parts : List (List (FTerm V) × List (FTerm V))} (h3 : ts.mapM (cdrTerm n nb 3) = some parts)
    (d : ℂ) :
    uncrossSplit n nb d ts =
      if ((parts.map Prod.fst).flatten.flatMap (fun t => elimN 3 t.2.length t) ++
          (parts.map Prod.snd).flatten.flatMap (fun t => elimN 3 t.2.length t)).all
            (fun t => labelFree t.2) then
        some ((parts.map Prod.fst).flatten.flatMap (fun t => elimN d t.2.length t),
          ((parts.map Prod.snd).flatten.map fun s => ((d - 2)⁻¹ * s.1, s.2)).flatMap
            (fun t => elimN d t.2.length t))
      else none := by
  have key : ∀ l : List (FTerm V),
      l.all (fun t => labelFree t.2) = (l.map Prod.snd).all labelFree :=
    fun l => by simp [List.all_map, Function.comp_def]
  have hfst : ((parts.map fun p => (p.1, p.2.map fun s => ((d - 2)⁻¹ * s.1, s.2))).map
      Prod.fst).flatten = (parts.map Prod.fst).flatten := by
    simp [List.map_map, Function.comp_def]
  have hsnd : ((parts.map fun p => (p.1, p.2.map fun s => ((d - 2)⁻¹ * s.1, s.2))).map
      Prod.snd).flatten = (parts.map Prod.snd).flatten.map fun s => ((d - 2)⁻¹ * s.1, s.2) := by
    simp [List.map_map, Function.comp_def, List.map_flatten]
  have hs0 := flatMap_elimN_shape d 3 (parts.map Prod.fst).flatten (parts.map Prod.fst).flatten rfl
  have hs1 := flatMap_elimN_shape d 3
    ((parts.map Prod.snd).flatten.map fun s => ((d - 2)⁻¹ * s.1, s.2))
    (parts.map Prod.snd).flatten (by simp [List.map_map, Function.comp_def])
  unfold uncrossSplit
  rw [mapM_cdrTerm_eq_map_three, h3]
  simp only [Option.map_some]
  rw [hfst, hsnd, key, key, List.map_append, List.map_append, hs0, hs1]

/-- **[R.15a.3.E.h2k2c]** `splitLT` removes exactly one atom. -/
theorem splitLT_length : ∀ {w A B : List (Atom V)}, splitLT w = some (A, B) →
    w.length = A.length + B.length + 1
  | [], A, B, h => by simp [splitLT] at h
  | a :: w, A, B, h => by
    unfold splitLT at h
    split_ifs at h
    · cases h; simp
    · rcases h2 : splitLT w with _ | ⟨A', B'⟩ <;> rw [h2] at h <;> simp only [Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [splitLT_length h2]; omega

/-- **[R.15a.3.E.h2k2c]** CDR [N.U11] keeps the length of every term. -/
theorem cdrTerm_length {n nb : V} {d : ℂ} {t : FTerm V} {p : List (FTerm V) × List (FTerm V)}
    (h : cdrTerm n nb d t = some p) : ∀ s ∈ p.1 ++ p.2, s.2.length = t.2.length := by
  unfold cdrTerm at h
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
        rcases hs with rfl | rfl | rfl <;> simp <;> omega

/-- **[R.15a.3.E.h2k2c]** Every part of a successful `List.mapM` of CDR comes from a term. -/
theorem mem_of_mapM_cdrTerm {n nb : V} {d : ℂ} : ∀ {ts : List (FTerm V)}
    {parts : List (List (FTerm V) × List (FTerm V))}, ts.mapM (cdrTerm n nb d) = some parts →
      ∀ q ∈ parts, ∃ t ∈ ts, cdrTerm n nb d t = some q
  | [], parts, h, q, hq => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hq
  | t :: ts, parts, h, q, hq => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    rcases h1 : cdrTerm n nb d t with _ | p
    · rw [h1] at h; simp at h
    · rcases h2 : ts.mapM (cdrTerm n nb d) with _ | qs
      · rw [h1, h2] at h; simp at h
      · rw [h1, h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨t, List.mem_cons_self .., h1⟩
        · obtain ⟨t', ht', e⟩ := mem_of_mapM_cdrTerm h2 q hq
          exact ⟨t', List.mem_cons_of_mem _ ht', e⟩

/-- **[R.15a.3.E.h2k2c]** Label-freeness transfers between lists with the same atoms. -/
theorem labelFree_of_shape {X Y : List (FTerm V)} (h : X.map Prod.snd = Y.map Prod.snd)
    (hY : ∀ t ∈ Y, labelFree t.2 = true) : ∀ t ∈ X, labelFree t.2 = true := by
  intro t ht
  have : t.2 ∈ Y.map Prod.snd := h ▸ List.mem_map_of_mem ht
  obtain ⟨y, hy, he⟩ := List.mem_map.1 this
  rw [← he]; exact hY y hy

end Chain

open Chain Polynomial in
/-- **[R.15a.3.E.h2k2d] The `r = 0` flat-line reduction is separable in `d`:** in the scheme
`r = 0` ([N.U12], `H.extra = false`) and any `l_reg²`, [GE.E24g] `flatMatD H d ts` is
`∑ₛ Pₛ(d) γ(v₁)⋯γ(vₖ) + l_reg² ∑ₛ (d − 2)⁻¹ Qₛ(d) γ(v₁)⋯γ(vₖ)` for lists of polynomials and
label-free atom lists that do not depend on `d`, each polynomial of degree at most the length of
a term of `ts`. Holds for every `d` (at `d = 2` both sides use `(0 : ℂ)⁻¹ = 0`). -/
theorem GE.flatMatD_eq_sep_r0 {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ)
    (hx : H.extra = false) (ts : List (FTerm (Fin 4 → ℂ))) :
    ∃ W₀ W₁ : List (PTerm (Fin 4 → ℂ)),
      (∀ s ∈ W₀ ++ W₁, ∃ t ∈ ts, s.1.natDegree ≤ t.2.length) ∧
      ∀ d, GE.flatMatD H d ts = (W₀.map fun s => s.1.eval d •
        (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum +
        (H.lsq : ℂ) • (W₁.map fun s => ((d - 2)⁻¹ * s.1.eval d) •
          (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum := by
  classical
  unfold GE.flatMatD
  generalize hn : ts.filter (fun t => decide (t.1 ≠ 0)) = nonzero
  simp only [hx, Bool.false_eq_true, ↓reduceIte]
  rcases h3 : nonzero.mapM (cdrTerm FourD.nP FourD.nM 3) with _ | parts
  · refine ⟨[], [], by simp, fun d => ?_⟩
    rw [show uncrossSplit FourD.nP FourD.nM d nonzero = none by
      unfold uncrossSplit; rw [mapM_cdrTerm_eq_map_three, h3]; rfl]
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
    obtain ⟨t, ht, e⟩ := mem_of_mapM_cdrTerm h3 q hq
    refine ⟨t, ?_, cdrTerm_length e s hsq⟩
    rw [← hn] at ht
    exact List.mem_of_mem_filter ht
  by_cases hc : (L₀.flatMap (fun t => elimN 3 t.2.length t) ++
      L₁.flatMap (fun t => elimN 3 t.2.length t)).all (fun t => labelFree t.2) = true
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
    · rw [uncrossSplit_eq_of_three h3 d, ← hL₀, ← hL₁, if_pos hc]
      simp only [List.all_append, Bool.and_eq_true, List.all_eq_true] at hc
      have hlf0 := labelFree_of_shape (flatMap_elimN_shape d 3 L₀ L₀ rfl) hc.1
      have hlf1 := labelFree_of_shape (flatMap_elimN_shape d 3
        (L₁.map fun s => ((d - 2)⁻¹ * s.1, s.2)) L₁
        (by simp [List.map_map, Function.comp_def])) hc.2
      dsimp only
      rw [eval_toWord _ (fun _ => 0) 0 _ hlf0, eval_toWord _ (fun _ => 0) 0 _ hlf1,
        flatMap_elimN_eval, flatMap_elimN_scale]
      simp only [fsum, wordEnv, rules_γ, List.map_map, Function.comp_def, PTerm.eval]
  · refine ⟨[], [], by simp, fun d => ?_⟩
    rw [uncrossSplit_eq_of_three h3 d, ← hL₀, ← hL₁, if_neg hc]
    simp

namespace GE

open Chain Polynomial

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2k2e] The `r = 0` chain matrix [GE.E24l] is separable in `d`:** in the scheme
`r = 0` (`H.extra = false`), for every hard split, loop momentum, `η` and `ξ`,
`chainMatTD = ∑_{k ≤ 18|hs|} d^k A₀ₖ + l_reg² (d − 2)⁻¹ ∑_{k ≤ 18|hs|} d^k A₁ₖ` with `Aₚₖ` free
of `d` (`p = false`: degree-`0` part, `p = true`: `l_T²` part of [N.U12]). -/
theorem chainMatTD_eq_sep_r0 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = false) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    ∃ A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ, ∀ d : ℂ,
      chainMatTD t H η d pm hs μT =
        ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ((d - 2)⁻¹ • ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A true k) := by
  have hlen := len_chainMatTD_line t H η pm hs μT
  obtain ⟨W₀, W₁, hW, hd⟩ := flatMatD_eq_sep_r0 H hx
    (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))
  set M : PTerm (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun s =>
    (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod with hM
  refine ⟨fun p k => ((if p then W₁ else W₀).map fun s => s.1.coeff k • M s).sum, fun d => ?_⟩
  have hdeg : ∀ s ∈ W₀ ++ W₁, (s.1 : ℂ[X]).natDegree ≤ 18 * hs.length := fun s hs' => by
    obtain ⟨u, hu, hdeg⟩ := hW s hs'
    exact hdeg.trans (hlen u hu)
  have h1 : (W₁.map fun s => ((d - 2)⁻¹ * s.1.eval d) • M s).sum =
      (d - 2)⁻¹ • (W₁.map fun s => s.1.eval d • M s).sum := by
    rw [List.smul_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun s _ => by simp [mul_smul])
  rw [chainMatTD_eq_flat, hd d, h1,
    list_sum_eval_smul M (fun s => s.1) _ d W₀ fun s hs' => hdeg s (List.mem_append_left _ hs'),
    list_sum_eval_smul M (fun s => s.1) _ d W₁ fun s hs' => hdeg s (List.mem_append_right _ hs')]
  rfl

/-- **[R.15a.3.E.h2k2e]** Coefficient matrices of [R.15a.3.E.h2k2e] (a choice). -/
noncomputable def chainCoeffR0 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = false) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ :=
  Classical.choose (chainMatTD_eq_sep_r0 t H hx η pm hs μT)

/-- **[R.15a.3.E.h2k2e]** The defining property of `chainCoeffR0`. -/
theorem chainMatTD_eq_chainCoeffR0 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = false) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (d : ℂ) :
    chainMatTD t H η d pm hs μT =
      ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • chainCoeffR0 t H hx η pm hs μT false k +
        (H.lsq : ℂ) • ((d - 2)⁻¹ • ∑ k ∈ Finset.range (18 * hs.length + 1),
          d ^ k • chainCoeffR0 t H hx η pm hs μT true k) :=
  Classical.choose_spec (chainMatTD_eq_sep_r0 t H hx η pm hs μT) d

/-- **[R.15a.3.E.h2k2f] Coefficients of the `r = 0` `ε`-split**, index `j = (b, p, k)`: the
coefficient [R.15c.1.h109] of `(b, k)` (projector part × `d^k`), times `(d − 2)⁻¹` for the
`l_T²` part `p = true`, at `d = 4 − 2ε`. -/
noncomputable def splitCoeffR0 (t : Term Γ) (j : Bool × Bool × ℕ) (ε : ℂ) : ℂ :=
  splitCoeff t (j.1, j.2.2) ε * (if j.2.1 then ((4 - 2 * ε) - 2)⁻¹ else 1)

/-- **[R.15a.3.E.h2k2f] The coefficients [R.15a.3.E.h2k2f] are complex differentiable at
`ε = 0`** (poles only at `d = 2`). -/
theorem differentiableAt_splitCoeffR0 (t : Term Γ) (j : Bool × Bool × ℕ) :
    DifferentiableAt ℂ (splitCoeffR0 t j) 0 := by
  rcases j with ⟨b, p, k⟩
  unfold splitCoeffR0 splitCoeff
  dsimp only
  generalize t.factorTerm.kin.i = i
  cases b <;> cases p <;> cases i <;>
    simp only [photonSplit, div_eq_mul_inv, mul_inv, one_mul,
      Bool.false_eq_true, ↓reduceIte] <;>
    fun_prop (disch := norm_num)

/-- **[R.15a.3.E.h2k2f] Pieces of the `r = 0` `ε`-split** of [GE.E26]: as [R.15c.1.h112] with the
coefficient matrix [R.15a.3.E.h2k2e] of `(p, k)`, times `l_reg²` for `p = true`. -/
noncomputable def splitPieceR0 (t : Term Γ) (hs : List (Fin Γ.g.nH)) (j : Bool × Bool × ℕ)
    (H : HardSplit Γ) (hx : H.extra = false) (η : ℝ) : ℂ :=
  let tE := t
  let t := t.factorTerm
  match (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target), hs.head?, hs.getLast? with
  | some vT, some h0, some hk =>
    (if j.2.1 then (H.lsq : ℂ) else 1) *
    ((1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t σ * targetFactor tE σ H.loops vT *
            chainCoeffR0 t H hx η (if j.1 then .momenta else .metric) hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) j.2.1 j.2.2
              (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1)
              (spin4 (Γ.g.field h0) (σ h0).1))
  | _, _, _ => 0

/-- **[R.15a.3.E.h2k2g] The `r = 0` pre-integrand of a single-chain term is a finite `ε`-split:**
for a DIS term (no PDF operator) with open chain `hs` and any hard split in the scheme `r = 0`
(the [GE.E30a] input, `l_reg² = −t`), [GE.E26] at `d = 4 − 2ε` is `∑ⱼ cⱼ(ε) pⱼ(H, η)` over
`j ∈ Bool × Bool × {0, …, 18|hs|}` with the coefficients [R.15a.3.E.h2k2f] (differentiable at
`ε = 0`) and pieces that do not depend on `ε`. Every gauge parameter `ξ`. -/
theorem preIntegrandD_eq_split_r0 (t : Term Γ) (hpdf : t.kin.pdf = none)
    {hs : List (Fin Γ.g.nH)} (hoc : openChain t = some hs) (ε : ℂ) (H : HardSplit Γ)
    (hx : H.extra = false) (η : ℝ) :
    preIntegrandD t H η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
          Finset.range (18 * hs.length + 1)),
        splitCoeffR0 t j ε * splitPieceR0 t hs j H hx η := by
  classical
  rcases hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · exfalso
    unfold openChain at hoc
    simp [hv] at hoc
  rcases hh0 : hs.head? with _ | h0
  · simp [preIntegrandD, splitPieceR0, hpdf, hoc, hv, hh0]
  rcases hhk : hs.getLast? with _ | hk
  · simp [preIntegrandD, splitPieceR0, hpdf, hoc, hv, hh0, hhk]
  simp only [preIntegrandD, splitPieceR0, hpdf, hoc, hv, hh0, hhk, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, chainMatTD_eq_chainCoeffR0 (hx := hx), Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_product, Fintype.sum_bool,
    splitCoeffR0, splitCoeff, Finset.mul_sum]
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

end GE

section Limits

open Filter Topology

/-- **[R.15a.3.E.h2k2h] A limit of a finite combination** (used for the `i0 → 0⁺` limit of
[GE.E30a], the damping limit of [LF.27a] and [G.35s.d5]/[G.35s.d6]): if each `g j → L j`, then
`limUnder (∑ⱼ aⱼ gⱼ) = ∑ⱼ aⱼ Lⱼ`. -/
theorem limUnder_sum_mul_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ} (a : Fin n → ℂ)
    (g : Fin n → α → ℂ) (L : Fin n → ℂ) (h : ∀ j, Tendsto (g j) l (𝓝 (L j))) :
    limUnder l (fun x => ∑ j, a j * g j x) = ∑ j, a j * L j :=
  (tendsto_finsetSum _ fun j _ => (h j).const_mul (a j)).limUnder_eq

/-- **[R.15a.3.E.h2k2h] The `t⁻¹` coefficient [G.35s.d6] of a finite combination:** if eventually
`F = ∑ⱼ aⱼ Gⱼ` and each `Gⱼ = Lⱼ + Aⱼ/t + o(1/t)`, then `uvLogCoeff F = ∑ⱼ aⱼ Aⱼ`. -/
theorem uvLogCoeff_eq_sum_of_tendsto {n : ℕ} (a : Fin n → ℂ) (G : Fin n → ℝ → ℂ) {F : ℝ → ℂ}
    (hF : ∀ᶠ t in atTop, F t = ∑ j, a j * G j t) (L A : Fin n → ℂ)
    (hL : ∀ j, Tendsto (G j) atTop (𝓝 (L j)))
    (hA : ∀ j, Tendsto (fun t : ℝ => (t : ℂ) * (G j t - L j)) atTop (𝓝 (A j))) :
    uvLogCoeff F = ∑ j, a j * A j := by
  have hlead : uvLead F = ∑ j, a j * L j := by
    unfold uvLead
    exact ((tendsto_finsetSum _ fun j _ => (hL j).const_mul (a j)).congr'
      (hF.mono fun t ht => ht.symm)).limUnder_eq
  unfold uvLogCoeff
  rw [hlead]
  refine ((tendsto_finsetSum _ fun j _ => (hA j).const_mul (a j)).congr'
    (hF.mono fun t ht => ?_)).limUnder_eq
  rw [ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Limits

end DISFact
