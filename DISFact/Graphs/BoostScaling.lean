import DISFact.Graphs.BoostEquivariance

/-! # Coefficient-weighted boost equivariance (B59)

[G.38.E40] needs every input term to have the same atom weight. On the PDF ray the
coefficients scale too (propagators `1/(p² + iη)` have degree `−2`, the covariant-gauge term
`k k/k²` has atoms of weight `2` and a coefficient of degree `−4`). Here the term's coefficient
carries the missing power: a term of atom weight `w` is multiplied by `ρ^(k − w)`. Then no
uniformity hypothesis is needed. -/

namespace DISFact

namespace Chain

section Scale

variable {V : Type*}

/-- **[G.38.E42]** Scale the coefficient of a flat term. -/
def fscale (μ : ℂ) (t : FTerm V) : FTerm V := (μ * t.1, t.2)

/-- **[G.38.E42]** Helper (`fscale_fst`). -/
@[simp] theorem fscale_fst (μ : ℂ) (t : FTerm V) : (fscale μ t).1 = μ * t.1 := rfl

/-- **[G.38.E42]** Helper (`fscale_snd`). -/
@[simp] theorem fscale_snd (μ : ℂ) (t : FTerm V) : (fscale μ t).2 = t.2 := rfl

/-- **[G.38.E42]** Eliminating a pair commutes with scaling the coefficient. -/
theorem elimTerm_fscale (d μ : ℂ) (a : ℕ) (t : FTerm V) :
    elimTerm d a (fscale μ t) = (elimTerm d a t).map (fscale μ) := by
  unfold elimTerm
  rw [fscale_snd]
  rcases splitPair a t.2 with _ | ⟨L, M, R⟩
  · rfl
  · simp [fscale, mul_assoc]

/-- **[G.38.E42]** Eliminating all pairs commutes with scaling the coefficient. -/
theorem elimN_fscale (d μ : ℂ) : ∀ (n : ℕ) (t : FTerm V),
    elimN d n (fscale μ t) = (elimN d n t).map (fscale μ)
  | 0, t => rfl
  | n + 1, t => by
    simp only [elimN, fscale_snd]
    rcases pickLabel t.2 with _ | a
    · rfl
    · simp only [elimTerm_fscale, List.flatMap_map, List.map_flatMap, elimN_fscale d μ n]

/-- **[G.38.E42]** The CDR step commutes with scaling the coefficient. -/
theorem cdrTerm_fscale (n nb : V) (d μ : ℂ) (t : FTerm V) :
    cdrTerm n nb d (fscale μ t) =
      (cdrTerm n nb d t).map fun p => (p.1.map (fscale μ), p.2.map (fscale μ)) := by
  unfold cdrTerm
  simp only [fscale_snd, fscale_fst]
  by_cases h0 : ltCount t.2 = 0
  · simp [h0]
  by_cases h1 : ltCount t.2 % 2 = 1
  · simp [h0, h1]
  by_cases h2 : ltCount t.2 = 2
  · simp only [h0, h1, h2, ite_false, ite_true]
    rcases splitLT2 t.2 with _ | ⟨L, M, R⟩
    · rfl
    · simp [fscale, mul_div_assoc]
  · simp [h0, h1, h2]

/-- **[G.38.E42]** Scale a term over `V ⊕ Bool` by `ρ^(k − w)`, `w` its weight [G.38.E37]. -/
noncomputable def wscale (ω : V → ℤ) (k : ℤ) (ρ : ℂ) (t : FTerm (V ⊕ Bool)) :
    FTerm (V ⊕ Bool) :=
  fscale (ρ ^ (k - wbal ω t.2)) t

/-- **[G.38.E42]** Helper (`wscale_snd`). -/
@[simp] theorem wscale_snd (ω : V → ℤ) (k : ℤ) (ρ : ℂ) (t : FTerm (V ⊕ Bool)) :
    (wscale ω k ρ t).2 = t.2 := rfl

/-- **[G.38.E42]** On terms of one weight `j`, `wscale` is the scaling by `ρ^(k − j)`. -/
theorem map_wscale_of_bal (ω : V → ℤ) (k j : ℤ) (ρ : ℂ) (us : List (FTerm (V ⊕ Bool)))
    (h : ∀ u ∈ us, wbal ω u.2 = j) :
    us.map (fscale (ρ ^ (k - j))) = us.map (wscale ω k ρ) :=
  List.map_congr_left fun u hu => by simp [wscale, h u hu]

/-- **[G.38.E42]** The pipeline [N.U12] with symbolic `n, n̄` commutes with `wscale`. -/
theorem uncrossSplit_wscale (ω : V → ℤ) (k : ℤ) (ρ d : ℂ) (ts : List (FTerm (V ⊕ Bool))) :
    uncrossSplit (Sum.inr true) (Sum.inr false) d (ts.map (wscale ω k ρ)) =
      (uncrossSplit (Sum.inr true) (Sum.inr false) d ts).map
        fun p => (p.1.map (wscale ω k ρ), p.2.map (wscale ω k ρ)) := by
  have hc : ∀ t, cdrTerm (Sum.inr true) (Sum.inr false) d (wscale ω k ρ t) =
      (cdrTerm (Sum.inr true) (Sum.inr false) d t).map
        fun p => (p.1.map (wscale ω k ρ), p.2.map (wscale ω k ρ)) := by
    intro t
    rw [wscale, cdrTerm_fscale]
    rcases h : cdrTerm (Sum.inr true) (Sum.inr false) d t with _ | p
    · rfl
    · have hb := cdrTerm_bal ω d _ t rfl h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨map_wscale_of_bal ω k _ ρ _ fun u hu => hb u (List.mem_append_left _ hu),
        map_wscale_of_bal ω k _ ρ _ fun u hu => hb u (List.mem_append_right _ hu)⟩
  have he : ∀ t : FTerm (V ⊕ Bool), elimN d (wscale ω k ρ t).2.length (wscale ω k ρ t) =
      (elimN d t.2.length t).map (wscale ω k ρ) := by
    intro t
    rw [wscale_snd]
    change elimN d t.2.length (fscale (ρ ^ (k - wbal ω t.2)) t) = _
    rw [elimN_fscale]
    exact map_wscale_of_bal ω k _ ρ _ fun u hu => elimN_bal ω d _ _ t rfl u hu
  have hm : ∀ ts : List (FTerm (V ⊕ Bool)),
      (ts.map (wscale ω k ρ)).mapM (cdrTerm (Sum.inr true) (Sum.inr false) d) =
      (ts.mapM (cdrTerm (Sum.inr true) (Sum.inr false) d)).map
        (List.map fun p => (p.1.map (wscale ω k ρ), p.2.map (wscale ω k ρ))) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.mapM_cons, hc, ih]
      rcases cdrTerm (Sum.inr true) (Sum.inr false) d t with _ | p <;>
        rcases ts.mapM (cdrTerm (Sum.inr true) (Sum.inr false) d) with _ | ps <;> rfl
  unfold uncrossSplit
  rw [hm]
  rcases ts.mapM (cdrTerm (Sum.inr true) (Sum.inr false) d) with _ | parts
  · rfl
  · have hl : ∀ l : List (FTerm (V ⊕ Bool)),
        (l.map (wscale ω k ρ)).flatMap (fun t => elimN d t.2.length t) =
        (l.flatMap fun t => elimN d t.2.length t).map (wscale ω k ρ) := by
      intro l
      simp only [List.flatMap_map, List.map_flatMap, he]
    have hf : ∀ g : List (FTerm (V ⊕ Bool)) × List (FTerm (V ⊕ Bool)) → List (FTerm (V ⊕ Bool)),
        (parts.map fun x => (g x).map (wscale ω k ρ)).flatten =
          (parts.map g).flatten.map (wscale ω k ρ) := by
      intro g
      rw [List.map_flatten, List.map_map]
      rfl
    simp only [Option.map_some, List.map_map, Function.comp_def]
    rw [hf (fun x => x.1), hf (fun x => x.2), hl, hl, ← List.map_append, List.all_map]
    simp only [Function.comp_def, wscale_snd]
    rw [apply_ite (Option.map _)]
    rfl

/-- **[G.38.E42]** The pipeline's outputs are label-free. -/
theorem uncrossSplit_labelFree {U : Type*} (n nb : U) (d : ℂ) (ts : List (FTerm U))
    {w₀ w₁ : List (FTerm U)} (h : uncrossSplit n nb d ts = some (w₀, w₁)) :
    ∀ u ∈ w₀ ++ w₁, labelFree u.2 = true := by
  unfold uncrossSplit at h
  rcases hm : ts.mapM (cdrTerm n nb d) with _ | parts <;> rw [hm] at h
  · simp at h
  · dsimp only at h
    split_ifs at h with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact List.all_eq_true.mp hl

/-- **[G.38.E43]** Term-by-term form of [G.38.E38] with `wscale`: no uniform weight needed. -/
theorem fsum_wscale {d ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (k : ℤ) (R₁ Rρ : V ⊕ Bool → Fin 4 → ℂ)
    (hR : ∀ x, Rρ x = ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (R₁ x)) :
    ∀ (w : List (FTerm (V ⊕ Bool))), (∀ u ∈ w, labelFree u.2 = true) →
    fsum (DiracModelD.rules d) 0 0 ((w.map (wscale ω k ρ)).map (ftMap Rρ)) =
      ρ ^ k • (spinB ρ * fsum (DiracModelD.rules d) 0 0 (w.map (ftMap R₁)) * spinBinv ρ)
  | [], _ => by simp [fsum]
  | u :: w, hw => by
    simp only [List.map_cons, fsum_cons, ftMap_fst, ftMap_snd, wscale_snd]
    rw [wordEnv_weighted hρ ω R₁ Rρ hR 0 0 u.2 (hw u (List.mem_cons_self ..)),
      fsum_wscale hρ ω k R₁ Rρ hR w (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
    simp only [wscale, fscale_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul]
    congr 1
    rw [mul_comm _ u.1, mul_assoc, ← zpow_add₀ hρ, sub_add_cancel, mul_comm]

/-- **[G.38.E43]** Helper (`eval_wscale`). -/
theorem eval_wscale {d ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (k : ℤ) (R₁ Rρ : V ⊕ Bool → Fin 4 → ℂ)
    (hR : ∀ x, Rρ x = ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (R₁ x))
    (w : List (FTerm (V ⊕ Bool))) (hw : ∀ u ∈ w, labelFree u.2 = true) :
    (toWord ((w.map (wscale ω k ρ)).map (ftMap Rρ))).eval (DiracModelD.rules d) =
      ρ ^ k • (spinB ρ * (toWord (w.map (ftMap R₁))).eval (DiracModelD.rules d) * spinBinv ρ) := by
  have hlf : ∀ (g : V ⊕ Bool → Fin 4 → ℂ) (w' : List (FTerm (V ⊕ Bool))),
      (∀ u ∈ w', labelFree u.2 = true) → ∀ u ∈ w'.map (ftMap g), labelFree u.2 = true := by
    intro g w' hw' u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [ftMap_snd, labelFree_map]
    exact hw' v hv
  have hw' : ∀ u ∈ w.map (wscale ω k ρ), labelFree u.2 = true := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact hw v hv
  rw [eval_toWord _ 0 0 _ (hlf _ _ hw'), eval_toWord _ 0 0 _ (hlf _ _ hw),
    fsum_wscale hρ ω k R₁ Rρ hR w hw]

/-- **[G.38.E43]** The input of [G.38.E44]: the term `t` at radius `ρ`, with coefficient scaled
by `ρ^(k − w)` (`w` the atom weight) and atoms `ρ^{ω x} B_ρ(g x)`. -/
noncomputable def rayTerm (ω : V → ℤ) (k : ℤ) (ρ : ℂ) (g : V → Fin 4 → ℂ) (t : FTerm V) :
    FTerm (Fin 4 → ℂ) :=
  ftMap (fun x => ρ ^ ω x • boostV ρ (g x)) (fscale (ρ ^ (k - (t.2.map (Atom.wt ω)).sum)) t)

/-- **[G.38.E44]** Weighted boost equivariance of the pipeline without a uniform weight. -/
theorem uncrossSplit_rayTerm {ρ : ℂ} (hρ : ρ ≠ 0) (d : ℂ) (ω : V → ℤ) (k : ℤ)
    (g : V → Fin 4 → ℂ) (ts : List (FTerm V)) :
    (uncrossSplit FourD.nP FourD.nM d (ts.map (rayTerm ω k ρ g))).map (evalPair d) =
      (uncrossSplit FourD.nP FourD.nM d (ts.map (ftMap g))).map fun p =>
        (ρ ^ k • (spinB ρ * (evalPair d p).1 * spinBinv ρ),
          ρ ^ k • (spinB ρ * (evalPair d p).2 * spinBinv ρ)) := by
  set gρ : V → Fin 4 → ℂ := fun x => ρ ^ ω x • boostV ρ (g x)
  have hin : ts.map (rayTerm ω k ρ g) =
      ((ts.map (ftMap Sum.inl)).map (wscale ω k ρ)).map (ftMap (realV gρ)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, rayTerm, wscale, ftMap_snd, wbal_map_inl]
    simp [ftMap, fscale, List.map_map, Function.comp_def, Atom.map_map, realV, gρ]
  have hU1 := uncrossSplit_map (realV g) (Sum.inr true) (Sum.inr false) d
    (ts.map (ftMap Sum.inl))
  have hU2 := uncrossSplit_map (realV gρ) (Sum.inr true) (Sum.inr false) d
    ((ts.map (ftMap Sum.inl)).map (wscale ω k ρ))
  simp only [realV] at hU1 hU2
  rw [map_ftMap_inl] at hU1
  rw [hin, hU1, hU2, uncrossSplit_wscale]
  have hR : ∀ x, realV gρ x = ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (realV g x) := by
    rintro (v | _ | _)
    · rfl
    · simp [realV, Atom.bal, boostV_nM, smul_smul, hρ]
    · simp [realV, Atom.bal, boostV_nP, smul_smul, hρ]
  rcases hU : uncrossSplit (Sum.inr true) (Sum.inr false) d (ts.map (ftMap Sum.inl)) with
    _ | ⟨w₀, w₁⟩
  · rfl
  · have hb := uncrossSplit_labelFree _ _ d _ hU
    simp only [Option.map_some, evalPair, Option.some.injEq, Prod.mk.injEq]
    exact ⟨eval_wscale hρ ω k _ _ hR w₀ (fun u hu => hb u (List.mem_append_left _ hu)),
      eval_wscale hρ ω k _ _ hR w₁ (fun u hu => hb u (List.mem_append_right _ hu))⟩

/-- **[G.38.E45]** `rayTerm` is multiplicative: the product of flat lines [GE.E20] of degrees
`k₁`, `k₂` has degree `k₁ + k₂`. -/
theorem fmul_rayTerm {ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (k₁ k₂ : ℤ) (g : V → Fin 4 → ℂ)
    (a b : List (FTerm V)) :
    (GE.fmul a b).map (rayTerm ω (k₁ + k₂) ρ g) =
      GE.fmul (a.map (rayTerm ω k₁ ρ g)) (b.map (rayTerm ω k₂ ρ g)) := by
  simp only [GE.fmul, List.map_flatMap, List.flatMap_map, List.map_map]
  refine List.flatMap_congr fun t _ => List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply, rayTerm, ftMap, fscale, List.map_append, List.sum_append,
    Prod.mk.injEq, and_true]
  rw [show k₁ + k₂ - ((t.2.map (Atom.wt ω)).sum + (u.2.map (Atom.wt ω)).sum) =
    (k₁ - (t.2.map (Atom.wt ω)).sum) + (k₂ - (u.2.map (Atom.wt ω)).sum) by ring, zpow_add₀ hρ]
  ring

/-- **[G.38.E45]** `rayTerm` commutes with a fixed scalar [GE.E20b]. -/
theorem fsmul_rayTerm (ω : V → ℤ) (k : ℤ) (ρ c : ℂ) (g : V → Fin 4 → ℂ) (a : List (FTerm V)) :
    (GE.fsmul c a).map (rayTerm ω k ρ g) = GE.fsmul c (a.map (rayTerm ω k ρ g)) := by
  simp only [GE.fsmul, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, rayTerm, ftMap, fscale, Prod.mk.injEq, and_true]
  ring

/-- **[G.38.E45]** A scalar of degree `j` (`ρ^j c`) raises the degree by `j`. -/
theorem fsmul_pow_rayTerm {ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (k j : ℤ) (c : ℂ)
    (g : V → Fin 4 → ℂ) (a : List (FTerm V)) :
    GE.fsmul (ρ ^ j * c) (a.map (rayTerm ω k ρ g)) =
      (GE.fsmul c a).map (rayTerm ω (k + j) ρ g) := by
  simp only [GE.fsmul, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, rayTerm, ftMap, fscale, Prod.mk.injEq, and_true]
  rw [show k + j - (t.2.map (Atom.wt ω)).sum = j + (k - (t.2.map (Atom.wt ω)).sum) by ring,
    zpow_add₀ hρ]
  ring

/-- **[G.38.E45]** The unit flat line has degree `0`. -/
theorem fone_rayTerm (ω : V → ℤ) (ρ : ℂ) (g : V → Fin 4 → ℂ) :
    (GE.fone : List (FTerm V)).map (rayTerm ω 0 ρ g) = GE.fone := by
  simp [GE.fone, rayTerm, ftMap, fscale]

/-- **[G.38.E45]** A product of flat lines of degrees `kᵢ` has degree `Σ kᵢ`. -/
theorem foldr_fmul_rayTerm {ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (g : V → Fin 4 → ℂ) :
    ∀ ps : List (ℤ × List (FTerm V)),
      ((ps.map Prod.snd).foldr GE.fmul GE.fone).map (rayTerm ω (ps.map Prod.fst).sum ρ g) =
        (ps.map fun p => p.2.map (rayTerm ω p.1 ρ g)).foldr GE.fmul GE.fone
  | [] => fone_rayTerm ω ρ g
  | p :: ps => by
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [fmul_rayTerm hρ, foldr_fmul_rayTerm hρ ω g ps]

end Scale

end Chain

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38.E44]** [G.38.E40] without a uniform weight: each term's coefficient carries
`ρ^(k − w)`, `w` its atom weight. -/
theorem flatMatD_rayTerm {V : Type*} (H : HardSplit Γ) (hx : H.extra = false) {ρ : ℂ}
    (hρ : ρ ≠ 0) (d : ℂ) (ω : V → ℤ) (k : ℤ) (g : V → Fin 4 → ℂ) (ts : List (Chain.FTerm V)) :
    flatMatD H d (ts.map (Chain.rayTerm ω k ρ g)) =
      ρ ^ k • (Chain.spinB ρ * flatMatD H d (ts.map (Chain.ftMap g)) * Chain.spinBinv ρ) := by
  let ps := ts.filter fun t => decide (t.1 ≠ 0)
  have h := Chain.uncrossSplit_rayTerm hρ d ω k g ps
  have hray : (ts.map (Chain.rayTerm ω k ρ g)).filter (fun t => decide (t.1 ≠ 0)) =
      ps.map (Chain.rayTerm ω k ρ g) := by
    rw [List.filter_map]
    refine congrArg (fun p : Chain.FTerm V → Bool => (ts.filter p).map
      (Chain.rayTerm ω k ρ g)) (funext fun t => ?_)
    by_cases ht : t.1 = 0 <;>
      simp [Function.comp_def, Chain.rayTerm, Chain.ftMap, Chain.fscale, zpow_ne_zero _ hρ, ht]
  simp only [flatMatD, hx, Bool.false_eq_true, ite_false, hray, Chain.filter_ftMap]
  refold_let ps
  rcases hA : Chain.uncrossSplit Chain.FourD.nP Chain.FourD.nM d
      (ps.map (Chain.rayTerm ω k ρ g)) with _ | ⟨a₀, a₁⟩ <;>
    rcases hB : Chain.uncrossSplit Chain.FourD.nP Chain.FourD.nM d (ps.map (Chain.ftMap g)) with
      _ | ⟨b₀, b₁⟩ <;>
    rw [hA, hB] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq, Chain.evalPair] at h
  · simp
  · dsimp only
    rw [h.1, h.2, mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_comm]

open Classical in
/-- **[G.38.E46]** Weights of the vectors on the PDF ray: the Wilson direction `n` has `−1`,
every other vector (line momenta on the ray, plus-only vectors) `+1` ([G.38.E41]). -/
noncomputable def rayW (v : Fin 4 → ℂ) : ℤ := if v = cvec wilsonDir then -1 else 1

/-- **[G.38.E46]** A light-cone vector with `k⁻ ≠ 1` or `k_T ≠ 0` is not the Wilson direction. -/
theorem cvec_ne_wilsonDir (k : LC) (h : k.minus ≠ 1 ∨ k.perp 0 ≠ 0) :
    cvec k ≠ cvec wilsonDir := by
  intro he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h3 := congrFun he 3
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  simp [cvec, LC.toMink, DiracModel4.η, wilsonDir] at h0 h1 h3
  rcases h with h | h
  · apply h
    have h0' : ((k.plus + k.minus : ℝ) : ℂ) = 1 := by
      push_cast; field_simp at h0; linear_combination h0
    have h3' : ((k.plus - k.minus : ℝ) : ℂ) = -1 := by
      push_cast; field_simp at h3; linear_combination h3
    have a : k.plus + k.minus = 1 := by exact_mod_cast h0'
    have b : k.plus - k.minus = -1 := by exact_mod_cast h3'
    linarith
  · exact h (by exact_mod_cast h1)

/-- **[G.38.E46]** The flat line `v̸ + c l̸_T` [GE.E21b] of a ray vector has degree `1` when the
regulated direction is `0` (as at `hardPoint`). -/
theorem momLine_ray {ρ : ℝ} (t : Term Γ) (H₁ Hρ : HardSplit Γ) (h₁ : H₁.dir = 0)
    (hρ' : Hρ.dir = 0) (h : Fin Γ.g.nH) (v₁ vρ : LC)
    (hv : cvec vρ = (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec v₁)) (hn : cvec v₁ ≠ cvec wilsonDir) :
    momLine t Hρ h vρ = (momLine t H₁ h v₁).map (Chain.rayTerm rayW 1 (ρ : ℂ) id) := by
  have hl : ∀ H : HardSplit Γ, H.dir = 0 → ltCoeff t H.dir h = 0 := by
    intro H hH
    simp [ltCoeff, hH]
  simp [momLine, Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map, Chain.Atom.wt, rayW,
    hn, hv, hl _ h₁, hl _ hρ']

/-- **[G.38.E46]** The Wilson direction's flat line has degree `−1`. -/
theorem wilsonLine_ray {ρ : ℝ} (hρ : ρ ≠ 0) :
    ([(1, [Chain.Atom.vec (cvec wilsonDir)])] : List (Chain.FTerm (Fin 4 → ℂ))) =
      [(1, [Chain.Atom.vec (cvec wilsonDir)])].map (Chain.rayTerm rayW (-1) (ρ : ℂ) id) := by
  simp [Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map, Chain.Atom.wt, rayW,
    ← cvec_wilsonDir_scale hρ]

/-- **[G.38.E46]** A plus-only vector's flat line has degree `1`. -/
theorem plusLine_ray {ρ : ℝ} (hρ : ρ ≠ 0) (P : ℝ) :
    ([(1, [Chain.Atom.vec (cvec ⟨P, 0, 0⟩)])] : List (Chain.FTerm (Fin 4 → ℂ))) =
      [(1, [Chain.Atom.vec (cvec ⟨P, 0, 0⟩)])].map (Chain.rayTerm rayW 1 (ρ : ℂ) id) := by
  have hn : cvec ⟨P, 0, 0⟩ ≠ cvec wilsonDir := cvec_ne_wilsonDir _ (Or.inl (by simp))
  simp only [List.map_cons, List.map_nil, Chain.rayTerm, Chain.ftMap, Chain.fscale,
    Chain.Atom.map, Chain.Atom.wt, rayW, hn, ite_false, id, List.sum_cons, List.sum_nil, add_zero,
    sub_self, zpow_zero, mul_one, zpow_one, ← cvec_plus_scale hρ]

/-- **[G.38.E47]** A Feynman denominator [N.P4] of an invariant `ρ² s` at regulator `η` is `ρ²`
times the one of `s` at `η/ρ²` ([G.38.E20]). -/
theorem feynmanDenom_ray {ρ : ℝ} (hρ : ρ ≠ 0) (left : Bool) (s : ℂ) (η : ℝ) :
    Model.SM.feynmanDenom left ((ρ : ℂ) ^ 2 * s) η =
      (ρ : ℂ) ^ 2 * Model.SM.feynmanDenom left s ((ρ ^ 2)⁻¹ * η) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  simp only [Model.SM.feynmanDenom]
  push_cast
  field_simp

/-- **[G.38.E47]** Degree of the quark line [GE.E22] on the PDF ray: `0` on target legs, `1` for
a cut line (`p̸`), `−1` otherwise (`p̸/p²`). -/
def quarkDeg (ho : Fin Γ.g.nH) : ℤ :=
  if (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) then 0
  else if Canon.isCut Γ ho then 1 else -1

/-- **[G.38.E47]** The quark line [GE.E22] at radius `ρ` and regulator `η` is the degree
[`quarkDeg`] copy of the unit-radius line at `η/ρ²`. Hypotheses: no Dirac insertions, line
momenta `ρ B_ρ` of their unit-radius values and not along `n`, squares scaling by `ρ²`, no residue
rule [GE.11g]. -/
theorem quarkLineD_ray {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (H₁ Hρ : HardSplit Γ)
    (h₁ : H₁.dir = 0) (hρ' : Hρ.dir = 0) (η : ℝ) (ho : Fin Γ.g.nH) (hins : ∀ h, t.ins h = 1)
    (hmom : ∀ h, cvec (t.propMom h Hρ.loops) =
      (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec (t.propMom h H₁.loops)))
    (hn : ∀ h, cvec (t.propMom h H₁.loops) ≠ cvec wilsonDir)
    (hsq : sqD t Hρ ho = (ρ : ℂ) ^ 2 * sqD t H₁ ho)
    (hres : t.res ho = none := by exact rfl) :
    quarkLineD t Hρ η ho =
      (quarkLineD t H₁ ((ρ ^ 2)⁻¹ * η) ho).map (Chain.rayTerm rayW (quarkDeg ho) (ρ : ℂ) id) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hm1 : matLine (1 : Matrix (Fin 4) (Fin 4) ℂ) = fone := by simp [matLine]
  simp only [quarkLineD, hins, hm1, hres]
  rw [show quarkDeg ho = 0 + (quarkDeg ho + 0) by ring, Chain.fmul_rayTerm hρc,
    Chain.fmul_rayTerm hρc, Chain.fone_rayTerm]
  congr 2
  unfold quarkDeg
  split_ifs with htg hcut
  · exact (Chain.fone_rayTerm _ _ _).symm
  · exact momLine_ray t H₁ Hρ h₁ hρ' _ _ _ (hmom _) (hn _)
  · exact momLine_ray t H₁ Hρ h₁ hρ' _ _ _ (hmom _) (hn _)
  · rw [momLine_ray t H₁ Hρ h₁ hρ' _ _ _ (hmom _) (hn _), hsq, feynmanDenom_ray hρ,
      show (-1 : ℤ) = 1 + -2 by norm_num, ← Chain.fsmul_pow_rayTerm hρc]
    congr 1
    rw [zpow_neg, zpow_two]
    field_simp

/-- **[G.38.E48]** The degree-`k` copy of a gluon end [GE.E23] on the PDF ray: a label stays,
a flat line is mapped by `rayTerm rayW k ρ id`. -/
noncomputable def GEnd.ray (k : ℤ) (ρ : ℂ) : GEnd → GEnd
  | .label => .label
  | .lin ts => .lin (ts.map (Chain.rayTerm rayW k ρ id))

/-- **[G.38.E48]** A gluon numerator term `b` at radius `ρ` is the degree-`J` copy of the
unit-radius term `a`: coefficient degree `j`, end degrees `k₁, k₂`, `j + k₁ + k₂ = J`. -/
def GTermRay (ρ : ℂ) (J : ℤ) (a b : ℂ × GEnd × GEnd) : Prop :=
  ∃ j k₁ k₂ : ℤ, j + k₁ + k₂ = J ∧ b = (ρ ^ j * a.1, a.2.1.ray k₁ ρ, a.2.2.ray k₂ ρ)

/-- **[G.38.E65]** Gluon-term scaling with end degrees fixed at zero for
labels. Both ends of a term from [GE.E23a] are labels or both are linear. -/
def GTermRayEnds (ρ : ℂ) (J : ℤ) (a b : ℂ × GEnd × GEnd) : Prop :=
  ∃ j k₁ k₂ : ℤ, j + k₁ + k₂ = J ∧
    (a.2.1 = .label ↔ a.2.2 = .label) ∧
    (a.2.1 = .label → k₁ = 0) ∧ (a.2.2 = .label → k₂ = 0) ∧
    b = (ρ ^ j * a.1, a.2.1.ray k₁ ρ, a.2.2.ray k₂ ρ)

/-- **[G.38.E48]** Degree of a gluon line's numerator over denominator [GE.E23a] on the PDF
ray: `0` when cut (`−g`, `k n/(n·k)`), `−2` otherwise (one propagator `1/k²`). -/
def gluonDeg (h : Fin Γ.g.nH) : ℤ := if Canon.isCut Γ h then 0 else -2

/-- **[G.38.E48]** Helper: the propagator coefficient `∓i/(k² ± iη)` [GE.E23a] at radius `ρ` is
`ρ^(-2)` times the unit-radius one at `η/ρ²`. -/
theorem gluonCoeff_ray {ρ : ℝ} (hρ : ρ ≠ 0) (left : Bool) (s : ℂ) (η : ℝ) :
    Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left ((ρ : ℂ) ^ 2 * s) η =
      (ρ : ℂ) ^ (-2 : ℤ) *
        (Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left s ((ρ ^ 2)⁻¹ * η)) := by
  rw [feynmanDenom_ray hρ, zpow_neg, zpow_two]
  ring

set_option hygiene false in
/-- **[G.38.E48]** Closing tactic for one gluon term of [G.38.E48]. -/
local macro "gt_close" : tactic => `(tactic| (
  simp only [GEnd.ray, Chain.fsmul_rayTerm, ← hln, ← hlnb, Prod.mk.injEq, GEnd.lin.injEq,
    and_true, true_and]
  try (simp only [zpow_neg, zpow_ofNat, zpow_zero]; ring)
  done))

/-- **[G.38.E65]** The witnesses for [G.38.E48] record zero degree at each
label and preserve the paired end shapes required by [G.38.E53]. -/
theorem gluonTermsD_ray_ends {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (H₁ Hρ : HardSplit Γ)
    (h₁ : H₁.dir = 0) (hρ' : Hρ.dir = 0) (η : ℝ) (h : Fin Γ.g.nH)
    (hmom : cvec (t.propMom h Hρ.loops) =
      (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec (t.propMom h H₁.loops)))
    (hn : cvec (t.propMom h H₁.loops) ≠ cvec wilsonDir)
    (hplus : (t.propMom h Hρ.loops).plus = (t.propMom h H₁.loops).plus)
    (hsq : sqD t Hρ h = (ρ : ℂ) ^ 2 * sqD t H₁ h) :
    List.Forall₂ (GTermRayEnds (ρ : ℂ) (gluonDeg h))
      (gluonTermsD t H₁ ((ρ ^ 2)⁻¹ * η) h) (gluonTermsD t Hρ η h) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hkl := momLine_ray t H₁ Hρ h₁ hρ' h _ _ hmom hn
  have hnk : (LC.dot wilsonDir (t.propMom h Hρ.loops) : ℂ) =
      LC.dot wilsonDir (t.propMom h H₁.loops) := by
    rw [dot_wilsonDir, dot_wilsonDir, hplus]
  have hnk' : (LC.dot wilsonDir (lcNeg (t.propMom h Hρ.loops)) : ℂ) =
      LC.dot wilsonDir (lcNeg (t.propMom h H₁.loops)) := by
    rw [dot_wilsonDir, dot_wilsonDir]
    simp [lcNeg, hplus]
  have hln := wilsonLine_ray hρ
  have hlnb := plusLine_ray hρ 1
  have hs : Chain.sideConj (Γ.side (Γ.g.vtx h)) (-Complex.I) / ((ρ : ℂ) ^ 2 *
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD t H₁ h) ((ρ ^ 2)⁻¹ * η)) =
      (ρ : ℂ) ^ (-2 : ℤ) * (Chain.sideConj (Γ.side (Γ.g.vtx h)) (-Complex.I) /
        Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD t H₁ h) ((ρ ^ 2)⁻¹ * η)) := by
    rw [zpow_neg, zpow_two]; ring
  unfold gluonTermsD gluonDeg
  simp only [hsq, hkl, hnk, hnk', feynmanDenom_ray hρ]
  split_ifs with hc <;> rcases t.gnum h with _ | _ | _ <;>
    rcases t.gnum (Γ.g.pair h) with _ | _ | _ <;>
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true, hs]
  all_goals try and_intros
  all_goals
    first
    | refine ⟨0, 0, 0, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close
    | refine ⟨0, 1, -1, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close
    | refine ⟨0, -1, 1, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close
    | refine ⟨-2, 0, 0, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close
    | refine ⟨-2, 1, -1, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close
    | refine ⟨-2, -1, 1, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close
    | refine ⟨-4, 1, 1, by norm_num, by simp, by simp, by simp, ?_⟩; gt_close

/-- **[G.38.E48]** The gluon terms [GE.E23a] at radius `ρ` and regulator `η` are degree
[`gluonDeg`] copies of the unit-radius terms at `η/ρ²`. Hypotheses as in [G.38.E47], plus
`n·k = k⁺` fixed along the ray. -/
theorem gluonTermsD_ray {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (H₁ Hρ : HardSplit Γ)
    (h₁ : H₁.dir = 0) (hρ' : Hρ.dir = 0) (η : ℝ) (h : Fin Γ.g.nH)
    (hmom : cvec (t.propMom h Hρ.loops) =
      (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec (t.propMom h H₁.loops)))
    (hn : cvec (t.propMom h H₁.loops) ≠ cvec wilsonDir)
    (hplus : (t.propMom h Hρ.loops).plus = (t.propMom h H₁.loops).plus)
    (hsq : sqD t Hρ h = (ρ : ℂ) ^ 2 * sqD t H₁ h) :
    List.Forall₂ (GTermRay (ρ : ℂ) (gluonDeg h))
      (gluonTermsD t H₁ ((ρ ^ 2)⁻¹ * η) h) (gluonTermsD t Hρ η h) := by
  apply (gluonTermsD_ray_ends hρ t H₁ Hρ h₁ hρ' η h hmom hn hplus hsq).imp
  rintro a b ⟨j, k₁, k₂, hj, _, _, _, he⟩
  exact ⟨j, k₁, k₂, hj, he⟩

/-- **[G.38.E49]** The Wilson direction sees the boost as `ρ⁻¹`: `g(n, B_ρ v) = ρ⁻¹ g(n, v)`
(`B_ρ n = ρ n`, [G.38.E41]). -/
theorem g_wilsonDir_boost {ρ : ℂ} (hρ : ρ ≠ 0) (v : Fin 4 → ℂ) :
    DiracModel4.g (cvec wilsonDir) (Chain.boostV ρ v) =
      ρ⁻¹ * DiracModel4.g (cvec wilsonDir) v := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  simp [DiracModel4.g, cvec, LC.toMink, Chain.boostV, DiracModel4.η, wilsonDir]
  field_simp
  ring

/-- **[G.38.E49]** [GE.E32a] of a degree-`k` flat line has degree `k − 1`: the contraction with
`n` (weight `−1`) lowers the degree by one. -/
theorem ndotLine_ray {ρ : ℂ} (hρ : ρ ≠ 0) (k : ℤ) :
    ∀ ts : List (Chain.FTerm (Fin 4 → ℂ)),
      ndotLine (ts.map (Chain.rayTerm rayW k ρ id)) = ρ ^ (k - 1) * ndotLine ts
  | [] => by simp [ndotLine]
  | t :: ts => by
    have ih := ndotLine_ray hρ k ts
    simp only [ndotLine, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    obtain ⟨c, l⟩ := t
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [Chain.rayTerm, Chain.ftMap, Chain.fscale]
    · cases a with
      | vec v =>
        simp only [Chain.rayTerm, Chain.ftMap, Chain.fscale, List.map_cons, List.map_nil,
          Chain.Atom.map, Chain.Atom.wt, List.sum_cons, List.sum_nil, add_zero, id, map_smul,
          smul_eq_mul, g_wilsonDir_boost hρ]
        rw [show k - 1 = (k - rayW v) + rayW v + (-1) by ring, zpow_add₀ hρ, zpow_add₀ hρ,
          zpow_neg_one]
        ring
      | idx i => simp [Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map]
      | lT => simp [Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map]
    · simp [Chain.rayTerm, Chain.ftMap, Chain.fscale]

/-- **[G.38.E49]** The operator vertex `s γ⁺/2` [GE.E32c] has degree `−1` (`γ⁺ = n̸`). -/
theorem pdfJunction_ray {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℂ) :
    pdfJunction s = (pdfJunction s).map (Chain.rayTerm rayW (-1) (ρ : ℂ) id) := by
  have hw : (⟨0, 1, 0⟩ : LC) = wilsonDir := rfl
  simp [pdfJunction, hw, Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map, Chain.Atom.wt,
    rayW, ← cvec_wilsonDir_scale hρ]

/-- **[G.38.E50]** `List.sections` preserves a pointwise relation. -/
theorem forall₂_sections {α β : Type*} {R : α → β → Prop} :
    ∀ {L : List (List α)} {L' : List (List β)}, List.Forall₂ (List.Forall₂ R) L L' →
      List.Forall₂ (List.Forall₂ R) L.sections L'.sections
  | [], [], .nil => by simp [List.sections]
  | _, _, .cons h₁ h₂ => by
    simp only [List.sections]
    exact List.rel_flatMap (forall₂_sections h₂) fun _ _ hs =>
      List.rel_map (fun _ _ hab => List.Forall₂.cons hab hs) h₁

/-- **[G.38.E50]** Related gluon choices: same line, the term at `ρ` the [`gluonDeg`] copy of
the unit-radius one. -/
def GChRay (ρ : ℂ) (a b : Fin Γ.g.nH × (ℂ × GEnd × GEnd)) : Prop :=
  a.1 = b.1 ∧ GTermRay ρ (gluonDeg a.1) a.2 b.2

/-- **[G.38.E50]** The choices of gluon terms [GE.E32f] at radius `ρ` and at unit radius are
related term by term once each line's terms are ([G.38.E48]). -/
theorem choices_ray (ρ : ℂ) (T₁ Tρ : Fin Γ.g.nH → List (ℂ × GEnd × GEnd))
    (hT : ∀ h, List.Forall₂ (GTermRay ρ (gluonDeg h)) (T₁ h) (Tρ h)) :
    List.Forall₂ (List.Forall₂ (GChRay ρ))
      ((gluonReps (Γ := Γ)).map fun h => (T₁ h).map fun x => (h, x)).sections
      ((gluonReps (Γ := Γ)).map fun h => (Tρ h).map fun x => (h, x)).sections := by
  apply forall₂_sections
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro h _
  exact List.rel_map (fun a b hab => ⟨rfl, hab⟩) (hT h)

/-- **[G.38.E51]** Degree of a selected gluon end after sewing it to a vertex.
A label acquires the Wilson vector at the partner end, while a linear end at
an eikonal vertex is contracted with the Wilson vector there. If both vertices
are eikonal, a label gives zero and may be assigned the same degree. -/
def endDeg (e : GEnd) (k : ℤ) (eik partnerEik : Bool) : ℤ :=
  match e with
  | .label => if partnerEik then -1 else 0
  | .lin _ => if eik then k - 1 else k

/-- **[G.38.E51]** Sewing a selected gluon end to a non-current chain vertex
preserves its ray scaling with the degree prescribed by [G.38.E51]. -/
theorem vertexLineD_ray {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (pm : PhotonMode)
    (ch₁ chρ : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (v : Fin Γ.g.nV)
    (hcurrent : ∀ f, Γ.g.kind v ≠ .current f) (h r : Fin Γ.g.nH)
    (hh : findField Γ v .gluon 0 = some h)
    (a b : ℂ × GEnd × GEnd) (k₁ k₂ : ℤ) (c : ℂ)
    (ha : ch₁.find? (fun e => e.1 == h || Γ.g.pair e.1 == h) = some (r, a))
    (hb : chρ.find? (fun e => e.1 == h || Γ.g.pair e.1 == h) = some (r, b))
    (hray : b = (c, a.2.1.ray k₁ (ρ : ℂ), a.2.2.ray k₂ (ρ : ℂ))) :
    vertexLineD t pm chρ v = (vertexLineD t pm ch₁ v).map
      (Chain.rayTerm rayW
        (endDeg (if r == h then a.2.1 else a.2.2) (if r == h then k₁ else k₂)
          false (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG)) (ρ : ℂ) id) := by
  have hs (e : GEnd) (k : ℤ) :
      (match e.ray k (ρ : ℂ) with
        | .label => if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = VertexKind.eikonalG then
            [(1, [Chain.Atom.vec (cvec wilsonDir)])] else [(1, [Chain.Atom.idx (r : ℕ)])]
        | .lin ts => ts) =
      (match e with
        | .label => if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = VertexKind.eikonalG then
            [(1, [Chain.Atom.vec (cvec wilsonDir)])] else [(1, [Chain.Atom.idx (r : ℕ)])]
        | .lin ts => ts).map
        (Chain.rayTerm rayW
          (endDeg e k false (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == VertexKind.eikonalG)) (ρ : ℂ) id) := by
    cases e with
    | lin ts => rfl
    | label =>
      by_cases he : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = VertexKind.eikonalG
      · simpa [GEnd.ray, endDeg, he] using wilsonLine_ray hρ
      · simp [GEnd.ray, endDeg, he, Chain.rayTerm, Chain.ftMap, Chain.fscale, Chain.Atom.map,
          Chain.Atom.wt]
  obtain ⟨ca, e₁, e₂⟩ := a
  subst b
  cases he : Γ.g.kind v
  case current f => exact (hcurrent f he).elim
  all_goals
    simp only [vertexLineD, he, hh, ha, hb, Chain.fsmul_rayTerm]
    by_cases hr : (r == h) = true
    · cases e₁ with
      | label => simpa only [hr, ite_true, GEnd.ray] using congrArg (fsmul _) (hs .label k₁)
      | lin ts => simpa only [hr, ite_true, GEnd.ray] using congrArg (fsmul _) (hs (.lin ts) k₁)
    · cases e₂ with
      | label => simpa only [hr, Bool.false_eq_true, ite_false, GEnd.ray] using
          congrArg (fsmul _) (hs .label k₂)
      | lin ts => simpa only [hr, Bool.false_eq_true, ite_false, GEnd.ray] using
          congrArg (fsmul _) (hs (.lin ts) k₂)

/-- **[G.38.E52]** Sewing a selected gluon end to an eikonal vertex scales
its scalar factor by the degree prescribed by [G.38.E51]. -/
theorem eikVertexD_ray {ρ : ℂ} (hρ : ρ ≠ 0)
    (ch₁ chρ : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (v : Fin Γ.g.nV)
    (h r : Fin Γ.g.nH) (hh : findField Γ v .gluon 0 = some h)
    (a b : ℂ × GEnd × GEnd) (k₁ k₂ : ℤ) (c : ℂ)
    (ha : ch₁.find? (fun e => e.1 == h || Γ.g.pair e.1 == h) = some (r, a))
    (hb : chρ.find? (fun e => e.1 == h || Γ.g.pair e.1 == h) = some (r, b))
    (hray : b = (c, a.2.1.ray k₁ ρ, a.2.2.ray k₂ ρ)) :
    eikVertexD chρ v = ρ ^
      (endDeg (if r == h then a.2.1 else a.2.2) (if r == h then k₁ else k₂)
        true (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG)) * eikVertexD ch₁ v := by
  let lor : GEnd → ℂ
    | .label => if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG then 0 else 1
    | .lin ts => ndotLine ts
  have hs (e : GEnd) (k : ℤ) : lor (e.ray k ρ) =
      ρ ^ (endDeg e k true (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG)) * lor e := by
    cases e with
    | lin ts => exact ndotLine_ray hρ k ts
    | label =>
      by_cases he : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG <;>
        simp [lor, GEnd.ray, endDeg, he]
  let coupling := Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ))
  have hsew (e : GEnd) (k : ℤ) : coupling * lor (e.ray k ρ) =
      ρ ^ (endDeg e k true (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG)) *
        (coupling * lor e) := by rw [hs, mul_left_comm]
  obtain ⟨ca, e₁, e₂⟩ := a
  subst b
  simp only [eikVertexD, hh, ha, hb]
  by_cases he : (r == h) = true
  · cases e₁ with
    | label => simpa only [he, ite_true, lor, coupling, GEnd.ray] using hsew .label k₁
    | lin ts => simpa only [he, ite_true, lor, coupling, GEnd.ray] using hsew (.lin ts) k₁
  · cases e₂ with
    | label =>
      simpa only [he, Bool.false_eq_true, ite_false, lor, coupling, GEnd.ray] using hsew .label k₂
    | lin ts =>
      simpa only [he, Bool.false_eq_true, ite_false, lor, coupling, GEnd.ray] using hsew (.lin ts) k₂

/-- **[G.38.E53]** For a gluon with two labelled or two linear ends, the sum of the
sewn degrees is lowered by the number of eikonal vertices. Labelled ends each
carry degree zero before sewing. -/
theorem endDeg_pair (a b : GEnd) (ka kb : ℤ) (ea eb : Bool)
    (hshape : (a = .label) ↔ (b = .label))
    (ha : a = .label → ka = 0) (hb : b = .label → kb = 0) :
    endDeg a ka ea eb + endDeg b kb eb ea =
      ka + kb - (if ea then 1 else 0) - (if eb then 1 else 0) := by
  cases a <;> cases b <;> cases ea <;> cases eb <;> simp_all [endDeg] <;> omega

/-- **[G.38.E54]** Taking the trace removes the spinor boost. -/
theorem trace_spinBoost {ρ : ℂ} (hρ : ρ ≠ 0) (k : ℤ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (ρ ^ k • (Chain.spinB ρ * M * Chain.spinBinv ρ)).trace = ρ ^ k * M.trace := by
  rw [Matrix.trace_smul, Matrix.trace_mul_comm (Chain.spinB ρ * M),
    ← mul_assoc, Chain.spinBinv_mul hρ, one_mul, smul_eq_mul]

/-- **[G.38.E54]** A plus-only external quark slash adds one power to the
trace of the boosted chain. -/
theorem trace_spinBoost_mul_plus {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℤ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (P : ℝ) :
    ((ρ : ℂ) ^ k • (Chain.spinB ρ * M * Chain.spinBinv ρ) *
      DiracModel4.γ (cvec ⟨P, 0, 0⟩)).trace =
      (ρ : ℂ) ^ (k + 1) * (M * DiracModel4.γ (cvec ⟨P, 0, 0⟩)).trace := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hs : DiracModel4.γ (cvec ⟨P, 0, 0⟩) =
      (ρ : ℂ) • (Chain.spinB ρ * DiracModel4.γ (cvec ⟨P, 0, 0⟩) * Chain.spinBinv ρ) := by
    have h := congrArg DiracModel4.γ (cvec_plus_scale hρ P)
    simpa only [map_smul, Chain.slash_boost hρc] using h
  conv_lhs => rw [hs]
  have hpow : (ρ : ℂ) ^ k * (ρ : ℂ) = (ρ : ℂ) ^ (k + 1) := by
    rw [zpow_add₀ hρc, zpow_one]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hpow]
  have hm : (Chain.spinB (ρ : ℂ) * M * Chain.spinBinv (ρ : ℂ)) *
      (Chain.spinB (ρ : ℂ) * DiracModel4.γ (cvec ⟨P, 0, 0⟩) * Chain.spinBinv (ρ : ℂ)) =
      Chain.spinB (ρ : ℂ) * (M * DiracModel4.γ (cvec ⟨P, 0, 0⟩)) * Chain.spinBinv (ρ : ℂ) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Chain.spinBinv (ρ : ℂ)),
      Chain.spinBinv_mul hρc, one_mul]
  rw [hm, trace_spinBoost hρc]

/-- **[G.38.E55]** The degree of an open piece of fermion chain is the sum of
its line degrees and the degrees of the vertices between those lines. -/
def chainElemsDeg (hs : List (Fin Γ.g.nH)) (vdeg : Fin Γ.g.nV → ℤ) : ℤ :=
  (hs.map quarkDeg).sum + (hs.tail.map fun h => vdeg (Γ.g.vtx h)).sum

/-- **[G.38.E55]** Assign degrees to the factors in [GE.E24f] in their matrix
order. The counterterm factor is excluded by the interior vertex hypothesis. -/
theorem chainElemsD_ray {ρ : ℂ} (t : Term Γ) (H₁ Hρ : HardSplit Γ) (η₁ ηρ : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch₁ chρ : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (vdeg : Fin Γ.g.nV → ℤ)
    (hq : ∀ h ∈ hs, quarkLineD t Hρ ηρ h = (quarkLineD t H₁ η₁ h).map
      (Chain.rayTerm rayW (quarkDeg h) ρ id))
    (hv : ∀ h ∈ hs.tail, vertexLineD t pm chρ (Γ.g.vtx h) =
      (vertexLineD t pm ch₁ (Γ.g.vtx h)).map (Chain.rayTerm rayW (vdeg (Γ.g.vtx h)) ρ id))
    (hkind : ∀ h ∈ hs.tail, ∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f) :
    ∃ ps : List (ℤ × List (Chain.FTerm (Fin 4 → ℂ))),
      ps.map Prod.snd = chainElemsD t H₁ η₁ pm hs ch₁ ∧
      (ps.map fun p => p.2.map (Chain.rayTerm rayW p.1 ρ id)) =
        chainElemsD t Hρ ηρ pm hs chρ ∧
      (ps.map Prod.fst).sum = chainElemsDeg hs vdeg := by
  cases hs with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons h₀ rest =>
    let ps := rest.reverse.flatMap (fun h =>
      [(quarkDeg h, quarkLineD t H₁ η₁ h), (vdeg (Γ.g.vtx h), vertexLineD t pm ch₁ (Γ.g.vtx h))])
    have hc (H : HardSplit Γ) (h : Fin Γ.g.nH) (hh : h ∈ rest.reverse) :
        ctVertexLineD t H pm h = [] := by
      obtain ⟨f, hf⟩ := hkind h (List.mem_reverse.mp hh)
      simp [ctVertexLineD, hf]
    refine ⟨ps ++ [(quarkDeg h₀, quarkLineD t H₁ η₁ h₀)], ?_, ?_, ?_⟩
    · simp only [ps, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, chainElemsD]
      congr 1
      exact List.flatMap_congr fun h hh => by rw [hc _ h hh, List.append_nil]
    · simp only [ps, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, chainElemsD]
      rw [← hq h₀ (by simp)]
      congr 1
      refine List.flatMap_congr fun h hh => ?_
      have hr := List.mem_reverse.mp hh
      rw [← hq h (List.mem_cons_of_mem _ hr), ← hv h hr, hc _ h hh, List.append_nil]
    · simp only [ps, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, chainElemsDeg, List.tail_cons]
      have hs : ∀ l : List (Fin Γ.g.nH),
          (l.flatMap fun h => [quarkDeg h, vdeg (Γ.g.vtx h)]).sum =
            (l.map quarkDeg).sum + (l.map fun h => vdeg (Γ.g.vtx h)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons h l ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            List.sum_cons, ih, List.map_cons]; omega
      rw [hs]
      simp only [List.map_reverse, List.sum_reverse]
      omega

/-- **[G.38.E56]** The chain [GE.E24d] scales by the sum of its coefficient
degree and all degrees assigned in [G.38.E55]. -/
theorem chainLineD_ray {ρ : ℂ} (hρ : ρ ≠ 0) (t : Term Γ) (H₁ Hρ : HardSplit Γ)
    (η₁ ηρ : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch₁ chρ : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (vdeg : Fin Γ.g.nV → ℤ) (j : ℤ)
    (hq : ∀ h ∈ hs, quarkLineD t Hρ ηρ h = (quarkLineD t H₁ η₁ h).map
      (Chain.rayTerm rayW (quarkDeg h) ρ id))
    (hv : ∀ h ∈ hs.tail, vertexLineD t pm chρ (Γ.g.vtx h) =
      (vertexLineD t pm ch₁ (Γ.g.vtx h)).map (Chain.rayTerm rayW (vdeg (Γ.g.vtx h)) ρ id))
    (hkind : ∀ h ∈ hs.tail, ∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f)
    (hc : (chρ.map fun e => e.2.1).prod = ρ ^ j * (ch₁.map fun e => e.2.1).prod) :
    chainLineD t Hρ ηρ pm hs chρ = (chainLineD t H₁ η₁ pm hs ch₁).map
      (Chain.rayTerm rayW (chainElemsDeg hs vdeg + j) ρ id) := by
  obtain ⟨ps, h₁, h₂, hd⟩ := chainElemsD_ray t H₁ Hρ η₁ ηρ pm hs ch₁ chρ vdeg hq hv hkind
  simp only [chainLineD, hc, ← h₁, ← h₂, ← hd, ← Chain.foldr_fmul_rayTerm hρ]
  exact Chain.fsmul_pow_rayTerm hρ _ _ _ _ _ _

/-- **[G.38.E57]** A PDF line scales by its two chain degrees, the junction
degree, and the degree of the gluon coefficients and eikonal vertices. -/
theorem pdfLineD_ray {ρ : ℝ} (hρ : ρ ≠ 0) (t : Term Γ) (H₁ Hρ : HardSplit Γ)
    (η₁ ηρ : ℝ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (ch₁ chρ : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (vdeg : Fin Γ.g.nV → ℤ) (j : ℤ)
    (hq : ∀ h ∈ hs₁ ++ hs₂, quarkLineD t Hρ ηρ h = (quarkLineD t H₁ η₁ h).map
      (Chain.rayTerm rayW (quarkDeg h) (ρ : ℂ) id))
    (hv : ∀ h ∈ hs₁.tail ++ hs₂.tail, vertexLineD t .metric chρ (Γ.g.vtx h) =
      (vertexLineD t .metric ch₁ (Γ.g.vtx h)).map
        (Chain.rayTerm rayW (vdeg (Γ.g.vtx h)) (ρ : ℂ) id))
    (hkind : ∀ h ∈ hs₁.tail ++ hs₂.tail, ∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f)
    (hc :
      let coeff (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) := (ch.map fun e => e.2.1).prod *
        (((List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG).map
          (eikVertexD ch)).prod
      coeff chρ = (ρ : ℂ) ^ j * coeff ch₁) :
    pdfLineD t Hρ ηρ hs₁ hs₂ s chρ = (pdfLineD t H₁ η₁ hs₁ hs₂ s ch₁).map
      (Chain.rayTerm rayW (chainElemsDeg hs₂ vdeg - 1 + chainElemsDeg hs₁ vdeg + j) (ρ : ℂ) id) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  obtain ⟨ps₁, ha₁, hb₁, hd₁⟩ := chainElemsD_ray t H₁ Hρ η₁ ηρ .metric hs₁ ch₁ chρ vdeg
    (fun h hh => hq h (List.mem_append_left _ hh))
    (fun h hh => hv h (List.mem_append_left _ hh))
    (fun h hh => hkind h (List.mem_append_left _ hh))
  obtain ⟨ps₂, ha₂, hb₂, hd₂⟩ := chainElemsD_ray t H₁ Hρ η₁ ηρ .metric hs₂ ch₁ chρ vdeg
    (fun h hh => hq h (List.mem_append_right _ hh))
    (fun h hh => hv h (List.mem_append_right _ hh))
    (fun h hh => hkind h (List.mem_append_right _ hh))
  let ps := ps₂ ++ [(-1, pdfJunction s)] ++ ps₁
  have ha : ps.map Prod.snd =
      chainElemsD t H₁ η₁ .metric hs₂ ch₁ ++ [pdfJunction s] ++
        chainElemsD t H₁ η₁ .metric hs₁ ch₁ := by simp [ps, ha₁, ha₂]
  have hb : (ps.map fun p => p.2.map (Chain.rayTerm rayW p.1 (ρ : ℂ) id)) =
      chainElemsD t Hρ ηρ .metric hs₂ chρ ++ [pdfJunction s] ++
        chainElemsD t Hρ ηρ .metric hs₁ chρ := by
    simp only [ps, List.map_append, hb₁, hb₂, List.map_cons, List.map_nil, ← pdfJunction_ray hρ]
  have hd : (ps.map Prod.fst).sum = chainElemsDeg hs₂ vdeg - 1 + chainElemsDeg hs₁ vdeg := by
    simp only [ps, List.map_append, List.sum_append, hd₁, hd₂, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    omega
  dsimp only at hc
  rw [pdfLineD, pdfLineD, hc, ← ha, ← hb, ← hd,
    ← Chain.foldr_fmul_rayTerm hρc, Chain.fsmul_pow_rayTerm hρc]

/-- **[G.38.E58]** A common degree for the summands of [GE.E32f] gives the
same degree for the PDF matrix, with spinor conjugation. -/
theorem pdfMatD_ray {ρ : ℂ} (hρ : ρ ≠ 0) (t : Term Γ) (H₁ Hρ : HardSplit Γ)
    (hx₁ : H₁.extra = false) (hxρ : Hρ.extra = false) (hlsq : Hρ.lsq = H₁.lsq)
    (η₁ ηρ : ℝ) (d : ℂ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) (k : ℤ)
    (hchoices : List.Forall₂ (fun ch₁ chρ =>
      pdfLineD t Hρ ηρ hs₁ hs₂ s chρ =
        (pdfLineD t H₁ η₁ hs₁ hs₂ s ch₁).map (Chain.rayTerm rayW k ρ id))
      ((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t H₁ η₁ h).map fun x => (h, x)).sections
      ((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t Hρ ηρ h).map fun x => (h, x)).sections) :
    pdfMatD t Hρ ηρ d hs₁ hs₂ s =
      ρ ^ k • (Chain.spinB ρ * pdfMatD t H₁ η₁ d hs₁ hs₂ s * Chain.spinBinv ρ) := by
  have hflat {cs₁ csρ} (hc : List.Forall₂ (fun ch₁ chρ =>
      pdfLineD t Hρ ηρ hs₁ hs₂ s chρ =
        (pdfLineD t H₁ η₁ hs₁ hs₂ s ch₁).map (Chain.rayTerm rayW k ρ id)) cs₁ csρ) :
      csρ.flatMap (pdfLineD t Hρ ηρ hs₁ hs₂ s) =
        (cs₁.flatMap (pdfLineD t H₁ η₁ hs₁ hs₂ s)).map (Chain.rayTerm rayW k ρ id) := by
    induction hc with
    | nil => rfl
    | cons h _ ih => simp only [List.flatMap_cons, List.map_append, h, ih]
  unfold pdfMatD
  rw [hflat hchoices, flatMatD_rayTerm Hρ hxρ hρ]
  have hid : Chain.ftMap (id : (Fin 4 → ℂ) → (Fin 4 → ℂ)) = id :=
    funext Chain.ftMap_id
  simp only [hid, List.map_id, flatMatD, hxρ, hx₁, hlsq]

/-- **[G.38.E59]** At a quark-gluon or Wilson emission vertex, the unique
gluon slot is selected by [GE.E6a]. -/
theorem findField_gluon_of_emission (wf : Γ.g.WellFormed) (h : Fin Γ.g.nH)
    (hg : Γ.g.field h = .gluon)
    (hv : (∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f) ∨ Γ.g.kind (Γ.g.vtx h) = .eikonalG) :
    findField Γ (Γ.g.vtx h) .gluon 0 = some h := by
  let v := Γ.g.vtx h
  let l := (hList Γ v).filter fun e => Γ.g.field e = FieldKind.gluon
  have hlen : l.length = ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count .gluon := by
    rw [Multiset.count_map, FGraph.halfEdgesAt, Fin.univ_def]
    simp [l, hList, eq_comm]
  have hm : h ∈ l := by simp [l, hList, v, hg]
  have hone : l.length = 1 := by
    rw [hlen]
    rcases hv with ⟨f, hf⟩ | he
    · have hs : (Γ.g.kind v).signature =
          some ({.quark f, .antiquark f, .gluon} : Multiset (FieldKind nf)) := by
        rw [hf]
        rfl
      rcases wf.signature v _ hs with hsig | ⟨_, hok, _⟩
      · simp [hsig]
      · rw [hf] at hok
        cases hok
    · have hs : (Γ.g.kind v).signature =
          some ({.eikonal, .eikonal, .gluon} : Multiset (FieldKind nf)) := by
        rw [he]
        rfl
      rcases wf.signature v _ hs with hsig | ⟨_, hok, _⟩
      · simp [hsig]
      · rw [he] at hok
        cases hok
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hone
  have heh : h = e := by simpa [he] using hm
  change l[0]? = some h
  simp [he, heh]

/-- **[G.38.E60]** An order-two graph whose gluon slots lie at quark-gluon or
Wilson emission vertices has at most one gluon propagator representative. -/
theorem gluonReps_eq_nil_or_singleton (wf : Γ.g.WellFormed) (horder : Γ.g.gPower = 2)
    (hkind : ∀ h, Γ.g.field h = .gluon →
      (∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f) ∨ Γ.g.kind (Γ.g.vtx h) = .eikonalG) :
    gluonReps (Γ := Γ) = [] ∨ ∃ h, gluonReps (Γ := Γ) = [h] := by
  have hsub : ∀ h ∈ gluonReps (Γ := Γ), ∀ k ∈ gluonReps (Γ := Γ), h = k := by
    intro h hh k hk
    have hmem (e : Fin Γ.g.nH) (he : e ∈ gluonReps (Γ := Γ)) :
        e < Γ.g.pair e ∧ Γ.g.field e = .gluon := by
      simpa [gluonReps] using he
    obtain ⟨hlo, hgl⟩ := hmem h hh
    obtain ⟨hko, hkg⟩ := hmem k hk
    have hpg : Γ.g.field (Γ.g.pair h) = .gluon := by rw [wf.dual, hgl]; rfl
    by_contra hne
    have hkp : k ≠ Γ.g.pair h := by
      intro he
      rw [he, Γ.g.pair_invol] at hko
      exact (not_lt_of_gt hlo) hko
    have hvne {a b : Fin Γ.g.nH} (ha : Γ.g.field a = .gluon) (hb : Γ.g.field b = .gluon)
        (hn : a ≠ b) : Γ.g.vtx a ≠ Γ.g.vtx b := by
      intro he
      have hsa := findField_gluon_of_emission wf a ha (hkind a ha)
      rw [he, findField_gluon_of_emission wf b hb (hkind b hb)] at hsa
      exact hn (Option.some.inj hsa).symm
    have hp (e : Fin Γ.g.nH) (he : Γ.g.field e = .gluon) :
        (Γ.g.kind (Γ.g.vtx e)).gPower = 1 := by
      rcases hkind e he with ⟨f, hf⟩ | hf <;> rw [hf] <;> rfl
    have hab := hvne hgl hpg hlo.ne
    have hac := hvne hgl hkg hne
    have hbc := hvne hpg hkg hkp.symm
    have hle : 3 ≤ Γ.g.gPower := by
      unfold FGraph.gPower
      calc
        3 = ∑ v ∈ ({Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h), Γ.g.vtx k} : Finset _),
            (Γ.g.kind v).gPower := by
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
            Finset.sum_singleton, hp h hgl, hp (Γ.g.pair h) hpg, hp k hkg]
          rfl
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hn : (gluonReps (Γ := Γ)).Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  cases he : gluonReps (Γ := Γ) with
  | nil => exact Or.inl rfl
  | cons h l =>
    right
    refine ⟨h, ?_⟩
    cases l with
    | nil => rfl
    | cons k ks =>
      have heq : h = k := hsub h (by simp [he]) k (by simp [he])
      exact ((List.nodup_cons.mp (he ▸ hn)).1 (by simp [heq])).elim

/-- **[G.38.E61]** When the vertices in the PDF line enumerate the two ends
of one gluon propagator, the coefficient and vertex degrees sum to the
propagator degree minus the number of eikonal ends. -/
theorem sum_endDeg_single_gluon (h : Fin Γ.g.nH) (j k₁ k₂ : ℤ) (a b : GEnd)
    (vertices : List (Fin Γ.g.nV)) (deg : Fin Γ.g.nV → ℤ)
    (hvertices : vertices.Perm [Γ.g.vtx h, Γ.g.vtx (Γ.g.pair h)])
    (hj : j + k₁ + k₂ = gluonDeg h)
    (hab : a = .label ↔ b = .label) (ha : a = .label → k₁ = 0) (hb : b = .label → k₂ = 0)
    (hdeg₁ : deg (Γ.g.vtx h) =
      endDeg a k₁ (Γ.g.kind (Γ.g.vtx h) == .eikonalG)
        (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG))
    (hdeg₂ : deg (Γ.g.vtx (Γ.g.pair h)) =
      endDeg b k₂ (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG)
        (Γ.g.kind (Γ.g.vtx h) == .eikonalG)) :
    j + (vertices.map deg).sum = gluonDeg h -
      (if Γ.g.kind (Γ.g.vtx h) == .eikonalG then 1 else 0) -
      (if Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG then 1 else 0) := by
  have hs := (hvertices.map deg).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  rw [hs, hdeg₁, hdeg₂, endDeg_pair _ _ _ _ _ _ hab ha hb]
  omega

/-- **[G.38.E70]** A successful PDF-chain walk visits every quark-gluon
vertex. The evaluator's coverage check allows only the target, PDF
operators and eikonal vertices outside the two interiors. -/
theorem pdfChain_vertices (t : Term Γ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (hchain : pdfChain t = some (hs₁, hs₂, s)) (v : Fin Γ.g.nV) :
    Γ.g.kind v = .target ∨ isPdfOp v = true ∨ Γ.g.kind v = .eikonalG ∨
      ∃ f, Γ.g.kind v = .qqg f ∧ ∃ h ∈ hs₁.tail ++ hs₂.tail, Γ.g.vtx h = v := by
  unfold pdfChain at hchain
  split at hchain <;> try contradiction
  try dsimp only at hchain
  split at hchain <;> try contradiction
  try dsimp only at hchain
  split at hchain <;> try contradiction
  try dsimp only at hchain
  split at hchain <;> try contradiction
  try dsimp only at hchain
  split at hchain <;> try contradiction
  rename_i hguard
  simp only [Option.some.injEq, Prod.mk.injEq] at hchain
  obtain ⟨rfl, rfl, rfl⟩ := hchain
  have hall := (Bool.and_eq_true_iff.mp hguard).2
  have hv := List.all_eq_true.mp hall v (List.mem_finRange v)
  simp only [Bool.or_eq_true_iff, beq_iff_eq, Bool.and_eq_true_iff, or_assoc] at hv
  rcases hv with ht | hp | he | ⟨hc, hk⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · obtain ⟨h, hh, hv⟩ := List.any_eq_true.mp hc
    have hv' : Γ.g.vtx h = v := by simpa using hv
    cases hg : Γ.g.kind v <;> simp [hg] at hk
    exact Or.inr (Or.inr (Or.inr ⟨_, rfl, h, hh, hv'⟩))

/-- **[G.38.E70]** In the quark-chain channel with fermions at the target
and PDF operators, the evaluator's successful walk places every gluon slot
at a quark-gluon or eikonal emission vertex. -/
theorem pdfChain_gluonReps (t : Term Γ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (hchain : pdfChain t = some (hs₁, hs₂, s)) {a b : Parton nf}
    (ha : a ≠ .gluon) (hb : b ≠ .gluon) (hpdf : Γ.IsPDF b)
    (hlegs : partonicTreeLegs Γ a) (horder : Γ.g.gPower = 2) :
    gluonReps (Γ := Γ) = [] ∨ ∃ h, gluonReps (Γ := Γ) = [h] := by
  apply gluonReps_eq_nil_or_singleton hpdf.wf horder
  intro h hf
  rcases pdfChain_vertices t hs₁ hs₂ s hchain (Γ.g.vtx h) with ht | ho | he | ⟨f, hqqg, _⟩
  · exfalso
    unfold partonicTreeLegs at hlegs
    have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
        ((↑(((List.finRange Γ.g.nH).filter fun k => Γ.g.kind (Γ.g.vtx k) == .target).map
          fun k => (Γ.g.field k, Γ.side (Γ.g.vtx (Γ.g.pair k))))) : Multiset _) := by
      rw [Multiset.mem_coe]
      exact List.mem_map.mpr ⟨h, by simp [ht], rfl⟩
    rw [hlegs, hf] at hm
    cases a <;> simp_all [Parton.toField, FieldKind.dual]
  · exfalso
    have hkind : Γ.g.kind (Γ.g.vtx h) = .pdfOp b := by
      obtain ⟨v, w, _, hv, hw, _, _, hops⟩ := hpdf.ops
      cases hk : Γ.g.kind (Γ.g.vtx h) <;> simp [isPdfOp, hk] at ho
      rename_i b'
      rcases hops _ b' hk with hh | hh
      · rw [hh] at hk
        exact hk.symm.trans hv
      · rw [hh] at hk
        exact hk.symm.trans hw
    have hh := hpdf.op_orient h hkind (by simp [hf])
    rw [hf] at hh
    cases b with
    | gluon => exact hb rfl
    | quark f => cases hc : Γ.side (Γ.g.vtx h) <;> simp [hc, Parton.toField, FieldKind.dual] at hh
    | antiquark f => cases hc : Γ.side (Γ.g.vtx h) <;> simp [hc, Parton.toField, FieldKind.dual] at hh
  · exact Or.inr he
  · exact Or.inl ⟨f, hqqg⟩

/-- **[G.38.E71]** Discarding zero-coefficient terms in the closed and
linear-gluon PDF contractions commutes with the ray map at nonzero radius. -/
theorem filter_rayTerm {ρ : ℂ} (hρ : ρ ≠ 0) (k : ℤ)
    (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    (ts.map (Chain.rayTerm rayW k ρ id)).filter (fun t => decide (t.1 ≠ 0)) =
      (ts.filter (fun t => decide (t.1 ≠ 0))).map (Chain.rayTerm rayW k ρ id) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hc : (Chain.rayTerm rayW k ρ id t).1 ≠ 0 ↔ t.1 ≠ 0 := by
      simp [Chain.rayTerm, Chain.ftMap, Chain.fscale, zpow_ne_zero _ hρ]
    simp only [List.map_cons, List.filter_cons, hc, ih]
    split <;> rfl

end GE

end DISFact
