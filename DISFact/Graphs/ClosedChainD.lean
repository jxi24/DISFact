import DISFact.Graphs.PartonicEval

/-! # Closed fermion chains with gluon target legs

B56 and B57 use the physical block of the external gluon density to compare the
hadronic and partonic fusion pre-integrands at four dimensions.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.cl1]** The hadronic and partonic evaluators traverse the fusion fermion
cycle in the same order. -/
theorem closedDISCycle_eq_fusionCycle (Γ : CutGraph nf) :
    closedDISCycle Γ = PartonicEval.fusionCycle Γ := rfl

/-- **[GE.15.cl2.aux]** The longitudinal vectors in the gluon density have reciprocal
normalizations relative to the Clifford sandwich identity. -/
private theorem fusionDensity_vectors :
    cvec wilsonDir = (↑(Real.sqrt 2) : ℂ)⁻¹ • Chain.FourD.nP ∧
    cvec (PartonicEval.momentum 1) = (↑(Real.sqrt 2) : ℂ) • Chain.FourD.nM := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num)
  constructor <;> funext μ <;> fin_cases μ <;>
    norm_num [cvec, wilsonDir, PartonicEval.momentum, LC.toMink, DiracModel4.η,
      Chain.FourD.nP, Chain.FourD.nM, Pi.smul_apply, smul_eq_mul]
  all_goals field_simp <;>
    (ring_nf; exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm)

/-- **[GE.15.cl2.aux]** The gluon density's three sandwiches sum to the two physical
transverse sandwiches. The matrix between the gluon slots is arbitrary. -/
private theorem fusionDensity_sandwich (X : Matrix (Fin 4) (Fin 4) ℂ) :
    -Chain.S4 X +
        DiracModel4.γ (cvec wilsonDir) * X * DiracModel4.γ (cvec (PartonicEval.momentum 1)) +
        DiracModel4.γ (cvec (PartonicEval.momentum 1)) * X * DiracModel4.γ (cvec wilsonDir) =
      DiracModel4.γ (Chain.basisSlot 1) * X * DiracModel4.γ (Chain.basisSlot 1) +
        DiracModel4.γ (Chain.basisSlot 2) * X * DiracModel4.γ (Chain.basisSlot 2) := by
  have h₁ : Chain.FourD.e1 = Chain.basisSlot 1 := by
    ext μ; fin_cases μ <;> simp [Chain.FourD.e1, Chain.basisSlot]
  have h₂ : Chain.FourD.e2 = Chain.basisSlot 2 := by
    ext μ; fin_cases μ <;> simp [Chain.FourD.e2, Chain.basisSlot]
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num)
  rw [fusionDensity_vectors.1, fusionDensity_vectors.2]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ hn, mul_inv_cancel₀ hn, one_smul]
  have h := Chain.S4_transverse X
  rw [h₁, h₂] at h
  have hneg := congrArg Neg.neg h
  simp only [neg_neg] at hneg
  rw [← hneg]
  abel

/-- **[GE.15.cl2.aux]** A physical flat line bypasses the transverse-momentum reduction.
The remaining guard checks that Clifford elimination has removed every label. -/
private theorem flatMatD_physical (H : HardSplit Γ) (hzero : H.lsq = 0)
    (ts : List (Chain.FTerm (Fin 4 → ℂ)))
    (hphys : ∀ t ∈ ts, Chain.ltCount t.2 = 0) :
    flatMatD H 4 ts =
      let reduced := ts.flatMap fun t => Chain.elimN 4 t.2.length t
      if reduced.all (fun t => Chain.labelFree t.2) then
        Chain.fsum (DiracModelD.rules 4) (fun _ => 0) 0 reduced else 0 := by
  have hc : ts.mapM (Chain.cdrTerm Chain.FourD.nP Chain.FourD.nM 4) =
      some (ts.map fun t => ([t], [])) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp [Chain.cdrTerm, hphys t (by simp),
        ih (fun u hu => hphys u (by simp [hu]))]
  have he : ts.mapM
      (Chain.cdrTermEps Chain.FourD.nP Chain.FourD.nM Chain.FourD.e1 Chain.FourD.e2 4) =
      some (ts.map fun t => ([t], [])) := by
    clear hc
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp [Chain.cdrTermEps, hphys t (by simp),
        ih (fun u hu => hphys u (by simp [hu]))]
  have h₀ : ((ts.map fun t => ([t], ([] : List (Chain.FTerm (Fin 4 → ℂ))))).map Prod.fst).flatten =
      ts := by
    clear hphys hc he
    induction ts with
    | nil => rfl
    | cons t ts ih => simpa only [List.map_cons, List.flatten_cons, List.singleton_append]
        using congrArg (t :: ·) ih
  have h₁ : ((ts.map fun t => ([t], ([] : List (Chain.FTerm (Fin 4 → ℂ))))).map Prod.snd).flatten =
      [] := by
    clear hphys hc he h₀
    induction ts <;> simp_all
  by_cases hg : (ts.flatMap fun t => Chain.elimN 4 t.2.length t).all
      (fun t => Chain.labelFree t.2) = true
  · have h := Chain.eval_toWord (DiracModelD.rules 4) (fun _ => 0) 0 _ (List.all_eq_true.mp hg)
    cases hx : H.extra <;>
      simpa only [flatMatD, hx, Bool.false_eq_true, ↓reduceIte, Chain.uncrossSplit,
        Chain.uncrossSplitEps, hc, he, h₀, h₁, List.flatMap_nil, List.append_nil,
        hg, hzero, Complex.ofReal_zero, zero_smul, add_zero] using h
  · cases hx : H.extra <;>
      simp only [flatMatD, hx, Bool.false_eq_true, ↓reduceIte, Chain.uncrossSplit,
        Chain.uncrossSplitEps, hc, he, h₀, h₁, List.flatMap_nil, List.append_nil, hg]

section FlatContraction

open Chain

/-- **[GE.15.cl2.aux]** For a physical flat term with paired labels, the evaluator
reaches a label-free list when given one step per pair. -/
private theorem physical_elimN_labelFree (n : ℕ) {t : FTerm (Fin 4 → ℂ)} {labels : List ℕ}
    (hphys : ltCount t.2 = 0) (hnd : labels.Nodup)
    (hcount : ∀ k, labelCount k t.2 = if k ∈ labels then 2 else 0)
    (hsteps : labels.length ≤ n) :
    ∀ u ∈ elimN 4 n t, labelFree u.2 = true := by
  classical
  have free_of_counts (w : List (Atom (Fin 4 → ℂ))) (hlt : ltCount w = 0)
      (hl : ∀ k, labelCount k w = 0) : labelFree w = true := by
    apply List.all_eq_true.mpr
    intro a ha
    cases a with
    | vec v => rfl
    | idx k =>
      have h := List.countP_eq_zero.mp (hl k) _ ha
      simp [Atom.hasLabel] at h
    | lT =>
      have h := List.countP_eq_zero.mp hlt _ ha
      simp [Atom.isLT] at h
  induction n generalizing t labels with
  | zero =>
    have hnil : labels = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    intro u hu
    have : u = t := by simpa [elimN] using hu
    subst u
    exact free_of_counts _ hphys (by simpa using hcount)
  | succ n ih =>
    cases hp : pickLabel t.2 with
    | none =>
      intro u hu
      have : u = t := by simpa [elimN, hp] using hu
      subst u
      exact free_of_counts _ hphys (pickLabel_none hp)
    | some a =>
      have ha : a ∈ labels := by
        have h := pickLabel_pos hp
        rw [hcount] at h
        split at h <;> simp_all
      have htwo : labelCount a t.2 = 2 := by simp [hcount, ha]
      obtain ⟨L, M, R, hsplit, hw, hL, hM, hR⟩ := splitPair_spec a htwo
      intro u hu
      simp only [elimN, hp, List.mem_flatMap, elimTerm, hsplit, List.mem_map] at hu
      obtain ⟨_, ⟨v, hv, rfl⟩, hu⟩ := hu
      have hperm := cpair_perm 4 M v hv
      refine ih ?_ (hnd.erase a) ?_ ?_ _ hu
      · rw [hw] at hphys
        simp only [ltCount, List.countP_append, List.countP_cons, Atom.isLT,
          Bool.false_eq_true, ↓reduceIte, add_zero] at hphys ⊢
        rw [hperm.countP_eq]
        omega
      · intro k
        have hk := hcount k
        rw [hw] at hk
        simp only [labelCount, List.countP_append, List.countP_cons] at hk ⊢
        rw [hperm.countP_eq]
        by_cases hka : k = a
        · subst k
          simp only [labelCount] at hL hM hR
          simp [hL, hM, hR, hnd.not_mem_erase]
        · have hlabel : (Atom.idx a : Atom (Fin 4 → ℂ)).hasLabel k = false := by
            simp [Atom.hasLabel, Ne.symm hka]
          rw [hlabel] at hk
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hk
          simpa only [List.mem_erase_of_ne hka, Nat.add_assoc] using hk
      · rw [List.length_erase_of_mem ha]
        omega

/-- **[GE.15.cl2.aux]** For a physical flat term, every pair of labels evaluates to the
genuine four-dimensional metric sum. This includes crossed photon and gluon labels. -/
theorem flatMatD_four_eq_semF (H : HardSplit Γ) (hzero : H.lsq = 0)
    (t : FTerm (Fin 4 → ℂ)) (labels : List ℕ) (hphys : ltCount t.2 = 0)
    (hnd : labels.Nodup) (hcount : ∀ k, labelCount k t.2 = if k ∈ labels then 2 else 0)
    (hlen : labels.length ≤ t.2.length) :
    flatMatD H 4 [t] =
      semF labels (fun y => t.1 • wordEnv (DiracModelD.rules 4) y 0 t.2) (fun _ => 0) := by
  rw [flatMatD_physical H hzero [t] (by simpa using hphys)]
  have hg : (elimN 4 t.2.length t).all (fun u => labelFree u.2) = true :=
    List.all_eq_true.mpr (physical_elimN_labelFree _ hphys hnd hcount hlen)
  simp only [List.flatMap_singleton, hg, ↓reduceIte]
  exact (elimN_four _ _ _ _ _ hnd hcount hlen).symm

set_option maxHeartbeats 800000 in
-- Matching the rewrites through the matrix-valued contractions exceeds the default limit.
/-- **[GE.15.cl2.aux]** The three gluon-density terms equal the two diagonal transverse
terms for a physical flat word. Any remaining photon label is contracted in both
expressions, including when its slots cross the two gluon slots. -/
theorem flatMatD_fusionDensity_four (H : HardSplit Γ) (hzero : H.lsq = 0) (a : ℕ) (c : ℂ)
    (L M R : List (Atom (Fin 4 → ℂ))) (labels : List ℕ)
    (hna : a ∉ labels) (hnd : labels.Nodup) (hphys : ltCount (L ++ M ++ R) = 0)
    (hcount : ∀ k, labelCount k (L ++ M ++ R) = if k ∈ labels then 2 else 0)
    (hlen : labels.length ≤ (L ++ M ++ R).length) :
    let vectorTerm x y := flatMatD H 4 [(c, L ++ .vec x :: (M ++ .vec y :: R))];
    (-flatMatD H 4 [(c, L ++ .idx a :: (M ++ .idx a :: R))]) +
      vectorTerm (cvec wilsonDir) (cvec (PartonicEval.momentum 1)) +
      vectorTerm (cvec (PartonicEval.momentum 1)) (cvec wilsonDir) =
      vectorTerm (basisSlot 1) (basisSlot 1) + vectorTerm (basisSlot 2) (basisSlot 2) := by
  let eval := fun y => wordEnv (DiracModelD.rules 4) y 0
  let gluonWord := L ++ .idx a :: (M ++ .idx a :: R)
  have hcounts : labelCount a L = 0 ∧ labelCount a M = 0 ∧ labelCount a R = 0 := by
    have h := hcount a
    simp only [labelCount, List.countP_append, hna, ↓reduceIte] at h
    unfold labelCount
    omega
  have hmetric : flatMatD H 4 [(c, gluonWord)] =
      semF labels (fun y => c • (eval y L * S4 (eval y M) * eval y R)) (fun _ => 0) := by
    have hp : ltCount gluonWord = 0 := by
      simpa only [gluonWord, ltCount, List.countP_append, List.countP_cons, Atom.isLT,
        Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_assoc] using hphys
    have hc (k : ℕ) : labelCount k gluonWord = if k ∈ a :: labels then 2 else 0 := by
      have h := hcount k
      by_cases hk : k = a
      · subst k
        simp only [gluonWord, labelCount_split, hcounts.1, hcounts.2.1, hcounts.2.2,
          List.mem_cons_self, ↓reduceIte]
      · simp only [labelCount, List.countP_append] at h
        simpa only [gluonWord, labelCount, List.countP_append, List.countP_cons,
          Atom.hasLabel, beq_iff_eq, Ne.symm hk, List.mem_cons, hk, false_or,
          ↓reduceIte, add_zero, Nat.add_assoc] using h
    have hl : (a :: labels).length ≤ gluonWord.length := by
      simp only [gluonWord, List.length_cons, List.length_append] at hlen ⊢
      omega
    rw [flatMatD_four_eq_semF H hzero (c, gluonWord) (a :: labels) hp
      (List.nodup_cons.mpr ⟨hna, hnd⟩) hc hl, semF_cons _ _ _ _ hna]
    apply congrArg (fun f => semF labels f (fun _ => 0))
    funext y
    dsimp only [eval, gluonWord]
    rw [step_four a c L M R hcounts.1 hcounts.2.1 hcounts.2.2, fsum_map_frame, fsum_cpair_four]
  have hv (x z : Fin 4 → ℂ) :
      flatMatD H 4 [(c, L ++ .vec x :: (M ++ .vec z :: R))] =
        semF labels (fun y => c • (eval y L *
          (DiracModel4.γ x * eval y M * DiracModel4.γ z) * eval y R)) (fun _ => 0) := by
    have hp : ltCount (L ++ .vec x :: (M ++ .vec z :: R)) = 0 := by
      simpa only [ltCount, List.countP_append, List.countP_cons, Atom.isLT,
        Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_assoc] using hphys
    have hc (k : ℕ) :
        labelCount k (L ++ .vec x :: (M ++ .vec z :: R)) = if k ∈ labels then 2 else 0 := by
      simpa only [labelCount, List.countP_append, List.countP_cons, Atom.hasLabel,
        Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_assoc] using hcount k
    have hl : labels.length ≤ (L ++ .vec x :: (M ++ .vec z :: R)).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    rw [flatMatD_four_eq_semF H hzero _ labels hp hnd hc hl]
    simp only [eval, wordEnv_append, wordEnv_cons, Atom.vecOf, rules_γ, mul_assoc]
  have hadd (ys : List ℕ) (F G : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (y : ℕ → Fin 4 → ℂ) :
      semF ys (fun x => F x + G x) y = semF ys F y + semF ys G y := by
    induction ys generalizing y with
    | nil => rfl
    | cons a ys ih => simp only [semF, ih, smul_add, Finset.sum_add_distrib]
  have hneg (F : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (y : ℕ → Fin 4 → ℂ) :
      semF labels (fun x => -F x) y = -semF labels F y := by
    simpa only [neg_one_smul] using semF_smul labels (-1 : ℂ) F y
  have pointwise (y : ℕ → Fin 4 → ℂ) :=
    congrArg (fun X => c • (eval y L * X * eval y R)) (fusionDensity_sandwich (eval y M))
  dsimp only
  change -flatMatD H 4 [(c, gluonWord)] + _ + _ = _
  rw [hmetric, hv, hv, hv, hv, ← hneg, ← hadd, ← hadd, ← hadd]
  apply congrArg (fun f => semF labels f (fun _ => 0))
  funext y
  simpa only [mul_add, add_mul, mul_neg, neg_mul, smul_add, smul_neg] using pointwise y

end FlatContraction

/-- **[GE.15.cl2]** With the physical gluon density inserted into the target
amplitude and matched light-front momenta, the closed DIS fallback gives [G.37.E20] at
`d = 4`. The partonic radius is placed along the first physical transverse axis. At
four dimensions the density has weight `1/16` for each diagonal transverse and colour slot.
TODO (B62): apply the flat-term contraction to the matched graph words. -/
theorem preIntegrandD_fusion_four (t : Term Γ) (H K : HardSplit Γ) (vT : Fin Γ.g.nV)
    (l r : Fin Γ.g.nH) (η : ℝ)
    (hpdf : t.kin.pdf = none) (hopen : openChain t = none)
    (hmulti : openChains t = none) (hpair : t.pairProj = [])
    (hlegs : closedTargetLegs t = some (vT, l, r)) (hphysical : H.lsq = 0)
    (hkin : H.loops = fun j =>
      ⟨(K.loops j).plus, (K.loops j).minus,
        (K.dir j : ℝ) • EuclideanSpace.single 0 (Real.sqrt (-K.lsq))⟩)
    (hdensity : ∀ (σ : Assign Γ) (μ ν : Fin 4),
      targetFactor t (closedTargetSpins σ l r μ ν) H.loops vT =
        if adjOf (Γ.g.field l) (σ l).2 = adjOf (Γ.g.field r) (σ r).2 ∧
            μ = ν ∧ (μ = 1 ∨ μ = 2) then (1 / 16 : ℂ) else 0) :
    preIntegrandD t H η 4 = PartonicEval.fusionPreIntegrand t K t.kin.T.P t.kin.q l r η 4 := by
  calc
    _ = closedPreIntegrandD t H η 4 := by
      simp [preIntegrandD, hpdf, hopen, preIntegrandMCD, hmulti, hpair]
    _ = _ := by
      unfold closedPreIntegrandD PartonicEval.fusionPreIntegrand
      simp only [hlegs, hpdf, closedDISCycle_eq_fusionCycle]
      cases hcycle : PartonicEval.fusionCycle Γ with
      | none => simp
      | some cycle =>
        dsimp only
        unfold closedTargetContraction
        refine congrArg (fun z : ℂ => _ * z) ?_
        refine Finset.sum_congr rfl fun σ _ => congrArg (colorFactorD t σ * ·) ?_
        simp only [hdensity]
        by_cases hc : adjOf (Γ.g.field l) (σ l).2 = adjOf (Γ.g.field r) (σ r).2
        · simp only [hc, true_and, PartonicEval.gluonDensity, ite_true, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          simp only [Fin.sum_univ_four]
          norm_num
          sorry
        · simp [hc, PartonicEval.gluonDensity]

end DISFact.GE
