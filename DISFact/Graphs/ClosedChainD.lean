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

set_option maxHeartbeats 650000 in
-- Elaborating the nested flat-line products exceeds the default limit.
/-- **[GE.15.cl2.aux]** At zero regulated square, the physical trace of the closed DIS
word depends on the split only through the common loop momenta. -/
private theorem closedTraceD_physical_split (t : Term Γ) (H J : HardSplit Γ) (η : ℝ)
    (hH : H.lsq = 0) (hJ : J.lsq = 0) (hloop : H.loops = J.loops)
    (pm : PhotonMode) (cycle : List (Fin Γ.g.nH))
    (choices : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    closedTraceD H 4 (closedDISWord t H η pm cycle choices) =
      closedTraceD J 4 (closedDISWord t J η pm cycle choices) := by
  classical
  let physical : List (Chain.FTerm (Fin 4 → ℂ)) → List (Chain.FTerm (Fin 4 → ℂ)) :=
    List.filter fun term => term.2.all (!Chain.Atom.isLT ·)
  have hmul (ts us : List (Chain.FTerm (Fin 4 → ℂ))) :
      physical (fmul ts us) = fmul (physical ts) (physical us) := by
    induction ts with
    | nil => rfl
    | cons a ts ih =>
      cases ha : a.2.all (!Chain.Atom.isLT ·) <;>
        simp only [fmul, physical, List.filter_cons, List.flatMap_cons, List.filter_append,
          List.filter_map, Function.comp_def, List.all_append, ha, Bool.true_and,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.filter_false, List.map_nil,
          List.nil_append] at ih ⊢ <;> rw [ih]
  have hline (h : Fin Γ.g.nH) :
      physical (quarkLineD t H η h) = physical (quarkLineD t J η h) := by
    have hs : sqD t H h = sqD t J h := by simp [sqD, hH, hJ, hloop]
    have hmom (j : Fin Γ.g.nH) :
        physical (momLine t H j (t.propMom j H.loops)) =
          physical (momLine t J j (t.propMom j J.loops)) := by
      simp [physical, momLine, hloop, Chain.Atom.isLT]
    have hscale (c : ℂ) (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
        physical (fsmul c ts) = fsmul c (physical ts) := by
      simp [physical, fsmul, List.filter_map, Function.comp_def]
    simp only [quarkLineD, hmul, hs]
    split
    · rfl
    · split
      · rw [hmom]
      · rw [hscale, hscale, hmom]
  have hprod (factors : List (List (Chain.FTerm (Fin 4 → ℂ)))) :
      physical (factors.foldr fmul fone) = (factors.map physical).foldr fmul fone := by
    induction factors with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.foldr_cons, List.map_cons, hmul, ih]
  let reduced := (physical (closedDISWord t J η pm cycle choices)).filter fun t =>
    decide (t.1 ≠ 0)
  have hw : physical (closedDISWord t H η pm cycle choices) =
      physical (closedDISWord t J η pm cycle choices) := by
    simp only [closedDISWord, hprod, List.map_flatMap, List.map_cons, List.map_nil, hline]
  have hlt : ∀ u ∈ reduced, Chain.ltCount u.2 = 0 := by
    intro u hu
    have hu' := (List.mem_filter.mp (List.mem_filter.mp hu).1).2
    exact List.countP_eq_zero.mpr (fun x hx => by
      simpa using List.all_eq_true.mp hu' x hx)
  simp only [closedTraceD, hH, hJ, ite_true]
  rw [List.filter_comm (q := fun u : Chain.FTerm (Fin 4 → ℂ) => decide (u.1 ≠ 0)),
    List.filter_comm (q := fun u : Chain.FTerm (Fin 4 → ℂ) => decide (u.1 ≠ 0))]
  change (flatMatD H 4 ((physical (closedDISWord t H η pm cycle choices)).filter _)).trace =
    (flatMatD J 4 reduced).trace
  rw [hw, flatMatD_physical H hH reduced hlt, flatMatD_physical J hJ reduced hlt]

/-- **[GE.15.cl2.aux]** A nonzero product of flat terms is physical if both
nonzero factors are physical. -/
private theorem fmul_nonzero_physical (ts us : List (Chain.FTerm (Fin 4 → ℂ)))
    (ht : ∀ u ∈ ts, u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true)
    (hu : ∀ u ∈ us, u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true) :
    ∀ u ∈ fmul ts us, u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true := by
  intro u hmem hn
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hmem
  obtain ⟨b, hbu, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hna, hnb⟩ := mul_ne_zero_iff.mp hn
  simp only [List.all_append, ht a ha hna, hu b hbu hnb, Bool.and_self]

/-- **[GE.15.cl2.aux]** With zero regulated direction the coefficient filter
removes the regulated slash from the partonic word. -/
private theorem closedTraceD_zero_dir (t : Term Γ) (J : HardSplit Γ)
    (hJ : J.lsq = 0) (hdir : J.dir = 0) (η : ℝ) (pm : PhotonMode)
    (cycle : List (Fin Γ.g.nH)) (choices : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hvertex : ∀ v, ∀ u ∈ vertexLineD t pm choices v,
      u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true) :
    closedTraceD J 4 (closedDISWord t J η pm cycle choices) =
      (flatMatD J 4 ((closedDISWord t J η pm cycle choices).filter
        fun u => decide (u.1 ≠ 0))).trace := by
  classical
  have hunit : ∀ u ∈ (fone : List (Chain.FTerm (Fin 4 → ℂ))),
      u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true := by
    simp [fone]
  have hmat (M : Matrix (Fin 4) (Fin 4) ℂ) :
      ∀ u ∈ matLine M, u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true := by
    unfold matLine
    split
    · exact hunit
    · intro u hu _
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      simp [Chain.Atom.isLT]
  have hmom (h : Fin Γ.g.nH) (p : LC) (c : ℂ) :
      ∀ u ∈ fsmul c (momLine t J h p), u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true := by
    have hz : ltCoeff t J.dir h = 0 := by
      simp [hdir, ltCoeff]
    simp [fsmul, momLine, hz, Chain.Atom.isLT]
  have hline (h : Fin Γ.g.nH) :
      ∀ u ∈ quarkLineD t J η h, u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true := by
    unfold quarkLineD
    dsimp only
    apply fmul_nonzero_physical _ _ (hmat _)
    apply fmul_nonzero_physical _ _ _ (hmat _)
    split
    · exact hunit
    · split
      · simpa [fsmul] using hmom _ _ 1
      · exact hmom _ _ _
  have hword (edges : List (Fin Γ.g.nH)) :
      ∀ u ∈ ((edges.flatMap fun h =>
        [quarkLineD t J η h, vertexLineD t pm choices (Γ.g.vtx h)]).foldr fmul fone),
        u.1 ≠ 0 → u.2.all (!Chain.Atom.isLT ·) = true := by
    induction edges with
    | nil => exact hunit
    | cons h hs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons]
      exact fmul_nonzero_physical _ _ (hline h)
        (fmul_nonzero_physical _ _ (hvertex _) ih)
  simp only [closedTraceD, hJ, ite_true]
  congr 2
  apply List.filter_eq_self.mpr
  intro u hu
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hu
  exact hword cycle.reverse u hm (of_decide_eq_true hne)

/-- **[GE.15.cl2.aux]** With singleton physical endpoint atoms, the two
implementations of the photon substitution produce the same vertex line. -/
private theorem vertexLineD_fusionPhoton (t : Term Γ) (l r : Fin Γ.g.nH)
    (a b : Chain.Atom (Fin 4 → ℂ))
    (ha : a.hasLabel Γ.g.nH = false) (hb : b.hasLabel Γ.g.nH = false)
    (v : Fin Γ.g.nV) :
    let choices := closedTargetChoices l r (.lin [(1, [a])]) (.lin [(1, [b])])
    vertexLineD t .momenta choices v =
      (vertexLineD t .metric choices v).map fun (c, atoms) =>
        (c, atoms.map fun
          | .idx j => if j = Γ.g.nH then .vec (cvec t.kin.T.P) else .idx j
          | x => x) := by
  let project : Chain.Atom (Fin 4 → ℂ) → Chain.Atom (Fin 4 → ℂ)
    | .idx j => if j = Γ.g.nH then .vec (cvec t.kin.T.P) else .idx j
    | x => x
  have hfix (x : Chain.Atom (Fin 4 → ℂ)) (hx : x.hasLabel Γ.g.nH = false) :
      project x = x := by
    cases x with
    | idx k =>
      have hk : k ≠ Γ.g.nH := by simpa [Chain.Atom.hasLabel] using hx
      simp [project, hk]
    | vec _ | lT => rfl
  dsimp only
  change _ = List.map (fun u : Chain.FTerm (Fin 4 → ℂ) => (u.1, u.2.map project)) _
  simp only [vertexLineD, closedTargetChoices, fsmul, List.map_map]
  cases Γ.g.kind v
  case current => simp [Function.comp_def, project]
  all_goals
    cases findField Γ v .gluon 0 with
    | none => rfl
    | some hg =>
      simp only [List.find?_cons, List.find?_nil]
      cases (Γ.g.pair l == hg || Γ.g.pair (Γ.g.pair l) == hg) <;>
        cases (Γ.g.pair r == hg || Γ.g.pair (Γ.g.pair r) == hg) <;>
        simp only [ite_self, List.map_cons, List.map_nil, Function.comp_def, hfix a ha, hfix b hb]

/-- **[GE.15.cl2.aux]** The partonic projector with singleton physical
endpoints uses the same closed word and trace as the hadronic fallback. -/
private theorem fusionProjected_eq_closedTraceD (t : Term Γ) (J : HardSplit Γ)
    (hJ : J.lsq = 0) (hdir : J.dir = 0) (η : ℝ) (pm : PhotonMode)
    (cycle : List (Fin Γ.g.nH)) (l r : Fin Γ.g.nH) (a b : Chain.Atom (Fin 4 → ℂ))
    (ha : a.isLT = false) (hb : b.isLT = false)
    (ha' : a.hasLabel Γ.g.nH = false) (hb' : b.hasLabel Γ.g.nH = false) :
    let choices := closedTargetChoices l r (.lin [(1, [a])]) (.lin [(1, [b])])
    let word := (cycle.reverse.flatMap fun h =>
      let vertex := vertexLineD t .metric
        [(Γ.g.pair l, (1, .lin [(1, [a])], .lin [(1, [a])])),
         (Γ.g.pair r, (1, .lin [(1, [b])], .lin [(1, [b])]))] (Γ.g.vtx h)
      let vertex := match pm with
        | .metric => vertex
        | .momenta => vertex.map fun (c, atoms) =>
          (c, atoms.map fun
            | .idx j => if j = Γ.g.nH then .vec (cvec t.kin.T.P) else .idx j
            | x => x)
      [quarkLineD t J η h, vertex]).foldr fmul fone
    (flatMatD J 4 (word.filter fun u => decide (u.1 ≠ 0))).trace =
      closedTraceD J 4 (closedDISWord t J η pm cycle choices) := by
  let choices := closedTargetChoices l r (.lin [(1, [a])]) (.lin [(1, [b])])
  have hvertex (v : Fin Γ.g.nV) :
      ∀ u ∈ vertexLineD t pm choices v, u.1 ≠ 0 →
        u.2.all (!Chain.Atom.isLT ·) = true := by
    simp only [vertexLineD, choices, closedTargetChoices, fsmul]
    cases Γ.g.kind v
    case current => cases pm <;> simp [Chain.Atom.isLT]
    all_goals
      cases findField Γ v .gluon 0 with
      | none => simp
      | some hg =>
        simp only [List.find?_cons, List.find?_nil]
        cases (Γ.g.pair l == hg || Γ.g.pair (Γ.g.pair l) == hg) <;>
          cases (Γ.g.pair r == hg || Γ.g.pair (Γ.g.pair r) == hg) <;>
          simp [ha, hb]
  have htrace := closedTraceD_zero_dir t J hJ hdir η pm cycle choices hvertex
  dsimp only
  rw [htrace]
  cases pm
  · rfl
  · simp only [closedDISWord, choices, vertexLineD_fusionPhoton t l r a b ha' hb']
    rfl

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
          generalize hrad : (⟨0, fun j =>
            ⟨(K.loops j).plus, (K.loops j).minus,
              (K.dir j : ℝ) • EuclideanSpace.single 0 (Real.sqrt (-K.lsq))⟩, 0, false⟩ :
              HardSplit Γ) = radial
          have hzero : radial.lsq = 0 := (congrArg HardSplit.lsq hrad).symm
          have hdir : radial.dir = 0 := (congrArg HardSplit.dir hrad).symm
          have hrloops : H.loops = radial.loops := hkin.trans (congrArg HardSplit.loops hrad)
          simp only [closedTraceD_physical_split t H radial η hphysical hzero hrloops,
            PartonicEval.fusionEnd, ← decide_not]
          have hmetric (a b : Chain.Atom (Fin 4 → ℂ)) :=
            fusionProjected_eq_closedTraceD t radial hzero hdir η .metric cycle l r a b
          have hmomenta (a b : Chain.Atom (Fin 4 → ℂ)) :=
            fusionProjected_eq_closedTraceD t radial hzero hdir η .momenta cycle l r a b
          dsimp only at hmetric hmomenta
          let trace (pm : PhotonMode) (a b : Chain.Atom (Fin 4 → ℂ)) :=
            closedTraceD radial 4 (closedDISWord t radial η pm cycle
              (closedTargetChoices l r (.lin [(1, [a])]) (.lin [(1, [b])])))
          let g : Chain.Atom (Fin 4 → ℂ) := .idx (Γ.g.nH + 1)
          let n : Chain.Atom (Fin 4 → ℂ) := .vec (cvec wilsonDir)
          let nb : Chain.Atom (Fin 4 → ℂ) := .vec (cvec (PartonicEval.momentum 1))
          let e₁ : Chain.Atom (Fin 4 → ℂ) := .vec (Chain.basisSlot 1)
          let e₂ : Chain.Atom (Fin 4 → ℂ) := .vec (Chain.basisSlot 2)
          have hg : g.hasLabel Γ.g.nH = false := by
            simp [g, Chain.Atom.hasLabel]
          rw [hmetric g g rfl rfl hg hg,
            hmetric n nb rfl rfl rfl rfl, hmetric nb n rfl rfl rfl rfl]
          erw [hmomenta g g rfl rfl hg hg,
            hmomenta n nb rfl rfl rfl rfl, hmomenta nb n rfl rfl rfl rfl]
          suffices h : ∀ pm, -trace pm g g + trace pm n nb + trace pm nb n =
              trace pm e₁ e₁ + trace pm e₂ e₂ by
            dsimp only [trace, g, n, nb, e₁, e₂] at h
            dsimp only [g, n, nb]
            linear_combination
              ((photonSplit 4 t.kin.T.P t.kin.q t.kin.Q t.kin.i).1 / 16) * h .metric -
              ((photonSplit 4 t.kin.T.P t.kin.q t.kin.Q t.kin.i).2 / 16) * h .momenta
          intro pm
          sorry
        · simp [hc, PartonicEval.gluonDensity]

end DISFact.GE
