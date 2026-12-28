import DISFact.Assembly.RelabelPairPre

/-!
# [R.15a.3.p2.v68] The pre-integrand of a term with several pair projections transports

[R.15a.3.p2.v63] `preIntegrandD_unrelabel_oneGluon_pair` for any non-empty list of pair projections. Since B137 (A) a
nested term can carry two of them ([RG.11.d7]). In the scope of [GE.E24u] the pieces [GE.E24z2] of the cut chain are
related one by one and their signs multiply to the sign `1` of the whole chain. Outside the scope both sides are `0`.
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-! ### The pieces of a chain with several cuts -/

/-- **[R.15a.3.p2.v68a]** The product of the factors `s, …, e` of a chain. -/
noncomputable def sliceLine (E : List (List (FTerm (Fin 4 → ℂ)))) (s e : ℕ) : List (FTerm (Fin 4 → ℂ)) :=
  (elemSlice E s e).foldr fmul fone

/-- **[R.15a.3.p2.v68a]** The middle piece of [GE.E24z2] between the cuts `x` (outer) and `y` (inner). -/
noncomputable def midPiece (E : List (List (FTerm (Fin 4 → ℂ)))) (k : ℕ) (x y : ℕ × ℕ) : List (FTerm (Fin 4 → ℂ)) :=
  fmul (sliceLine E (2 * (k - x.2) + 1) (2 * (k - y.2)))
    (fmul gPlusLine (fmul (sliceLine E (2 * (k - y.1)) (2 * (k - x.1) - 1)) gMinusLine))

/-- **[R.15a.3.p2.v68a]** The outer piece of [GE.E24z2] for the outermost cut `o`. -/
noncomputable def outPiece (E : List (List (FTerm (Fin 4 → ℂ)))) (k : ℕ) (o : ℕ × ℕ) : List (FTerm (Fin 4 → ℂ)) :=
  fmul (sliceLine E 0 (2 * (k - o.2))) (fmul gPlusLine (sliceLine E (2 * (k - o.1)) (2 * k)))

/-- **[R.15a.3.p2.v68a]** The pieces [GE.E24z2] of a chain with factors `E` cut at `cs`. -/
noncomputable def listPieces (E : List (List (FTerm (Fin 4 → ℂ)))) (k : ℕ) (cs : List (ℕ × ℕ)) :
    List (List (FTerm (Fin 4 → ℂ))) :=
  match cs.head?, cs.getLast? with
  | some o, some n => sliceLine E (2 * (k - n.2) + 1) (2 * (k - n.1) - 1) ::
      ((cs.zip cs.tail).map fun x => midPiece E k x.1 x.2) ++ [outPiece E k o]
  | _, _ => []

/-- **[R.15a.3.p2.v68b]** Adjacent slices multiply. -/
theorem elemSlice_prod_split (S : List ℂ) {s m e : ℕ} (h1 : s ≤ m + 1) (h2 : m ≤ e) :
    (elemSlice S s m).prod * (elemSlice S (m + 1) e).prod = (elemSlice S s e).prod := by
  unfold elemSlice
  rw [show e + 1 - s = (m + 1 - s) + (e + 1 - (m + 1)) by omega, List.take_add, List.prod_append, List.drop_drop,
    show s + (m + 1 - s) = m + 1 by omega]

/-- **[R.15a.3.p2.v68b]** Slices of a list with product `1` have non-zero products. -/
theorem elemSlice_prod_ne_zero {S : List ℂ} (hS : S.prod = 1) (s e : ℕ) : (elemSlice S s e).prod ≠ 0 := by
  refine List.prod_ne_zero fun h => ?_
  have h0 : (0 : ℂ) ∈ S := List.mem_of_mem_drop (List.mem_of_mem_take h)
  rw [List.prod_eq_zero h0] at hS
  exact zero_ne_one hS

/-- **[R.15a.3.p2.v68c]** The factor of the hard and the middle pieces in [GE.E24z4], from the outermost cut inwards. -/
noncomputable def innerAmp (H : HardSplit Γ) (d : ℂ) (E : List (List (FTerm (Fin 4 → ℂ)))) (k : ℕ) :
    ℕ × ℕ → List (ℕ × ℕ) → ℂ
  | c, [] => ∑ u : Fin 4, ∑ v : Fin 4, flatMatD H d (sliceLine E (2 * (k - c.2) + 1) (2 * (k - c.1) - 1)) u v *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) v u
  | c, c' :: r => Matrix.trace (flatMatD H d (midPiece E k c c')) * innerAmp H d E k c' r

/-- **[R.15a.3.p2.v68c]** The amplitude [GE.E24z4] of the pieces is the inner factor times the outer piece. -/
theorem pairNestAmpD_listPieces (H : HardSplit Γ) (d : ℂ) (E : List (List (FTerm (Fin 4 → ℂ)))) (k : ℕ) (c : ℕ × ℕ)
    (r : List (ℕ × ℕ)) (a₀ b₀ : Fin 4) :
    pairNestAmpD H d (listPieces E k (c :: r)) a₀ b₀ = innerAmp H d E k c r * flatMatD H d (outPiece E k c) a₀ b₀ := by
  have key : ∀ (r : List (ℕ × ℕ)) (c : ℕ × ℕ), ∀ n, (c :: r).getLast? = some n →
      (∑ u : Fin 4, ∑ v : Fin 4, flatMatD H d (sliceLine E (2 * (k - n.2) + 1) (2 * (k - n.1) - 1)) u v *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) v u) *
        ((((c :: r).zip r).map fun x => midPiece E k x.1 x.2).map fun m => Matrix.trace (flatMatD H d m)).prod =
      innerAmp H d E k c r := by
    intro r
    induction r with
    | nil =>
      intro c n hn
      obtain rfl : c = n := by simpa using hn
      simp [innerAmp]
    | cons c' r ih =>
      intro c n hn
      rw [List.getLast?_cons_cons] at hn
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, innerAmp]
      rw [← ih c' n hn]
      ring
  obtain ⟨n, hn⟩ : ∃ n, (c :: r).getLast? = some n := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
  have e : listPieces E k (c :: r) = sliceLine E (2 * (k - n.2) + 1) (2 * (k - n.1) - 1) ::
      ((((c :: r).zip r).map fun x => midPiece E k x.1 x.2) ++ [outPiece E k c]) := by
    unfold listPieces
    rw [hn]
    rfl
  rw [e, ← key r c n hn]
  simp only [pairNestAmpD, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_reverse, List.prod_reverse]

/-- **[R.15a.3.p2.v68d]** Middle pieces of related chains are related. -/
theorem midPiece_rel {e : Equiv.Perm ℕ} {S A A'} (hE : ERel e S A A') (k : ℕ) (x y : ℕ × ℕ) :
    FRel e ((elemSlice S (2 * (k - x.2) + 1) (2 * (k - y.2))).prod *
        (1 * ((elemSlice S (2 * (k - y.1)) (2 * (k - x.1) - 1)).prod * 1))) (midPiece A k x y) (midPiece A' k x y) :=
  (hE.slice _ _).foldr.mul ((FRel.refl gPlusLine (by simp [gPlusLine])).mul
    ((hE.slice _ _).foldr.mul (FRel.refl gMinusLine (by simp [gMinusLine]))))

/-- **[R.15a.3.p2.v68d]** Outer pieces of related chains are related. -/
theorem outPiece_rel {e : Equiv.Perm ℕ} {S A A'} (hE : ERel e S A A') (k : ℕ) (o : ℕ × ℕ) :
    FRel e ((elemSlice S 0 (2 * (k - o.2))).prod * (1 * (elemSlice S (2 * (k - o.1)) (2 * k)).prod))
      (outPiece A k o) (outPiece A' k o) :=
  (hE.slice _ _).foldr.mul ((FRel.refl gPlusLine (by simp [gPlusLine])).mul (hE.slice _ _).foldr)

/-- **[R.15a.3.p2.v68e]** The pieces of related chains pass the closed-label test [GE.E24z3] together. -/
theorem listPieces_labels {e : Equiv.Perm ℕ} {S A A'} (hE : ERel e S A A') (k : ℕ) (cs : List (ℕ × ℕ)) :
    (listPieces A' k cs).all labelsPaired = (listPieces A k cs).all labelsPaired := by
  unfold listPieces
  split
  · simp only [List.cons_append, List.all_cons, List.all_append, List.all_nil, List.all_map]
    refine congrArg₂ and (hE.slice _ _).foldr.labelsPaired (congrArg₂ and ?_ (congrArg₂ and
      (outPiece_rel hE _ _).labelsPaired rfl))
    exact congrArg (fun F => List.all _ F) (funext fun x => (midPiece_rel hE _ _ _).labelsPaired)
  · rfl

/-- **[R.15a.3.p2.v68f]** The inner factors of related chains differ by the sign of the factors inside the cut. -/
theorem innerAmp_rel {Γ Γ' : CutGraph nf} (H : HardSplit Γ) (H' : HardSplit Γ')
    (hx : H.extra = true) (hx' : H'.extra = true) (hl : H'.lsq = H.lsq) (d : ℂ)
    {e : Equiv.Perm ℕ} {S A A'} (hE : ERel e S A A') (hS : S.prod = 1) (k : ℕ) :
    ∀ (r : List (ℕ × ℕ)) (c : ℕ × ℕ), (∀ x ∈ c :: r, x.1 < x.2 ∧ x.2 ≤ k) → pairNested (c :: r) = true →
      innerAmp H' d A' k c r =
        (elemSlice S (2 * (k - c.2) + 1) (2 * (k - c.1) - 1)).prod * innerAmp H d A k c r := by
  have h0 := elemSlice_prod_ne_zero hS
  intro r
  induction r with
  | nil =>
    intro c _ _
    have e1 := (hE.slice (2 * (k - c.2) + 1) (2 * (k - c.1) - 1)).foldr.flatMatD H H' hx hx' hl d (h0 _ _)
    simp only [innerAmp, sliceLine]
    rw [e1]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  | cons c' r ih =>
    intro c hm hn
    simp only [pairNested, Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    obtain ⟨m1, m2⟩ := hm c (by simp)
    obtain ⟨m3, m4⟩ := hm c' (by simp)
    have e1 := (midPiece_rel hE k c c').flatMatD H H' hx hx' hl d
      (mul_ne_zero (h0 _ _) (mul_ne_zero one_ne_zero (mul_ne_zero (h0 _ _) one_ne_zero)))
    simp only [innerAmp]
    rw [e1, ih c' (fun x hx => hm x (List.mem_cons_of_mem _ hx)) n3, Matrix.trace_smul, smul_eq_mul,
      ← elemSlice_prod_split S (s := 2 * (k - c.2) + 1) (m := 2 * (k - c'.2)) (e := 2 * (k - c.1) - 1) (by omega) (by omega),
      ← elemSlice_prod_split S (s := 2 * (k - c'.2) + 1) (m := 2 * (k - c'.1) - 1) (e := 2 * (k - c.1) - 1)
        (by omega) (by omega), show 2 * (k - c'.1) - 1 + 1 = 2 * (k - c'.1) by omega]
    ring

/-- **[R.15a.3.p2.v68g]** The pieces of related chains cut at nested positions have the same amplitude [GE.E24z4], if the
total sign is `1`. -/
theorem listPieces_amp {Γ Γ' : CutGraph nf} (H : HardSplit Γ) (H' : HardSplit Γ')
    (hx : H.extra = true) (hx' : H'.extra = true) (hl : H'.lsq = H.lsq) (d : ℂ)
    {e : Equiv.Perm ℕ} {S A A'} (hE : ERel e S A A') (hS : S.prod = 1) {k : ℕ} (hn : S.length ≤ 2 * k + 1)
    {cs : List (ℕ × ℕ)} (hm : ∀ x ∈ cs, x.1 < x.2 ∧ x.2 ≤ k) (hc : pairNested cs = true) (a₀ b₀ : Fin 4) :
    pairNestAmpD H' d (listPieces A' k cs) a₀ b₀ = pairNestAmpD H d (listPieces A k cs) a₀ b₀ := by
  cases cs with
  | nil => rfl
  | cons c r =>
    obtain ⟨m1, m2⟩ := hm c (by simp)
    have h0 := elemSlice_prod_ne_zero hS
    have hprod := elemSlice_prod S (lo := 2 * (k - c.2)) (hi := 2 * (k - c.1)) (by omega) hn
    rw [hS] at hprod
    have e1 := (outPiece_rel hE k c).flatMatD H H' hx hx' hl d (mul_ne_zero (h0 _ _) (mul_ne_zero one_ne_zero (h0 _ _)))
    rw [pairNestAmpD_listPieces, pairNestAmpD_listPieces, innerAmp_rel H H' hx hx' hl d hE hS k r c hm hc, e1,
      Matrix.smul_apply, smul_eq_mul]
    linear_combination (innerAmp H d A k c r * flatMatD H d (outPiece A k c) a₀ b₀) * hprod

/-! ### Cut positions of a list of projections -/

/-- **[R.15a.3.p2.v68h]** A chain position [GE.E24y1] is a pair `a < b` on the chain. -/
theorem pairPos_bounds {hs : List (Fin Γ.g.nH)} {p : PairProj Γ} {c : ℕ × ℕ} (h : pairPos hs p = some c) :
    c.1 < c.2 ∧ c.2 ≤ hs.length - 1 := by
  have hat : ∀ (x y : Fin Γ.g.nH), pairPosAt hs x y = some c → c.1 < c.2 ∧ c.2 ≤ hs.length - 1 := by
    intro x y hc
    unfold pairPosAt at hc
    split_ifs at hc with hq
    obtain rfl := Option.some.inj hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hq
    have := List.idxOf_lt_length_of_mem hq.1.2
    exact ⟨hq.2, by dsimp only; omega⟩
  cases p with
  | gluon x y => cases h
  | quark x y =>
    simp only [pairPos, pairFlow] at h
    cases hq : Γ.g.field x <;> rw [hq] at h <;> exact hat _ _ h

/-- **[R.15a.3.p2.v68h]** The cut positions [GE.E24y3] are pairs `a < b` on the chain and strictly nested. -/
theorem pairCuts_bounds {hs : List (Fin Γ.g.nH)} {ps : List (PairProj Γ)} {cs : List (ℕ × ℕ)}
    (h : pairCuts hs ps = some cs) : (∀ x ∈ cs, x.1 < x.2 ∧ x.2 ≤ hs.length - 1) ∧ pairNested cs = true := by
  have hmem : ∀ (ps : List (PairProj Γ)) (xs : List (ℕ × ℕ)), ps.mapM (pairPos hs) = some xs →
      ∀ x ∈ xs, x.1 < x.2 ∧ x.2 ≤ hs.length - 1 := by
    intro ps
    induction ps with
    | nil =>
      intro xs hx x hm
      obtain rfl : [] = xs := by simpa using hx
      cases hm
    | cons p ps ih =>
      intro xs hx x hm
      rw [List.mapM_cons] at hx
      cases hp : pairPos hs p with
      | none => simp [hp] at hx
      | some y =>
        cases hq : ps.mapM (pairPos hs) with
        | none => simp [hp, hq] at hx
        | some ys =>
          obtain rfl : y :: ys = xs := by simpa [hp, hq] using hx
          rcases List.mem_cons.1 hm with rfl | hm
          · exact pairPos_bounds hp
          · exact ih ys hq x hm
  unfold pairCuts at h
  split at h
  · rename_i xs hxs
    dsimp only at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    rw [Bool.and_eq_true] at hc
    exact ⟨fun x hx => hmem ps xs hxs x (List.mem_mergeSort.1 hx), hc.2⟩
  · cases h

/-- **[R.15a.3.p2.v68i]** The chain position of any projection transports along the relabelling. -/
theorem pairPos_unrelabel (hs : List (Fin Γ.g.nH)) (p : PairProj (Γ.relabel σV σH)) :
    pairPos (Γ := Γ.relabel σV σH) (hs.map σH) p = pairPos hs p.unrelabel := by
  cases p with
  | gluon x y => rfl
  | quark x y =>
    refine Eq.trans ?_ (pairPos_relabel (σV := σV) (σH := σH) hs (σH.symm x) (σH.symm y))
    exact congrArg₂ (fun a b => pairPos (Γ := Γ.relabel σV σH) (hs.map σH) (.quark a b))
      (σH.apply_symm_apply x).symm (σH.apply_symm_apply y).symm

/-- **[R.15a.3.p2.v68i]** The cut positions of any list of projections transport along the relabelling. -/
theorem pairCuts_unrelabel (hs : List (Fin Γ.g.nH)) (ps : List (PairProj (Γ.relabel σV σH))) :
    pairCuts (Γ := Γ.relabel σV σH) (hs.map σH) ps = pairCuts hs (ps.map PairProj.unrelabel) := by
  have hm : ∀ ps : List (PairProj (Γ.relabel σV σH)), ps.mapM (pairPos (Γ := Γ.relabel σV σH) (hs.map σH)) =
      (ps.map PairProj.unrelabel).mapM (pairPos hs) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih, pairPos_unrelabel]
  unfold pairCuts
  rw [hm]

/-- **[R.15a.3.p2.v68i]** The target-line test of any list of projections transports along the relabelling. -/
theorem pairOnTargets_unrelabel (hs : List (Fin Γ.g.nH)) (ps : List (PairProj (Γ.relabel σV σH))) :
    pairOnTargets (Γ := Γ.relabel σV σH) (hs.map σH) ps = pairOnTargets hs (ps.map PairProj.unrelabel) := by
  match ps with
  | [] => rfl
  | [.gluon _ _] => rfl
  | [.quark x y] =>
    refine Eq.trans ?_ (pairOnTargets_relabel (σV := σV) (σH := σH) hs (σH.symm x) (σH.symm y))
    exact congrArg₂ (fun a b => pairOnTargets (Γ := Γ.relabel σV σH) (hs.map σH) [.quark a b])
      (σH.apply_symm_apply x).symm (σH.apply_symm_apply y).symm
  | p :: q :: r => cases p <;> rfl

/-! ### The pre-integrand -/

/-- **[R.15a.3.p2.v68j]** The amplitude in [GE.E26e] for one photon mode and nested cuts transports. -/
theorem nestAmp_unrelabel_list (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    {cs : List (ℕ × ℕ)} (hm : ∀ x ∈ cs, x.1 < x.2 ∧ x.2 ≤ hs.length - 1) (hc : pairNested cs = true)
    (μT μT' : Fin Γ.g.nH → Fin 4) {a₀ b₀ a₀' b₀' : Fin 4} (ha₀ : a₀' = a₀) (hb₀ : b₀' = b₀) :
    (let chs := (((innerGluonReps (Γ := Γ.relabel σV σH)).map fun h =>
        (gluonTermsD t H η h).map fun x => (h, x)).sections).map fun ch =>
          ch ++ (tgtGluonReps (Γ := Γ.relabel σV σH)).map
            (tgtGluonEntry (Γ := Γ.relabel σV σH) μT)
      if chs.all (fun ch => (pairPieceLines t H η pm (hs.map σH) cs ch).all labelsPaired) then
        (chs.map fun ch => (ch.map fun e => e.2.1).prod *
          pairNestAmpD H d (pairPieceLines t H η pm (hs.map σH) cs ch) a₀' b₀').sum
      else 0) =
    (let chs := (((innerGluonReps (Γ := Γ)).map fun h =>
        (gluonTermsD t.unrelabel H.unrelabel η h).map fun x => (h, x)).sections).map fun ch =>
          ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT')
      if chs.all (fun ch =>
          (pairPieceLines t.unrelabel H.unrelabel η pm hs cs ch).all labelsPaired) then
        (chs.map fun ch => (ch.map fun e => e.2.1).prod *
          pairNestAmpD H.unrelabel d
            (pairPieceLines t.unrelabel H.unrelabel η pm hs cs ch) a₀ b₀).sum
      else 0) := by
  subst ha₀ hb₀
  obtain ⟨r', hr', hi, ht⟩ := hG.line.relabel (σV := σV) (σH := σH)
  obtain ⟨e, he, he0⟩ := exists_label_perm r r'
  refine (nestAmp_one (Γ := Γ.relabel σV σH) t hi ht H η d pm _ _ μT _ _).trans (Eq.trans ?_
    (nestAmp_one t.unrelabel hG.line.inner hG.line.tgt H.unrelabel η d pm hs _ μT' _ _).symm)
  refine guardedSum_congr (gluonTermsD_oriented t hG.line hf hr' H η e) fun x z h => ?_
  obtain ⟨hc', s, hs1, hE⟩ := chainElemsD_oriented t hf.res H η pm he he0 (hG.line.fix r) hs
    hG.gluonSlot hG.verts h
  have hS : (chainSg (Γ := Γ) s hs).prod = 1 := by
    rcases hs1 with h | h <;> rw [h]
    · exact List.prod_eq_one (chainSg_one hs)
    · exact hG.sign
  have hlen : (hs.map σH).length - 1 = hs.length - 1 := by rw [List.length_map]
  have p1 : pairPieceLines t H η pm (hs.map σH) cs [(r', z)] =
      listPieces (chainElemsD (Γ := Γ.relabel σV σH) t H η pm (hs.map σH) [(r', z)]) (hs.length - 1) cs := by
    rw [← hlen]; rfl
  have p2 : pairPieceLines t.unrelabel H.unrelabel η pm hs cs [(r, x)] =
      listPieces (chainElemsD t.unrelabel H.unrelabel η pm hs [(r, x)]) (hs.length - 1) cs := rfl
  rw [p1, p2]
  refine ⟨listPieces_labels hE _ _, ?_⟩
  rw [listPieces_amp H.unrelabel H hx hx rfl d hE hS (length_chainSg s hs) hm hc]
  exact congrArg₂ (· * ·) (congrArg (fun c : ℂ => [c].prod) hc') rfl

/-- **[R.15a.3.p2.v68k]** The nested pre-integrand [GE.E26e] with any pair projections transports for a graph with one
gluon line on one open chain ([R.15a.3.p2.v62] for one projection). -/
theorem preIntegrandPPN_unrelabel_list (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    (hb : t.blobMap = none) (hvs : t.vsub (σV vT) = MomSub.id _) (H : HardSplit (Γ.relabel σV σH))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandPPN t H η d (hs.map σH) (σV vT) =
      preIntegrandPPN t.unrelabel H.unrelabel η d hs vT := by
  obtain ⟨a', c', hp, ha', hc'⟩ := hG.legs
  have hf' : FlipTerm t.factorTerm r := ⟨hf.res, hf.lsub, hf.gnum, hf.mark⟩
  have hcu : pairCuts (Γ := Γ.relabel σV σH) (hs.map σH) t.pairProj = pairCuts hs t.unrelabel.pairProj :=
    pairCuts_unrelabel hs t.pairProj
  unfold preIntegrandPPN
  rw [hcu]
  erw [List.head?_map, List.getLast?_map]
  cases hcs : pairCuts hs t.unrelabel.pairProj with
  | none => rfl
  | some cs =>
  obtain ⟨hm, hn⟩ := pairCuts_bounds hcs
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hG.loops, sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [colorFactorD_unrelabel_slots hG.slots hG.line.fix hG.colour t.unrelabel.factorTerm
      t.factorTerm rfl σ,
    targetFactor_unrelabel_term t σ H.loops hb hvs hp ha' hc']
  refine congrArg₂ (· * ·) rfl ?_
  have key : ∀ x y : Fin Γ.g.nH, x = y →
      spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field y) (σ y).1 := by
    rintro _ _ rfl
    rfl
  have ha₀ : spin4 ((Γ.relabel σV σH).g.field ((Γ.relabel σV σH).g.pair (σH hk)))
      (σ (σH.symm ((Γ.relabel σV σH).g.pair (σH hk)))).1 =
        spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1 := by
    erw [relabel_pair]
    exact key _ _ (σH.symm_apply_apply _)
  have hb₀ : spin4 ((Γ.relabel σV σH).g.field (σH h0)) (σ (σH.symm (σH h0))).1 =
      spin4 (Γ.g.field h0) (σ h0).1 := key _ _ (σH.symm_apply_apply _)
  have hA := fun pm => nestAmp_unrelabel_list t.factorTerm hG hf' H hx η d pm hm hn
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1) ha₀ hb₀
  have key2 : ∀ (c₁ c₂ A₁ A₂ B₁ B₂ : ℂ), A₁ = B₁ → A₂ = B₂ →
      -c₁ * A₁ + c₂ * A₂ = -c₁ * B₁ + c₂ * B₂ := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  exact key2 _ _ _ _ _ _ (hA .metric) (hA .momenta)

/-- **[R.15a.3.p2.v68] `hpre` on the terms with pair projections:** the pre-integrand [GE.E26] of a term of the relabelled
graph with any non-empty list of pair projections is that of the pulled-back term, for a graph with one open chain and one
gluon line on it. Outside the scope of [GE.E24u] both sides are `0`. -/
theorem preIntegrandD_unrelabel_oneGluon_list (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj ≠ []) (hb : t.blobMap = none)
    (hvs : t.vsub (σV vT) = MomSub.id _) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t.unrelabel H.unrelabel η d := by
  have hpp₀ : t.unrelabel.pairProj ≠ [] := fun h => hpp (List.map_eq_nil_iff.mp h)
  obtain ⟨a, ha⟩ := hG.start
  have h2 : openChain { t.unrelabel with pairProj := [] } = some hs :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have h1 : openChain { t with pairProj := [] } = some (hs.map σH) :=
    (openChain_eq_base _ rfl).trans (openChain_unrelabel t.kin t.route hG.target ha
      (fun v f => (hG.slots v).2.2 (.quark f)) (hG.chain _ _ hpdf))
  have hon : pairOnTargets (Γ := Γ.relabel σV σH) (hs.map σH) t.pairProj = pairOnTargets hs t.unrelabel.pairProj :=
    pairOnTargets_unrelabel hs t.pairProj
  have hcu : pairCuts (Γ := Γ.relabel σV σH) (hs.map σH) t.pairProj = pairCuts hs t.unrelabel.pairProj :=
    pairCuts_unrelabel hs t.pairProj
  have hc₀ : pairChain t.unrelabel =
      if pairOnTargets hs t.unrelabel.pairProj || (pairCuts hs t.unrelabel.pairProj).isSome then some hs else none := by
    unfold pairChain
    rw [h2, ite_eq_right (by simpa using hpp₀)]
  have hcR : pairChain t = if pairOnTargets hs t.unrelabel.pairProj || (pairCuts hs t.unrelabel.pairProj).isSome then
      some (hs.map σH) else none := by
    unfold pairChain
    rw [h1, ite_eq_right (by simpa using hpp), ← hon, ← hcu]
    rfl
  by_cases hin : (pairOnTargets hs t.unrelabel.pairProj || (pairCuts hs t.unrelabel.pairProj).isSome) = true
  swap
  · rw [ite_eq_right hin] at hc₀ hcR
    rw [preIntegrandD_of_pairProj_of_pairChain_none t hpdf hpp hcR,
      preIntegrandD_of_pairProj_of_pairChain_none t.unrelabel hpdf hpp₀ hc₀]
  rw [ite_eq_left hin] at hc₀ hcR
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) hG.target
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(hG.target vT).2 rfl])
      (fun v _ hv => (hG.target v).1 (by simpa using hv))
  rw [preIntegrandD_of_pairProj t hpdf hpp, preIntegrandD_of_pairProj t.unrelabel hpdf hpp₀]
  unfold preIntegrandPPD
  rw [hcR, hc₀, hf1, hf2]
  dsimp only
  by_cases ht : pairOnTargets hs t.unrelabel.pairProj = true
  · refine (ite_eq_left (hon.trans ht)).trans (Eq.trans ?_ (ite_eq_left ht).symm)
    have hq : ∃ x y, t.unrelabel.pairProj = [.quark x y] := by
      revert ht
      match t.unrelabel.pairProj with
      | [] => intro h; cases h
      | [.gluon _ _] => intro h; cases h
      | [.quark x y] => exact fun _ => ⟨x, y, rfl⟩
      | p :: q :: r => intro h; cases p <;> cases h
    obtain ⟨x, y, hxy⟩ := hq
    obtain ⟨p, hp, hp'⟩ := List.map_eq_singleton_iff.mp hxy
    have hpq : p = .quark (σH x) (σH y) := by
      cases p with
      | gluon _ _ => cases hp'
      | quark u v =>
        injection hp' with h1 h2
        subst h1 h2
        exact congrArg₂ PairProj.quark (σH.apply_symm_apply u).symm (σH.apply_symm_apply v).symm
    exact preIntegrandPPT_unrelabel_oneGluon t hG hf (hp.trans (congrArg (fun q => [q]) hpq)) hb hvs H hx η d
  · exact (ite_eq_right fun h => ht (hon.symm.trans h)).trans
      ((preIntegrandPPN_unrelabel_list t hG hf hb hvs H hx η d).trans (ite_eq_right ht).symm)

/-! ### Terms with any pair projections -/

/-- **[R.15a.3.p2.v69] The class of terms** [R.15a.3.p2.v64] without the condition on the pair projections. -/
structure PairListClass (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH) (u : Term Γ) : Prop where
  res : ∀ h, u.res h = none
  lsub : u.lsub (Γ.g.pair r) = u.lsub r
  gnum : ∀ h, u.gnum h ≠ .transverse
  mark : u.gnum r ≠ .kGluon
  blob : u.blobMap = none
  vsub : u.vsub vT = MomSub.id Γ

/-- **[R.15a.3.p2.v69]** The base term with any UV subtractions is in the class. -/
theorem PairListClass.base (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH) (k : Kin nf) (R : MomentumRouting Γ)
    (us : List (UVSub Γ)) : PairListClass vT r { Term.base k R with uvSub := us } where
  res _ := rfl
  lsub := rfl
  gnum _ := by simp [Term.base]
  mark := by simp [Term.base]
  blob := rfl
  vsub := rfl

/-- **[R.15a.3.p2.v69a]** The class is stable under the approximation [RG.11.d8] with any pair projection, for a
collinear set `A` that contains the target and not the `H` end `r`. -/
theorem PairListClass.approx {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {u : Term Γ} (h : PairListClass vT r u)
    {A : Finset (Fin Γ.g.nV)} (hT : vT ∈ A) (hr : r ∉ hardAttach Γ A) (p : PairProj Γ) :
    PairListClass vT r (addPair p (kGluonsExcept A ∅ (onShellHard (momProj A u)))) where
  res := h.res
  lsub := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, Γ.g.pair_invol, h.lsub]
    exact if_congr and_comm rfl rfl
  gnum x := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj]
    split_ifs
    · simp
    · exact h.gnum x
  mark := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, hr, false_and, if_false]
    exact h.mark
  blob := h.blob
  vsub := by
    simp only [addPair, kGluonsExcept, onShellHard, momProj, hT, if_true]
    exact h.vsub

/-- **[R.15a.3.p2.v69b] `hpre` on the class:** the pre-integrand [GE.E26] of a term whose pull-back is in
[R.15a.3.p2.v69] transports, whatever pair projections it carries ([R.15a.3.p2.v68]). -/
theorem PairListClass.preIntegrandD {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hG : OneGluonChain Γ vT r hs) {t : Term (Γ.relabel σV σH)} (h : PairListClass vT r t.unrelabel)
    (hpdf : t.kin.pdf = none) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t H η d = GE.preIntegrandD t.unrelabel H.unrelabel η d := by
  have hf : FlipTerm t r := by
    refine ⟨fun x => ?_, h.lsub, h.gnum, fun hm => h.mark hm.1⟩
    obtain ⟨y, rfl⟩ := σH.surjective x
    exact Option.map_eq_none_iff.mp (h.res y)
  have hb : t.blobMap = none := Option.map_eq_none_iff.mp h.blob
  by_cases h0 : t.pairProj = []
  · exact preIntegrandD_unrelabel_oneGluon t hG hf hpdf h0 hb h.vsub H hx η d
  · exact preIntegrandD_unrelabel_oneGluon_list t hG hf hpdf h0 hb h.vsub H hx η d

end DISFact.GE
