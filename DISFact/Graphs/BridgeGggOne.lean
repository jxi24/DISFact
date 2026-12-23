import DISFact.Graphs.BridgeGggDirac

/-!
# The `d = 4` bridge for one target-fed three-gluon vertex (B85 (A), [GE.15.g7])

Both sides of the Dirac identity of [GE.15.g4] equal the contracted chain [GE.15.g6] `gTot`:
the spin fibre sum of the four-dimensional body, and the `d = 4` chain matrix [GE.E24g3].
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

variable {h0 : Fin Γ.g.nH} {vT vG : Fin Γ.g.nV} {gV : Fin Γ.g.nH} {e : Fin 3 → Fin Γ.g.nH}
  {tl : List (Fin Γ.g.nH)} {hL hR : Fin Γ.g.nH}

/-! ### Graph side -/

/-- **[GE.15.g7]** The line product of the four-dimensional body along the shape [GE.15.g6]. -/
theorem GggShape.prod_lines (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (σ : Assign Γ)
    (hc : colorFactorD t σ ≠ 0) (L : FullLoop Γ) (η : ℝ) {s : Fin Γ.g.nH → Fin 4}
    (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ))) :
    ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h),
        lineFactor t (liftSpin σ s) L η h =
      ((h0 :: walkQuark Γ.g.nH h0).map fun q =>
          quarkLineMat t L η q (s (Γ.g.pair q)) (s q)).prod *
        (innerNum t L η gV (s gV) (s (Γ.g.pair gV)) *
          (tl.map fun g => if s g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0).prod) := by
  classical
  have hlt (q : Fin Γ.g.nH) : min q (Γ.g.pair q) < Γ.g.pair (min q (Γ.g.pair q)) := by
    rcases lt_or_gt_of_ne (Ne.symm (S.noext q)) with hq | hq
    · simpa [min_eq_left hq.le] using hq
    · simpa [min_eq_right hq.le, Γ.g.pair_invol] using hq
  have hcol (q : Fin Γ.g.nH) : lineColor (liftSpin σ s) (min q (Γ.g.pair q)) = 1 :=
    lineColor_liftSpin_eq_one t σ s hc (hlt q)
  have hsp := spinOf_liftSpin_of_mem_freeSet hs
  have hset : Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h) =
      (((h0 :: walkQuark Γ.g.nH h0) ++ gV :: tl).map fun h => min h (Γ.g.pair h)).toFinset := by
    ext h
    rw [Finset.mem_filter, List.mem_toFinset]
    refine ⟨fun hh => S.lineCover h hh.2, fun hh => ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hh
    exact hlt q
  rw [hset, List.prod_toFinset _ S.lineNodup, List.map_map, List.map_append, List.prod_append]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
    have hqf : ∃ f, Γ.g.field q = .quark f := by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact S.startF
      · obtain ⟨p, hp⟩ := S.exists_step hq
        obtain ⟨f, hf, -⟩ := S.step _ hp
        exact ⟨f, hf⟩
    obtain ⟨f, hf⟩ := hqf
    have h := lineFactor_quark_of_dual S.dual t (liftSpin σ s) L η hf (min_choice q (Γ.g.pair q))
      (hcol q)
    rw [hsp] at h
    exact h
  rw [List.map_cons, List.prod_cons]
  congr 1
  · show lineFactor t (liftSpin σ s) L η (min gV (Γ.g.pair gV)) = _
    have hcg := hcol gV
    unfold innerNum
    rcases lt_or_gt_of_ne (Ne.symm (S.noext gV)) with hq | hq
    · rw [min_eq_left hq.le] at hcg ⊢
      rw [lineFactor_gluon_eq t _ L η S.gVf hcg, hsp, ite_eq_left hq]
    · rw [min_eq_right hq.le] at hcg ⊢
      have hf : Γ.g.field (Γ.g.pair gV) = .gluon := by rw [S.dual, S.gVf]; rfl
      rw [lineFactor_gluon_eq t _ L η hf hcg, hsp, ite_eq_right (not_lt.2 hq.le), Γ.g.pair_invol]
  · refine congrArg List.prod (List.map_congr_left fun g hg => ?_)
    obtain ⟨hgf, hgt, hgn⟩ := S.tlp g hg
    show lineFactor t (liftSpin σ s) L η (min g (Γ.g.pair g)) = _
    have hcg := hcol g
    have hsT : s (Γ.g.pair g) = spinOf σ (Γ.g.pair g) :=
      mem_freeSet.1 hs _ (by simp [freeHE, hgt])
    rcases min_choice g (Γ.g.pair g) with hm | hm <;> rw [hm] at hcg ⊢
    · rw [lineFactor_gluon_eq t _ L η hgf hcg, hsp, hsT]
      simp [gluonLineNum, hgt]
    · have hf : Γ.g.field (Γ.g.pair g) = .gluon := by rw [S.dual, hgf]; rfl
      rw [lineFactor_gluon_eq t _ L η hf hcg, hsp, Γ.g.pair_invol, hsT]
      simp [gluonLineNum, hgt, eq_comm]

/-- **[GE.15.g7]** The vertex product of the four-dimensional body, where the target gluon `δ`s
hold. -/
theorem GggShape.prod_vertices (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (σ : Assign Γ)
    (L : FullLoop Γ) (ρL ρR : Fin 4) {s : Fin Γ.g.nH → Fin 4}
    (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)))
    (hg : ∀ g ∈ tl, s g = spinOf σ (Γ.g.pair g)) :
    ∏ v, vertexDiracG t (liftSpin σ s) L ρL ρR v =
      gggX t L (spinOf σ) vG gV (Chain.basisSlot (s gV)) *
        (((h0 :: walkQuark Γ.g.nH h0).zip (walkQuark Γ.g.nH h0)).map fun x =>
          slotMat t (spinOf σ) gV (Chain.basisSlot (s (Γ.g.pair gV))) (Chain.basisSlot ρL)
            (Chain.basisSlot ρR) (Γ.g.vtx x.2) (s x.2) (s (Γ.g.pair x.1))).prod := by
  classical
  have hsp := spinOf_liftSpin_of_mem_freeSet hs
  have hspx (h : Fin Γ.g.nH) : spin4 (Γ.g.field h) (liftSpin σ s h).1 = s h := congrFun hsp h
  have hu : (Finset.univ : Finset (Fin Γ.g.nV)) =
      (vT :: vG :: (walkQuark Γ.g.nH h0).map Γ.g.vtx).toFinset :=
    (Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (S.coverV v)).symm
  rw [hu, List.prod_toFinset _ S.nodupV, List.map_cons, List.map_cons, List.prod_cons,
    List.prod_cons]
  have h1 : vertexDiracG t (liftSpin σ s) L ρL ρR vT = 1 := by
    simp [vertexDiracG, vertexDirac, S.kindT]
  have h2 : vertexDiracG t (liftSpin σ s) L ρL ρR vG =
      gggX t L (spinOf σ) vG gV (Chain.basisSlot (s gV)) := by
    rw [vertexDiracG, ite_eq_left S.kindG, gggLorentz4_eq t L (spinOf σ) S.slots, hsp]
    intro i hi
    rw [hsp]
    exact hg _ (S.slotsT i hi)
  rw [h1, h2, one_mul]
  congr 1
  have hz : walkQuark Γ.g.nH h0 =
      ((h0 :: walkQuark Γ.g.nH h0).zip (walkQuark Γ.g.nH h0)).map Prod.snd :=
    (List.map_snd_zip (by simp)).symm
  conv_lhs => rw [hz]
  rw [List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
  obtain ⟨f, -, hQ, hA, hk⟩ := S.step x hx
  show vertexDiracG t (liftSpin σ s) L ρL ρR (Γ.g.vtx x.2) = _
  rcases hk with hk | ⟨hk, k, hkk, hkt⟩
  · rw [vertexDiracG, ite_eq_right (by simp [hk]),
      vertexDirac_current t _ L ρL ρR hk (hOut := x.2) (hIn := Γ.g.pair x.1)
        (by simp [slotHE, slotField, hQ]) (by simp [slotHE, slotField, hA]), hspx, hspx]
    simp only [slotMat, hk]
    split_ifs <;> rfl
  · rw [vertexDiracG, ite_eq_right (by simp [hk]),
      vertexDirac_qqg t _ L ρL ρR hk (hOut := x.2) (hIn := Γ.g.pair x.1) (hg := k)
        (by simp [slotHE, slotField, hQ]) (by simp [slotHE, slotField, hA])
        (by simp [slotHE, slotField, hkk]), hspx, hspx, hspx]
    simp only [slotMat, hk, hkk]
    by_cases hkg : k = Γ.g.pair gV
    · simp only [hkg, ite_true]
    · simp only [hkg, ite_false, hg k (hkt.resolve_left hkg)]

/-- **[GE.15.g7] Graph side of the Dirac identity:** the spin fibre sum of the four-dimensional
body is the entry of the contracted chain [GE.15.g6] at the photon basis slots. -/
theorem GggShape.fibreSum (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (σ : Assign Γ)
    (hσ : tgtSpinOnly σ) (hc : colorFactorD t σ ≠ 0) (L : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    ∑ σ' ∈ univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBodyG t σ' L η ρL ρR =
      gTot t L η (spinOf σ) h0 vG gV (Chain.basisSlot ρL) (Chain.basisSlot ρR)
        (spinOf σ (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0))) (spinOf σ h0) := by
  classical
  set a := spinOf σ (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0)) with ha
  let Ms : Fin 4 → List (Matrix (Fin 4) (Fin 4) ℂ) := fun ν =>
    chainPathMatrices (quarkLineMat t L η) (fun q => slotMat t (spinOf σ) gV (Chain.basisSlot ν)
      (Chain.basisSlot ρL) (Chain.basisSlot ρR) (Γ.g.vtx q)) h0 (walkQuark Γ.g.nH h0)
  let K : Fin 4 → Fin 4 → ℂ := fun μ ν =>
    gggX t L (spinOf σ) vG gV (Chain.basisSlot μ) * innerNum t L η gV μ ν
  have hBody : ∀ s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)),
      diracBodyG t (liftSpin σ s) L η ρL ρR =
        (tl.map fun g => if s g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0).prod *
          (K (s gV) (s (Γ.g.pair gV)) * pathProd s (Ms (s (Γ.g.pair gV)))
            (chainJunctions h0 (walkQuark Γ.g.nH h0)) a (spinOf σ h0)) := by
    intro s hs
    rw [diracBodyG, S.prod_lines t σ hc L η hs]
    by_cases hg : ∀ g ∈ tl, s g = spinOf σ (Γ.g.pair g)
    · rw [S.prod_vertices t σ L ρL ρR hs hg]
      have hp := pathProd_chainPathMatrices (quarkLineMat t L η) (fun q =>
        slotMat t (spinOf σ) gV (Chain.basisSlot (s (Γ.g.pair gV)))
          (Chain.basisSlot ρL) (Chain.basisSlot ρR) (Γ.g.vtx q)) s h0 Γ.g.nH
      dsimp only at hp
      have e1 : s (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0)) = a :=
        mem_freeSet.1 hs _ (by simp only [freeHE, Finset.mem_filter, S.stop]; simp)
      have e2 : s h0 = spinOf σ h0 := mem_freeSet.1 hs _ (by simp [freeHE, S.startT])
      rw [e1, e2] at hp
      simp only [Ms, K, hp]
      ring
    · push Not at hg
      obtain ⟨g, hgm, hne⟩ := hg
      have hz : (tl.map fun g => if s g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0).prod = 0 :=
        List.prod_eq_zero (List.mem_map.2 ⟨g, hgm, by simp [hne]⟩)
      rw [hz]
      ring
  rw [sum_fibre_eq_sum_freeSet σ hσ (fun σ' => diracBodyG t σ' L η ρL ρR)
    (fun s => diracBodyG t (liftSpin σ s) L η ρL ρR) fun σ' hp =>
      (congrArg (fun x => diracBodyG t x L η ρL ρR) (liftSpin_spinOf hp)).symm,
    Finset.sum_congr rfl hBody, S.free,
    sum_freeSet_two (fun g => spinOf σ (Γ.g.pair g)) _ tl gV (Γ.g.pair gV) K Ms a (spinOf σ h0)
      (spinOf σ) S.freeNodup (fun ν => chainPathMatrices_length _ _ _ _)]
  simp only [gTot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, K]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Ms, chainPathMatrices_prod, gChain]

/-! ### Flat side -/

open Chain in
/-- **[GE.15.g7]** [R.15c.1.h219] from the pairing of dual species alone. -/
theorem find_tgtGluonEntry_of_dual (hd : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hn : ∀ h, Γ.g.pair h ≠ h) (μ : Fin Γ.g.nH → Fin 4) {g : Fin Γ.g.nH}
    (hg : Γ.g.field g = .gluon) (ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target)
    (hnt : Γ.g.kind (Γ.g.vtx g) ≠ .target) :
    ∃ r, ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μ)).find?
        (fun e => e.1 == g || Γ.g.pair e.1 == g) =
      some (r, (1, GEnd.lin [(1, [Atom.vec (basisSlot (μ (Γ.g.pair g)))])],
        GEnd.lin [(1, [Atom.vec (basisSlot (μ (Γ.g.pair g)))])])) := by
  classical
  let ch := (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μ)
  have hgp : Γ.g.field (Γ.g.pair g) = .gluon := by rw [hd, hg]; rfl
  have hrep {r : Fin Γ.g.nH} (hr : r < Γ.g.pair r) (hf : Γ.g.field r = .gluon)
      (hT : Γ.g.kind (Γ.g.vtx r) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) = .target) :
      r ∈ tgtGluonReps (Γ := Γ) := by
    rcases hT with hT | hT <;> simp [tgtGluonReps, gluonReps, hr, hf, hT]
  change ∃ r, ch.find? _ = _
  cases he : ch.find? (fun e => e.1 == g || Γ.g.pair e.1 == g) with
  | none =>
    have hn' := List.find?_eq_none.mp he
    rcases lt_or_gt_of_ne (Ne.symm (hn g)) with hh | hh
    · exact (hn' (tgtGluonEntry μ g)
        (List.mem_map_of_mem (hrep hh hg (Or.inr ht))) (by simp [tgtGluonEntry])).elim
    · have hh' : Γ.g.pair g < Γ.g.pair (Γ.g.pair g) := by rwa [Γ.g.pair_invol]
      exact (hn' (tgtGluonEntry μ (Γ.g.pair g))
        (List.mem_map_of_mem (hrep hh' hgp (Or.inl ht)))
        (by simp [tgtGluonEntry, Γ.g.pair_invol])).elim
  | some e =>
    have hp := List.find?_some he
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    change (r == g || Γ.g.pair r == g) = true at hp
    simp only [Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with hp | hp
    · subst hp
      exact ⟨r, by simp [tgtGluonEntry, hnt]⟩
    · have er : r = Γ.g.pair g := by rw [← hp, Γ.g.pair_invol]
      subst r
      exact ⟨Γ.g.pair g, by simp [tgtGluonEntry, ht]⟩

/-- **[GE.15.g7]** The contraction [GE.E24g2] leaves the target gluon entries unchanged. -/
theorem gggEntryD_tgt (t : Term Γ) (H : HardSplit Γ) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (μ : Fin Γ.g.nH → Fin 4) {h : Fin Γ.g.nH} (hh : h ∈ tgtGluonReps (Γ := Γ)) :
    gggEntryD t H ch (tgtGluonEntry μ h) = tgtGluonEntry μ h := by
  have ht : Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
    simpa using (List.mem_filter.1 hh).2
  have h1 : (tgtGluonEntry μ h).1 = h := rfl
  unfold gggEntryD
  simp only [h1]
  rcases ht with ht | ht <;> simp [ht]

/-- **[GE.15.g7]** The vertex part [GE.E24g2] reads the slot vectors only at its target slots. -/
theorem gggLorentzD_congr (t : Term Γ) (H : HardSplit Γ) (hs : GggSlots vG gV e)
    {xs xs' : Fin Γ.g.nH → Fin 4 → ℂ} (h : ∀ i, e i ≠ gV → xs (e i) = xs' (e i))
    (y : Fin 4 → ℂ) : gggLorentzD t H vG xs gV y = gggLorentzD t H vG xs' gV y := by
  obtain ⟨-, hi, -⟩ := hs
  unfold gggLorentzD
  dsimp only
  congr 2
  funext i
  rw [hi i]
  by_cases hg : e i = gV
  · simp [hg]
  · simp [hg, h i hg]

open Chain in
/-- **[GE.15.g7] The inner gluon entry after the contraction [GE.E24g2]:** its chain end is a
slashed vector, and coefficient times vector is the three-gluon vertex contracted with the tensor
[GE.15.g5] of the gluon term. -/
theorem GggShape.gggEntryD_inner (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ)
    (L : FullLoop Γ) (μT : Fin Γ.g.nH → Fin 4) {x : ℂ × GEnd × GEnd} (hx : GoodTerm x)
    {r : Fin Γ.g.nH} (hr : r = gV ∨ r = Γ.g.pair gV) :
    ∃ c ts, GoodEnd ts ∧
      gggEntryD t ⟨0, L, 0, true⟩ ((r, x) :: (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)) (r, x) =
        (r, (c, if r = gV then .lin [] else .lin ts, if r = gV then .lin ts else .lin [])) ∧
      ∀ ν, c * ftVecD ts ν = ∑ μ : Fin 4, gggX t L μT vG gV (Chain.basisSlot μ) *
        (if r = gV then endTensor x μ ν else endTensor x ν μ) := by
  classical
  obtain ⟨φ, hφ⟩ := gggX_linear t L μT S.slots
  obtain ⟨f, hf⟩ := S.gCk
  have hGk : Γ.g.kind (Γ.g.vtx gV) = .ggg := by rw [S.gVv]; exact S.kindG
  set ch := (r, x) :: (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) with hch
  let XS : Fin Γ.g.nH → Fin 4 → ℂ := fun h => match choiceEnd ch h with
    | some (.lin ts) => ftVecD ts
    | _ => 0
  have hne := S.noext gV
  have hX (y : Fin 4 → ℂ) :
      gggLorentzD t ⟨0, L, 0, true⟩ (Γ.g.vtx gV) XS gV y = φ y := by
    rw [← hφ, S.gVv]
    unfold gggX
    refine gggLorentzD_congr t _ S.slots (fun i hi => ?_) y
    have hm := S.slotsT i hi
    obtain ⟨hgf, hgt, hgn⟩ := S.tlp _ hm
    obtain ⟨r', hr'⟩ := find_tgtGluonEntry_of_dual S.dual S.noext μT hgf hgt hgn
    have hd := List.nodup_append.1 S.freeNodup
    have hn1 : gV ≠ e i := fun h => hd.2.2 _ hm _ (List.mem_cons_self) h.symm
    have hn2 : Γ.g.pair gV ≠ e i := fun h =>
      hd.2.2 _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self) h.symm
    have hh : (r == e i || Γ.g.pair r == e i) = false := by
      rcases hr with rfl | rfl <;> simp [hn1, hn2, Γ.g.pair_invol]
    have hce : choiceEnd ch (e i) =
        some (.lin [(1, [Atom.vec (basisSlot (μT (Γ.g.pair (e i))))])]) := by
      unfold choiceEnd
      rw [hch, List.find?_cons_of_neg (by simpa using hh), hr']
      simp
    show (match choiceEnd ch (e i) with
      | some (.lin ts) => ftVecD ts
      | _ => 0) = _
    rw [hce]
    simp [ftVecD]
  have hlab (ν : Fin 4) : ftVecD ((List.finRange 4).map fun μ =>
      (DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot μ) *
        gggLorentzD t ⟨0, L, 0, true⟩ (Γ.g.vtx gV) XS gV (Chain.basisSlot μ),
          [Chain.Atom.vec (Chain.basisSlot μ)])) ν = DiracModel4.η ν * φ (Chain.basisSlot ν) := by
    simp only [hX]
    fin_cases ν <;> simp [ftVecD, List.finRange_succ, DiracModel4.g, DiracModel4.η,
      Chain.basisSlot]
  have hgood : GoodEnd ((List.finRange 4).map fun μ =>
      (DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot μ) *
        gggLorentzD t ⟨0, L, 0, true⟩ (Γ.g.vtx gV) XS gV (Chain.basisSlot μ),
          [Chain.Atom.vec (Chain.basisSlot μ)])) := by
    intro w hw
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hw
    exact Or.inl ⟨_, rfl⟩
  have hsum (a : List (FTerm (Fin 4 → ℂ))) : (a.map fun x => match x.2 with
      | [Atom.vec y] => x.1 * gggLorentzD t ⟨0, L, 0, true⟩ (Γ.g.vtx gV) XS gV y
      | _ => 0).sum = φ (ftVecD a) := by
    simp only [hX]
    exact linForm_goodEnd φ a
  have hexp (a : List (FTerm (Fin 4 → ℂ))) :
      ∑ μ : Fin 4, φ (Chain.basisSlot μ) * ftVecD a μ = φ (ftVecD a) :=
    (linForm_expand φ _).symm
  simp only [hφ]
  rcases hr with rfl | rfl
  · rcases hx with ⟨c, rfl⟩ | ⟨c, a, b, rfl, ha, hb⟩
    · refine ⟨c, _, hgood, ?_, fun ν => ?_⟩
      · unfold gggEntryD
        simp only [hGk, hf, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rfl
      · rw [hlab]
        simp only [ite_true, endTensor]
        fin_cases ν <;> simp <;> ring
    · refine ⟨c * φ (ftVecD a), b, hb, ?_, fun ν => ?_⟩
      · rw [← hsum a]
        unfold gggEntryD
        simp only [hGk, hf, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rfl
      · simp only [ite_true, endTensor]
        rw [← hexp a, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun μ _ => by ring
  · have hne' : gV ≠ Γ.g.pair gV := Ne.symm hne
    rcases hx with ⟨c, rfl⟩ | ⟨c, a, b, rfl, ha, hb⟩
    · refine ⟨c, _, hgood, ?_, fun ν => ?_⟩
      · unfold gggEntryD
        simp only [hGk, hf, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, ite_false,
          false_and, Γ.g.pair_invol, hne, hne']
        rfl
      · rw [hlab]
        simp only [hne, ite_false, endTensor]
        fin_cases ν <;> simp <;> ring
    · refine ⟨c * φ (ftVecD b), a, ha, ?_, fun ν => ?_⟩
      · rw [← hsum b]
        unfold gggEntryD
        simp only [hGk, hf, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, ite_false,
          false_and, Γ.g.pair_invol, hne, hne']
        rfl
      · simp only [hne, ite_false, endTensor]
        rw [← hexp b, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun μ _ => by ring

end GE

end DISFact
