import DISFact.Graphs.RelabelValue

/-! # Relabelling the two-particle DIS sum -/

namespace DISFact

variable {nf : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- **[G.37.R14.check.lab1]** The physical two-particle cuts are transported by a
half-edge permutation. Sorting by the new labels can exchange their order. -/
theorem GE.cutReps_relabel_perm (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (cutReps (Γ := Γ.relabel σV σH)).Perm ((cutReps (Γ := Γ)).map σH) := by
  unfold cutReps
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map σH.injective)).mpr
  intro h
  obtain ⟨j, rfl⟩ := σH.surjective h
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, isCut_relabel, relabel_vtx,
    relabel_side, relabel_field]

set_option backward.isDefEq.respectTransparency false in
/-- **[G.37.R14.check.lab2]** The conditions defining a DIS graph transport along
vertex and half-edge permutations. -/
theorem CutGraph.IsDIS.relabel {Γ : CutGraph nf} (H : Γ.IsDIS)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel σV σH).IsDIS := by
  let G := Γ.relabel σV σH
  have hk (v) : G.g.kind (σV v) = Γ.g.kind v := GE.relabel_kind Γ σV σH v
  have hv (h) : G.g.vtx (σH h) = σV (Γ.g.vtx h) := GE.relabel_vtx Γ σV σH h
  have hp (h) : G.g.pair (σH h) = σH (Γ.g.pair h) := GE.relabel_pair Γ σV σH h
  have hs (v) : G.side (σV v) = Γ.side v := GE.relabel_side Γ σV σH v
  have hpath {v w} (p : Relation.ReflTransGen (fun a b =>
      ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v w) :
      Relation.ReflTransGen (fun a b =>
        ∃ h, G.g.vtx h = a ∧ G.g.vtx (G.g.pair h) = b) (σV v) (σV w) :=
    p.lift σV fun _ _ ⟨h, ha, hb⟩ => ⟨σH h, by rw [hv, ha], by rw [hp, hv, hb]⟩
  obtain ⟨f, f', v, w, hvw, hfl, hfr, hl, hr, hu⟩ := H.currents
  change G.IsDIS
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨h, rfl⟩ := σH.surjective h
    rw [hp]
    exact fun he => H.wf.no_external h (σH.injective he)
  · intro h
    obtain ⟨h, rfl⟩ := σH.surjective h
    simpa only [hp, show ∀ j, G.g.field (σH j) = Γ.g.field j from
      GE.relabel_field Γ σV σH] using H.wf.dual h
  · intro h
    simpa [G, CutGraph.relabel] using H.wf.no_target_selfloop (σH.symm h)
  · intro v sig hh
    have he : (G.g.halfEdgesAt v).val.map G.g.field =
        (Γ.g.halfEdgesAt (σV.symm v)).val.map Γ.g.field := by
      rw [CutGraph.halfEdgesAt_relabel]
      simp [G, Finset.map_val, Multiset.map_map, CutGraph.relabel]
    rw [he]
    simpa [G, CutGraph.relabel] using H.wf.signature (σV.symm v) sig hh
  · exact fun v j => H.wf.ct_pos (σV.symm v) j
  · intro (a : Fin Γ.g.nV) (b : Fin Γ.g.nV)
    obtain ⟨a, rfl⟩ := σV.surjective a
    obtain ⟨b, rfl⟩ := σV.surjective b
    exact hpath (H.wf.connected a b)
  · have he : G.verticesOfKind .target = (Γ.verticesOfKind .target).map σV.toEmbedding := by
      ext (u : Fin Γ.g.nV)
      simp [G, CutGraph.verticesOfKind, CutGraph.relabel]
    rw [he, Finset.card_map]
    exact H.one_target
  · refine ⟨f, f', σV v, σV w, fun he => hvw (σV.injective he), by rwa [hk],
      by rwa [hk], by rwa [hs], by rwa [hs], ?_⟩
    intro u j hj
    obtain ⟨u, rfl⟩ := σV.surjective u
    rw [hk] at hj
    exact (hu u j hj).imp (congrArg σV) (congrArg σV)
  · intro v
    simpa [G, CutGraph.relabel] using H.no_eikonal (σV.symm v)
  · intro v a
    simpa [G, CutGraph.relabel] using H.no_pdfOp (σV.symm v) a
  · intro h hh
    simpa [G, CutGraph.relabel] using H.cut_ok (σH.symm h)
      (by simpa [G, CutGraph.IsCut, CutGraph.relabel] using hh)
  · intro v h
    exact H.target_side (σV.symm v) h
  · intro v hh s
    obtain ⟨v, rfl⟩ := σV.surjective v
    rw [hk] at hh
    obtain ⟨h, ha, hb⟩ := H.target_cut v hh s
    exact ⟨σH h, by rw [hv, ha], by rw [hp, hv, hs, hb]⟩
  · intro v hh
    obtain ⟨v, rfl⟩ := σV.surjective v
    rw [hk] at hh
    obtain ⟨w, f, hfw, path⟩ := H.photon_reach v hh
    refine ⟨σV w, f, by rwa [hk], path.lift σV ?_⟩
    intro a b ⟨ha, hb, h, hha, hhb⟩
    exact ⟨by rwa [hk], by rwa [hk], σH h, by rw [hv, hha], by rw [hp, hv, hhb]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **[G.37.G9.check.lab3]** Relabelling a member of the filtered sum preserves its order
and its number of cuts. -/
theorem CutGraph.relabel_mem_disGraphs_twoCuts {Γ : CutGraph nf} {k : ℕ}
    (hΓ : Γ ∈ (disGraphs nf k).filter (fun G => (GE.cutReps (Γ := G)).length = 2))
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    Γ.relabel σV σH ∈ (disGraphs nf k).filter (fun G => (GE.cutReps (Γ := G)).length = 2) := by
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, gPower_relabel]
    exact ⟨hm.1.relabel σV σH, hm.2⟩
  · rw [(GE.cutReps_relabel_perm Γ σV σH).length_eq, List.length_map, hc]

namespace PartonicEval

/-- **[G.37.R14.check.lab4]** The four real-emission products. On each side a
flag records whether the gluon vertex is encountered first from the target. -/
abbrev realEmissionRep (f : Fin nf) (leftFirst rightFirst : Bool) : CutGraph nf where
  g := { (realEmission f).g with
    vtx := ![0, 0, 1, 1, 2, 2, 3, 3, if leftFirst then 3 else 1,
      4, 4, if rightFirst then 4 else 2]
    kind := ![.target, if leftFirst then .current f else .qqg f,
      if rightFirst then .current f else .qqg f,
      if leftFirst then .qqg f else .current f, if rightFirst then .qqg f else .current f] }
  side := (realEmission f).side

/-- **[G.37.G9.check.lab4]** The four fusion products for a single produced flavour.
The two flags specify the vertex order in the two pieces of the fermion cycle. -/
abbrev gluonFusionRep (f : Fin nf) (leftFirst rightFirst : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 2, 2, 3, 3, 4, 4, 1,
        if leftFirst then 1 else 2, if rightFirst then 4 else 3]
      kind := ![.target, if leftFirst then .qqg f else .current f,
        if leftFirst then .current f else .qqg f,
        if rightFirst then .current f else .qqg f,
        if rightFirst then .qqg f else .current f]
      pair := ![10, 11, 3, 2, 5, 4, 7, 6, 9, 8, 0, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .antiquark f, .gluon, .gluon] }
  side := ![true, true, true, false, false]

/-- **[G.37.R14.check.lab5]** Real-emission representatives share the quark and gluon cut
positions, independent of the positions of the photon vertices. -/
theorem realEmissionRep_cutReps (f : Fin nf) (leftFirst rightFirst : Bool) :
    GE.cutReps (Γ := realEmissionRep f leftFirst rightFirst) = [2, 8] := by
  cases leftFirst <;> cases rightFirst <;> rfl

/-- **[G.37.G9.check.lab5]** Fusion representatives have a quark and antiquark cut;
the quark cycle crosses the cut and contributes no closed-loop minus sign. -/
theorem gluonFusionRep_cutReps (f : Fin nf) (leftFirst rightFirst : Bool) :
    let Γ := gluonFusionRep f leftFirst rightFirst
    GE.cutReps (Γ := Γ) = [4, 9] ∧ GE.closedFermionLoops (Γ := Γ) = 0 := by
  have hcurrent : ((.current f : VertexKind nf) != .target) = true :=
    bne_iff_ne.mpr (by intro h; cases h)
  have hqqg : ((.qqg f : VertexKind nf) != .target) = true :=
    bne_iff_ne.mpr (by intro h; cases h)
  cases leftFirst <;> cases rightFirst <;> refine ⟨rfl, ?_⟩
  all_goals
    simp (config := {decide := true}) [GE.closedFermionLoops, GE.walkQuark, GE.nextQuark,
      GE.findField, GE.hList, List.finRange_succ, List.filter, GE.Canon.isCut, hcurrent, hqqg]

/-- **[G.37.R14.check.lab7]** Each quark representative is an admissible order-two
two-particle DIS graph. -/
theorem realEmissionRep_mem (f : Fin nf) (leftFirst rightFirst : Bool) :
    realEmissionRep f leftFirst rightFirst ∈
      (disGraphs nf 2).filter (fun Γ => (GE.cutReps (Γ := Γ)).length = 2) := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, by simp [realEmissionRep_cutReps]⟩
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · cases leftFirst <;> cases rightFirst
    all_goals
      refine ⟨⟨(realEmission_isDIS f).wf.no_external, (realEmission_isDIS f).wf.dual,
        ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        fin_cases h <;> simp
      · intro v sig hsig
        fin_cases v <;> cases hsig <;> exact .inl rfl
      · intro v j
        fin_cases v <;> simp [VertexKind.ctOrder]
      · refine FGraph.connected_of_root _ 0 fun v => ?_
        fin_cases v
        · rfl
        · exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨6, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail (.single ⟨1, rfl, rfl⟩) ⟨10, rfl, rfl⟩
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
      · refine Finset.card_eq_one.mpr ⟨0, ?_⟩
        ext v
        fin_cases v <;> simp [CutGraph.verticesOfKind]
      · first
        | refine ⟨f, f, 1, 2, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · intro h; cases h
          · rfl
          · rfl
          · intro u f' hu; fin_cases u <;> simp_all
        | refine ⟨f, f, 1, 4, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · intro h; cases h
          · rfl
          · rfl
          · intro u f' hu; fin_cases u <;> simp_all
        | refine ⟨f, f, 3, 2, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · intro h; cases h
          · rfl
          · rfl
          · intro u f' hu; fin_cases u <;> simp_all
        | refine ⟨f, f, 3, 4, ?_, rfl, rfl, rfl, rfl, ?_⟩
          · intro h; cases h
          · intro u f' hu; fin_cases u <;> simp_all
      · intro v
        fin_cases v <;> simp
      · intro v a
        fin_cases v <;> simp
      · intro h _
        fin_cases h <;> trivial
      · intro v hv
        fin_cases v <;> simp_all
      · intro v hv s
        fin_cases v <;> simp at hv
        cases s <;> first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩
      · intro v hv
        fin_cases v <;> simp at hv
        all_goals
          first
          | exact ⟨1, f, rfl, .refl⟩
          | exact ⟨2, f, rfl, .refl⟩
          | exact ⟨3, f, rfl, .refl⟩
          | exact ⟨4, f, rfl, .refl⟩
          | exact ⟨1, f, rfl, .single ⟨by simp, by simp, 6, rfl, rfl⟩⟩
          | exact ⟨2, f, rfl, .single ⟨by simp, by simp, 10, rfl, rfl⟩⟩
          | exact ⟨3, f, rfl, .single ⟨by simp, by simp, 3, rfl, rfl⟩⟩
          | exact ⟨4, f, rfl, .single ⟨by simp, by simp, 4, rfl, rfl⟩⟩
  · cases leftFirst <;> cases rightFirst <;>
      simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[G.37.G9.check.lab7]** Each fusion representative is an admissible order-two
two-particle DIS graph. -/
theorem gluonFusionRep_mem (f : Fin nf) (leftFirst rightFirst : Bool) :
    gluonFusionRep f leftFirst rightFirst ∈
      (disGraphs nf 2).filter (fun Γ => (GE.cutReps (Γ := Γ)).length = 2) := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, by rw [(gluonFusionRep_cutReps f leftFirst rightFirst).1]; rfl⟩
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · cases leftFirst <;> cases rightFirst
    all_goals
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        fin_cases h <;> simp
      · intro h
        fin_cases h <;> rfl
      · intro h
        fin_cases h <;> simp
      · intro v sig hsig
        fin_cases v <;> cases hsig <;> apply Or.inl
        all_goals
          first
          | rfl
          | change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
            exact Multiset.cons_swap _ _ _
          | change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
            exact Multiset.cons_swap _ _ _
      · intro v j
        fin_cases v <;> simp [VertexKind.ctOrder]
      · refine FGraph.connected_of_root _ 0 fun v => ?_
        fin_cases v
        · rfl
        all_goals
          first
          | exact .single ⟨0, rfl, rfl⟩
          | exact .single ⟨1, rfl, rfl⟩
          | exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩
          | exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨3, rfl, rfl⟩
          | exact Relation.ReflTransGen.tail (.single ⟨1, rfl, rfl⟩) ⟨6, rfl, rfl⟩
          | exact Relation.ReflTransGen.tail (.single ⟨1, rfl, rfl⟩) ⟨7, rfl, rfl⟩
      · refine Finset.card_eq_one.mpr ⟨0, ?_⟩
        ext v
        fin_cases v <;> simp [CutGraph.verticesOfKind]
      · first
        | refine ⟨f, f, 1, 3, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · intro h; cases h
          · rfl
          · rfl
          · intro u f' hu; fin_cases u <;> simp_all
        | refine ⟨f, f, 1, 4, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · intro h; cases h
          · rfl
          · rfl
          · intro u f' hu; fin_cases u <;> simp_all
        | refine ⟨f, f, 2, 3, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · intro h; cases h
          · rfl
          · rfl
          · intro u f' hu; fin_cases u <;> simp_all
        | refine ⟨f, f, 2, 4, ?_, rfl, rfl, rfl, rfl, ?_⟩
          · intro h; cases h
          · intro u f' hu; fin_cases u <;> simp_all
      · intro v
        fin_cases v <;> simp
      · intro v a
        fin_cases v <;> simp
      · intro h _
        fin_cases h <;> trivial
      · intro v hv
        fin_cases v <;> simp_all
      · intro v hv s
        fin_cases v <;> simp at hv
        cases s <;> first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩
      · intro v hv
        fin_cases v <;> simp at hv
        all_goals
          first
          | exact ⟨1, f, rfl, .refl⟩
          | exact ⟨2, f, rfl, .refl⟩
          | exact ⟨3, f, rfl, .refl⟩
          | exact ⟨4, f, rfl, .refl⟩
          | exact ⟨1, f, rfl, .single ⟨by simp, by simp, 3, rfl, rfl⟩⟩
          | exact ⟨2, f, rfl, .single ⟨by simp, by simp, 2, rfl, rfl⟩⟩
          | exact ⟨3, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩
          | exact ⟨4, f, rfl, .single ⟨by simp, by simp, 6, rfl, rfl⟩⟩
  · cases leftFirst <;> cases rightFirst <;>
      simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[G.37.R14.check.lab6]** A labelled sum reduces to a sum over representatives
when the relabelling map enumerates the support and has no repetitions. The
factor `5! · 12!` counts the vertex and half-edge permutations. -/
theorem sum_twoBody_labellings {I : Type*} [Fintype I]
    (s : Finset (CutGraph nf)) (profile : CutGraph nf → ℂ)
    (label : I → (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) → CutGraph nf)
    (value : I → ℂ)
    (hinj : Function.Injective (fun x : I × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
      label x.1 x.2))
    (hmem : ∀ i σ, label i σ ∈ s)
    (hsupport : ∀ Γ ∈ s, profile Γ ≠ 0 → ∃ i σ, label i σ = Γ)
    (hvalue : ∀ i σ, profile (label i σ) = value i) :
    (∑ Γ ∈ s, profile Γ) = (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
      ∑ i, value i := by
  classical
  calc
    _ = ∑ x : I × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)), value x.1 := by
      symm
      refine Finset.sum_bij_ne_zero (fun x _ _ => label x.1 x.2)
        (fun x _ _ => hmem x.1 x.2) (fun _ _ _ _ _ _ h => hinj h) ?_
        (fun x _ _ => (hvalue x.1 x.2).symm)
      intro Γ hΓ hne
      obtain ⟨i, σ, rfl⟩ := hsupport Γ hΓ hne
      exact ⟨(i, σ), Finset.mem_univ _, hvalue i σ ▸ hne, rfl⟩
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      simp [Fintype.card_perm, nsmul_eq_mul, Nat.cast_mul]

end PartonicEval

end DISFact
