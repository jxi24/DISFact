import DISFact.Assembly.PdfChainGluon

/-!
# [P4.h13.reg.c.x] The two one-gluon PDF graphs with a cut gluon between the quark and the Wilson line

`chainWilsonGraph f true` [GE.E32m] has the quark-gluon vertex left of the cut and the Wilson vertex right of it. Here is
its mirror image, and both are order-two PDF graphs [G.7].
-/

namespace DISFact

open _root_.DISFact.GE

variable {nf : ℕ}

/-- **[P4.h13.reg.c.x.d1]** The mirror of `chainWilsonGraph f true`: the Wilson vertex `3` left of the cut, the quark-gluon
vertex `4` right of it, the gluon is cut. -/
abbrev chainWilsonMirror (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark f), .pdfOp (.quark f), .eikonalG, .qqg f]
      pair := ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .antiquark f, .eikonal, .quark f, .eikonal,
        .eikonal, .eikonal, .gluon, .antiquark f, .quark f, .gluon] }
  side := ![true, true, false, true, false]

/-- **[P4.h13.reg.c.x0]** If `x` is the only QCD vertex and has two lines to other vertices than the target, there is no
correction on a target leg. -/
theorem noTargetLegCorrection_of_two_lines (Γ : CutGraph nf) {x : Fin Γ.g.nV} {l l' : Fin Γ.g.nH}
    (hx : ∀ v, Γ.LegVertexOK v → v = x) (hne : l ≠ l') (hl : Γ.g.vtx l = x) (hl' : Γ.g.vtx l' = x)
    (h1 : Γ.g.vtx (Γ.g.pair l) ≠ x) (h1' : Γ.g.vtx (Γ.g.pair l') ≠ x)
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair l)) ≠ .target) (h2' : Γ.g.kind (Γ.g.vtx (Γ.g.pair l')) ≠ .target) :
    Γ.NoTargetLegCorrection := by
  intro X hX
  obtain ⟨r, hr, -⟩ := hX.connected
  have hX' : ∀ v ∈ X, v = x := fun v hv => hx v (hX.vertex_ok v hv)
  have hxX : x ∈ X := hX' r hr ▸ hr
  exact hne (hX.one_line l l' ⟨hl ▸ hxX, fun h => h1 (hX' _ h), h2⟩ ⟨hl' ▸ hxX, fun h => h1' (hX' _ h), h2'⟩)

/-- **[P4.h13.reg.c.x1]** Every eikonal half-edge of `chainWilsonGraph f true` lies on an operator-to-cut path. -/
private theorem chainWilson_wilson_paths (f : Fin nf) :
    ∀ h, (chainWilsonGraph f true).g.field h = .eikonal → (chainWilsonGraph f true).OnWilsonPath (.quark f) h := by
  intro h hh
  have hne {Γ : CutGraph nf} {a b : Fin Γ.g.nH} (hab : a.val ≠ b.val) : a ≠ b := fun e => hab (congrArg Fin.val e)
  have s1 : (chainWilsonGraph f true).WilsonStep 5 6 :=
    ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
  have c1 : (chainWilsonGraph f true).IsCutEikonal 3 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have c2 : (chainWilsonGraph f true).IsCutEikonal 6 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have he : h = 3 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by fin_cases h <;> simp_all
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨3, 3, 3, rfl, rfl, .refl, .inl rfl, .refl, c1⟩
  · exact ⟨5, 5, 6, rfl, rfl, .refl, .inl rfl, .single s1, c2⟩
  · exact ⟨3, 3, 3, rfl, rfl, .refl, .inr rfl, .refl, c1⟩
  · exact ⟨5, 5, 6, rfl, rfl, .refl, .inr rfl, .single s1, c2⟩

/-- **[P4.h13.reg.c.x2]** Every eikonal half-edge of the mirror graph lies on an operator-to-cut path. -/
private theorem chainWilsonMirror_wilson_paths (f : Fin nf) :
    ∀ h, (chainWilsonMirror f).g.field h = .eikonal → (chainWilsonMirror f).OnWilsonPath (.quark f) h := by
  intro h hh
  have hne {Γ : CutGraph nf} {a b : Fin Γ.g.nH} (hab : a.val ≠ b.val) : a ≠ b := fun e => hab (congrArg Fin.val e)
  have s1 : (chainWilsonMirror f).WilsonStep 3 7 :=
    ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
  have c1 : (chainWilsonMirror f).IsCutEikonal 5 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have c2 : (chainWilsonMirror f).IsCutEikonal 7 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have he : h = 3 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by fin_cases h <;> simp_all
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨3, 3, 7, rfl, rfl, .refl, .inl rfl, .single s1, c2⟩
  · exact ⟨5, 5, 5, rfl, rfl, .refl, .inl rfl, .refl, c1⟩
  · exact ⟨3, 3, 7, rfl, rfl, .refl, .inr rfl, .single s1, c2⟩
  · exact ⟨5, 5, 5, rfl, rfl, .refl, .inr rfl, .refl, c1⟩

/-- **[P4.h13.reg.c.x3]** `chainWilsonGraph f true` is a quark PDF cut graph. -/
theorem chainWilsonReal_isPDF (f : Fin nf) : (chainWilsonGraph f true).IsPDF (.quark f) where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by
        intro v sig hsig
        fin_cases v
        · cases hsig
        · exact .inr ⟨_, rfl, rfl⟩
        · cases hsig; exact .inl rfl
        · cases hsig; exact .inl rfl
        · cases hsig
          exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _ from Multiset.cons_swap _ _ _)
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨10, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
        · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨11, rfl, rfl⟩
        · exact .single ⟨0, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  ops := ⟨1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
    intro u b hu; fin_cases u <;> simp_all⟩
  no_current := by intro v; fin_cases v <;> rfl
  op_orient := by
    intro h hk he; fin_cases h <;> simp_all [Parton.toField, FieldKind.dual]
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  wilson_reach := by
    intro v t ht
    have h : t = 0 := by fin_cases t <;> simp_all
    subst t
    fin_cases v
    · rfl
    · exact .tail (.single ⟨2, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩)
        ⟨9, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨4, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .tail (.single ⟨8, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩)
        ⟨9, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨9, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
  wilson_paths := chainWilson_wilson_paths f
  no_target_leg := noTargetLegCorrection_of_two_lines _ (x := (4 : Fin 5)) (l := (10 : Fin 12)) (l' := (11 : Fin 12))
    (fun v hv => by fin_cases v <;> simp_all [CutGraph.LegVertexOK])
    (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e)) rfl rfl (by simp) (by simp) (by simp) (by simp)

/-- **[P4.h13.reg.c.x4]** The mirror graph is a quark PDF cut graph. -/
theorem chainWilsonMirror_isPDF (f : Fin nf) : (chainWilsonMirror f).IsPDF (.quark f) where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by
        intro v sig hsig
        fin_cases v
        · cases hsig
        · exact .inr ⟨_, rfl, rfl⟩
        · cases hsig; exact .inl rfl
        · cases hsig; exact .inl rfl
        · cases hsig
          exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _ from Multiset.cons_swap _ _ _)
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨9, rfl, rfl⟩
        · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨11, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  ops := ⟨1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
    intro u b hu; fin_cases u <;> simp_all⟩
  no_current := by intro v; fin_cases v <;> rfl
  op_orient := by
    intro h hk he; fin_cases h <;> simp_all [Parton.toField, FieldKind.dual]
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  wilson_reach := by
    intro v t ht
    have h : t = 0 := by fin_cases t <;> simp_all
    subst t
    fin_cases v
    · rfl
    · exact .single ⟨2, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .tail (.single ⟨4, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩)
        ⟨10, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .tail (.single ⟨8, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩)
        ⟨10, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨10, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
  wilson_paths := chainWilsonMirror_wilson_paths f
  no_target_leg := noTargetLegCorrection_of_two_lines _ (x := (4 : Fin 5)) (l := (9 : Fin 12)) (l' := (11 : Fin 12))
    (fun v hv => by fin_cases v <;> simp_all [CutGraph.LegVertexOK])
    (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e)) rfl rfl (by simp) (by simp) (by simp) (by simp)

/-- **[P4.h13.reg.c.x5]** `chainWilsonGraph f true` is an order-two PDF graph. -/
theorem chainWilsonReal_mem_pdfGraphs (f : Fin nf) : chainWilsonGraph f true ∈ pdfGraphs nf (.quark f) 2 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨chainWilsonReal_isPDF f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[P4.h13.reg.c.x6]** The mirror graph is an order-two PDF graph. -/
theorem chainWilsonMirror_mem_pdfGraphs (f : Fin nf) : chainWilsonMirror f ∈ pdfGraphs nf (.quark f) 2 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨chainWilsonMirror_isPDF f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[P4.h13.reg.c.x7]** The mirror graph is in the scope of the PDF chain [GE.E32], for every term without pair
projections. -/
theorem chainWilsonMirror_pdfChain (f : Fin nf) (t : Term (chainWilsonMirror f)) (ξ : ℝ)
    (hk : t.kin.pdf = some (.quark f, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ([(0 : Fin 12)], [(4 : Fin 12), (10 : Fin 12)], 1) := by
  simp [pdfChain, hk, hp, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange, List.find?]
  rfl

/-- **[P4.h13.reg.c.x7a]** The chain of `chainWilsonGraph f true`, for every term without pair projections. -/
theorem chainWilsonReal_pdfChain (f : Fin nf) (t : Term (chainWilsonGraph f true)) (ξ : ℝ)
    (hk : t.kin.pdf = some (.quark f, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ([(0 : Fin 12), (10 : Fin 12)], [(4 : Fin 12)], 1) := by
  simp [pdfChain, hk, hp, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange, List.find?]
  rfl

/-- **[P4.h13.reg.c.x8]** The uncut Wilson segment `3` of the mirror graph sees the gluon at the Wilson line. -/
theorem chainWilsonMirror_emissions (f : Fin nf) :
    eikEmissions (Γ := chainWilsonMirror f) (3 : Fin 12) = [(8 : Fin 12)] := by
  have h1 := eikOuterGluons_one (Γ := chainWilsonMirror f) (v := (1 : Fin 5)) (w := (3 : Fin 5))
    (e := (3 : Fin 12)) (e' := (7 : Fin 12)) (g := (8 : Fin 12)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl
  simp [eikEmissions, h1]

/-- **[P4.h13.reg.c.x9]** The representatives of the two Wilson segments of the mirror graph. -/
private theorem chainWilsonMirror_reps (f : Fin nf) :
    (Finset.univ.filter fun h : Fin 12 => h < (chainWilsonMirror f).g.pair h ∧
      ((chainWilsonMirror f).g.field h == .eikonal) = true) = {3, 5} := by
  ext h; fin_cases h <;> simp

/-- **[P4.h13.reg.c.x10] Eikonal factor of the mirror graph:** `i/(p⁺ + iη)`, `p⁺` the cut gluon's plus momentum out of
the Wilson line. -/
theorem eikLinesD_chainWilsonMirror (f : Fin nf) (t : Term (chainWilsonMirror f)) (H : HardSplit (chainWilsonMirror f))
    (η : ℝ) : eikLinesD t H η = Model.SM.eikonalProp true (t.propMom (8 : Fin 12) H.loops).plus η := by
  have h3 : eikPropagatorPlus t H (3 : Fin 12) = (t.propMom (8 : Fin 12) H.loops).plus := by
    simp [eikPropagatorPlus, eikPlusAt, chainWilsonMirror_emissions f]
  change (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < (chainWilsonMirror f).g.pair h ∧
      ((chainWilsonMirror f).g.field h == .eikonal) = true), _) = _
  rw [chainWilsonMirror_reps, Finset.prod_insert (by decide), Finset.prod_singleton, ← h3]
  simp [Canon.isCut]

end DISFact
