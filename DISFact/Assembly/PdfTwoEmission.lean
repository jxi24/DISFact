import DISFact.Graphs.BoostScaling
import DISFact.Assembly.OrderOneClassify
import DISFact.Assembly.OrderOnePdfClassify

/-! # PDF graphs with two target gluons on the Wilson line (B94 item 1 (A))

Checks of the extended PDF chain [GE.E32] and Wilson propagators [GE.E32d]: the order-one values are
unchanged, and at order two the propagators follow Collins (7.49)–(7.51). -/

namespace DISFact

open _root_.DISFact.GE

variable {nf : ℕ}

/-! ### Emissions along a Wilson line -/

section Emissions

variable {Γ : CutGraph nf}

/-- **[GE.E32l]** The outward walk [GE.E9d] ends at a cut segment. -/
theorem eikChain_stop {n : ℕ} (hn : 1 ≤ n) {e : Fin Γ.g.nH} (hc : Canon.isCut Γ e = true) :
    eikChain n e = [e] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [eikChain, hc]

/-- **[GE.E32l]** One outward step of the walk [GE.E9d] through an emission. -/
theorem eikChain_step {n : ℕ} {e e' : Fin Γ.g.nH} (hc : Canon.isCut Γ e = false)
    (hs : eikNext e = some e') : eikChain (n + 1) e = e :: eikChain n e' := by
  simp [eikChain, hc, hs]

/-- **[GE.E32l]** The half-edges on the walk from an operator are near ends [GE.E9a]. -/
theorem eikNear_of_mem {v : Fin Γ.g.nV} {r e : Fin Γ.g.nH} (hop : isPdfOp v = true)
    (hr : findField Γ v .eikonal 0 = some r) (he : e ∈ eikChain Γ.g.nH r) : eikNear e = true := by
  unfold eikNear
  exact List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [hop, hr, he]⟩

/-- **[GE.E32l] One emission:** the segment between the operator and the emission sees its gluon. -/
theorem eikOuterGluons_one {v w : Fin Γ.g.nV} {e e' g : Fin Γ.g.nH} (hn : 2 ≤ Γ.g.nH)
    (hop : isPdfOp v = true) (hr : findField Γ v .eikonal 0 = some e)
    (hc : Canon.isCut Γ e = false) (hs : eikNext e = some e') (hc' : Canon.isCut Γ e' = true)
    (hw : Γ.g.vtx (Γ.g.pair e) = w) (hk : Γ.g.kind w = .eikonalG)
    (hg : findField Γ w .gluon 0 = some g) : eikOuterGluons e = [g] := by
  have ch : ∀ n, 2 ≤ n → eikChain n e = [e, e'] := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 2 = (m + 1) + 1 from rfl, eikChain_step hc hs, eikChain_stop (by omega) hc']
  have near : eikNear e = true := eikNear_of_mem hop hr (by rw [ch _ hn]; simp)
  simp [eikOuterGluons, eikNearEnd, near, ch _ hn, hc, hc', hw, hk, hg]

/-- **[GE.E32l] Two emissions on one side:** the segment next to the operator sees both gluons, the
segment between the emissions only the outer one (Collins (7.51)). -/
theorem eikOuterGluons_two {v w w' : Fin Γ.g.nV} {e e' e'' g g' : Fin Γ.g.nH} (hn : 3 ≤ Γ.g.nH)
    (hop : isPdfOp v = true) (hr : findField Γ v .eikonal 0 = some e)
    (hc : Canon.isCut Γ e = false) (hs : eikNext e = some e')
    (hc' : Canon.isCut Γ e' = false) (hs' : eikNext e' = some e'')
    (hc'' : Canon.isCut Γ e'' = true)
    (hw : Γ.g.vtx (Γ.g.pair e) = w) (hk : Γ.g.kind w = .eikonalG)
    (hg : findField Γ w .gluon 0 = some g)
    (hw' : Γ.g.vtx (Γ.g.pair e') = w') (hk' : Γ.g.kind w' = .eikonalG)
    (hg' : findField Γ w' .gluon 0 = some g') :
    eikOuterGluons e = [g, g'] ∧ eikOuterGluons e' = [g'] := by
  have ch' : ∀ n, 2 ≤ n → eikChain n e' = [e', e''] := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 2 = (m + 1) + 1 from rfl, eikChain_step hc' hs', eikChain_stop (by omega) hc'']
  have ch : ∀ n, 3 ≤ n → eikChain n e = [e, e', e''] := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 3 = (m + 2) + 1 from rfl, eikChain_step hc hs, ch' _ (by omega)]
  have near : eikNear e = true := eikNear_of_mem hop hr (by rw [ch _ hn]; simp)
  have near' : eikNear e' = true := eikNear_of_mem hop hr (by rw [ch _ hn]; simp)
  constructor
  · simp [eikOuterGluons, eikNearEnd, near, ch _ hn, hc, hc', hc'', hw, hk, hg, hw', hk', hg']
  · simp [eikOuterGluons, eikNearEnd, near', ch' _ (by omega : 2 ≤ Γ.g.nH), hc', hc'', hw', hk', hg']

end Emissions

/-- **[GE.E32g]** Two target gluons on the left part of the Wilson line: `T` emits the quark, the
antiquark and gluons `2` (inner emission, vertex `3`) and `3` (outer emission, vertex `4`). -/
abbrev twoEmissionLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark f), .pdfOp (.quark f), .eikonalG, .eikonalG]
      pair := ![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .gluon, .gluon, .antiquark f, .eikonal, .quark f,
        .eikonal, .eikonal, .eikonal, .gluon, .eikonal, .eikonal, .gluon] }
  side := ![true, true, false, true, true]

/-- **[GE.E32g]** One target gluon on each side of the cut: gluon `2` at vertex `3` (left), gluon `3` at
vertex `4` (right). -/
abbrev twoEmissionBoth (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark f), .pdfOp (.quark f), .eikonalG, .eikonalG]
      pair := ![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .gluon, .gluon, .antiquark f, .eikonal, .quark f,
        .eikonal, .eikonal, .eikonal, .gluon, .eikonal, .eikonal, .gluon] }
  side := ![true, true, false, true, false]

/-- **[GE.E32k]** Every eikonal half-edge of [GE.E32g] `twoEmissionLeft` lies on an operator-to-cut path. -/
private theorem twoEmissionLeft_wilson_paths (f : Fin nf) :
    ∀ h, (twoEmissionLeft f).g.field h = .eikonal → (twoEmissionLeft f).OnWilsonPath (.quark f) h := by
  intro h hh
  have hne {Γ : CutGraph nf} {a b : Fin Γ.g.nH} (hab : a.val ≠ b.val) : a ≠ b :=
    fun e => hab (congrArg Fin.val e)
  have s1 : (twoEmissionLeft f).WilsonStep 5 9 :=
    ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
  have s2 : (twoEmissionLeft f).WilsonStep 9 12 :=
    ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
  have c2 : (twoEmissionLeft f).IsCutEikonal 12 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have he : h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 11 ∨ h = 12 := by
    fin_cases h <;> simp_all
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 5, 12, rfl, rfl, .refl, .inl rfl, .tail (.single s1) s2, c2⟩
  · exact ⟨5, 12, 12, rfl, rfl, .tail (.single s1) s2, .inr rfl, .refl, c2⟩
  · exact ⟨5, 5, 12, rfl, rfl, .refl, .inr rfl, .tail (.single s1) s2, c2⟩
  · exact ⟨5, 9, 12, rfl, rfl, .single s1, .inl rfl, .single s2, c2⟩
  · exact ⟨5, 9, 12, rfl, rfl, .single s1, .inr rfl, .single s2, c2⟩
  · exact ⟨5, 12, 12, rfl, rfl, .tail (.single s1) s2, .inl rfl, .refl, c2⟩

/-- **[GE.E32k]** The graph [GE.E32g] `twoEmissionLeft` is a quark PDF cut graph. -/
theorem twoEmissionLeft_isPDF (f : Fin nf) : (twoEmissionLeft f).IsPDF (.quark f) where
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
        · cases hsig; exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
        · exact .single ⟨2, rfl, rfl⟩
        · exact .single ⟨3, rfl, rfl⟩ }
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
    · exact .single ⟨4, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨6, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨10, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨13, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
  wilson_paths := twoEmissionLeft_wilson_paths f
  no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
    fin_cases v <;> simp [CutGraph.LegVertexOK] at hv

/-- **[GE.E32k]** The graph [GE.E32g] `twoEmissionLeft` is an order-two PDF graph. -/
theorem twoEmissionLeft_mem_pdfGraphs (f : Fin nf) : twoEmissionLeft f ∈ pdfGraphs nf (.quark f) 2 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨twoEmissionLeft_isPDF f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[GE.E32k]** Every eikonal half-edge of [GE.E32g] `twoEmissionBoth` lies on an operator-to-cut path. -/
private theorem twoEmissionBoth_wilson_paths (f : Fin nf) :
    ∀ h, (twoEmissionBoth f).g.field h = .eikonal → (twoEmissionBoth f).OnWilsonPath (.quark f) h := by
  intro h hh
  have hne {Γ : CutGraph nf} {a b : Fin Γ.g.nH} (hab : a.val ≠ b.val) : a ≠ b :=
    fun e => hab (congrArg Fin.val e)
  have s1 : (twoEmissionBoth f).WilsonStep 5 9 :=
    ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
  have s2 : (twoEmissionBoth f).WilsonStep 7 12 :=
    ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
  have c1 : (twoEmissionBoth f).IsCutEikonal 9 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have c2 : (twoEmissionBoth f).IsCutEikonal 12 := ⟨by simp [CutGraph.IsCut], rfl⟩
  have he : h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 11 ∨ h = 12 := by
    fin_cases h <;> simp_all
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 5, 9, rfl, rfl, .refl, .inl rfl, .single s1, c1⟩
  · exact ⟨7, 7, 12, rfl, rfl, .refl, .inl rfl, .single s2, c2⟩
  · exact ⟨5, 5, 9, rfl, rfl, .refl, .inr rfl, .single s1, c1⟩
  · exact ⟨5, 9, 9, rfl, rfl, .single s1, .inl rfl, .refl, c1⟩
  · exact ⟨7, 7, 12, rfl, rfl, .refl, .inr rfl, .single s2, c2⟩
  · exact ⟨7, 12, 12, rfl, rfl, .single s2, .inl rfl, .refl, c2⟩

/-- **[GE.E32k]** The graph [GE.E32g] `twoEmissionBoth` is a quark PDF cut graph. -/
theorem twoEmissionBoth_isPDF (f : Fin nf) : (twoEmissionBoth f).IsPDF (.quark f) where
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
        · cases hsig; exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
        · exact .single ⟨2, rfl, rfl⟩
        · exact .single ⟨3, rfl, rfl⟩ }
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
    · exact .single ⟨4, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨6, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨10, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
    · exact .single ⟨13, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal] at h⟩
  wilson_paths := twoEmissionBoth_wilson_paths f
  no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
    fin_cases v <;> simp [CutGraph.LegVertexOK] at hv

/-- **[GE.E32k]** The graph [GE.E32g] `twoEmissionBoth` is an order-two PDF graph. -/
theorem twoEmissionBoth_mem_pdfGraphs (f : Fin nf) : twoEmissionBoth f ∈ pdfGraphs nf (.quark f) 2 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨twoEmissionBoth_isPDF f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[GE.E32g]** The target of [GE.E32g] has the shape [GE.E32] `pdfGluonLegTarget`. -/
theorem twoEmissionLeft_target (f : Fin nf) :
    pdfGluonLegTarget (Γ := twoEmissionLeft f) (0 : Fin 5) = true := by
  simp [pdfGluonLegTarget, hList, List.finRange, List.countP, List.countP.go]

/-- **[GE.E32g]** The target of [GE.E32g] has the shape [GE.E32] `pdfGluonLegTarget`. -/
theorem twoEmissionBoth_target (f : Fin nf) :
    pdfGluonLegTarget (Γ := twoEmissionBoth f) (0 : Fin 5) = true := by
  simp [pdfGluonLegTarget, hList, List.finRange, List.countP, List.countP.go]

/-- **[GE.E32h]** The two-emission graph (same side) is in the scope of the PDF chain [GE.E32]. -/
theorem twoEmissionLeft_pdfChain (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (twoEmissionLeft f)) :
    pdfChain (Term.base k R) = some ([(0 : Fin 14)], [(6 : Fin 14)], 1) := by
  simp [pdfChain, Term.base, hk, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange,
    List.find?, pdfGluonLegTarget, List.countP, List.countP.go]
  try rfl

/-- **[GE.E32h]** The graph with one emission on each side is in the scope of the PDF chain
[GE.E32]. -/
theorem twoEmissionBoth_pdfChain (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (twoEmissionBoth f)) :
    pdfChain (Term.base k R) = some ([(0 : Fin 14)], [(6 : Fin 14)], 1) := by
  simp [pdfChain, Term.base, hk, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange,
    List.find?, pdfGluonLegTarget, List.countP, List.countP.go]
  try rfl

/-- **[GE.E32i]** Emissions seen by the uncut segments of [GE.E32g], same side: both gluons next to the
operator, only the outer one on the next segment. -/
theorem twoEmissionLeft_emissions (f : Fin nf) :
    eikEmissions (Γ := twoEmissionLeft f) (5 : Fin 14) = [(10 : Fin 14), (13 : Fin 14)] ∧
      eikEmissions (Γ := twoEmissionLeft f) (9 : Fin 14) = [(13 : Fin 14)] := by
  obtain ⟨h1, h2⟩ := eikOuterGluons_two (Γ := twoEmissionLeft f) (v := (1 : Fin 5))
    (w := (3 : Fin 5)) (w' := (4 : Fin 5)) (e := (5 : Fin 14)) (e' := (9 : Fin 14))
    (e'' := (12 : Fin 14)) (g := (10 : Fin 14)) (g' := (13 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have ht := twoEmissionLeft_target f
  constructor
  · simp [eikEmissions, h1, ht]
  · simp [eikEmissions, h2, ht]

/-- **[GE.E32i]** Emissions seen by the uncut segments of [GE.E32g], opposite sides: the left gluon at its
Wilson end (`−g⁺`), the right one at its target end (`+g⁺`). -/
theorem twoEmissionBoth_emissions (f : Fin nf) :
    eikEmissions (Γ := twoEmissionBoth f) (5 : Fin 14) = [(10 : Fin 14)] ∧
      eikEmissions (Γ := twoEmissionBoth f) (7 : Fin 14) = [(3 : Fin 14)] := by
  have h1 := eikOuterGluons_one (Γ := twoEmissionBoth f) (v := (1 : Fin 5)) (w := (3 : Fin 5))
    (e := (5 : Fin 14)) (e' := (9 : Fin 14)) (g := (10 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 := eikOuterGluons_one (Γ := twoEmissionBoth f) (v := (2 : Fin 5)) (w := (4 : Fin 5))
    (e := (7 : Fin 14)) (e' := (12 : Fin 14)) (g := (13 : Fin 14)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have ht := twoEmissionBoth_target f
  constructor
  · simp [eikEmissions, h1, ht]
  · simp [eikEmissions, h2, ht]

/-- **[GE.E32i] Eikonal factor, two emissions on the left** (Collins (7.51), Q7):
`i/(−(g_in + g_out)⁺ + iη) · i/(−g_out⁺ + iη)`, the momenta taken at the Wilson ends of the gluons. -/
theorem eikLinesD_twoEmissionLeft (f : Fin nf) (t : Term (twoEmissionLeft f))
    (H : HardSplit (twoEmissionLeft f)) (η : ℝ) :
    eikLinesD t H η =
      Model.SM.eikonalProp true ((t.propMom (10 : Fin 14) H.loops).plus +
          (t.propMom (13 : Fin 14) H.loops).plus) η *
        Model.SM.eikonalProp true (t.propMom (13 : Fin 14) H.loops).plus η := by
  have hreps : (Finset.univ.filter fun h : Fin 14 => h < (twoEmissionLeft f).g.pair h ∧
      ((twoEmissionLeft f).g.field h == .eikonal) = true) = {5, 7, 9} := by
    ext h; fin_cases h <;> simp
  have h5 : eikPropagatorPlus t H (5 : Fin 14) = (t.propMom (10 : Fin 14) H.loops).plus +
      (t.propMom (13 : Fin 14) H.loops).plus := by
    simp [eikPropagatorPlus, (twoEmissionLeft_emissions f).1]
  have h9 : eikPropagatorPlus t H (9 : Fin 14) = (t.propMom (13 : Fin 14) H.loops).plus := by
    simp [eikPropagatorPlus, (twoEmissionLeft_emissions f).2]
  change (∏ h ∈ Finset.univ.filter (fun h : Fin 14 => h < (twoEmissionLeft f).g.pair h ∧
      ((twoEmissionLeft f).g.field h == .eikonal) = true), _) = _
  rw [hreps, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    ← h5, ← h9]
  simp [Canon.isCut]

/-- **[GE.E32i] Eikonal factor, one emission on each side:** `i/(−g_L⁺ + iη) · (−i)/(g_R⁺ − iη)`. -/
theorem eikLinesD_twoEmissionBoth (f : Fin nf) (t : Term (twoEmissionBoth f))
    (H : HardSplit (twoEmissionBoth f)) (η : ℝ) :
    eikLinesD t H η =
      Model.SM.eikonalProp true (t.propMom (10 : Fin 14) H.loops).plus η *
        Model.SM.eikonalProp false (t.propMom (3 : Fin 14) H.loops).plus η := by
  have hreps : (Finset.univ.filter fun h : Fin 14 => h < (twoEmissionBoth f).g.pair h ∧
      ((twoEmissionBoth f).g.field h == .eikonal) = true) = {5, 7, 9} := by
    ext h; fin_cases h <;> simp
  have h5 : eikPropagatorPlus t H (5 : Fin 14) = (t.propMom (10 : Fin 14) H.loops).plus := by
    simp [eikPropagatorPlus, (twoEmissionBoth_emissions f).1]
  have h7 : eikPropagatorPlus t H (7 : Fin 14) = (t.propMom (3 : Fin 14) H.loops).plus := by
    simp [eikPropagatorPlus, (twoEmissionBoth_emissions f).2]
  change (∏ h ∈ Finset.univ.filter (fun h : Fin 14 => h < (twoEmissionBoth f).g.pair h ∧
      ((twoEmissionBoth f).g.field h == .eikonal) = true), _) = _
  rw [hreps, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    ← h5, ← h7]
  simp [Canon.isCut]

set_option maxHeartbeats 1600000 in
/-- **[GE.E32j]** The uncut Wilson segment of [P4.h8.d2], emission on the left, sees the one gluon. -/
private theorem orderOneWilson_outerGluons_left (f : Fin nf) (anti : Bool) :
    eikOuterGluons (Γ := orderOneWilsonGraph f true anti) (4 : Fin 10) = [(9 : Fin 10)] := by
  have hop : isPdfOp (Γ := orderOneWilsonGraph f true anti) (1 : Fin 4) = true := by
    cases anti <;> rfl
  have hr : findField (orderOneWilsonGraph f true anti) (1 : Fin 4) .eikonal 0 =
      some (4 : Fin 10) := by cases anti <;> rfl
  have hc : Canon.isCut (orderOneWilsonGraph f true anti) (4 : Fin 10) = false := by
    cases anti <;> rfl
  have hs : eikNext (Γ := orderOneWilsonGraph f true anti) (4 : Fin 10) =
      some (8 : Fin 10) := by cases anti <;> rfl
  have hc' : Canon.isCut (orderOneWilsonGraph f true anti) (8 : Fin 10) = true := by
    cases anti <;> rfl
  have hg : findField (orderOneWilsonGraph f true anti) (3 : Fin 4) .gluon 0 =
      some (9 : Fin 10) := by cases anti <;> rfl
  exact eikOuterGluons_one (Γ := orderOneWilsonGraph f true anti) (Nat.le_of_ble_eq_true rfl)
    hop hr hc hs hc' rfl rfl hg

set_option maxHeartbeats 1600000 in
/-- **[GE.E32j]** The uncut Wilson segment of [P4.h8.d2], emission on the right, sees the one gluon. -/
private theorem orderOneWilson_outerGluons_right (f : Fin nf) (anti : Bool) :
    eikOuterGluons (Γ := orderOneWilsonGraph f false anti) (6 : Fin 10) = [(9 : Fin 10)] := by
  have hop : isPdfOp (Γ := orderOneWilsonGraph f false anti) (2 : Fin 4) = true := by
    cases anti <;> rfl
  have hr : findField (orderOneWilsonGraph f false anti) (2 : Fin 4) .eikonal 0 =
      some (6 : Fin 10) := by cases anti <;> rfl
  have hc : Canon.isCut (orderOneWilsonGraph f false anti) (6 : Fin 10) = false := by
    cases anti <;> rfl
  have hs : eikNext (Γ := orderOneWilsonGraph f false anti) (6 : Fin 10) =
      some (7 : Fin 10) := by cases anti <;> rfl
  have hc' : Canon.isCut (orderOneWilsonGraph f false anti) (7 : Fin 10) = true := by
    cases anti <;> rfl
  have hg : findField (orderOneWilsonGraph f false anti) (3 : Fin 4) .gluon 0 =
      some (9 : Fin 10) := by cases anti <;> rfl
  exact eikOuterGluons_one (Γ := orderOneWilsonGraph f false anti) (Nat.le_of_ble_eq_true rfl)
    hop hr hc hs hc' rfl rfl hg

/-- **[GE.E32j]** One emission: the Wilson propagator of [P4.h8.d2] carries the gluon's plus momentum at
the Wilson line (left) or at the target (right), as before B94 item 1. -/
theorem eikPropagatorPlus_orderOneWilson (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneWilsonGraph f left anti)) (H : HardSplit (orderOneWilsonGraph f left anti)) :
    eikPropagatorPlus t H (if left then (4 : Fin 10) else (6 : Fin 10)) =
      (t.propMom (if left then (9 : Fin 10) else (2 : Fin 10)) H.loops).plus := by
  have he : eikEmissions (Γ := orderOneWilsonGraph f left anti)
      (if left then (4 : Fin 10) else (6 : Fin 10)) =
        [if left then (9 : Fin 10) else (2 : Fin 10)] := by
    have ht : pdfGluonLegTarget (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4) = true := by
      cases anti <;> simp [pdfGluonLegTarget, hList, List.finRange, List.countP, List.countP.go,
        FieldKind.dual]
    have ho : eikOuterGluons (Γ := orderOneWilsonGraph f left anti)
        (if left then (4 : Fin 10) else (6 : Fin 10)) = [(9 : Fin 10)] := by
      cases left
      · exact orderOneWilson_outerGluons_right f anti
      · exact orderOneWilson_outerGluons_left f anti
    cases left <;> simp_all [eikEmissions]
  rw [eikPropagatorPlus, he]
  simp

/-- **[GE.E32j]** On order-one quark or antiquark PDF graphs without `ggg` and ghost vertices (whose
PDF chain is `none`) a gluon leg of a target that also has a quark-like leg ends on the Wilson line: a
`qqg` vertex there is a target-leg correction (Q-TLEG). So replacing the order-one shape of B74 (A),
whose gluon could end anywhere off the target, by [GE.E32] `pdfGluonLegTarget` loses no PDF graph. -/
theorem orderOnePdf_target_gluon_eikonalG (f : Fin nf) (anti : Bool) {Γ : CutGraph nf}
    (hΓ : Γ ∈ pdfGraphs nf (orderOneParton f anti) 1) (hggg : ∀ v, Γ.g.kind v ≠ .ggg)
    (hgh : ∀ v, Γ.g.kind v ≠ .ghost) {vT : Fin Γ.g.nV} (hT : Γ.g.kind vT = .target)
    {h : Fin Γ.g.nH} (hv : Γ.g.vtx h = vT) (hg : Γ.g.field h = .gluon)
    {hq : Fin Γ.g.nH} (hqv : Γ.g.vtx hq = vT) (hqf : CutGraph.isQuarkLike (Γ.g.field hq)) :
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG := by
  have hm := hΓ
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
  obtain ⟨hP, h1⟩ := hm
  have hpg : Γ.g.field (Γ.g.pair h) = .gluon := by rw [hP.wf.dual, hg]; rfl
  rcases pdfOrderOne_vertex_kind hP h1 (Γ.g.vtx (Γ.g.pair h)) with k | ⟨b, k⟩ | ⟨g, k⟩ | k | k | k
  · exact absurd k (hP.wf.no_target_selfloop h (by rw [hv, hT]))
  · exfalso
    obtain ⟨p, q, -, kp, kq, -, -, hops⟩ := hP.ops
    have hb : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .pdfOp (orderOneParton f anti) := by
      rcases hops _ b k with e | e <;> rw [e] <;> assumption
    have := hP.op_orient _ hb (by rw [hpg]; simp)
    rw [hpg] at this
    cases anti <;> split at this <;> simp [orderOneParton, Parton.toField, FieldKind.dual] at this
  · exfalso
    have hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti) := by
      intro left hl
      simp only [CtGraphs.labellings, Finset.mem_image] at hl
      obtain ⟨⟨σV, σH⟩, -, rfl⟩ := hl
      have hno : ∀ w, (orderOneWilsonGraph f left anti).g.kind w ≠ .qqg g := by
        intro w; cases anti <;> fin_cases w <;> simp
      exact hno _ k
    rcases pdfOrderOne_classify f anti hΓ hn with ht | ⟨e, -, he, hu⟩ | ⟨e, ⟨g', ke⟩, hqe, hpe⟩ |
        ⟨v, hv'⟩ | ⟨v, hv'⟩
    · exact not_isTargetOnlyInsertion hP.wf hP.no_target_leg ht
    · rw [hu hq (by rw [hqv, hT]), he] at hqf
      exact hqf
    · have hx : Γ.g.vtx e = Γ.g.vtx (Γ.g.pair h) := by
        by_contra hne
        have := two_le_gPower_of_ne hne (by simp [ke, VertexKind.gPower])
          (by simp [k, VertexKind.gPower])
        omega
      obtain ⟨a, b, c, -, -, -, fa, fb, fc, hat⟩ := orderOne_qqg_legs hP.wf k
      have hc : Γ.g.pair h = c := by
        rcases hat _ rfl with e | e | e
        · rw [e, fa] at hpg; cases hpg
        · rw [e, fb] at hpg; cases hpg
        · exact e
      have hpt : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) = .target := by
        rw [← hc, Γ.g.pair_invol, hv, hT]
      have hec : e ≠ c := by rintro rfl; rw [fc] at hqe; exact hqe
      have hpc : Γ.g.pair e ≠ c := by
        intro hh
        have : e = h := by rw [← Γ.g.pair_invol e, hh, ← hc, Γ.g.pair_invol]
        rw [this, hg] at hqe; exact hqe
      have hne := hP.wf.no_external e
      have hin : ∀ z, Γ.g.vtx z = Γ.g.vtx (Γ.g.pair h) →
          Γ.g.kind (Γ.g.vtx (Γ.g.pair z)) = .target ∨
            Γ.g.vtx (Γ.g.pair z) = Γ.g.vtx (Γ.g.pair h) := by
        intro z hz
        have hz' : z = c ∨ z = e ∨ z = Γ.g.pair e := by
          have h1 := hat z hz
          have h2 := hat e hx
          have h3 := hat (Γ.g.pair e) (hpe.trans hx)
          grind
        rcases hz' with rfl | rfl | rfl
        · exact .inl hpt
        · exact .inr (hpe.trans hx)
        · exact .inr (by rw [Γ.g.pair_invol]; exact hx)
      refine hP.no_target_leg {Γ.g.vtx (Γ.g.pair h)} ⟨?_, ?_, ?_, ?_⟩
      · intro v hv'
        rw [Finset.mem_singleton.mp hv']
        simp [CutGraph.LegVertexOK, k, VertexKind.photonFlavor]
      · exact ⟨_, Finset.mem_singleton_self _, fun v hv' => by rw [Finset.mem_singleton.mp hv']⟩
      · exact ⟨c, Finset.mem_singleton.mpr (by rw [← hc]), hpt⟩
      · intro z z' hz _
        rcases hin z (Finset.mem_singleton.mp hz.1) with e | e
        · exact absurd e hz.2.2
        · exact absurd (Finset.mem_singleton.mpr e) hz.2.1
    · exact hggg v hv'
    · exact hgh v hv'
  · exact absurd k (hggg _)
  · exact absurd k (hgh _)
  · exact k

end DISFact
