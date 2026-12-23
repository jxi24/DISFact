import DISFact.Graphs.RelabelValue

/-!
# Identical-leg slot exchanges outside the UFO

These are local facts for issue #97. See B45 and B46 for the Wilson-line
orientation and `NOTES/design-leg-symmetry.md` for target-leg order.
-/

namespace DISFact.GE

open scoped BigOperators

/-- **[G.16]** Both allowed signatures of a PDF operator have distinct species,
including the gluon operator and the dual-parton signature at the left endpoint. -/
theorem pdfOp_signatures_nodup {nf : ℕ} (a : Parton nf) :
    ({a.toField, .eikonal} : Multiset (FieldKind nf)).Nodup ∧
      ({a.toField.dual, .eikonal} : Multiset (FieldKind nf)).Nodup := by
  cases a <;> simp [Parton.toField, FieldKind.dual]

/-- **[GE.E9c]** The branch of `eikNext` taking the other eikonal half-edge
is invariant under exchanging the enumeration of the two distinct slots. -/
theorem eikNext_slots_swap {ι : Type*} [DecidableEq ι] {incoming a b : ι}
    (hne : a ≠ b) (hin : incoming = a ∨ incoming = b) :
    (if a = incoming then b else a) = (if b = incoming then a else b) := by
  rcases hin with rfl | rfl <;> simp [hne, Ne.symm hne]

/-- **[GE.E25]** If the two eikonal slots have opposite `eikNear` flags, the
colour entry selected by the evaluator is invariant under swapping slot order.
The vertex's scalar factor uses only the unique gluon slot. -/
theorem eikonalColor_slots_swap (a : Model.SM.Adj) (c₁ c₂ : Fin 3) (near₁ near₂ : Bool)
    (h : near₁ ≠ near₂) :
    Model.SM.eikonalColor a (if near₁ then c₁ else c₂) (if near₁ then c₂ else c₁) =
      Model.SM.eikonalColor a (if near₂ then c₂ else c₁) (if near₂ then c₁ else c₂) := by
  cases near₁ <;> cases near₂ <;> simp_all

/-- **[N.W1]** A sum over all attachment orders is invariant under simultaneous
reindexing of the attachment data. Store each gluon's momentum, Lorentz data and
colour together in `A`. The weight can include ordered eikonal propagators and
vertex contractions. The matrix product retains the order of the generators
within each summand. This is a reindexing identity for a complete ordering sum. -/
theorem eikonalOrderingSum_reindex {A : Type*} {n : ℕ} (leg : Fin n → A)
    (adj : A → Model.SM.Adj) (weight : List A → ℂ) (τ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), weight (List.ofFn fun j => leg (τ (σ j))) •
      ((List.ofFn fun j => leg (τ (σ j))).map (Model.SM.eikonalColor ∘ adj)).prod) =
    ∑ σ : Equiv.Perm (Fin n), weight (List.ofFn fun j => leg (σ j)) •
      ((List.ofFn fun j => leg (σ j)).map (Model.SM.eikonalColor ∘ adj)).prod :=
  Equiv.sum_comp (Equiv.mulLeft τ) fun σ : Equiv.Perm (Fin n) =>
    weight (List.ofFn fun j => leg (σ j)) •
      ((List.ofFn fun j => leg (σ j)).map (Model.SM.eikonalColor ∘ adj)).prod

/-- **[GE.E25]** Equal orientation flags can make the two enumerations select
different colour entries. The second SU(3) generator has opposite entries at
`(0,1)` and `(1,0)`. -/
theorem eikonalColor_swap_difference :
    Model.SM.eikonalColor 1 0 1 - Model.SM.eikonalColor 1 1 0 = -Complex.I := by
  change (1 / 2 : ℂ) * (-Complex.I) - (1 / 2 : ℂ) * Complex.I = -Complex.I
  ring

/-- **[GE.E9a]** A quark PDF with a gluon connecting the left eikonal line to the
quark chain. The cut eikonal segment is `5–7` and the uncut one is `3–6`. -/
private abbrev oneEmissionPdf : CutGraph 1 where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark 0), .pdfOp (.quark 0), .eikonalG, .qqg 0]
      pair := ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8]
      pair_invol := by decide
      field := ![.quark 0, .antiquark 0, .antiquark 0, .eikonal, .quark 0, .eikonal,
        .eikonal, .eikonal, .gluon, .antiquark 0, .quark 0, .gluon] }
  side := ![true, true, false, true, true]

/-- **[GE.E9a]** The walks stop on their own sides of the cut. The emission
slots and the uncut segment each have exactly one near end. -/
theorem eikNear_oneEmissionPdf :
    findField oneEmissionPdf 3 .eikonal 0 = some 6 ∧
      findField oneEmissionPdf 3 .eikonal 1 = some 7 ∧
      eikChain (Γ := oneEmissionPdf) 12 3 = [3, 7] ∧
      eikChain (Γ := oneEmissionPdf) 12 5 = [5] ∧
      eikNear (Γ := oneEmissionPdf) 3 = true ∧
      eikNear (Γ := oneEmissionPdf) 6 = false ∧
      eikNear (Γ := oneEmissionPdf) 7 = true := by
  decide

/-- **[GE.E25]** B45's colour swap at the emission exchanges half-edges 6 and
7. With the colours transported, the selected component and its vertex
scalar agree. -/
theorem eikonalColor_oneEmissionPdf_relabel :
    let swapped := oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 6 7)
    findField swapped (3 : Fin 5) .eikonal 0 = some (6 : Fin 12) ∧
      findField swapped (3 : Fin 5) .eikonal 1 = some (7 : Fin 12) ∧
      eikVertexD (Γ := oneEmissionPdf) [(8, (1, .label, .label))] 3 *
          Model.SM.eikonalColor 1
            (if eikNear (Γ := oneEmissionPdf) 6 then 0 else 1)
            (if eikNear (Γ := oneEmissionPdf) 6 then 1 else 0) =
        eikVertexD (Γ := swapped) [((8 : Fin 12), (1, .label, .label))] (3 : Fin 5) *
          Model.SM.eikonalColor 1
            (if eikNear (Γ := swapped) (6 : Fin 12) then 1 else 0)
            (if eikNear (Γ := swapped) (6 : Fin 12) then 0 else 1) := by
  exact ⟨rfl, rfl, rfl⟩

/-- **[GE.E32d]** B45's propagator swap exchanges the two ends of the
uncut line. The propagator reads the gluon half-edge `8` at the Wilson line, which the swap does not
move. Old → new (B94, project lead 2026-12-22): premise on the near-end momenta → on the gluon momenta. -/
theorem eikLinesD_oneEmissionPdf_relabel
    (t : Term oneEmissionPdf) (H : HardSplit oneEmissionPdf)
    (t' : Term (oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 3 6)))
    (H' : HardSplit (oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 3 6)))
    (η : ℝ) (hmom : t.propMom 8 H.loops = t'.propMom (8 : Fin 12) H'.loops) :
    eikLinesD t H η = eikLinesD t' H' η := by
  let swapped := oneEmissionPdf.relabel (Equiv.refl _) (Equiv.swap 3 6)
  let originalReps := Finset.univ.filter fun h : Fin 12 =>
    h < oneEmissionPdf.g.pair h ∧ (oneEmissionPdf.g.field h == .eikonal) = true
  let swappedReps := Finset.univ.filter fun h : Fin 12 =>
    h < (swapped.g.pair h : Fin 12) ∧ (swapped.g.field h == .eikonal) = true
  have original : originalReps = {3, 5} := by
    ext h
    fin_cases h <;> decide
  have relabelled : swappedReps = {3, 5} := by
    ext h
    fin_cases h <;> decide
  change (∏ h ∈ originalReps, _) = ∏ h ∈ swappedReps, _
  have distinct : (3 : Fin 12) ∉ ({5} : Finset (Fin 12)) := by decide
  rw [original, relabelled]
  simp only [Finset.prod_insert distinct, Finset.prod_singleton]
  have hs : (([8] : List (Fin 12)).map fun k => (t.propMom k H.loops).plus).sum =
      (([8] : List (Fin 12)).map fun k => (t'.propMom k H'.loops).plus).sum :=
    congrArg (fun x : LC => ([x.plus] : List ℝ).sum) hmom
  change Model.SM.eikonalProp true (([8] : List (Fin 12)).map fun k => (t.propMom k H.loops).plus).sum η * 1 =
    Model.SM.eikonalProp true (([8] : List (Fin 12)).map fun k => (t'.propMom k H'.loops).plus).sum η * 1
  rw [hs]

/-- **[G.21]** A tree quark PDF with an eikonal cycle attached to the target
by two gluons. The two eikonal lines of the cycle are uncut. -/
private abbrev cyclePdf : CutGraph 1 where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark 0), .pdfOp (.quark 0), .eikonalG, .eikonalG]
      pair := ![4, 6, 10, 13, 0, 7, 1, 5, 11, 12, 2, 8, 9, 3]
      pair_invol := by decide
      field := ![.quark 0, .antiquark 0, .gluon, .gluon, .antiquark 0, .eikonal,
        .quark 0, .eikonal, .eikonal, .eikonal, .gluon, .eikonal, .eikonal, .gluon] }
  side := ![true, true, false, true, true]

/-- **[GE.E9a]** B46 regression: the unrooted eikonal cycle precludes PDF membership. -/
theorem eikNear_cyclePdf : ¬ cyclePdf.IsPDF (.quark 0) := by
  intro hp
  obtain ⟨root, near, stop, hroot, heik, hstart, hnear, _, _⟩ :=
    hp.wilson_paths 8 rfl
  have hroots : ∀ r, cyclePdf.g.kind (cyclePdf.g.vtx r) = .pdfOp (.quark 0) →
      cyclePdf.g.field r = .eikonal → r = 5 ∨ r = 7 := by decide
  have hcut : ∀ r, r = 5 ∨ r = 7 → cyclePdf.IsCut r := by
    unfold CutGraph.IsCut
    decide
  have reachCut {j k} (hjk : Relation.ReflTransGen cyclePdf.WilsonStep j k)
      (hj : j = 5 ∨ j = 7) : k = 5 ∨ k = 7 := by
    induction hjk with
    | refl => exact hj
    | tail _ hstep ih => exact (hstep.2.1 (hcut _ ih)).elim
  have hnearCut := reachCut hstart (hroots root hroot heik)
  have hdisjoint : ∀ j : Fin 14, j = 5 ∨ j = 7 → j ≠ 8 ∧ j ≠ 11 := by decide
  rcases hnear with he | he
  · exact (hdisjoint near hnearCut).1 he
  · exact (hdisjoint near hnearCut).2 he

section WilsonOrientation

open Relation

variable {nf : ℕ} {Γ : CutGraph nf} {a : Parton nf}

/-- **[GE.E9a.b]** Counting eikonal slots in the vertex signature counts the entries
searched by `findField`. -/
private theorem eikonal_slots_length (v : Fin Γ.g.nV) :
    ((hList Γ v).filter fun h => Γ.g.field h = .eikonal).length =
      ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count .eikonal := by
  rw [Multiset.count_map, FGraph.halfEdgesAt, Fin.univ_def]
  simp [hList, eq_comm]

/-- **[GE.E9a.b]** Each operator has one eikonal slot, independently of the
species of its other half-edge. -/
private theorem operator_eikonal_slot (wf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v = .pdfOp a) :
    ∃ r, ((hList Γ v).filter fun h => Γ.g.field h = .eikonal) = [r] := by
  have hs : (Γ.g.kind v).signature = some {a.toField, .eikonal} := by
    rw [hv]
    cases a <;> rfl
  have hl := eikonal_slots_length v
  rcases wf.signature v _ hs with h | ⟨b, _, h⟩
  · rw [h] at hl
    apply List.length_eq_one_iff.mp
    cases a <;> simpa [Parton.toField] using hl
  · rw [h] at hl
    apply List.length_eq_one_iff.mp
    cases b <;> simpa [Parton.toField, FieldKind.dual] using hl

/-- **[GE.E9a.b]** An emission vertex has two distinct eikonal slots. -/
private theorem emission_eikonal_slots (wf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v = .eikonalG) :
    ∃ x y, x ≠ y ∧ ((hList Γ v).filter fun h => Γ.g.field h = .eikonal) = [x, y] := by
  have hs : (Γ.g.kind v).signature =
      some ({.eikonal, .eikonal, .gluon} : Multiset (FieldKind nf)) := by
    rw [hv]
    rfl
  have hl := eikonal_slots_length v
  rcases wf.signature v _ hs with h | ⟨b, hb, _⟩
  · rw [h] at hl
    have htwo : ((hList Γ v).filter fun h => Γ.g.field h = .eikonal).length = 2 := by
      simpa using hl
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp htwo
    have hn := ((List.nodup_finRange Γ.g.nH).filter
      (fun h => decide (Γ.g.vtx h = v))).filter
      (fun h => decide (Γ.g.field h = .eikonal))
    change ((hList Γ v).filter fun h => Γ.g.field h = .eikonal).Nodup at hn
    rw [hxy] at hn
    exact ⟨x, y, by simpa using (List.nodup_cons.mp hn).1, hxy⟩
  · rw [hv] at hb
    cases hb

/-- **[GE.E9a.b]** Membership in the eikonal slot list is exactly incidence
with eikonal species. -/
private theorem mem_eikonal_slots {v : Fin Γ.g.nV} {h : Fin Γ.g.nH} :
    h ∈ ((hList Γ v).filter fun j => Γ.g.field j = .eikonal) ↔
      Γ.g.vtx h = v ∧ Γ.g.field h = .eikonal := by
  simp [hList, and_comm]

/-- **[GE.E9a.b]** The cut predicate used by the walk agrees with the PDF path predicate. -/
private theorem canon_cut_iff {h : Fin Γ.g.nH} :
    Canon.isCut Γ h = true ↔ Γ.IsCut h := by
  simp [Canon.isCut, CutGraph.IsCut, and_assoc]

/-- **[GE.E9a.b]** Eikonal species is preserved across a propagator. -/
private theorem pair_eikonal (wf : Γ.g.WellFormed) {h : Fin Γ.g.nH}
    (he : Γ.g.field h = .eikonal) : Γ.g.field (Γ.g.pair h) = .eikonal := by
  rw [wf.dual, he, FieldKind.dual]

/-- **[GE.E9a.b]** A propagator crosses the cut exactly when its reverse does. -/
private theorem pair_cut_iff {h : Fin Γ.g.nH} :
    Γ.IsCut (Γ.g.pair h) ↔ Γ.IsCut h := by
  simp only [CutGraph.IsCut, Γ.g.pair_invol]
  exact ⟨fun hc => ⟨hc.2.1, hc.1, Ne.symm hc.2.2⟩,
    fun hc => ⟨hc.2.1, hc.1, Ne.symm hc.2.2⟩⟩

/-- **[GE.E9a.b]** The evaluator takes exactly the outward Wilson step when
started at an uncut eikonal half-edge. -/
private theorem wilsonStep_iff (wf : Γ.g.WellFormed) {h k : Fin Γ.g.nH} :
    Γ.WilsonStep h k ↔ Γ.g.field h = .eikonal ∧ ¬ Γ.IsCut h ∧
      eikNext (Γ := Γ) h = some k := by
  by_cases hv : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG
  · obtain ⟨x, y, hxy, hs⟩ := emission_eikonal_slots wf hv
    have hslots (j : Fin Γ.g.nH) :
        Γ.g.vtx j = Γ.g.vtx (Γ.g.pair h) ∧ Γ.g.field j = .eikonal ↔ j = x ∨ j = y := by
      rw [← mem_eikonal_slots, hs]
      simp
    unfold CutGraph.WilsonStep eikNext
    simp only [hv, ite_true, true_and, findField, hs, List.getElem?_cons_zero,
      List.getElem?_cons_succ]
    constructor
    · rintro ⟨he, hc, hk, hn, hke⟩
      refine ⟨he, hc, ?_⟩
      rcases (hslots _).mp ⟨rfl, pair_eikonal wf he⟩ with hx | hy <;>
        rcases (hslots _).mp ⟨hk, hke⟩ with rfl | rfl <;> simp_all
    · rintro ⟨he, hc, hk⟩
      refine ⟨he, hc, ?_⟩
      rcases (hslots _).mp ⟨rfl, pair_eikonal wf he⟩ with hx | hy
      · have hky : k = y := by simpa [hx] using hk.symm
        obtain ⟨hkv, hke⟩ := (hslots _).mpr (Or.inr hky)
        exact ⟨hkv, by simpa [hky, hx] using hxy.symm, hke⟩
      · have hkx : k = x := by simpa [hy, hxy] using hk.symm
        obtain ⟨hkv, hke⟩ := (hslots _).mpr (Or.inl hkx)
        exact ⟨hkv, by simpa [hkx, hy] using hxy, hke⟩
  · simp [CutGraph.WilsonStep, eikNext, hv]

/-- **[GE.E9a.b]** The outward Wilson step is deterministic. -/
private theorem wilsonStep_rightUnique (wf : Γ.g.WellFormed) :
    Relator.RightUnique Γ.WilsonStep := by
  intro h k j hk hj
  exact Option.some.inj (((wilsonStep_iff wf).mp hk).2.2.symm.trans
    ((wilsonStep_iff wf).mp hj).2.2)

/-- **[GE.E9a.b]** A chain that can reach the cut exhausts its reachable
half-edges within the graph's half-edge count. -/
private theorem terminating_eikChain (wf : Γ.g.WellFormed) {r stop : Fin Γ.g.nH}
    (hrs : ReflTransGen Γ.WilsonStep r stop) (hc : Γ.IsCut stop) :
    ∀ h, h ∈ eikChain (Γ := Γ) Γ.g.nH r ↔ ReflTransGen Γ.WilsonStep r h := by
  have stable : ∃ n, (eikChain (Γ := Γ) n r).length = n ∧
      (eikChain (Γ := Γ) n r).Nodup ∧
      (∀ h, h ∈ eikChain (Γ := Γ) n r ↔ ReflTransGen Γ.WilsonStep r h) ∧
      (∀ m, n ≤ m → eikChain (Γ := Γ) m r = eikChain (Γ := Γ) n r) := by
    induction hrs using ReflTransGen.head_induction_on with
    | refl =>
      have cut := canon_cut_iff.mpr hc
      refine ⟨1, by simp [eikChain, cut], by simp [eikChain, cut], ?_, ?_⟩
      · intro h
        simp only [eikChain, cut, ite_true, List.mem_singleton]
        exact ⟨fun e => e ▸ .refl, fun reach =>
          reach.cases_head.elim Eq.symm (fun ⟨_, step, _⟩ => (step.2.1 hc).elim)⟩
      · intro m hm
        cases m with
        | zero => omega
        | succ m => simp [eikChain, cut]
    | @head prev cur step tail ih =>
      obtain ⟨n, hlen, hn, hmem, hstable⟩ := ih
      obtain ⟨_, huncut, hnext⟩ := (wilsonStep_iff wf).mp step
      have cut : Canon.isCut Γ prev = false := by
        exact Bool.eq_false_iff.mpr (fun h => huncut (canon_cut_iff.mp h))
      have cons (m : ℕ) : eikChain (Γ := Γ) (m + 1) prev = prev :: eikChain m cur := by
        simp [eikChain, cut, hnext]
      -- A cycle at the preceding half-edge would, by determinism, give a cycle at its successor.
      have noCycle {j : Fin Γ.g.nH} (path : ReflTransGen Γ.WilsonStep j stop) :
          ¬ TransGen Γ.WilsonStep j j := by
        induction path using ReflTransGen.head_induction_on with
        | refl =>
          intro cycle
          obtain ⟨_, first, _⟩ := TransGen.head'_iff.mp cycle
          exact first.2.1 hc
        | @head b c first _ noCycleC =>
          intro cycle
          obtain ⟨d, first', rest⟩ := TransGen.head'_iff.mp cycle
          have e := wilsonStep_rightUnique wf first' first
          subst d
          exact noCycleC (TransGen.tail' rest first)
      refine ⟨n + 1, by rw [cons, List.length_cons, hlen], ?_, ?_, ?_⟩
      · rw [cons, List.nodup_cons]
        exact ⟨fun mem => noCycle tail (TransGen.tail' ((hmem _).mp mem) step), hn⟩
      · intro h
        rw [cons, List.mem_cons, hmem]
        constructor
        · rintro (rfl | path)
          · exact .refl
          · exact path.head step
        · intro path
          rcases path.cases_head with e | ⟨mid, first, rest⟩
          · exact Or.inl e.symm
          · have e := wilsonStep_rightUnique wf first step
            subst mid
            exact Or.inr rest
      · intro m hm
        cases m with
        | zero => omega
        | succ m => rw [cons, cons, hstable m (by omega)]
  obtain ⟨n, hlen, hn, hmem, hstable⟩ := stable
  have bound : n ≤ Γ.g.nH := by
    simpa [hlen] using hn.length_le_card
  rw [hstable _ bound]
  exact hmem

/-- **[GE.E9a.b]** No outward path can continue beyond a cut half-edge. -/
private theorem cut_reach_eq {h k : Fin Γ.g.nH}
    (hc : Γ.IsCut h) (reach : ReflTransGen Γ.WilsonStep h k) : h = k :=
  reach.cases_head.elim id fun ⟨_, step, _⟩ => (step.2.1 hc).elim

/-- **[GE.E9a.b]** A root can reach the cut. If its own segment is uncut,
a path covering it must use the root end, since a step cannot enter the operator. -/
private theorem root_reaches_cut (hp : Γ.IsPDF a) {r : Fin Γ.g.nH}
    (hr : Γ.g.kind (Γ.g.vtx r) = .pdfOp a) (he : Γ.g.field r = .eikonal) :
    ∃ stop, ReflTransGen Γ.WilsonStep r stop ∧ Γ.IsCut stop := by
  by_cases hc : Γ.IsCut r
  · exact ⟨r, .refl, hc⟩
  obtain ⟨_, near, stop, _, _, _, hnear, tail, hstop⟩ := hp.wilson_paths r he
  rcases hnear with rfl | rfl
  · exact ⟨stop, tail, hstop.1⟩
  · rcases tail.cases_head with e | ⟨_, first, _⟩
    · exact (hc (pair_cut_iff.mp (e.symm ▸ hstop.1))).elim
    · have hk := first.2.2.1
      rw [Γ.g.pair_invol, hr] at hk
      cases hk

/-- **[GE.E9a.b]** Wilson steps stay on one side of the cut. -/
private theorem wilson_reach_side {r h : Fin Γ.g.nH}
    (hr : Γ.g.kind (Γ.g.vtx r) = .pdfOp a) (reach : ReflTransGen Γ.WilsonStep r h) :
    Γ.side (Γ.g.vtx r) = Γ.side (Γ.g.vtx h) := by
  have info : (Γ.g.kind (Γ.g.vtx h) = .pdfOp a ∨ Γ.g.kind (Γ.g.vtx h) = .eikonalG) ∧
      Γ.side (Γ.g.vtx r) = Γ.side (Γ.g.vtx h) := by
    induction reach with
    | refl => exact ⟨Or.inl hr, rfl⟩
    | @tail prev next _ step ih =>
      obtain ⟨_, hc, hk, hv, _, _⟩ := step
      have hsource : Γ.g.kind (Γ.g.vtx prev) ≠ .target := by
        rcases ih.1 with he | he <;> simp [he]
      refine ⟨Or.inr (by rw [hv, hk]), ih.2.trans ?_⟩
      rw [hv]
      exact not_ne_iff.mp fun hne => hc ⟨hsource, by simp [hk], hne⟩
  exact info.2

/-- **[GE.E9a.b]** The two PDF operators have one root slot on each side. -/
private theorem wilson_root_eq (hp : Γ.IsPDF a) {r s : Fin Γ.g.nH}
    (hr : Γ.g.kind (Γ.g.vtx r) = .pdfOp a) (hs : Γ.g.kind (Γ.g.vtx s) = .pdfOp a)
    (her : Γ.g.field r = .eikonal) (hes : Γ.g.field s = .eikonal)
    (hside : Γ.side (Γ.g.vtx r) = Γ.side (Γ.g.vtx s)) : r = s := by
  obtain ⟨v, w, _, _, _, hv, hw, hops⟩ := hp.ops
  have heq : Γ.g.vtx r = Γ.g.vtx s := by
    rcases hops _ _ hr with hrv | hrw <;> rcases hops _ _ hs with hsv | hsw <;>
      simp_all
  obtain ⟨t, ht⟩ := operator_eikonal_slot hp.wf hr
  have hmemr := mem_eikonal_slots.mpr ⟨rfl, her⟩
  have hmems := mem_eikonal_slots.mpr ⟨heq.symm, hes⟩
  rw [ht, List.mem_singleton] at hmemr hmems
  exact hmemr.trans hmems.symm

/-- **[GE.E9a.b]** Reversing the two segments adjacent to an emission reverses the step,
provided the second segment is uncut. -/
private theorem reverse_wilsonStep (wf : Γ.g.WellFormed) {h k : Fin Γ.g.nH}
    (step : Γ.WilsonStep h k) (hc : ¬ Γ.IsCut k) :
    Γ.WilsonStep (Γ.g.pair k) (Γ.g.pair h) := by
  obtain ⟨he, _, hk, hv, hn, hke⟩ := step
  refine ⟨pair_eikonal wf hke, fun cut => hc (pair_cut_iff.mp cut), ?_⟩
  rw [Γ.g.pair_invol]
  exact ⟨by rw [hv, hk], hv.symm, Ne.symm hn, pair_eikonal wf he⟩

/-- **[GE.E9a.b]** Each uncut eikonal segment and each emission vertex of a PDF graph
has exactly one near end. The walks are rooted at the operators and stop at the cut. -/
theorem pdf_eikNear_unique {nf : ℕ} {Γ : CutGraph nf} {a : Parton nf}
    (hp : Γ.IsPDF a) :
    (∀ h, Γ.g.field h = .eikonal → ¬ Γ.IsCut h →
      eikNear (Γ := Γ) h ≠ eikNear (Γ := Γ) (Γ.g.pair h)) ∧
    (∀ v, Γ.g.kind v = .eikonalG → ∃! h, Γ.g.vtx h = v ∧
      Γ.g.field h = .eikonal ∧ eikNear (Γ := Γ) h = true) := by
  let Rooted (h : Fin Γ.g.nH) := ∃ r, Γ.g.kind (Γ.g.vtx r) = .pdfOp a ∧
    Γ.g.field r = .eikonal ∧ ReflTransGen Γ.WilsonStep r h
  have near_iff (h : Fin Γ.g.nH) : eikNear (Γ := Γ) h = true ↔ Rooted h := by
    simp only [eikNear, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨v, hv, hchain⟩
      have op : ∃ b, Γ.g.kind v = .pdfOp b := by
        unfold isPdfOp at hv
        split at hv <;> simp_all
      obtain ⟨b, hb⟩ := op
      obtain ⟨l, r, _, hl, hr, _, _, hall⟩ := hp.ops
      have ha : Γ.g.kind v = .pdfOp a := by
        rcases hall v b hb with rfl | rfl <;> assumption
      obtain ⟨root, hslot⟩ := operator_eikonal_slot hp.wf ha
      have ⟨hvr, he⟩ := mem_eikonal_slots.mp
        (show root ∈ ((hList Γ v).filter fun j => Γ.g.field j = .eikonal) by simp [hslot])
      have hroot : Γ.g.kind (Γ.g.vtx root) = .pdfOp a := by rw [hvr, ha]
      obtain ⟨stop, reach, hc⟩ := root_reaches_cut hp hroot he
      refine ⟨root, hroot, he, (terminating_eikChain hp.wf reach hc _).mp ?_⟩
      simpa [findField, hslot] using hchain
    · rintro ⟨r, hr, he, reach⟩
      refine ⟨Γ.g.vtx r, by simp [isPdfOp, hr], ?_⟩
      obtain ⟨s, hs⟩ := operator_eikonal_slot hp.wf hr
      have hre : r = s := by
        simpa [hs] using mem_eikonal_slots.mpr ⟨rfl, he⟩
      subst s
      obtain ⟨stop, tail, hc⟩ := root_reaches_cut hp hr he
      have hm := (terminating_eikChain hp.wf tail hc _).mpr reach
      simpa [findField, hs] using hm
  have covered {h : Fin Γ.g.nH} (he : Γ.g.field h = .eikonal) :
      Rooted h ∨ Rooted (Γ.g.pair h) := by
    obtain ⟨r, near, _, hr, hre, reach, hnear, _, _⟩ := hp.wilson_paths h he
    rcases hnear with rfl | rfl
    · exact Or.inl ⟨r, hr, hre, reach⟩
    · exact Or.inr ⟨r, hr, hre, reach⟩
  have reaches_cut {h : Fin Γ.g.nH} (hh : Rooted h) :
      ∃ stop, ReflTransGen Γ.WilsonStep h stop ∧ Γ.IsCut stop := by
    obtain ⟨r, hr, he, reach⟩ := hh
    obtain ⟨stop, tail, hc⟩ := root_reaches_cut hp hr he
    rcases ReflTransGen.total_of_right_unique (wilsonStep_rightUnique hp.wf) reach tail with
        path | path
    · exact ⟨stop, path, hc⟩
    · have e := cut_reach_eq hc path
      subst h
      exact ⟨stop, .refl, hc⟩
  -- Follow a putative reverse orientation back to the operator end.
  have excl {h : Fin Γ.g.nH} (hh : Rooted h) (hc : ¬ Γ.IsCut h) :
      ¬ Rooted (Γ.g.pair h) := by
    obtain ⟨r, hr, _, reach⟩ := hh
    induction reach with
    | refl =>
      intro far
      obtain ⟨stop, tail, hstop⟩ := reaches_cut far
      rcases tail.cases_head with e | ⟨_, first, _⟩
      · exact hc (pair_cut_iff.mp (e.symm ▸ hstop))
      · have he := first.2.2.1
        rw [Γ.g.pair_invol, hr] at he
        cases he
    | tail _ step ih =>
      intro far
      obtain ⟨s, hs, he, reachFar⟩ := far
      exact ih step.2.1 ⟨s, hs, he, reachFar.tail (reverse_wilsonStep hp.wf step hc)⟩
  have distinct_cut_sides {h k : Fin Γ.g.nH} (hh : Rooted h) (hk : Rooted k)
      (hc : Γ.IsCut h) (hd : Γ.IsCut k)
      (hside : Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx k)) : h = k := by
    obtain ⟨r, hr, he, hreach⟩ := hh
    obtain ⟨s, hs, hf, kreach⟩ := hk
    have e := wilson_root_eq hp hr hs he hf
      ((wilson_reach_side hr hreach).trans (hside.trans (wilson_reach_side hs kreach).symm))
    subst s
    rcases ReflTransGen.total_of_right_unique (wilsonStep_rightUnique hp.wf) hreach kreach with
        path | path
    · exact cut_reach_eq hc path
    · exact (cut_reach_eq hd path).symm
  constructor
  · intro h he hc eq
    rcases covered he with hh | hpair
    · exact excl hh hc ((near_iff _).mp (eq ▸ (near_iff _).mpr hh))
    · exact excl ((near_iff _).mp (eq.symm ▸ (near_iff _).mpr hpair)) hc hpair
  · intro v hv
    obtain ⟨x, y, hxy, hslots⟩ := emission_eikonal_slots hp.wf hv
    have slots (j : Fin Γ.g.nH) :
        Γ.g.vtx j = v ∧ Γ.g.field j = .eikonal ↔ j = x ∨ j = y := by
      rw [← mem_eikonal_slots, hslots]
      simp
    have ⟨hxv, hxe⟩ := (slots x).mpr (Or.inl rfl)
    have ⟨hyv, hye⟩ := (slots y).mpr (Or.inr rfl)
    -- If neither slot is rooted, both partners must be cut stops on the opposite side.
    have atLeastOne : Rooted x ∨ Rooted y := by
      by_contra! hn
      have hx := (covered hxe).resolve_left hn.1
      have hy := (covered hye).resolve_left hn.2
      have incoming_cut {j k : Fin Γ.g.nH} (hj : Γ.g.vtx j = v)
          (hk : Γ.g.vtx k = v) (he : Γ.g.field k = .eikonal) (hne : k ≠ j)
          (hnear : Rooted (Γ.g.pair j)) (hfar : ¬ Rooted k) : Γ.IsCut (Γ.g.pair j) := by
        by_contra hc
        obtain ⟨r, hr, hre, reach⟩ := hnear
        have step : Γ.WilsonStep (Γ.g.pair j) k := by
          refine ⟨?_, hc, ?_⟩
          · rcases reach.cases_tail with e | ⟨_, _, last⟩
            · exact e ▸ hre
            · exact last.2.2.2.2.2
          · rw [Γ.g.pair_invol, hj]
            exact ⟨hv, hk, hne, he⟩
        exact hfar ⟨r, hr, hre, reach.tail step⟩
      have hcx := incoming_cut hxv hyv hye hxy.symm hx hn.2
      have hcy := incoming_cut hyv hxv hxe hxy hy hn.1
      have sx := hcx.2.2
      have sy := hcy.2.2
      rw [Γ.g.pair_invol, hxv] at sx
      rw [Γ.g.pair_invol, hyv] at sy
      have e := distinct_cut_sides hx hy hcx hcy
        ((Bool.eq_not_of_ne sx).trans (Bool.eq_not_of_ne sy).symm)
      exact hxy ((show Function.Involutive Γ.g.pair from Γ.g.pair_invol).injective e)
    obtain ⟨h, hh, hnear⟩ : ∃ h, (h = x ∨ h = y) ∧ Rooted h := by
      rcases atLeastOne with hx | hy
      · exact ⟨x, Or.inl rfl, hx⟩
      · exact ⟨y, Or.inr rfl, hy⟩
    obtain ⟨hvtx, he⟩ := (slots h).mpr hh
    refine ⟨h, ⟨hvtx, he, (near_iff _).mpr hnear⟩, ?_⟩
    rintro j ⟨hjv, hje, hjnear⟩
    by_contra hne
    -- The last step to this slot arrives through the other slot's uncut segment.
    obtain ⟨r, hr, hre, reach⟩ := hnear
    rcases reach.cases_tail with e | ⟨prev, pre, step⟩
    · rw [← e, hvtx, hv] at hr
      cases hr
    · obtain ⟨heprev, hc, _, hvprev, hn, _⟩ := step
      have hpv : Γ.g.vtx (Γ.g.pair prev) = v := hvprev.symm.trans hvtx
      have ej : j = Γ.g.pair prev := by
        rcases (slots j).mp ⟨hjv, hje⟩ with rfl | rfl <;>
          rcases (slots (Γ.g.pair prev)).mp ⟨hpv, pair_eikonal hp.wf heprev⟩ with eq | eq <;>
          rcases hh with eh | eh <;> simp_all
      exact excl ⟨r, hr, hre, pre⟩ hc (ej ▸ (near_iff _).mp hjnear)

end WilsonOrientation

end DISFact.GE
