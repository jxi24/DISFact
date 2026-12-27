import DISFact.Graphs.QuarkReturns
import DISFact.Assembly.UVStruckCtPre
import DISFact.Assembly.OrderTwoRegions

/-!
# [R.15a.3.p3.s88]–[R.15a.3.p3.s97] The cut-line `ctQuark` graphs and their labellings

The facts [R.15a.3.p3.s80] for `ctStruck f left anti` and every labelling, conservation around the loop, the only region
`{target}`, and the index sum over colour and Dirac labels.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs DISFact.OrderTwo

variable {nf : ℕ}

/-- **[R.15a.3.p3.s88a]** Reducible copy of [P4.h10.a.d11] `ctStruck`, for the finite checks of this file. -/
abbrev ctG (f : Fin nf) (left anti : Bool) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![3, 4, 7, 0, 1, 6, 5, 2]
      pair_invol := by decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .quark f, .antiquark f, .quark f,
          .antiquark f, .quark f, .antiquark f] : Fin 8 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, left]

/-- **[R.15a.3.p3.s88]** The five half-edges `h0, x1, x2, h3, cl` of [R.15a.3.p3.s80] on [P4.h10.a.d11]. -/
def leg (left anti : Bool) : Fin 5 → Fin 8 :=
  ![if anti then 1 else 0, if anti then 5 else 2, if anti then 7 else 6, if anti then 3 else 4, if left then 6 else 2]

/-- **[R.15a.3.p3.s89d]** A list whose image is duplicate-free has at most one element of each image value. -/
theorem filter_length_le_one {α β : Type*} [DecidableEq β] (l : List α) (g : α → β) (hn : (l.map g).Nodup) (b : β) :
    (l.filter fun a => g a = b).length ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp hn b
  rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
  exact (congrArg List.length (List.filter_congr fun a _ => by
    by_cases hab : g a = b <;> simp [hab])).le.trans h

/-- **[R.15a.3.p3.s89a]** Each vertex of [P4.h10.a.d11] has at most one half-edge of each field. -/
theorem slots_ctStruck (f : Fin nf) (left anti : Bool) (v : Fin (ctG f left anti).g.nV) :
    isPdfOp (Γ := ctG f left anti) v = false ∧ (ctG f left anti).g.kind v ≠ .eikonalG ∧
      ∀ f', ((hList (ctG f left anti) v).filter fun h => (ctG f left anti).g.field h = f').length ≤ 1 := by
  have hn : ((hList (ctG f left anti) v).map (ctG f left anti).g.field).Nodup := by
    cases left <;> cases anti <;> fin_cases v <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  refine ⟨?_, ?_, fun b => ?_⟩
  · cases left <;> cases anti <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  · cases left <;> cases anti <;> fin_cases v <;> simp (config := {decide := true})
  · exact filter_length_le_one _ _ hn b

/-- **[R.15a.3.p3.s89b]** No walk along the flow in [P4.h10.a.d11] returns to its start. -/
theorem acyclic_ctStruck (f : Fin nf) (left anti : Bool) (h : Fin (ctG f left anti).g.nH) :
    h ∉ walkQuark (ctG f left anti).g.nH h := by
  cases left <;> cases anti <;> fin_cases h <;>
    simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList, List.finRange_succ,
      List.filter, FieldKind.dual] <;>
    exact (show ¬ ((_ : Fin 8) ∈ (_ : List (Fin 8))) by decide)

/-- **[R.15a.3.p3.s89c]** Without returning walks there is no closed fermion loop.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hc`, the quark lines cross the cut in
one direction only; a returning line gives the exponent [GE.E12b] a `1`. -/
theorem closedFermionLoops_of_acyclic {G : CutGraph nf} (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h)
    {a : Bool} (hc : noSideStep G a = true) : closedFermionLoops (Γ := G) = 0 :=
  closedFermionLoops_eq_zero_of_oneWay ha hc

/-- **[R.15a.3.p3.s89]** The facts [R.15a.3.p3.s80] on [P4.h10.a.d11]. -/
theorem ctLine_ctStruck (f : Fin nf) (left anti : Bool) :
    CtLine (ctG f left anti) f left anti (leg left anti 0) (leg left anti 1) (leg left anti 2) (leg left anti 3)
      (leg left anti 4) where
  k0 := by cases anti <;> rfl
  k1 := by cases anti <;> rfl
  k2 := by cases anti <;> rfl
  k3 := by cases anti <;> rfl
  k4 := by cases anti <;> rfl
  p0 := by cases anti <;> rfl
  p1 := by cases anti <;> rfl
  p2 := by cases anti <;> rfl
  s1 := by cases anti <;> rfl
  s2 := by cases anti <;> rfl
  s3 := by cases anti <;> rfl
  q1 := by cases anti <;> rfl
  q2 := by cases anti <;> rfl
  only := by
    intro h
    cases anti <;> fin_cases h <;> simp (config := {decide := true}) [leg, FieldKind.dual]
  noGluon := by
    intro h
    cases anti <;> fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual]
  gPower := (Fin.sum_univ_four (M := ℕ) _).trans rfl
  loops := by simp [FGraph.loops]
  cut := by
    cases left <;> cases anti <;>
      simp (config := {decide := true}) [leg, cutReps, List.finRange_succ, Canon.isCut, FieldKind.dual]
  chain := by
    intro k R hk
    cases left <;> cases anti <;>
      simp (config := {decide := true}) [leg, openChain, Term.base, hList, walkQuark, nextQuark, findField,
        List.finRange_succ, List.find?, List.filter, FieldKind.dual, hk]
  closed := closedFermionLoops_eq_zero_of_oneWay (a := anti) (acyclic_ctStruck f left anti)
    (by cases left <;> cases anti <;> rfl)
  nV := rfl
  nH := rfl

/-- **[R.15a.3.p3.s90a]** The target vertex of [P4.h10.a.d11]. -/
theorem target_ctStruck (f : Fin nf) (left anti : Bool) (v : Fin (ctG f left anti).g.nV) :
    (ctG f left anti).g.kind v = .target ↔ v = (0 : Fin 4) := by
  fin_cases v <;> simp (config := {decide := true})

/-- **[R.15a.3.p3.s90b]** The facts [R.15a.3.p3.s80] transport along a relabelling. -/
theorem CtLine.relabel {Γ : CutGraph nf} {f : Fin nf} {left anti : Bool} {h0 x1 x2 h3 cl : Fin Γ.g.nH}
    (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (hq : ∀ v f', ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1)
    (hac : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) {vT : Fin Γ.g.nV} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (ha : ((hList Γ vT).filter fun h => match Γ.g.field h with | .quark _ => true | _ => false) = [h0]) :
    CtLine (Γ.relabel σV σH) f left anti (σH h0) (σH x1) (σH x2) (σH h3) (σH cl) where
  k0 := by rw [relabel_vtx, relabel_kind]; exact S.k0
  k1 := by rw [relabel_vtx, relabel_kind]; exact S.k1
  k2 := by rw [relabel_vtx, relabel_kind]; exact S.k2
  k3 := by rw [relabel_vtx, relabel_kind]; exact S.k3
  k4 := by rw [relabel_pair, relabel_vtx, relabel_kind]; exact S.k4
  p0 := by rw [relabel_pair, relabel_vtx, relabel_vtx]; exact congrArg σV S.p0
  p1 := by rw [relabel_pair, relabel_vtx, relabel_vtx]; exact congrArg σV S.p1
  p2 := by rw [relabel_pair, relabel_vtx, relabel_vtx]; exact congrArg σV S.p2
  s1 := by rw [relabel_vtx, relabel_side]; exact S.s1
  s2 := by rw [relabel_vtx, relabel_side]; exact S.s2
  s3 := by rw [relabel_vtx, relabel_side]; exact S.s3
  q1 := by rw [relabel_field]; exact S.q1
  q2 := by rw [relabel_field]; exact S.q2
  only := by
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    rw [relabel_field]
    intro ha
    exact (S.only a ha).imp (congrArg σH) (Or.imp (congrArg σH) (Or.imp (congrArg σH) (congrArg σH)))
  noGluon := fun h => S.noGluon (σH.symm h)
  gPower := (CutGraph.gPower_relabel _ σV σH).trans S.gPower
  loops := S.loops
  cut := cutReps_relabel_singleton S.cut
  chain := fun k R hk => openChain_unrelabel k R ht ha hq (S.chain k R.unrelabel hk)
  closed := (closedFermionLoops_relabel_of_acyclic σV σH (fun h => by
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [walkQuark_unrelabel hq]
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hac a (σH.injective he ▸ hb)) hac).trans S.closed
  nV := S.nV
  nH := S.nH

/-- **[R.15a.3.p3.s90]** The facts [R.15a.3.p3.s80] on every labelling of [P4.h10.a.d11]. -/
theorem ctLine_relabel (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) :
    CtLine ((ctG f left anti).relabel σV σH) f left anti (σH (leg left anti 0)) (σH (leg left anti 1))
      (σH (leg left anti 2)) (σH (leg left anti 3)) (σH (leg left anti 4)) := by
  have ha : ((hList (ctG f left anti) (0 : Fin 4)).filter fun h =>
      match (ctG f left anti).g.field h with | .quark _ => true | _ => false) = [leg left anti 0] := by
    cases left <;> cases anti <;>
      simp (config := {decide := true}) [leg, hList, List.finRange_succ, List.filter, FieldKind.dual]
  exact (ctLine_ctStruck f left anti).relabel σV σH (fun v f' => (slots_ctStruck f left anti v).2.2 _)
    (acyclic_ctStruck f left anti) (target_ctStruck f left anti) ha

/-- **[R.15a.3.p3.s91] Conservation around the loop** of [P4.h10.a.d11], for any routing. -/
theorem coeff_ctStruck (f : Fin nf) (left anti : Bool) (R : MomentumRouting (ctG f left anti)) :
    (∀ j, R.loopCoeff (1 : Fin 8) j = -R.loopCoeff (0 : Fin 8) j ∧ R.loopCoeff (0 : Fin 8) j = R.loopCoeff (2 : Fin 8) j ∧
      R.loopCoeff (6 : Fin 8) j = R.loopCoeff (2 : Fin 8) j ∧ R.loopCoeff (7 : Fin 8) j = -R.loopCoeff (2 : Fin 8) j ∧
      R.loopCoeff (5 : Fin 8) j = -R.loopCoeff (2 : Fin 8) j ∧ R.loopCoeff (3 : Fin 8) j = -R.loopCoeff (0 : Fin 8) j ∧
      R.loopCoeff (4 : Fin 8) j = R.loopCoeff (0 : Fin 8) j) ∧
    R.qCoeff (1 : Fin 8) = -R.qCoeff (0 : Fin 8) ∧ R.qCoeff (0 : Fin 8) = R.qCoeff (2 : Fin 8) + -1 ∧
      R.qCoeff (6 : Fin 8) = R.qCoeff (2 : Fin 8) ∧ R.qCoeff (7 : Fin 8) = -R.qCoeff (2 : Fin 8) ∧
      R.qCoeff (5 : Fin 8) = -R.qCoeff (2 : Fin 8) := by
  constructor
  · intro j
    have e0 := congrFun (R.cons_loop (0 : Fin 4)) j
    have e1 := congrFun (R.cons_loop (1 : Fin 4)) j
    have e3 := congrFun (R.cons_loop (3 : Fin 4)) j
    have p0 := congrFun (R.pair_loop (0 : Fin 8)) j
    have p1 := congrFun (R.pair_loop (1 : Fin 8)) j
    have p2 := congrFun (R.pair_loop (2 : Fin 8)) j
    have p6 := congrFun (R.pair_loop (6 : Fin 8)) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
    omega
  · have e0 := R.cons_q (0 : Fin 4)
    have e1 := R.cons_q (1 : Fin 4)
    have e3 := R.cons_q (3 : Fin 4)
    have p0 := R.pair_q (0 : Fin 8)
    have p2 := R.pair_q (2 : Fin 8)
    have p6 := R.pair_q (6 : Fin 8)
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega

/-- **[R.15a.3.p3.s91a]** The cut line of [P4.h10.a.d11] has loop coefficient `±1`. -/
theorem loopCoeff_two_ctStruck (f : Fin nf) (left anti : Bool) (R : MomentumRouting (ctG f left anti))
    (j : Fin (ctG f left anti).g.loops) :
    R.loopCoeff (2 : Fin 8) j = 1 ∨ R.loopCoeff (2 : Fin 8) j = -1 := by
  refine loopCoeff_eq_pm_one R j (2 : Fin 8) fun h => ?_
  obtain ⟨c, -⟩ := coeff_ctStruck f left anti R
  obtain ⟨c1, c0, c6, c7, c5, c3, c4⟩ := c j
  fin_cases h
  · exact .inl c0
  · exact .inr (c1.trans (congrArg _ c0))
  · exact .inl rfl
  · exact .inr (c3.trans (congrArg _ c0))
  · exact .inl (c4.trans c0)
  · exact .inr c5
  · exact .inl c6
  · exact .inr c7

/-- **[R.15a.3.p3.s91b]** No loop of [P4.h10.a.d11] is an eikonal line. -/
theorem eikCoord_ctStruck (f : Fin nf) (left anti : Bool) (R : MomentumRouting (ctG f left anti))
    (j : Fin (ctG f left anti).g.loops) : eikCoord R j = false := by
  unfold eikCoord
  generalize R.coord j = h
  cases anti <;> fin_cases h <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.s92]** [P4.h10.a.d11] is a DIS cut graph with one power of `α_s`. -/
theorem ctStruck_isDISBase (f : Fin nf) (left anti : Bool) : (ctG f left anti).IsDISBase where
  wf := ctStruck_wf f left anti
  one_target := Finset.card_eq_one.mpr ⟨(0 : Fin 4), by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, (1 : Fin 4), (2 : Fin 4), by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
  no_eikonal := by intro v; fin_cases v <;> simp
  no_pdfOp := by intro v a; fin_cases v <;> simp
  cut_ok := by intro h _; cases anti <;> fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  target_cut := by
    intro v hv s
    obtain rfl := (target_ctStruck f left anti v).1 hv
    cases s
    exacts [⟨(1 : Fin 8), rfl, rfl⟩, ⟨(0 : Fin 8), rfl, rfl⟩]
  photon_reach := by
    intro v hv
    cases left <;> fin_cases v
    · simp at hv
    · exact ⟨(1 : Fin 4), f, rfl, .refl⟩
    · exact ⟨(2 : Fin 4), f, rfl, .refl⟩
    · exact ⟨(2 : Fin 4), f, rfl, .single ⟨by simp, by simp, (6 : Fin 8), rfl, rfl⟩⟩
    · simp at hv
    · exact ⟨(1 : Fin 4), f, rfl, .refl⟩
    · exact ⟨(2 : Fin 4), f, rfl, .refl⟩
    · exact ⟨(1 : Fin 4), f, rfl, .single ⟨by simp, by simp, (7 : Fin 8), rfl, rfl⟩⟩

/-- **[R.15a.3.p3.s93]** `{target}` is a region of [P4.h10.a.d11]. -/
theorem isRegion_ctStruck (f : Fin nf) (left anti : Bool) :
    (ctG f left anti).IsRegion ({0} : Finset (Fin 4)) := by
  have hT : (ctG f left anti).attachments ({0} : Finset (Fin 4)) true = ({0} : Finset (Fin 8)) := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (ctG f left anti).attachments ({0} : Finset (Fin 4)) false = ({1} : Finset (Fin 8)) := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (ctG f left anti).targetLegs true = ({0} : Finset (Fin 8)) := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (ctG f left anti).targetLegs false = ({1} : Finset (Fin 8)) := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ (0 : Fin 4) fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ (1 : Fin 4) fun v hv => by
      fin_cases v
      · simp at hv
      · rfl
      · exact .tail (.single ⟨by simp, by simp, (2 : Fin 8), rfl, rfl⟩) ⟨by simp, by simp, (6 : Fin 8), rfl, rfl⟩
      · exact .single ⟨by simp, by simp, (2 : Fin 8), rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        cases anti <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        cases anti <;> simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := by cases left <;> cases anti <;> exact of_decide_eq_true rfl
    H_photon := by cases left <;> cases anti <;> exact of_decide_eq_true rfl }

/-- **[R.15a.3.p3.s93a]** It is the only one. -/
theorem region_ctStruck (f : Fin nf) (left anti : Bool) (R : Region (ctG f left anti)) :
    R.A = ({0} : Finset (Fin 4)) := by
  have h0 := R.2.target_mem (0 : Fin 4) rfl
  have h1 := R.2.current_not_mem (1 : Fin 4) f rfl
  have h2 := R.2.current_not_mem (2 : Fin 4) f rfl
  have h3 : (3 : Fin 4) ∉ R.1 := fun h3 => by
    have h := R.2.attach_one_quark true (0 : Fin 8)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h0, h1, rfl⟩) (7 : Fin 8)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h3, h1, rfl⟩)
      (by cases anti <;> trivial) (by cases anti <;> trivial)
    exact absurd (h : (0 : Fin 8) = 7) (show ¬ (0 : Fin 8) = 7 by decide)
  show R.1 = ({0} : Finset (Fin 4))
  ext v
  fin_cases v
  · exact ⟨fun _ => Finset.mem_singleton_self _, fun _ => h0⟩
  · exact ⟨fun h => absurd h h1, fun h => absurd h (show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide)⟩
  · exact ⟨fun h => absurd h h2, fun h => absurd h (show (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide)⟩
  · exact ⟨fun h => absurd h h3, fun h => absurd h (show (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide)⟩

/-- **[R.15a.3.p3.s94]** Colour factor [GE.E25] of [P4.h10.a.d11]: one common colour. -/
theorem colorFactorD_ctStruck (f : Fin nf) (left anti : Bool) (t : Term (ctG f left anti))
    (σ : Assign (ctG f left anti)) :
    colorFactorD t σ = if ∀ h : Fin 8, colAt σ h = colAt σ (0 : Fin 8) then 1 else 0 := by
  cases anti
  · simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
      isPdfOp, findField, hList, List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField,
      Matrix.one_apply, FieldKind.dual]
    have c0 : col3 (FieldKind.quark f) (σ (0 : Fin 8)).2 = colAt σ (0 : Fin 8) := rfl
    have c1 : col3 (FieldKind.antiquark f) (σ (1 : Fin 8)).2 = colAt σ (1 : Fin 8) := rfl
    have c2 : col3 (FieldKind.quark f) (σ (2 : Fin 8)).2 = colAt σ (2 : Fin 8) := rfl
    have c3 : col3 (FieldKind.antiquark f) (σ (3 : Fin 8)).2 = colAt σ (3 : Fin 8) := rfl
    have c4 : col3 (FieldKind.quark f) (σ (4 : Fin 8)).2 = colAt σ (4 : Fin 8) := rfl
    have c5 : col3 (FieldKind.antiquark f) (σ (5 : Fin 8)).2 = colAt σ (5 : Fin 8) := rfl
    have c6 : col3 (FieldKind.quark f) (σ (6 : Fin 8)).2 = colAt σ (6 : Fin 8) := rfl
    have c7 : col3 (FieldKind.antiquark f) (σ (7 : Fin 8)).2 = colAt σ (7 : Fin 8) := rfl
    simp only [c0, c1, c2, c3, c4, c5, c6, c7]
    by_cases hc : ∀ h : Fin 8, colAt σ h = colAt σ (0 : Fin 8)
    · rw [ite_eq_left hc]
      simp [hc]
    · rw [ite_eq_right hc]
      by_contra hne
      apply hc
      simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_imp, one_ne_zero,
        not_false_eq_true, and_true, imp_false, not_not] at hne
      intro h
      fin_cases h <;> grind
  · simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
      isPdfOp, findField, hList, List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField,
      Matrix.one_apply, FieldKind.dual]
    have c0 : col3 (FieldKind.antiquark f) (σ (0 : Fin 8)).2 = colAt σ (0 : Fin 8) := rfl
    have c1 : col3 (FieldKind.quark f) (σ (1 : Fin 8)).2 = colAt σ (1 : Fin 8) := rfl
    have c2 : col3 (FieldKind.antiquark f) (σ (2 : Fin 8)).2 = colAt σ (2 : Fin 8) := rfl
    have c3 : col3 (FieldKind.quark f) (σ (3 : Fin 8)).2 = colAt σ (3 : Fin 8) := rfl
    have c4 : col3 (FieldKind.antiquark f) (σ (4 : Fin 8)).2 = colAt σ (4 : Fin 8) := rfl
    have c5 : col3 (FieldKind.quark f) (σ (5 : Fin 8)).2 = colAt σ (5 : Fin 8) := rfl
    have c6 : col3 (FieldKind.antiquark f) (σ (6 : Fin 8)).2 = colAt σ (6 : Fin 8) := rfl
    have c7 : col3 (FieldKind.quark f) (σ (7 : Fin 8)).2 = colAt σ (7 : Fin 8) := rfl
    simp only [c0, c1, c2, c3, c4, c5, c6, c7]
    by_cases hc : ∀ h : Fin 8, colAt σ h = colAt σ (0 : Fin 8)
    · rw [ite_eq_left hc]
      simp [hc]
    · rw [ite_eq_right hc]
      by_contra hne
      apply hc
      simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_imp, one_ne_zero,
        not_false_eq_true, and_true, imp_false, not_not] at hne
      intro h
      fin_cases h <;> grind

/-- **[R.15a.3.p3.s95]** Target amplitude of the quark (`anti = false`) or antiquark flow. -/
noncomputable def flowAmp (anti : Bool) (k : Kin nf) (f : Fin nf) (m0 m1 : LC) (x : Fin 3 × Fin 4 × Fin 4) : ℂ :=
  match anti with
  | false => handbagAmp k f m0 m1 x
  | true => antiHandbagAmp k f m0 m1 x

/-- **[R.15a.3.p3.s95a]** The matrix entry that goes with it (row at the end of the flow). -/
def flowEntry (anti : Bool) (N : Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 3 × Fin 4 × Fin 4) : ℂ :=
  match anti with
  | false => N x.2.2 x.2.1
  | true => N x.2.1 x.2.2

/-- **[R.15a.3.p3.s95b]** The line factor of the colour factor on a quark line. -/
theorem pairColorFactor_quark {Γ : CutGraph nf} (σ : Assign Γ) (h : Fin Γ.g.nH)
    (hq : (∃ g, Γ.g.field h = .quark g) ∨ ∃ g, Γ.g.field h = .antiquark g) :
    pairColorFactor σ h = if colAt σ h = colAt σ (Γ.g.pair h) then 1 else 0 := by
  unfold pairColorFactor colAt
  split
  · rfl
  · rfl
  all_goals
    next e => rcases hq with ⟨g, hg⟩ | ⟨g, hg⟩ <;> rw [hg] at e <;> cases e

/-- **[R.15a.3.p3.s95c]** Every half-edge of [P4.h10.a.d11] is a quark or antiquark one. -/
theorem quarkLike_ctStruck (f : Fin nf) (left anti : Bool) (h : Fin (ctG f left anti).g.nH) :
    (∃ g, (ctG f left anti).g.field h = .quark g) ∨ ∃ g, (ctG f left anti).g.field h = .antiquark g := by
  cases anti <;> fin_cases h <;> first | exact .inl ⟨f, rfl⟩ | exact .inr ⟨f, rfl⟩

/-- **[R.15a.3.p3.s95d]** A quark index is given by its Dirac and colour labels. -/
theorem treeIdx_quark (k : FieldKind nf) (hq : (∃ g, k = .quark g) ∨ ∃ g, k = .antiquark g) (a : k.spinIdx × evColor k) :
    treeIdx k (spin4 k a.1) (col3 k a.2) = a := by
  rcases hq with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> rfl

/-- **[R.15a.3.p3.s96a]** The target factor [GE.E11] of [P4.h10.a.d11]. -/
theorem targetFactor_ctStruck (f : Fin nf) (left anti : Bool) (t : Term (ctG f left anti)) (hb : t.blobMap = none)
    (L : FullLoop (ctG f left anti)) (x : Fin 3 × Fin 4 × Fin 4) :
    targetFactor t (fun h => treeIdx ((ctG f left anti).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0, 0, 0] h) x.1) L (0 : Fin 4) =
      flowAmp anti t.kin f (t.vertexMom (0 : Fin 8) L) (lcNeg (t.vertexMom (1 : Fin 8) L)) x := by
  have he : targetFactorEdges t (0 : Fin 4) = [(0 : Fin 8), (1 : Fin 8)] := by
    cases anti <;> simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  rw [targetFactor_eq_on_of_edges he (by simp)]
  cases anti
  · simp only [targetFactorOn, hb, reduceCtorEq, ↓reduceIte, flowAmp, handbagAmp]
    congr 1
    all_goals funext j; fin_cases j <;> rfl
  · simp only [targetFactorOn, hb, reduceCtorEq, ↓reduceIte, flowAmp, antiHandbagAmp]
    congr 1
    all_goals funext j; fin_cases j <;> rfl

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.p3.s96] Index sum of [P4.h10.a.d11]** (as [R.15a.3.p2j.h45]): the sum over the assignments with spin labels
only at the target reduces to the colour and Dirac labels of the target legs. -/
theorem sum_ctStruck (f : Fin nf) (left anti : Bool) (t t' : Term (ctG f left anti)) (hb : t.blobMap = none)
    (L : FullLoop (ctG f left anti)) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ctG f left anti) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 4) *
        N (spin4 ((ctG f left anti).g.field ((ctG f left anti).g.pair (leg left anti 3)))
            (σ ((ctG f left anti).g.pair (leg left anti 3))).1)
          (spin4 ((ctG f left anti).g.field (leg left anti 0)) (σ (leg left anti 0)).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        flowAmp anti t.kin f (t.vertexMom (0 : Fin 8) L) (lcNeg (t.vertexMom (1 : Fin 8) L)) x * flowEntry anti N x := by
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (ctG f left anti) := fun x h =>
    treeIdx ((ctG f left anti).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0, 0, 0] h) x.1
  symm
  have hval : ∀ x, flowAmp anti t.kin f (t.vertexMom (0 : Fin 8) L) (lcNeg (t.vertexMom (1 : Fin 8) L)) x *
      flowEntry anti N x = colorFactorD t' (φ x) * targetFactor t (φ x) L (0 : Fin 4) *
        N (spin4 ((ctG f left anti).g.field ((ctG f left anti).g.pair (leg left anti 3)))
            (φ x ((ctG f left anti).g.pair (leg left anti 3))).1)
          (spin4 ((ctG f left anti).g.field (leg left anti 0)) (φ x (leg left anti 0)).1) := by
    intro x
    have h1 : colorFactorD t' (φ x) = 1 :=
      (colorFactorD_ctStruck f left anti t' (φ x)).trans (ite_eq_left fun h => by
        cases anti <;> fin_cases h <;> rfl)
    rw [h1, one_mul, targetFactor_ctStruck f left anti t hb L x]
    cases anti <;> rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    cases anti <;> fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := by cases anti <;> exact congrFun hxy (0 : Fin 8)
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := by cases anti <;> exact congrFun hxy (1 : Fin 8)
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD t' σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_ctStruck] at hcf
    have hc : ∀ h : Fin 8, colAt σ h = colAt σ (0 : Fin 8) := by
      by_contra h; exact hcf (ite_eq_right h)
    have hs : ∀ h : Fin 8, 2 ≤ h.val → @Eq (Fin 4) (spin4 ((ctG f left anti).g.field h) (σ h).1) 0 := by
      intro h hh
      cases anti <;> fin_cases h <;> first | (exact absurd hh (by decide)) | exact hσ _ (by simp)
    refine ⟨((colAt σ (0 : Fin 8), spin4 ((ctG f left anti).g.field (0 : Fin 8)) (σ (0 : Fin 8)).1,
      spin4 ((ctG f left anti).g.field (1 : Fin 8)) (σ (1 : Fin 8)).1)), Finset.mem_univ _, ?_, ?_⟩
    all_goals
      have hφ : φ (colAt σ (0 : Fin 8), spin4 ((ctG f left anti).g.field (0 : Fin 8)) (σ (0 : Fin 8)).1,
          spin4 ((ctG f left anti).g.field (1 : Fin 8)) (σ (1 : Fin 8)).1) = σ := by
        funext h
        have e : (![spin4 ((ctG f left anti).g.field (0 : Fin 8)) (σ (0 : Fin 8)).1,
            spin4 ((ctG f left anti).g.field (1 : Fin 8)) (σ (1 : Fin 8)).1, 0, 0, 0, 0, 0, 0] : Fin 8 → Fin 4) h =
            spin4 ((ctG f left anti).g.field h) (σ h).1 := by
          have hs' := hs h
          revert hs'
          clear hs hc hσ hne hcf hval
          fin_cases h
          · exact fun _ => rfl
          · exact fun _ => rfl
          all_goals exact fun hs' => (hs' (by simp)).symm
        change treeIdx _ (![_, _, 0, 0, 0, 0, 0, 0] h) _ = _
        rw [e, ← hc h]
        exact treeIdx_quark _ (quarkLike_ctStruck f left anti h) (σ h)
    · rw [hval, hφ]
      exact hne
    · exact hφ
  · intro x _ _
    exact hval x

/-- **[R.15a.3.p3.s97] Index sum of every labelling of [P4.h10.a.d11].** -/
theorem sum_ctStruck_relabel (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) (t t' : Term ((ctG f left anti).relabel σV σH))
    (hb : t.blobMap = none) (hs : t.vsub (σV (0 : Fin 4)) = MomSub.id _) (L : FullLoop (ctG f left anti))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((ctG f left anti).relabel σV σH) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (σV (0 : Fin 4)) *
        N (spin4 (((ctG f left anti).relabel σV σH).g.field (((ctG f left anti).relabel σV σH).g.pair (σH (leg left anti 3))))
            (σ (((ctG f left anti).relabel σV σH).g.pair (σH (leg left anti 3)))).1)
          (spin4 (((ctG f left anti).relabel σV σH).g.field (σH (leg left anti 0))) (σ (σH (leg left anti 0))).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        flowAmp anti t.kin f (t.vertexMom (σH (0 : Fin 8)) L) (lcNeg (t.vertexMom (σH (1 : Fin 8)) L)) x *
          flowEntry anti N x := by
  have hv : ∀ h : Fin (ctG f left anti).g.nH, t.unrelabel.vertexMom h L = t.vertexMom (σH h) L := by
    intro h
    have e : t.vsub (((ctG f left anti).relabel σV σH).g.vtx (σH h)) = t.vsub (σV ((ctG f left anti).g.vtx h)) :=
      congrArg t.vsub (relabel_vtx _ σV σH h)
    unfold Term.vertexMom
    rw [e]
    rfl
  have hp : (hList (ctG f left anti) (0 : Fin 4)).Perm [(0 : Fin 8), (1 : Fin 8)] := .refl _
  have hfix : ∀ h, (ctG f left anti).g.pair h ≠ h := (ctStruck_wf f left anti).no_external
  have hsym : ∀ (σ : Assign (ctG f left anti)) h,
      pairColorFactor σ ((ctG f left anti).g.pair h) = pairColorFactor σ h := by
    intro σ h
    rw [pairColorFactor_quark σ _ (quarkLike_ctStruck f left anti _),
      pairColorFactor_quark σ _ (quarkLike_ctStruck f left anti _), (ctG f left anti).g.pair_invol h]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  rw [sum_assign_unrelabel]
  have h := sum_ctStruck f left anti t.unrelabel t'.unrelabel (congrArg (Option.map σH.symm) hb) L N
  rw [hv, hv] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [colorFactorD_unrelabel_slots (slots_ctStruck f left anti) hfix hsym t'.unrelabel t' rfl σ,
    targetFactor_unrelabel_term t σ L hb hs hp rfl rfl]
  have g : ∀ (e : Fin (ctG f left anti).g.nH) (a : Fin (ctG f left anti).g.nH), σH.symm e = a →
      spin4 ((ctG f left anti).g.field (σH.symm e)) (σ (σH.symm e)).1 = spin4 ((ctG f left anti).g.field a) (σ a).1 := by
    rintro e _ rfl; rfl
  refine congrArg _ (congrArg₂ N (g _ _ ?_) (g _ _ (σH.symm_apply_apply _)))
  exact (congrArg σH.symm (relabel_pair _ σV σH (leg left anti 3))).trans (σH.symm_apply_apply _)

end DISFact.CtStruck
