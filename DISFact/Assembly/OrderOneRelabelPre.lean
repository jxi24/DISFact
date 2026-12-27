import DISFact.Assembly.CtHandbagRelabelPair
import DISFact.Assembly.OrderOneRelabel

/-! # Pre-integrand of the projected cut-adjacent term along a relabelling

Transport of the pair-projected pre-integrand [GE.E26d] along a relabelling for graphs with a single
gluon line that ends at the target, and its application to the cut-adjacent representative
[P4.h8.d1]. -/

namespace DISFact

namespace OrderOne

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-! ### A single gluon line at the target -/

/-- **[P4.h8.r1.d2]** The only gluon line runs from the target half-edge `hT` to `hH`. -/
structure OneTargetGluon (Γ : CutGraph nf) (hT hH : Fin Γ.g.nH) : Prop where
  pair_T : Γ.g.pair hT = hH
  pair_H : Γ.g.pair hH = hT
  ne : hT ≠ hH
  gluon : ∀ h, Γ.g.field h = .gluon ↔ h = hT ∨ h = hH
  target : Γ.g.kind (Γ.g.vtx hT) = .target
  off_target : Γ.g.kind (Γ.g.vtx hH) ≠ .target

/-- **[P4.h8.r1.h11]** [P4.h8.r1.d2] transports along a relabelling. -/
theorem OneTargetGluon.relabel {Γ : CutGraph nf} {hT hH : Fin Γ.g.nH}
    (h : OneTargetGluon Γ hT hH) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    OneTargetGluon (Γ.relabel σV σH) (σH hT) (σH hH) where
  pair_T := by erw [relabel_pair, h.pair_T]
  pair_H := by erw [relabel_pair, h.pair_H]
  ne := σH.injective.ne h.ne
  gluon := by
    intro x
    obtain ⟨a, rfl⟩ := σH.surjective x
    erw [relabel_field, h.gluon a]
    exact or_congr σH.injective.eq_iff.symm σH.injective.eq_iff.symm
  target := by erw [relabel_vtx, relabel_kind]; exact h.target
  off_target := by erw [relabel_vtx, relabel_kind]; exact h.off_target

/-- **[P4.h8.r1.h12]** The gluon representatives [GE.E24a] of [P4.h8.r1.d2]. -/
theorem gluonReps_of_one {Γ : CutGraph nf} {hT hH : Fin Γ.g.nH} (h : OneTargetGluon Γ hT hH) :
    gluonReps (Γ := Γ) = [if hT < hH then hT else hH] := by
  unfold gluonReps
  refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
  · split_ifs with hlt
    · simp [h.pair_T, hlt, (h.gluon hT).2 (Or.inl rfl)]
    · simp [h.pair_H, lt_of_le_of_ne (not_lt.1 hlt) h.ne.symm, (h.gluon hH).2 (Or.inr rfl)]
  · intro y _ hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hy
    rcases (h.gluon y).1 hy.2 with rfl | rfl
    · rw [h.pair_T] at hy
      rw [ite_eq_left hy.1]
    · rw [h.pair_H] at hy
      rw [ite_eq_right (not_lt.2 hy.1.le)]

/-- **[P4.h8.r1.h13]** The gluon of [P4.h8.r1.d2] is a target gluon [GE.E24j]; no gluon is inner. -/
theorem tgtGluonReps_of_one {Γ : CutGraph nf} {hT hH : Fin Γ.g.nH} (h : OneTargetGluon Γ hT hH) :
    tgtGluonReps (Γ := Γ) = [if hT < hH then hT else hH] ∧ innerGluonReps (Γ := Γ) = [] := by
  unfold tgtGluonReps innerGluonReps
  rw [gluonReps_of_one h]
  split_ifs <;> simp [h.pair_T, h.pair_H, h.target]

/-- **[P4.h8.r1.d3]** Coefficient and the two slashed ends (target end, hard end) of the target
gluon entry [GE.E24m]. -/
noncomputable def tgtEnds {Γ : CutGraph nf} (t : Term Γ) (L : FullLoop Γ) (hH : Fin Γ.g.nH)
    (μ : Fin 4) : ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ)) :=
  match t.gnum hH with
  | .kGluon =>
    (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ) /
        (LC.dot wilsonDir (t.vertexMom hH L) : ℂ),
      [(1, [Chain.Atom.vec (Chain.basisSlot μ)])], [(1, [Chain.Atom.vec (cvec (t.vertexMom hH L))])])
  | _ => (1, [(1, [Chain.Atom.vec (Chain.basisSlot μ)])], [(1, [Chain.Atom.vec (Chain.basisSlot μ)])])

/-- **[P4.h8.r1.h14]** The entry [GE.E24m] at the representative, in terms of [P4.h8.r1.d3]. -/
theorem tgtGluonKEntry_of_one {Γ : CutGraph nf} {hT hH : Fin Γ.g.nH} (h : OneTargetGluon Γ hT hH)
    (t : Term Γ) (H : HardSplit Γ) (μT : Fin Γ.g.nH → Fin 4) :
    tgtGluonKEntry t H μT (if hT < hH then hT else hH) =
      if hT < hH then (hT, ((tgtEnds t H.loops hH (μT hT)).1,
        GEnd.lin (tgtEnds t H.loops hH (μT hT)).2.1, GEnd.lin (tgtEnds t H.loops hH (μT hT)).2.2))
      else (hH, ((tgtEnds t H.loops hH (μT hT)).1,
        GEnd.lin (tgtEnds t H.loops hH (μT hT)).2.2,
        GEnd.lin (tgtEnds t H.loops hH (μT hT)).2.1)) := by
  have hk : (Γ.g.kind (Γ.g.vtx hH) == VertexKind.target) = false := by simp [h.off_target]
  have hk' : (Γ.g.kind (Γ.g.vtx hT) == VertexKind.target) = true := by simp [h.target]
  split_ifs with hlt
  · unfold tgtGluonKEntry tgtEnds
    simp only [hk', ite_true, h.pair_T]
    cases t.gnum hH <;> simp [tgtGluonEntry, hk']
  · unfold tgtGluonKEntry tgtEnds
    simp only [hk, Bool.false_eq_true, ite_false, h.pair_H]
    cases t.gnum hH <;> simp [tgtGluonEntry, hk, h.pair_H]

/-- **[P4.h8.r1.d5]** Coupling of a vertex [GE.E24c] for the kinematic data `K`. -/
noncomputable def vertexCoupling (K : Kin nf) (left : Bool) (κ : VertexKind nf) : ℂ :=
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  match Model.SM.lineRule (V := Fin 4 → ℂ) ⟨nf, K.charge, K.gaugeParam⟩
      (4 * Real.pi) 1 0 left κ zero zero 0 with
  | some (.vertex _ c _, _) => Chain.sideConj left c
  | _ => 0

/-- **[P4.h8.r1.d4]** Flat line of a vertex [GE.E24c] with the slashed target-gluon ends
`eT` (target end) and `eH` (hard end). -/
noncomputable def gluonVertexLine {Γ : CutGraph nf} (t : Term Γ) (pm : PhotonMode)
    (eT eH : List (Chain.FTerm (Fin 4 → ℂ))) (hH : Fin Γ.g.nH) (v : Fin Γ.g.nV) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  fsmul (vertexCoupling t.kin (Γ.side v) (Γ.g.kind v)) (match Γ.g.kind v with
    | .current _ =>
      match pm with
      | .metric => [(1, [Chain.Atom.idx Γ.g.nH])]
      | .momenta => [(1, [Chain.Atom.vec (cvec t.kin.projectorP)])]
    | _ =>
      match findField Γ v .gluon 0 with
      | none => []
      | some hg => if hg = hH then eH else eT)

/-- **[P4.h8.r1.h15]** [GE.E24c] with the single entry of a target gluon line is [P4.h8.r1.d4]. -/
theorem vertexLineD_of_one {Γ : CutGraph nf} {hT hH : Fin Γ.g.nH} (h : OneTargetGluon Γ hT hH)
    (t : Term Γ) (pm : PhotonMode) (c : ℂ) (eT eH : List (Chain.FTerm (Fin 4 → ℂ)))
    (v : Fin Γ.g.nV) :
    vertexLineD t pm [if hT < hH then (hT, (c, GEnd.lin eT, GEnd.lin eH))
        else (hH, (c, GEnd.lin eH, GEnd.lin eT))] v = gluonVertexLine t pm eT eH hH v := by
  have hf : ∀ hg, findField Γ v .gluon 0 = some hg → hg = hT ∨ hg = hH := by
    intro hg he
    unfold findField at he
    have := List.mem_of_getElem? he
    exact (h.gluon hg).1 (by simpa using (List.mem_filter.1 this).2)
  unfold vertexLineD gluonVertexLine
  dsimp only
  refine congrArg₂ fsmul rfl ?_
  cases hv : Γ.g.kind v <;> try rfl
  all_goals
    simp only
    cases he : findField Γ v .gluon 0 with
    | none => rfl
    | some hg =>
      rcases hf hg he with rfl | rfl <;> split_ifs <;>
        simp_all [h.pair_T, h.pair_H, h.ne, h.ne.symm]

/-! ### Transport -/

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h8.r1.h16a]** Filtering commutes with transport of a list up to permutation (public copy
of [R.15a.3.p2i.h9]). -/
theorem perm_filter_map {α β : Type*} {l : List α} {l' : List β}
    {e : α → β} {p : α → Bool} {p' : β → Bool} (hl : l'.Perm (l.map e))
    (hp : ∀ a, p' (e a) = p a) : (l'.filter p').Perm ((l.filter p).map e) := by
  refine (hl.filter p').trans ?_
  rw [List.filter_map]
  exact List.Perm.of_eq (congrArg (List.map e) (List.filter_congr fun a _ => hp a))

/-- **[P4.h8.r1.h16]** Transport of the half-edge of a species that occurs at most once at a
vertex. -/
theorem findField_relabel (v : Fin Γ.g.nV) (f : FieldKind nf)
    (hu : ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1) :
    findField (Γ.relabel σV σH) (σV v) f 0 = (findField Γ v f 0).map σH := by
  have h := perm_filter_map (hList_relabel_perm Γ σV σH v)
    (p := fun h => decide (Γ.g.field h = f))
    (p' := fun h => decide ((Γ.relabel σV σH).g.field h = f))
    (fun a => by erw [relabel_field])
  unfold findField
  cases he : (hList Γ v).filter (fun h => decide (Γ.g.field h = f)) with
  | nil =>
    rw [he] at h
    rw [List.Perm.eq_nil h]
    rfl
  | cons a l =>
    cases l with
    | nil =>
      rw [he] at h
      rw [List.perm_singleton.mp h]
      rfl
    | cons b l =>
      rw [he] at hu
      simp at hu

variable (t₀ : Term Γ) (tR : Term (Γ.relabel σV σH))

/-- **[P4.h8.r1.h17]** [P4.h8.r1.d4] transports along a relabelling. -/
theorem gluonVertexLine_relabel (hkin : tR.kin = t₀.kin) (pm : PhotonMode)
    (eT eH : List (Chain.FTerm (Fin 4 → ℂ))) (hH : Fin Γ.g.nH) (v : Fin Γ.g.nV)
    (hu : ((hList Γ v).filter fun h => Γ.g.field h = .gluon).length ≤ 1) :
    gluonVertexLine tR pm eT eH (σH hH) (σV v) = gluonVertexLine t₀ pm eT eH hH v := by
  have hf := findField_relabel (σV := σV) (σH := σH) v .gluon hu
  have he : ∀ hg : Fin Γ.g.nH, (if σH hg = σH hH then eH else eT) = if hg = hH then eH else eT :=
    fun hg => if_congr σH.injective.eq_iff rfl rfl
  unfold gluonVertexLine
  simp only [relabel_kind, relabel_side, hkin]
  refine congrArg₂ fsmul rfl ?_
  erw [hf]
  cases findField Γ v .gluon 0 with
  | none => cases Γ.g.kind v <;> rfl
  | some hg => cases Γ.g.kind v <;> first | rfl | exact he hg

/-- **[P4.h8.r1.h18]** Chain factors [GE.E24f] transport along a relabelling when the vertex
lines do. -/
theorem chainElemsD_relabel_of (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode)
    (ch' ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hV : ∀ v, vertexLineD tR pm ch' (σV v) = vertexLineD t₀ pm ch v)
    (hs : List (Fin Γ.g.nH)) :
    chainElemsD tR H η pm (hs.map σH) ch' =
      chainElemsD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm hs ch := by
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    change chainElemsD tR H η pm (σH h0 :: rest.map σH) ch' = _
    simp only [chainElemsD]
    erw [← List.map_reverse, List.flatMap_map]
    simp only [quarkLineD_unrelabel_of t₀ tR hp hins hr₀ hrR, ctVertexLineD_unrelabel_of t₀ tR hkin hp hv,
      relabel_vtx, hV]

/-- **[P4.h8.r1.h19]** The hard matrix [GE.E24x] of a graph with one target gluon line transports
along a relabelling, at corresponding target Lorentz labels. -/
theorem pairHardMatD_relabel_of_one {hT hH : Fin Γ.g.nH} (h1 : OneTargetGluon Γ hT hH)
    (hu : ∀ v, ((hList Γ v).filter fun h => Γ.g.field h = .gluon).length ≤ 1)
    (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl)
    (hgn : tR.gnum (σH hH) = t₀.gnum hH)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT' μT : Fin Γ.g.nH → Fin 4) (hμ : μT' (σH hT) = μT hT) :
    pairHardMatD tR H η d pm (hs.map σH) μT' =
      pairHardMatD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm hs μT := by
  have h1' := h1.relabel σV σH
  have hE : tgtEnds tR H.loops (σH hH) (μT' (σH hT)) = tgtEnds t₀ H.loops hH (μT hT) := by
    unfold tgtEnds
    rw [hgn, hμ, hv hH H.loops]
  have hc : ∀ (G : CutGraph nf) (a b : Fin G.g.nH) (c : ℂ) (e e' : GEnd),
      (([if a < b then (a, (c, e, e')) else (b, (c, e', e))] :
        List (Fin G.g.nH × (ℂ × GEnd × GEnd))).map fun x => x.2.1).prod = c := by
    intro G a b c e e'
    split_ifs <;> simp
  have key : pairHardLineD tR H η pm (hs.map σH)
        [tgtGluonKEntry tR H μT' (if σH hT < σH hH then σH hT else σH hH)] =
      pairHardLineD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm hs
        [tgtGluonKEntry t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ μT (if hT < hH then hT else hH)] := by
    have e1 := tgtGluonKEntry_of_one h1' tR H μT'
    have e2 := tgtGluonKEntry_of_one h1 t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ μT
    unfold pairHardLineD
    erw [e1, e2, hc (Γ.relabel σV σH), hc Γ, hE]
    refine congrArg₂ fsmul rfl ?_
    erw [chainElemsD_relabel_of t₀ tR hkin hp hv hins hr₀ hrR H η pm _ _ (fun v => ?_) hs]
    erw [vertexLineD_of_one h1' tR, vertexLineD_of_one h1 t₀]
    exact gluonVertexLine_relabel t₀ tR hkin pm _ _ hH v (hu v)
  unfold pairHardMatD
  rw [(tgtGluonReps_of_one h1).1, (tgtGluonReps_of_one h1).2]
  erw [(tgtGluonReps_of_one h1').1, (tgtGluonReps_of_one h1').2]
  simp only [List.map_nil, List.map_cons, List.sections, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  erw [key]
  rfl

/-- **[P4.h8.r1.h20]** The target-line pre-integrand [GE.E26d] along a relabelling, when the hard
matrices transport at corresponding target labels ([R.15a.3.p2i.r1.h56] without its no-gluon
hypothesis). -/
theorem preIntegrandPPT_relabel_of (hkin : tR.kin = t₀.kin)
    (hlp : tR.leadingPower = t₀.leadingPower)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl)
    {hl hr : Fin Γ.g.nH} (hpR : tR.pairProj = [.quark (σH hl) (σH hr)])
    (hp₀ : t₀.pairProj = [.quark hl hr])
    (hcl : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ))
    (hcol : ∀ σ : Assign Γ,
      colorFactorD tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀ σ)
    (vT : Fin Γ.g.nV)
    (htf : ∀ (σ : Assign Γ) (L : FullLoop Γ),
      targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV vT) =
        targetFactor t₀ σ L vT)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (hM : ∀ (pm : PhotonMode) (μT' μT : Fin Γ.g.nH → Fin 4), (∀ h, μT' (σH h) = μT h) →
      pairHardMatD tR.factorTerm H η d pm (hs.map σH) μT' =
        pairHardMatD t₀.factorTerm ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm hs μT) :
    preIntegrandPPT tR H η d (hs.map σH) (σV vT) =
      preIntegrandPPT t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d hs vT := by
  have hkinF : tR.factorTerm.kin = t₀.factorTerm.kin := by
    simp only [Term.factorTerm, hkin, hlp]
  have hcolF : ∀ σ : Assign Γ, colorFactorD tR.factorTerm
      (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀.factorTerm σ := hcol
  unfold preIntegrandPPT
  rw [hpR, hp₀]
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hcl, sum_assign_unrelabel, hkinF]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [hcolF σ, htf σ H.loops]
  have key : ∀ h x, x = h → spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field h) (σ h).1 := by
    rintro h _ rfl
    rfl
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  have hM' := fun pm => hM pm
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1) (fun h => key _ _ (σH.symm_apply_apply h))
  refine congrArg₂ (· * ·) ?_ ?_
  · erw [hM' .metric, hM' .momenta]
  · refine pairSpinFactor_pairFlow_unrelabel_of t₀ tR hp hins hr₀ hrR H.loops η _ _ (fun h => ?_) hl hr
    erw [relabel_pair]
    by_cases e2 : h = Γ.g.pair h0
    · subst e2
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e2), Function.update_of_ne e2]
    by_cases e1 : h = hk
    · subst e1
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e1), Function.update_of_ne e1]
    exact key _ _ (σH.symm_apply_apply h)

/-- **[P4.h8.r1.h21]** The target amplitude [GE.E11] on three legs of a term without a mapped blob
leg, in explicit form ([R.15a.3.p2i.r1.h54] for three legs). -/
theorem targetFactorOn_triple_of (t : Term Γ) (hb : t.blobMap = none) (σ : Assign Γ)
    (ℓ : FullLoop Γ) (a b c : Fin Γ.g.nH) :
    targetFactorOn t σ ℓ [a, b, c] = t.kin.T.amp
      [(Γ.g.field a, Γ.side (Γ.g.vtx (Γ.g.pair a))), (Γ.g.field b, Γ.side (Γ.g.vtx (Γ.g.pair b))),
        (Γ.g.field c, Γ.side (Γ.g.vtx (Γ.g.pair c)))]
      ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then t.vertexMom a ℓ else lcNeg (t.vertexMom a ℓ),
        if Γ.side (Γ.g.vtx (Γ.g.pair b)) then t.vertexMom b ℓ else lcNeg (t.vertexMom b ℓ),
        if Γ.side (Γ.g.vtx (Γ.g.pair c)) then t.vertexMom c ℓ else lcNeg (t.vertexMom c ℓ)]
      (Fin.cons (σ a).1 (Fin.cons (σ b).1 (Fin.cons (σ c).1 finZeroElim)))
      (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ b).2)
        (Fin.cons (toColorIdx _ (σ c).2) finZeroElim))) := by
  dsimp only [targetFactorOn]
  congr 1
  all_goals funext j; fin_cases j <;> first | rfl | (simp only [hb, reduceCtorEq, ↓reduceIte]; rfl)

/-- **[P4.h8.r1.h22]** Sorting two permuted lists by an injective key gives the same list. -/
theorem mergeSort_eq_of_perm {α : Type*} (key : α → ℕ) {l l' : List α} (hp : l'.Perm l)
    (hk : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) :
    l'.mergeSort (fun a b => decide (key a ≤ key b)) =
      l.mergeSort (fun a b => decide (key a ≤ key b)) := by
  have ht : ∀ a b c : α, decide (key a ≤ key b) = true → decide (key b ≤ key c) = true →
      decide (key a ≤ key c) = true := fun a b c h1 h2 => by
    simp only [decide_eq_true_eq] at *
    exact h1.trans h2
  have hT : ∀ a b : α, (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := fun a b => by
    simp [le_total]
  refine List.Perm.eq_of_pairwise (le := fun a b => decide (key a ≤ key b) = true) ?_
    (List.pairwise_mergeSort ht hT l') (List.pairwise_mergeSort ht hT l)
    ((List.mergeSort_perm l' _).trans (hp.trans (List.mergeSort_perm l _).symm))
  intro a b ha hb h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  exact hk a (hp.mem_iff.1 (List.mem_mergeSort.1 ha)) b (List.mem_mergeSort.1 hb)
    (le_antisymm h1 h2)

/-- **[P4.h8.r1.h23]** The target-leg order [GE.E11] of a three-leg target with distinct keys
transports along a relabelling. -/
theorem targetFactorEdges_relabel_three (vT : Fin Γ.g.nV) (hl : (hList Γ vT).length = 3)
    (hk : ∀ a ∈ hList Γ vT, ∀ b ∈ hList Γ vT,
      targetLegOrderKey (Γ := Γ) a = targetLegOrderKey (Γ := Γ) b → a = b) :
    targetFactorEdges tR (σV vT) = (targetFactorEdges t₀ vT).map σH := by
  have hperm := hList_relabel_perm Γ σV σH vT
  have hl' : (hList (Γ.relabel σV σH) (σV vT)).length = 3 := by
    exact hperm.length_eq.trans ((List.length_map _).trans hl)
  have hkey : ∀ a, targetLegOrderKey (Γ := Γ.relabel σV σH) (σH a) =
      targetLegOrderKey (Γ := Γ) a := by
    intro a
    unfold targetLegOrderKey
    simp only [relabel_pair, relabel_vtx, relabel_side, relabel_field]
  unfold targetFactorEdges
  simp only [hl, hl', le_refl, ite_true]
  refine (mergeSort_eq_of_perm (fun a => targetLegOrderKey (Γ := Γ.relabel σV σH) a) hperm
    ?_).trans ?_
  · intro a' ha' b' hb' hab
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact congrArg σH (hk a ha b hb ((hkey a).symm.trans (hab.trans (hkey b))))
  · symm
    refine List.map_mergeSort fun a _ b _ => ?_
    simp only [hkey]

/-- **[P4.h8.r1.h24]** The target factor [GE.E11] of a three-leg target with distinct keys at the
transported assignment ([R.15a.3.p2i.r1.h55a] for three legs). -/
theorem targetFactor_relabel_three (hkin : tR.kin = t₀.kin)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hb₀ : t₀.blobMap = none) (hbR : tR.blobMap = none)
    (σ : Assign Γ) (L : FullLoop Γ) (vT : Fin Γ.g.nV) (hl : (hList Γ vT).length = 3)
    (hk : ∀ a ∈ hList Γ vT, ∀ b ∈ hList Γ vT,
      targetLegOrderKey (Γ := Γ) a = targetLegOrderKey (Γ := Γ) b → a = b) :
    targetFactor tR (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L (σV vT) =
      targetFactor t₀ σ L vT := by
  have h3 : (targetFactorEdges t₀ vT).length = 3 := by
    unfold targetFactorEdges
    simp [hl]
  obtain ⟨a, b, c, he⟩ := List.length_eq_three.1 h3
  have he' := targetFactorEdges_relabel_three (σV := σV) (σH := σH) t₀ tR vT hl hk
  rw [he] at he'
  have key : ∀ (x0 x1 x2 : Fin Γ.g.nH) (s0 s1 s2 : Bool) (m : Fin 3 → LC),
      x0 = a → x1 = b → x2 = c →
      s0 = Γ.side (Γ.g.vtx (Γ.g.pair a)) → s1 = Γ.side (Γ.g.vtx (Γ.g.pair b)) →
      s2 = Γ.side (Γ.g.vtx (Γ.g.pair c)) →
      m = ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then t₀.vertexMom a L
            else lcNeg (t₀.vertexMom a L),
          if Γ.side (Γ.g.vtx (Γ.g.pair b)) then t₀.vertexMom b L
            else lcNeg (t₀.vertexMom b L),
          if Γ.side (Γ.g.vtx (Γ.g.pair c)) then t₀.vertexMom c L
            else lcNeg (t₀.vertexMom c L)] →
      t₀.kin.T.amp [(Γ.g.field x0, s0), (Γ.g.field x1, s1), (Γ.g.field x2, s2)] m
        (Fin.cons (σ x0).1 (Fin.cons (σ x1).1 (Fin.cons (σ x2).1 finZeroElim)))
        (Fin.cons (toColorIdx _ (σ x0).2) (Fin.cons (toColorIdx _ (σ x1).2)
          (Fin.cons (toColorIdx _ (σ x2).2) finZeroElim))) =
      targetFactorOn t₀ σ L [a, b, c] := by
    rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    exact (targetFactorOn_triple_of t₀ hb₀ σ _ _ _ _).symm
  have hs : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx
      ((Γ.relabel σV σH).g.pair (σH h))) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by
    erw [relabel_pair, relabel_vtx, relabel_side]
  rw [targetFactor_eq_on_of_edges he (by simp)]
  refine (targetFactor_eq_on_of_edges he' (Nat.le_refl 3) _ L).trans ?_
  refine (targetFactorOn_triple_of tR hbR _ L _ _ _).trans ?_
  rw [hkin]
  refine key _ _ _ _ _ _ _ (σH.symm_apply_apply a) (σH.symm_apply_apply b)
    (σH.symm_apply_apply c) (hs a) (hs b) (hs c) ?_
  funext j
  fin_cases j
  · change (if _ then _ else _) = (if _ then _ else _)
    erw [hs a, hv a]
  · change (if _ then _ else _) = (if _ then _ else _)
    erw [hs b, hv b]
  · change (if _ then _ else _) = (if _ then _ else _)
    erw [hs c, hv c]

end OrderOne

end DISFact
