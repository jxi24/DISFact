import DISFact.Assembly.OrderOneRelabelPre
import DISFact.Assembly.OrderOneWard
import DISFact.Graphs.LegSymmetry

/-! # Pre-integrand of the one-emission Wilson graph along a relabelling

Transport of the PDF pre-integrand [GE.E26a] of the representative [P4.h8.d2]: Wilson-line walks,
colour, eikonal propagators, the quark chain and the chain matrix. -/

namespace DISFact

namespace OrderOne

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

section General

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h8.r2.h9]** Partner, vertex, species and kind in a labelling, with the permutations
implicit. -/
theorem relP (h : Fin Γ.g.nH) : (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) :=
  relabel_pair ..

/-- **[P4.h8.r2.h9]** Vertex of a labelled half-edge. -/
theorem relV (h : Fin Γ.g.nH) : (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) :=
  relabel_vtx ..

/-- **[P4.h8.r2.h9]** Vertex of the partner of a labelled half-edge. -/
theorem relVP (h : Fin Γ.g.nH) : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) =
    σV (Γ.g.vtx (Γ.g.pair h)) := by rw [relP, relV]

/-- **[P4.h8.r2.h9]** Species of a labelled half-edge. -/
theorem relF (h : Fin Γ.g.nH) : (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h :=
  relabel_field ..

/-- **[P4.h8.r2.h9]** Kind of a labelled vertex. -/
theorem relK (v : Fin Γ.g.nV) : (Γ.relabel σV σH).g.kind (σV v) = Γ.g.kind v :=
  relabel_kind ..

/-- **[P4.h8.r2.h10]** A filter with one element at a vertex transports along a relabelling. -/
theorem filter_relabel_single (p : FieldKind nf → Bool) (v : Fin Γ.g.nV) {x : Fin Γ.g.nH}
    (hx : (hList Γ v).filter (fun h => p (Γ.g.field h)) = [x]) :
    (hList (Γ.relabel σV σH) (σV v)).filter (fun h => p ((Γ.relabel σV σH).g.field h)) =
      [σH x] := by
  have h := perm_filter_map (hList_relabel_perm Γ σV σH v) (p := fun h => p (Γ.g.field h))
    (p' := fun h => p ((Γ.relabel σV σH).g.field h)) (fun a => by erw [relabel_field])
  rw [hx] at h
  exact List.perm_singleton.mp h

/-- **[P4.h8.r2.h11]** A filter with two elements at a vertex transports up to order. -/
theorem filter_relabel_pair (p : FieldKind nf → Bool) (v : Fin Γ.g.nV) {x y : Fin Γ.g.nH}
    (hx : (hList Γ v).filter (fun h => p (Γ.g.field h)) = [x, y]) :
    (hList (Γ.relabel σV σH) (σV v)).filter (fun h => p ((Γ.relabel σV σH).g.field h)) =
        [σH x, σH y] ∨
      (hList (Γ.relabel σV σH) (σV v)).filter (fun h => p ((Γ.relabel σV σH).g.field h)) =
        [σH y, σH x] := by
  have h := perm_filter_map (hList_relabel_perm Γ σV σH v) (p := fun h => p (Γ.g.field h))
    (p' := fun h => p ((Γ.relabel σV σH).g.field h)) (fun a => by erw [relabel_field])
  rw [hx] at h
  revert h
  generalize (hList (Γ.relabel σV σH) (σV v)).filter _ = l
  intro h
  exact List.perm_pair.1 h

/-- **[P4.h8.r2.h12]** `List.any` over the vertices transports along a relabelling. -/
theorem any_vertices_relabel (p : Fin Γ.g.nV → Bool) (p' : Fin (Γ.relabel σV σH).g.nV → Bool)
    (h : ∀ v, p' (σV v) = p v) :
    (List.finRange (Γ.relabel σV σH).g.nV).any p' = (List.finRange Γ.g.nV).any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := σV.surjective v
    exact ⟨w, (h w).symm.trans hv⟩
  · rintro ⟨w, hw⟩
    exact ⟨σV w, (h w).trans hw⟩

/-- **[P4.h8.r2.h13]** The operator test transports along a relabelling. -/
theorem isPdfOp_relabel (v : Fin Γ.g.nV) :
    isPdfOp (Γ := Γ.relabel σV σH) (σV v) = isPdfOp (Γ := Γ) v := by
  unfold isPdfOp
  rw [relabel_kind]

/-- **[P4.h8.r2.h14]** Wilson-line walks transport along a relabelling when the steps do on a set
of half-edges closed under them. -/
theorem eikChain_relabel (S : Fin Γ.g.nH → Prop)
    (hs : ∀ e, S e → eikNext (Γ := Γ.relabel σV σH) (σH e) = (eikNext (Γ := Γ) e).map σH)
    (hc : ∀ e e', S e → eikNext (Γ := Γ) e = some e' → S e') (n : ℕ) (e : Fin Γ.g.nH) (he : S e) :
    eikChain (Γ := Γ.relabel σV σH) n (σH e) = (eikChain (Γ := Γ) n e).map σH := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [eikChain, isCut_relabel, hs e he]
    split_ifs with h
    · rfl
    · cases hn : eikNext (Γ := Γ) e with
      | none => rfl
      | some e' => exact congrArg (List.cons (σH e)) (ih e' (hc e e' he hn))

/-- **[P4.h8.r2.h33]** The Wilson step [GE.E9c] at an emission with slots `a`, `b`. -/
theorem eikNext_of_slots {e a b : Fin Γ.g.nH} {w : Fin Γ.g.nV} (hw : Γ.g.vtx (Γ.g.pair e) = w)
    (hk : Γ.g.kind w = .eikonalG) (h0 : findField Γ w .eikonal 0 = some a)
    (h1 : findField Γ w .eikonal 1 = some b) :
    eikNext (Γ := Γ) e = if a = Γ.g.pair e then some b else some a := by
  subst hw
  unfold eikNext
  simp only [hk, ite_true, h0, h1]

/-- **[P4.h8.r2.h34]** The Wilson step [GE.E9c] stops away from emissions. -/
theorem eikNext_none_of {e : Fin Γ.g.nH} {w : Fin Γ.g.nV} (hw : Γ.g.vtx (Γ.g.pair e) = w)
    (hk : Γ.g.kind w ≠ .eikonalG) : eikNext (Γ := Γ) e = none := by
  subst hw
  unfold eikNext
  simp only [hk, ite_false]

/-- **[P4.h8.r2.d4]** The slot `x` lies on the Wilson line of the operator that emits a quark
([GE.E9e]). -/
def wTowards (Γ : CutGraph nf) (x : Fin Γ.g.nH) : Bool :=
  (List.finRange Γ.g.nV).any fun v =>
    match Γ.g.kind v with
    | .pdfOp (.quark _) | .pdfOp (.antiquark _) =>
      (hList Γ v).any (fun h => match Γ.g.field h with | .quark _ => true | _ => false) &&
        (findField Γ v .eikonal 0).any fun e => (eikChain (Γ := Γ) Γ.g.nH e).contains x
    | _ => false

/-- **[P4.h8.r2.d5]** The slot `x` lies on the Wilson line of an antiquark operator ([GE.E9e]). -/
def wAnti (Γ : CutGraph nf) (x : Fin Γ.g.nH) : Bool :=
  (List.finRange Γ.g.nV).any fun v =>
    match Γ.g.kind v with
    | .pdfOp (.antiquark _) =>
      (findField Γ v .eikonal 0).any fun e => (eikChain (Γ := Γ) Γ.g.nH e).contains x
    | _ => false

/-- **[P4.h8.r2.d6]** The Wilson generator with the near slot `eInf` and the other slot `eOp`. -/
noncomputable def wColor (σ : Assign Γ) (eInf eOp hg : Fin Γ.g.nH) : ℂ :=
  (if wAnti Γ eInf then -1 else 1) * Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
    (if wTowards Γ eInf then col3 (Γ.g.field eOp) (σ eOp).2 else col3 (Γ.g.field eInf) (σ eInf).2)
    (if wTowards Γ eInf then col3 (Γ.g.field eInf) (σ eInf).2 else col3 (Γ.g.field eOp) (σ eOp).2)

/-- **[P4.h8.r2.h35]** [GE.E9e] through the near slot. -/
theorem eikonalVertexColor_eq_wColor (σ : Assign Γ) (e₁ e₂ hg : Fin Γ.g.nH) :
    eikonalVertexColor σ e₁ e₂ hg =
      if eikNear (Γ := Γ) e₁ then wColor σ e₁ e₂ hg else wColor σ e₂ e₁ hg := by
  have key : ∀ (b A : Bool) (T : Fin Γ.g.nH → Bool) (B : Fin Γ.g.nH → Bool),
      (fun p : Fin Γ.g.nH × Fin Γ.g.nH => (if B (if b then e₁ else e₂) then (-1 : ℂ) else 1) *
        Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2) (col3 (Γ.g.field p.1) (σ p.1).2)
          (col3 (Γ.g.field p.2) (σ p.2).2))
        (if T (if b then (e₁, e₂) else (e₂, e₁)).1 then
          ((if b then (e₁, e₂) else (e₂, e₁)).2, (if b then (e₁, e₂) else (e₂, e₁)).1)
          else ((if b then (e₁, e₂) else (e₂, e₁)).1, (if b then (e₁, e₂) else (e₂, e₁)).2)) =
      if b then (if B e₁ then -1 else 1) * Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
          (if T e₁ then col3 (Γ.g.field e₂) (σ e₂).2 else col3 (Γ.g.field e₁) (σ e₁).2)
          (if T e₁ then col3 (Γ.g.field e₁) (σ e₁).2 else col3 (Γ.g.field e₂) (σ e₂).2)
        else (if B e₂ then -1 else 1) * Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
          (if T e₂ then col3 (Γ.g.field e₁) (σ e₁).2 else col3 (Γ.g.field e₂) (σ e₂).2)
          (if T e₂ then col3 (Γ.g.field e₂) (σ e₂).2 else col3 (Γ.g.field e₁) (σ e₁).2) := by
    intro b _ T B
    cases b
    · change (fun p : Fin Γ.g.nH × Fin Γ.g.nH => (if B e₂ = true then (-1 : ℂ) else 1) *
        Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2) (col3 (Γ.g.field p.1) (σ p.1).2)
          (col3 (Γ.g.field p.2) (σ p.2).2)) (if T e₂ = true then (e₁, e₂) else (e₂, e₁)) =
        (if B e₂ = true then (-1 : ℂ) else 1) *
          Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
          (if T e₂ = true then col3 (Γ.g.field e₁) (σ e₁).2 else col3 (Γ.g.field e₂) (σ e₂).2)
          (if T e₂ = true then col3 (Γ.g.field e₂) (σ e₂).2 else col3 (Γ.g.field e₁) (σ e₁).2)
      generalize T e₂ = c
      cases c <;> rfl
    · change (fun p : Fin Γ.g.nH × Fin Γ.g.nH => (if B e₁ = true then (-1 : ℂ) else 1) *
        Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2) (col3 (Γ.g.field p.1) (σ p.1).2)
          (col3 (Γ.g.field p.2) (σ p.2).2)) (if T e₁ = true then (e₂, e₁) else (e₁, e₂)) =
        (if B e₁ = true then (-1 : ℂ) else 1) *
          Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
          (if T e₁ = true then col3 (Γ.g.field e₂) (σ e₂).2 else col3 (Γ.g.field e₁) (σ e₁).2)
          (if T e₁ = true then col3 (Γ.g.field e₁) (σ e₁).2 else col3 (Γ.g.field e₂) (σ e₂).2)
      generalize T e₁ = c
      cases c <;> rfl
  exact key (eikNear (Γ := Γ) e₁) true (wTowards Γ) (wAnti Γ)

/-- **[P4.h8.r2.h15]** The Wilson generator does not depend on the order of the two slots of an
emission when exactly one of them is a near end ([GE.E9e]). -/
theorem eikonalVertexColor_swap (σ : Assign Γ) (e₁ e₂ hg : Fin Γ.g.nH)
    (h : eikNear (Γ := Γ) e₁ ≠ eikNear (Γ := Γ) e₂) :
    eikonalVertexColor σ e₂ e₁ hg = eikonalVertexColor σ e₁ e₂ hg := by
  rw [eikonalVertexColor_eq_wColor, eikonalVertexColor_eq_wColor]
  revert h
  cases eikNear (Γ := Γ) e₁ <;> cases eikNear (Γ := Γ) e₂ <;> simp

/-- **[P4.h8.r2.h36]** Colour factor at a Wilson emission. -/
theorem vertexColorFactor_emission (t : Term Γ) (σ : Assign Γ) {v : Fin Γ.g.nV}
    (hk : Γ.g.kind v = .eikonalG) {e₁ e₂ hg : Fin Γ.g.nH}
    (h0 : findField Γ v .eikonal 0 = some e₁) (h1 : findField Γ v .eikonal 1 = some e₂)
    (h2 : findField Γ v .gluon 0 = some hg) :
    vertexColorFactor t σ v = eikonalVertexColor σ e₁ e₂ hg := by
  have ho : isPdfOp (Γ := Γ) v = false := by unfold isPdfOp; rw [hk]
  unfold vertexColorFactor
  simp only [ho, hk, h0, h1, h2, reduceCtorEq, Bool.false_eq_true, ite_false, ite_true]

/-- **[P4.h8.r2.h37]** Colour factor at a PDF operator. -/
theorem vertexColorFactor_op (t : Term Γ) (σ : Assign Γ) {v : Fin Γ.g.nV} {a : Parton nf}
    (hk : Γ.g.kind v = .pdfOp a) {e p : Fin Γ.g.nH}
    (h0 : findField Γ v .eikonal 0 = some e)
    (h1 : (hList Γ v).filter (fun h => Γ.g.field h != .eikonal) = [p]) :
    vertexColorFactor t σ v =
      if col3 (Γ.g.field e) (σ e).2 = col3 (Γ.g.field p) (σ p).2 then 1 else 0 := by
  have ho : isPdfOp (Γ := Γ) v = true := by unfold isPdfOp; rw [hk]
  unfold vertexColorFactor
  simp only [ho, hk, h0, h1, reduceCtorEq, ite_false, ite_true, List.getElem?_cons_zero]

/-- **[P4.h8.r2.h38]** Colour labels transport along a relabelling. -/
theorem col3_relabel (σ : Assign Γ) (e : Fin Γ.g.nH) :
    col3 ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 =
        col3 (Γ.g.field e) (σ e).2 ∧
      adjOf ((Γ.relabel σV σH).g.field (σH e)) (σ (σH.symm (σH e))).2 =
        adjOf (Γ.g.field e) (σ e).2 := by
  have key : ∀ x, x = e → col3 (Γ.g.field x) (σ x).2 = col3 (Γ.g.field e) (σ e).2 ∧
      adjOf (Γ.g.field x) (σ x).2 = adjOf (Γ.g.field e) (σ e).2 := by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  exact key _ (σH.symm_apply_apply e)

/-- **[P4.h8.r2.h39]** Eikonal lines [GE.E32d] of a graph with a single uncut Wilson segment
`a`–`b`. -/
theorem eikLinesD_of_single (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {a b : Fin Γ.g.nH}
    (hab : a ≠ b) (pa : Γ.g.pair a = b) (pb : Γ.g.pair b = a) (fa : Γ.g.field a = .eikonal)
    (fb : Γ.g.field b = .eikonal) (ca : Canon.isCut Γ a = false) (cb : Canon.isCut Γ b = false)
    (hcov : ∀ e, Γ.g.field e = .eikonal → e = a ∨ e = b ∨ Canon.isCut Γ e = true) {X : ℂ}
    (ha : Model.SM.eikonalProp (Γ.side (Γ.g.vtx a)) (eikPropagatorPlus t H a) η = X)
    (hb : Model.SM.eikonalProp (Γ.side (Γ.g.vtx b)) (eikPropagatorPlus t H b) η = X) :
    eikLinesD t H η = X := by
  classical
  unfold eikLinesD
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [Finset.prod_eq_single a]
    · rw [ca]; simpa using ha
    · intro y hy hya
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hy
      rcases hcov y (by simpa using h2) with rfl | rfl | hc
      · exact absurd rfl hya
      · rw [pb] at h1; exact absurd h1 (not_lt.2 hlt.le)
      · rw [ite_eq_left hc]
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [pa]; exact hlt, by simp [fa]⟩) hn
  · rw [Finset.prod_eq_single b]
    · rw [cb]; simpa using hb
    · intro y hy hyb
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hy
      rcases hcov y (by simpa using h2) with rfl | rfl | hc
      · rw [pa] at h1; exact absurd h1 (not_lt.2 hlt.le)
      · exact absurd rfl hyb
      · rw [ite_eq_left hc]
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [pb]; exact hlt, by simp [fb]⟩) hn

/-- **[P4.h8.r2.h40]** The chain [GE.E32] of an order-one graph without `qqg` vertices, from the two
operators `vA`, `vB` and the quark half-edges `qA`, `qB`. -/
theorem pdfChain_of_direct (t : Term Γ) {a : Parton nf} {ξ : ℝ} (hk : t.kin.pdf = some (a, ξ))
    (ha : a ≠ .gluon) (hp : t.pairProj = []) {vT vA vB : Fin Γ.g.nV} {qA qB : Fin Γ.g.nH}
    (hT : ∀ v, Γ.g.kind v = .target ↔ v = vT) (h3 : pdfGluonLegTarget (Γ := Γ) vT = true)
    (hop : ∀ v, isPdfOp (Γ := Γ) v = true ↔ v = vA ∨ v = vB) (hAB : vA ≠ vB)
    (hkA : Γ.g.kind vA = .pdfOp a) (hkB : Γ.g.kind vB = .pdfOp a)
    (hqA : (hList Γ vT).filter (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      [qA])
    (hqB : (hList Γ vB).filter (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      [qB])
    (hwA : walkQuark (Γ := Γ) Γ.g.nH qA = []) (hwB : walkQuark (Γ := Γ) Γ.g.nH qB = [])
    (hvA : Γ.g.vtx (Γ.g.pair qA) = vA) (hvB : Γ.g.vtx (Γ.g.pair qB) = vT)
    (hall : ∀ v, Γ.g.kind v = .target ∨ isPdfOp (Γ := Γ) v = true ∨ Γ.g.kind v = .eikonalG) :
    pdfChain t = some ([qA], [qB], 1) := by
  have hT' : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(hT vT).2 rfl])
      (fun v _ hv => (hT v).1 (by simpa using hv))
  have hmem : ∀ y, y ∈ (List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v) ↔
      y = vA ∨ y = vB := by
    intro y
    simp only [List.mem_filter, List.mem_finRange, true_and]
    exact hop y
  have hlen : ((List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v)).length = 2 := by
    have hperm : ((List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v)).Perm [vA, vB] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp [hAB])).2 fun y => by
        rw [hmem]; simp
    rw [hperm.length_eq]; rfl
  have hfind : ((List.finRange Γ.g.nV).filter (fun v => isPdfOp (Γ := Γ) v)).find?
      (fun v => v != vA) = some vB := by
    refine find?_eq_some_of_unique ((hmem _).2 (Or.inr rfl)) (by simp [hAB.symm]) ?_
    intro y hy hy1
    rcases (hmem y).1 hy with rfl | rfl
    · simp at hy1
    · rfl
  have f1 : (hList Γ vT).find? (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      some qA := by rw [← List.head?_filter, hqA]; rfl
  have f2 : (hList Γ vB).find? (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      some qB := by rw [← List.head?_filter, hqB]; rfl
  have hcover : (List.finRange Γ.g.nV).all (fun v => Γ.g.kind v == .target ||
      isPdfOp (Γ := Γ) v || Γ.g.kind v == .eikonalG || false) = true := by
    rw [List.all_eq_true]
    intro v _
    rcases hall v with h | h | h <;> simp [h]
  cases a with
  | gluon => exact absurd rfl ha
  | quark g =>
    unfold pdfChain
    simp only [hk, hT']
    erw [f1]
    simp only [hwA, List.getLast?_singleton, Option.getD_some, hvA, hfind]
    erw [f2]
    simp only [hwB, List.tail_cons, List.append_nil, List.any_nil, Bool.false_and, h3,
      Bool.or_true, hp, List.isEmpty_nil, hlen, hkA, hkB, hvB, (hT vT).2 rfl, beq_self_eq_true,
      Bool.and_true, hcover, List.getLast?_singleton, Option.getD_some, ite_true, antiquarkOpSign]
  | antiquark g =>
    unfold pdfChain
    simp only [hk, hT']
    erw [f1]
    simp only [hwA, List.getLast?_singleton, Option.getD_some, hvA, hfind]
    erw [f2]
    simp only [hwB, List.tail_cons, List.append_nil, List.any_nil, Bool.false_and, h3,
      Bool.or_true, hp, List.isEmpty_nil, hlen, hkA, hkB, hvB, (hT vT).2 rfl, beq_self_eq_true,
      Bool.and_true, hcover, List.getLast?_singleton, Option.getD_some, ite_true, antiquarkOpSign]

/-- **[P4.h8.r2.d3]** Chain matrix of [P4.h8.d2] with target gluon slot `μ`: target lines, the
operator junction and the eikonal vertex. -/
noncomputable def wilsonChainMat (H : HardSplit Γ) (d : ℂ) (left : Bool)
    (μ : Fin 4) (lA lB : List (Chain.FTerm (Fin 4 → ℂ))) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (fsmul (1 * (Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
      ndotLine [(1, [Chain.Atom.vec (Chain.basisSlot μ)])]))
    ([lB, pdfJunction 1, lA].foldr fmul fone))

/-- **[P4.h8.r2.h30]** The chain matrix [GE.E26a] of a graph whose only gluon joins the target to its
only Wilson emission. -/
theorem pdfTargetMatD_of_one (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) {hT hH : Fin Γ.g.nH}
    (h1 : OneTargetGluon Γ hT hH) {vE : Fin Γ.g.nV}
    (hv : (List.finRange Γ.g.nV).filter (fun v => Γ.g.kind v == .eikonalG) = [vE])
    (hg : findField Γ vE .gluon 0 = some hH) (a b : Fin Γ.g.nH) (μT : Fin Γ.g.nH → Fin 4) :
    pdfTargetMatD t H η d [a] [b] 1 μT =
      wilsonChainMat H d (Γ.side vE) (μT hT) (quarkLineD t H η a) (quarkLineD t H η b) := by
  have k1 : (Γ.g.kind (Γ.g.vtx hT) == VertexKind.target) = true := by simp [h1.target]
  have k2 : (Γ.g.kind (Γ.g.vtx hH) == VertexKind.target) = false := by simp [h1.off_target]
  let e : GEnd := .lin [(1, [Chain.Atom.vec (Chain.basisSlot (μT hT))])]
  have hent : ∀ r, r = hT ∨ r = hH → tgtGluonEntry (Γ := Γ) μT r = (r, (1, e, e)) := by
    rintro r (rfl | rfl)
    · unfold tgtGluonEntry; simp only [k1, ite_true]; rfl
    · unfold tgtGluonEntry; simp only [k2, Bool.false_eq_true, ite_false, h1.pair_H]; rfl
  have heik : ∀ r, r = hT ∨ r = hH → eikVertexD (Γ := Γ) [(r, (1, e, e))] vE =
      Chain.sideConj (Γ.side vE) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        ndotLine [(1, [Chain.Atom.vec (Chain.basisSlot (μT hT))])] := by
    intro r hr
    have hf : (r == hH || Γ.g.pair r == hH) = true := by
      rcases hr with rfl | rfl
      · simp [h1.pair_T]
      · simp
    unfold eikVertexD
    simp only [hg, List.find?_cons, hf, ite_self]
    rfl
  obtain ⟨hTg, hI⟩ := tgtGluonReps_of_one h1
  have hr : (if hT < hH then hT else hH) = hT ∨ (if hT < hH then hT else hH) = hH := by
    split_ifs <;> simp
  revert hTg hr
  generalize (if hT < hH then hT else hH) = r
  intro hTg hr
  unfold pdfTargetMatD wilsonChainMat
  refine congrArg (flatMatD H d) ?_
  simp only [hTg, hI, List.map_nil, List.map_cons, List.sections, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, hent r hr]
  unfold pdfLineD
  simp only [hv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, heik r hr]
  simp [chainElemsD]

/-- **[P4.h8.r2.h47a]** `List.all` over the half-edges at a vertex transports along a relabelling. -/
theorem all_hList_relabel (v : Fin Γ.g.nV) (p : Fin Γ.g.nH → Bool)
    (p' : Fin (Γ.relabel σV σH).g.nH → Bool) (h : ∀ e, p' (σH e) = p e) :
    (hList (Γ.relabel σV σH) (σV v)).all p' = (hList Γ v).all p := by
  refine ((hList_relabel_perm Γ σV σH v).all_eq).trans ?_
  erw [List.all_map]
  exact List.all_congr rfl h

/-- **[P4.h8.r2.h47b]** `List.any` over the half-edges at a vertex transports along a relabelling. -/
theorem any_hList_relabel (v : Fin Γ.g.nV) (p : Fin Γ.g.nH → Bool)
    (p' : Fin (Γ.relabel σV σH).g.nH → Bool) (h : ∀ e, p' (σH e) = p e) :
    (hList (Γ.relabel σV σH) (σV v)).any p' = (hList Γ v).any p := by
  refine ((hList_relabel_perm Γ σV σH v).any_eq).trans ?_
  erw [List.any_map]
  exact List.any_congr rfl h

/-- **[P4.h8.r2.h47c]** The gluon-leg target test [GE.E32] transports along a relabelling. -/
theorem pdfGluonLegTarget_relabel (vT : Fin Γ.g.nV) :
    pdfGluonLegTarget (Γ := Γ.relabel σV σH) (σV vT) = pdfGluonLegTarget (Γ := Γ) vT := by
  have hl : (hList (Γ.relabel σV σH) (σV vT)).length = (hList Γ vT).length :=
    (hList_relabel_perm Γ σV σH vT).length_eq.trans (List.length_map _)
  have hn : ∀ (p : Fin Γ.g.nH → Bool) (p' : Fin (Γ.relabel σV σH).g.nH → Bool),
      (∀ e, p' (σH e) = p e) →
      (hList (Γ.relabel σV σH) (σV vT)).countP p' = (hList Γ vT).countP p := by
    intro p p' h
    refine ((hList_relabel_perm Γ σV σH vT).countP_eq p').trans ?_
    erw [List.countP_map]
    exact List.countP_congr fun e _ => by
      rw [show (p' ∘ σH) e = p' (σH e) from rfl, h e]
  unfold pdfGluonLegTarget
  dsimp only
  rw [hl]
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl
    (all_hList_relabel vT _ _ fun e => ?_))
    (congrArg (· == 1) (hn _ _ fun e => ?_))) (congrArg (· == 1) (hn _ _ fun e => ?_))
  · simp only [relF, relP, relV, relK]
  · simp only [relF]
  · simp only [relF]

/-- **[P4.h8.r2.h49]** The plus momentum of a Wilson segment [GE.E32d] whose walk to the cut passes one
target emission with gluon half-edge `g`. -/
theorem eikPropagatorPlus_of_one (t : Term Γ) (H : HardSplit Γ) {h n c' g : Fin Γ.g.nH}
    {v : Fin Γ.g.nV} (hn : eikNearEnd (Γ := Γ) h = n)
    (hch : eikChain (Γ := Γ) Γ.g.nH n = [n, c']) (h1 : Canon.isCut Γ n = false)
    (h2 : Canon.isCut Γ c' = true) (hv : Γ.g.vtx (Γ.g.pair n) = v) (hk : Γ.g.kind v = .eikonalG)
    (hg : findField Γ v .gluon 0 = some g)
    (hT : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target)
    (hT' : pdfGluonLegTarget (Γ := Γ) (Γ.g.vtx (Γ.g.pair g)) = true) :
    eikPropagatorPlus t H h =
      (t.propMom (if Γ.side (Γ.g.vtx g) then g else Γ.g.pair g) H.loops).plus := by
  have ho : eikOuterGluons (Γ := Γ) h = [g] := by
    unfold eikOuterGluons
    rw [hn, hch]
    simp [h1, h2, hv, hk, hg]
  have he : eikEmissions (Γ := Γ) h = [if Γ.side (Γ.g.vtx g) then g else Γ.g.pair g] := by
    unfold eikEmissions
    simp only [ho, List.all_cons, List.all_nil, hT, hT', beq_self_eq_true, Bool.and_self,
      Bool.and_true, ite_true, List.map_cons, List.map_nil]
  unfold eikPropagatorPlus eikPlusAt
  rw [he]
  simp

end General

/-! ### The representative -/

/-- **[P4.h8.r2.h16]** Eikonal half-edges of [P4.h8.d2]. -/
def IsWilsonEnd (h : Fin 10) : Prop := h = 4 ∨ h = 6 ∨ h = 7 ∨ h = 8

variable (f : Fin nf) (left anti : Bool)
  {σV : Equiv.Perm (Fin (orderOneWilsonGraph f left anti).g.nV)}
  {σH : Equiv.Perm (Fin (orderOneWilsonGraph f left anti).g.nH)}

/-- **[P4.h8.r2.h17]** The eikonal slots of [P4.h8.d2]: one at each operator, two at the
emission. -/
theorem eikonal_slots_wilson :
    (hList (orderOneWilsonGraph f left anti) (1 : Fin 4)).filter
        (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .eikonal)) = [(4 : Fin 10)] ∧
      (hList (orderOneWilsonGraph f left anti) (2 : Fin 4)).filter
        (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .eikonal)) = [(6 : Fin 10)] ∧
      (hList (orderOneWilsonGraph f left anti) (3 : Fin 4)).filter
        (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .eikonal)) =
          [(7 : Fin 10), (8 : Fin 10)] := by
  cases anti <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]

/-- **[P4.h8.r2.h18]** The Wilson steps of [P4.h8.d2] transport along a relabelling. -/
theorem eikNext_wilson_relabel (e : Fin 10) (he : IsWilsonEnd e) :
    eikNext (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH e) =
        (eikNext (Γ := orderOneWilsonGraph f left anti) e).map σH ∧
      ∀ e', eikNext (Γ := orderOneWilsonGraph f left anti) e = some e' → IsWilsonEnd e' := by
  obtain ⟨-, -, h3⟩ := eikonal_slots_wilson f left anti
  have hR := filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
    (3 : Fin 4) h3
  have h78 : σH (7 : Fin 10) ≠ σH (8 : Fin 10) :=
    σH.injective.ne (show (7 : Fin 10) ≠ 8 by decide)
  have f0 : findField (orderOneWilsonGraph f left anti) (3 : Fin 4) .eikonal 0 = some (7 : Fin 10) := by
    unfold findField; rw [h3]; rfl
  have f1 : findField (orderOneWilsonGraph f left anti) (3 : Fin 4) .eikonal 1 = some (8 : Fin 10) := by
    unfold findField; rw [h3]; rfl
  have kin : ∀ (e y : Fin 10) (v : Fin 4), (orderOneWilsonGraph f left anti).g.pair e = y →
      (orderOneWilsonGraph f left anti).g.vtx y = v →
      ((orderOneWilsonGraph f left anti).relabel σV σH).g.pair (σH e) = σH y ∧
      ((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx (σH y) = σV v ∧
      ((orderOneWilsonGraph f left anti).relabel σV σH).g.kind (σV v) =
        (orderOneWilsonGraph f left anti).g.kind v := by
    rintro e y v rfl rfl
    exact ⟨relabel_pair .., relabel_vtx .., relabel_kind ..⟩
  have hR0 : (findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 0 = some (σH (7 : Fin 10)) ∧
      findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 1 = some (σH (8 : Fin 10))) ∨
      (findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 0 = some (σH (8 : Fin 10)) ∧
      findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 1 = some (σH (7 : Fin 10))) := by
    unfold findField
    rcases hR with hR | hR
    · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
    · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
  have step : ∀ e y z : Fin 10, (orderOneWilsonGraph f left anti).g.pair e = y →
      (y = 7 ∧ z = 8 ∨ y = 8 ∧ z = 7) →
      eikNext (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH e) = some (σH z) ∧
        eikNext (Γ := orderOneWilsonGraph f left anti) e = some z := by
    intro e y z hy hz
    have hv : (orderOneWilsonGraph f left anti).g.vtx y = (3 : Fin 4) := by
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    obtain ⟨p1, p2, p3⟩ := kin e y 3 hy hv
    have hw' : ((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx
        (((orderOneWilsonGraph f left anti).relabel σV σH).g.pair (σH e)) = σV (3 : Fin 4) :=
      (congrArg _ p1).trans p2
    have h1 := eikNext_of_slots (Γ := orderOneWilsonGraph f left anti)
      ((congrArg _ hy).trans hv) rfl f0 f1
    rw [hy] at h1
    constructor
    · rcases hR0 with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · have h2 := eikNext_of_slots (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
          hw' p3 g0 g1
        rw [p1] at h2
        refine h2.trans ?_
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_left rfl
        · exact ite_eq_right h78
      · have h2 := eikNext_of_slots (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
          hw' p3 g0 g1
        rw [p1] at h2
        refine h2.trans ?_
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_right h78.symm
        · exact ite_eq_left rfl
    · refine h1.trans ?_
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ite_eq_left rfl
      · exact ite_eq_right (show (7 : Fin 10) ≠ 8 by decide)
  have stop : ∀ (e y : Fin 10) (v : Fin 4), (orderOneWilsonGraph f left anti).g.pair e = y →
      (orderOneWilsonGraph f left anti).g.vtx y = v →
      (orderOneWilsonGraph f left anti).g.kind v ≠ .eikonalG →
      eikNext (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH e) = none ∧
        eikNext (Γ := orderOneWilsonGraph f left anti) e = none := by
    intro e y v hy hv hk
    obtain ⟨p1, p2, p3⟩ := kin e y v hy hv
    exact ⟨eikNext_none_of (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
        ((congrArg _ p1).trans p2) (fun h => hk (p3.symm.trans h)),
      eikNext_none_of (Γ := orderOneWilsonGraph f left anti) ((congrArg _ hy).trans hv) hk⟩
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨a, b⟩ := step 4 7 8 rfl (Or.inl ⟨rfl, rfl⟩)
    refine ⟨a.trans (by rw [b]; rfl), fun e' h => ?_⟩
    rw [b] at h; cases h; exact Or.inr (Or.inr (Or.inr rfl))
  · obtain ⟨a, b⟩ := step 6 8 7 rfl (Or.inr ⟨rfl, rfl⟩)
    refine ⟨a.trans (by rw [b]; rfl), fun e' h => ?_⟩
    rw [b] at h; cases h; exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨a, b⟩ := stop 7 4 1 rfl rfl (by simp)
    exact ⟨a.trans (by rw [b]; rfl), fun e' h => by rw [b] at h; cases h⟩
  · obtain ⟨a, b⟩ := stop 8 6 2 rfl rfl (by simp)
    exact ⟨a.trans (by rw [b]; rfl), fun e' h => by rw [b] at h; cases h⟩

/-- **[P4.h8.r2.h19]** Walks from the operators of [P4.h8.d2] transport along a relabelling. -/
theorem eikChain_wilson_relabel (e : Fin 10) (he : IsWilsonEnd e) (n : ℕ) :
    eikChain (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) n (σH e) =
      (eikChain (Γ := orderOneWilsonGraph f left anti) n e).map σH :=
  eikChain_relabel (Γ := orderOneWilsonGraph f left anti) (fun e => IsWilsonEnd e)
    (fun e h => (eikNext_wilson_relabel f left anti e h).1)
    (fun e e' h => (eikNext_wilson_relabel (σV := σV) (σH := σH) f left anti e h).2 e') n e he

/-- **[P4.h8.r2.h20]** First eikonal slot at an operator of [P4.h8.d2]. -/
theorem findField_op_wilson (v : Fin 4)
    (hv : isPdfOp (Γ := orderOneWilsonGraph f left anti) v = true) :
    ∃ e : Fin 10, IsWilsonEnd e ∧
      findField (orderOneWilsonGraph f left anti) v .eikonal 0 = some e ∧
      findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV v) .eikonal 0 =
        some (σH e) := by
  obtain ⟨h1, h2, -⟩ := eikonal_slots_wilson f left anti
  have key : ∀ (v : Fin 4) (x : Fin 10), IsWilsonEnd x →
      (hList (orderOneWilsonGraph f left anti) v).filter
        (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .eikonal)) = [x] →
      ∃ e : Fin 10, IsWilsonEnd e ∧
        findField (orderOneWilsonGraph f left anti) v .eikonal 0 = some e ∧
        findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV v) .eikonal 0 =
          some (σH e) := by
    intro v x hx hl
    refine ⟨x, hx, by unfold findField; rw [hl]; rfl, ?_⟩
    unfold findField
    erw [filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hl]
    rfl
  fin_cases v
  · simp [isPdfOp] at hv
  · exact key 1 4 (Or.inl rfl) h1
  · exact key 2 6 (Or.inr (Or.inl rfl)) h2
  · simp [isPdfOp] at hv

/-- **[P4.h8.r2.h21]** The near-end test [GE.E9a] transports along a relabelling. -/
theorem eikNear_wilson_relabel (h : Fin 10) :
    eikNear (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH h) =
      eikNear (Γ := orderOneWilsonGraph f left anti) h := by
  unfold eikNear
  refine any_vertices_relabel _ _ fun v => ?_
  rw [isPdfOp_relabel]
  cases hv : isPdfOp (Γ := orderOneWilsonGraph f left anti) v with
  | false => rfl
  | true =>
    obtain ⟨e, he, h1, h2⟩ := findField_op_wilson (σV := σV) (σH := σH) f left anti v hv
    simp only [Bool.true_and]
    erw [h2, h1]
    dsimp only
    erw [eikChain_wilson_relabel f left anti e he]
    exact contains_map_relabel _ _

/-- **[P4.h8.r2.h22]** The near slot at the emission: `8` for an emission left of the cut, `7` for
one on the right. -/
theorem eikNear_wilson :
    eikNear (Γ := orderOneWilsonGraph f left anti) (7 : Fin 10) = !left ∧
      eikNear (Γ := orderOneWilsonGraph f left anti) (8 : Fin 10) = left ∧
      eikNear (Γ := orderOneWilsonGraph f left anti) (4 : Fin 10) = true ∧
      eikNear (Γ := orderOneWilsonGraph f left anti) (6 : Fin 10) = true := by
  cases left <;> cases anti <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **[P4.h8.r2.h23]** The Wilson generator of [P4.h8.d2] transports along a relabelling. -/
theorem eikonalVertexColor_wilson_relabel (σ : Assign (orderOneWilsonGraph f left anti)) :
    eikonalVertexColor (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
        (fun e => σ (σH.symm e)) (σH (7 : Fin 10)) (σH (8 : Fin 10)) (σH (9 : Fin 10)) =
      eikonalVertexColor (Γ := orderOneWilsonGraph f left anti) σ
        (7 : Fin 10) (8 : Fin 10) (9 : Fin 10) := by
  have hcol (e : Fin 10) :
      col3 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        col3 ((orderOneWilsonGraph f left anti).g.field e) (σ e).2 := by
    change col3 ((orderOneWilsonGraph f left anti).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hadj (e : Fin 10) :
      adjOf (((orderOneWilsonGraph f left anti).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        adjOf ((orderOneWilsonGraph f left anti).g.field e) (σ e).2 := by
    change adjOf ((orderOneWilsonGraph f left anti).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hslot : ∀ x : Fin 10, ∀ v : Fin 4,
      isPdfOp (Γ := orderOneWilsonGraph f left anti) v = true →
      ((findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV v) .eikonal 0).any
        fun e => (eikChain (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
          ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH e).contains (σH x)) =
      ((findField (orderOneWilsonGraph f left anti) v .eikonal 0).any
        fun e => (eikChain (Γ := orderOneWilsonGraph f left anti)
          (orderOneWilsonGraph f left anti).g.nH e).contains x) := by
    intro x v hv
    obtain ⟨e, he, h1, h2⟩ := findField_op_wilson (σV := σV) (σH := σH) f left anti v hv
    refine (congrArg (Option.any fun e => (eikChain
      (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
      ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH e).contains (σH x)) h2).trans
      (Eq.trans ?_ (congrArg (Option.any fun e => (eikChain (Γ := orderOneWilsonGraph f left anti)
        (orderOneWilsonGraph f left anti).g.nH e).contains x) h1).symm)
    exact (congrArg (fun l => List.contains l (σH x))
      (eikChain_wilson_relabel (σV := σV) (σH := σH) f left anti e he _)).trans
        (contains_map_relabel (σV := σV) _ _)
  have hq : ∀ v : Fin 4,
      ((hList ((orderOneWilsonGraph f left anti).relabel σV σH) (σV v)).any fun h =>
        match ((orderOneWilsonGraph f left anti).relabel σV σH).g.field h with
        | .quark _ => true | _ => false) =
      ((hList (orderOneWilsonGraph f left anti) v).any fun h =>
        match (orderOneWilsonGraph f left anti).g.field h with
        | .quark _ => true | _ => false) := by
    intro v
    refine ((hList_relabel_perm (orderOneWilsonGraph f left anti) σV σH v).any_eq).trans ?_
    erw [List.any_map]
    refine List.any_congr rfl fun h => ?_
    exact congrArg (fun g : FieldKind nf => match g with | .quark _ => true | _ => false)
      (relabel_field (Γ := orderOneWilsonGraph f left anti) (σV := σV) (σH := σH) h)
  have hto : ∀ x : Fin 10, wTowards ((orderOneWilsonGraph f left anti).relabel σV σH) (σH x) =
      wTowards (orderOneWilsonGraph f left anti) x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    have hq' := hq v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (orderOneWilsonGraph f left anti).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | gluon => rfl
      | quark g => exact congrArg₂ (· && ·) hq' (hs rfl)
      | antiquark g => exact congrArg₂ (· && ·) hq' (hs rfl)
    | _ => rfl
  have han : ∀ x : Fin 10, wAnti ((orderOneWilsonGraph f left anti).relabel σV σH) (σH x) =
      wAnti (orderOneWilsonGraph f left anti) x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (orderOneWilsonGraph f left anti).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | antiquark g => exact hs rfl
      | _ => rfl
    | _ => rfl
  obtain ⟨n7, n8, -, -⟩ := eikNear_wilson f left anti
  have n7' := (eikNear_wilson_relabel (σV := σV) (σH := σH) f left anti 7).trans n7
  have n8' := (eikNear_wilson_relabel (σV := σV) (σH := σH) f left anti 8).trans n8
  have hw : ∀ x y : Fin 10, wColor (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
      (fun e => σ (σH.symm e)) (σH x) (σH y) (σH (9 : Fin 10)) =
      wColor (Γ := orderOneWilsonGraph f left anti) σ x y (9 : Fin 10) := by
    intro x y
    unfold wColor
    rw [hto x, han x, hcol x, hcol y, hadj 9]
  have hite : ∀ (b b' : Bool) (x y x' y' : ℂ), b = b' → x = x' → y = y' →
      (if b = true then x else y) = if b' = true then x' else y' := by
    rintro b _ x y _ _ rfl rfl rfl
    rfl
  exact (eikonalVertexColor_eq_wColor _ _ _ _).trans ((hite _ _ _ _ _ _
    (eikNear_wilson_relabel (σV := σV) (σH := σH) f left anti 7) (hw 7 8) (hw 8 7)).trans
      (eikonalVertexColor_eq_wColor _ _ _ _).symm)

/-- **[P4.h8.r2.h41]** Slots of the Wilson emission and of the gluon in a labelling. -/
theorem emission_slots_relabel :
    ((findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 0 = some (σH (7 : Fin 10)) ∧
      findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 1 = some (σH (8 : Fin 10))) ∨
      (findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 0 = some (σH (8 : Fin 10)) ∧
      findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4))
        .eikonal 1 = some (σH (7 : Fin 10)))) ∧
      findField ((orderOneWilsonGraph f left anti).relabel σV σH) (σV (3 : Fin 4)) .gluon 0 =
        some (σH (9 : Fin 10)) := by
  obtain ⟨-, -, h3⟩ := eikonal_slots_wilson f left anti
  have g3 : (hList (orderOneWilsonGraph f left anti) (3 : Fin 4)).filter
      (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .gluon)) = [(9 : Fin 10)] := by
    cases anti <;> rfl
  have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon))
    (3 : Fin 4) g3
  refine ⟨?_, by unfold findField; exact congrArg (fun l => l[0]?) g3'⟩
  unfold findField
  rcases filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
    (3 : Fin 4) h3 with hR | hR
  · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
  · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩

/-- **[P4.h8.r2.h24]** The colour factor of [P4.h8.d2] transports along a relabelling. -/
theorem colorFactorD_wilson_relabel (t : Term (orderOneWilsonGraph f left anti))
    (t' : Term ((orderOneWilsonGraph f left anti).relabel σV σH))
    (σ : Assign (orderOneWilsonGraph f left anti)) :
    colorFactorD t' (fun e => σ (σH.symm e) :
      Assign ((orderOneWilsonGraph f left anti).relabel σV σH)) = colorFactorD t σ := by
  have hfix : ∀ h, (orderOneWilsonGraph f left anti).g.pair h ≠ h := by
    intro h; fin_cases h <;> simp (config := {decide := true})
  have hpair : ∀ h, pairColorFactor σ ((orderOneWilsonGraph f left anti).g.pair h) =
      pairColorFactor σ h := by
    intro h
    unfold pairColorFactor
    cases anti <;> fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  obtain ⟨e1, e2, e3⟩ := eikonal_slots_wilson f left anti
  have hop : ∀ (v : Fin 4) (x y : Fin 10),
      (orderOneWilsonGraph f left anti).g.kind v =
        .pdfOp (if anti then Parton.antiquark f else Parton.quark f) →
      (hList (orderOneWilsonGraph f left anti) v).filter
        (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .eikonal)) = [x] →
      (hList (orderOneWilsonGraph f left anti) v).filter
        (fun h => (orderOneWilsonGraph f left anti).g.field h != .eikonal) = [y] →
      vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((orderOneWilsonGraph f left anti).relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
    intro v x y hk hx hy
    have hx' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hx
    have hy' := filter_relabel_single (σV := σV) (σH := σH) (fun g => g != .eikonal) v hy
    refine (vertexColorFactor_op t' _ ((relabel_kind ..).trans hk)
      (by unfold findField; exact congrArg (fun l => l[0]?) hx') hy').trans (Eq.trans ?_
      (vertexColorFactor_op t σ hk (by unfold findField; exact congrArg (fun l => l[0]?) hx)
        hy).symm)
    have h1 := (col3_relabel (σV := σV) (σH := σH) σ x).1
    have h2 := (col3_relabel (σV := σV) (σH := σH) σ y).1
    exact if_congr (Iff.of_eq (congrArg₂ (· = ·) h1 h2)) rfl rfl
  have hvert : ∀ v : Fin 4, vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((orderOneWilsonGraph f left anti).relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
    intro v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl
    · have h0 : ∀ (G : CutGraph nf) (t : Term G) (τ : Assign G) (w : Fin G.g.nV),
          G.g.kind w = .target → vertexColorFactor t τ w = 1 := by
        intro G t τ w hw
        unfold vertexColorFactor
        simp only [hw, ite_true]
      exact (h0 _ t' _ _ (relabel_kind ..)).trans (h0 _ t σ _ rfl).symm
    · exact hop 1 4 3 (by cases anti <;> rfl) e1 (by cases anti <;> rfl)
    · exact hop 2 6 5 (by cases anti <;> rfl) e2 (by cases anti <;> rfl)
    · obtain ⟨h78, h9⟩ := emission_slots_relabel (σV := σV) (σH := σH) f left anti
      have hne : eikNear (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH (7 : Fin 10)) ≠
          eikNear (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH (8 : Fin 10)) := by
        obtain ⟨n7, n8, -, -⟩ := eikNear_wilson f left anti
        intro h
        have h' := ((eikNear_wilson_relabel f left anti 7).symm.trans h).trans
          (eikNear_wilson_relabel f left anti 8)
        rw [n7, n8] at h'
        cases left <;> simp at h'
      have hR : vertexColorFactor t σ (3 : Fin 4) =
          eikonalVertexColor σ (7 : Fin 10) (8 : Fin 10) (9 : Fin 10) :=
        vertexColorFactor_emission t σ rfl
          (by unfold findField; exact congrArg (fun l => l[0]?) e3)
          (by unfold findField; exact congrArg (fun l => l[1]?) e3) (by cases anti <;> rfl)
      refine Eq.trans ?_ ((eikonalVertexColor_wilson_relabel (σV := σV) (σH := σH)
        f left anti σ).trans hR.symm)
      rcases h78 with ⟨a, b⟩ | ⟨a, b⟩
      · exact vertexColorFactor_emission t' _ (relabel_kind ..) a b h9
      · exact (vertexColorFactor_emission t' _ (relabel_kind ..) a b h9).trans
          (eikonalVertexColor_swap _ _ _ _ hne)
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix hpair]
  congr 1
  exact (Fintype.prod_equiv σV _ _ fun v => (hvert v).symm).symm

/-- **[P4.h8.r2.d1]** Half-edge whose plus component enters the uncut Wilson propagator [GE.E32d] of
[P4.h8.d2]: the gluon's end at the emission on the left, at the target on the right. -/
def wilsonPropEnd (left : Bool) : Fin 10 := if left then 9 else 2

/-- **[P4.h8.r2.h25]** Near half-edge of the uncut Wilson segment of [P4.h8.d2]. -/
def wilsonNear (left : Bool) : Fin 10 := if left then 4 else 6

/-- **[P4.h8.r2.h26]** The order-one three-leg target test [GE.E32] holds on every labelling. -/
theorem pdfGluonLegTarget_wilson_relabel :
    pdfGluonLegTarget (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σV (0 : Fin 4)) = true ∧
      pdfGluonLegTarget (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4) = true := by
  have h0 : pdfGluonLegTarget (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4) = true := by
    cases anti <;> rfl
  exact ⟨(pdfGluonLegTarget_relabel (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4)).trans h0, h0⟩

/-- **[P4.h8.r2.h27]** The plus momentum [GE.E32d] at both ends of the uncut segment of a labelling of
[P4.h8.d2]. -/
theorem eikPropagatorPlus_wilson_relabel
    (t : Term ((orderOneWilsonGraph f left anti).relabel σV σH))
    (H : HardSplit ((orderOneWilsonGraph f left anti).relabel σV σH)) (h : Fin 10)
    (hh : h = wilsonNear left ∨ h = (orderOneWilsonGraph f left anti).g.pair (wilsonNear left)) :
    eikPropagatorPlus t H (σH h) = (t.propMom (σH (wilsonPropEnd left)) H.loops).plus := by
  obtain ⟨n7, n8, n4, n6⟩ := eikNear_wilson f left anti
  have t1 := (pdfGluonLegTarget_wilson_relabel (σV := σV) (σH := σH) f left anti).1
  have hnear : (if eikNear (Γ := orderOneWilsonGraph f left anti) h then h
      else (orderOneWilsonGraph f left anti).g.pair h) = wilsonNear left := by
    rcases hh with rfl | rfl
    · cases left <;> simp only [wilsonNear, n4, n6, Bool.false_eq_true, ite_true, ite_false]
    · cases left
      · change (if eikNear (Γ := orderOneWilsonGraph f false anti) (8 : Fin 10) then _ else _) = _
        rw [n8]; rfl
      · change (if eikNear (Γ := orderOneWilsonGraph f true anti) (7 : Fin 10) then _ else _) = _
        rw [n7]; rfl
  have hnear' : eikNearEnd (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH h) =
      σH (wilsonNear left) := by
    unfold eikNearEnd
    rw [eikNear_wilson_relabel, relP, ← hnear]
    exact (apply_ite σH _ _ _).symm
  have hw : IsWilsonEnd (wilsonNear left) := by
    cases left
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have hch : eikChain (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
      ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH (σH (wilsonNear left)) =
      [σH (wilsonNear left), σH (if left then (8 : Fin 10) else (7 : Fin 10))] := by
    refine (eikChain_wilson_relabel (σV := σV) (σH := σH) f left anti _ hw _).trans ?_
    refine congrArg (List.map σH) (?_ : _ = [wilsonNear left,
      (if left then (8 : Fin 10) else (7 : Fin 10))])
    cases left <;> cases anti <;> rfl
  have hv9 : ((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx
      (((orderOneWilsonGraph f left anti).relabel σV σH).g.pair (σH (9 : Fin 10))) =
        σV (0 : Fin 4) := relVP (Γ := orderOneWilsonGraph f left anti) (9 : Fin 10)
  refine (eikPropagatorPlus_of_one t H (g := σH (9 : Fin 10)) (v := σV (3 : Fin 4)) hnear' hch
    ((isCut_relabel ..).trans (by cases left <;> rfl))
    ((isCut_relabel ..).trans (by cases left <;> rfl))
    ((relVP (Γ := orderOneWilsonGraph f left anti) (wilsonNear left)).trans
      (congrArg σV (by cases left <;> rfl)))
    (relK (Γ := orderOneWilsonGraph f left anti) (3 : Fin 4))
    (emission_slots_relabel (σV := σV) (σH := σH) f left anti).2
    ((congrArg _ hv9).trans (relK (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4)))
    ((congrArg _ hv9).trans t1)).trans ?_
  have hsd : ((orderOneWilsonGraph f left anti).relabel σV σH).side
      (((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx (σH (9 : Fin 10))) = left :=
    (side_vtx_relabel ..).trans (by cases left <;> rfl)
  rw [hsd]
  have hp9 : ((orderOneWilsonGraph f left anti).relabel σV σH).g.pair (σH (9 : Fin 10)) =
      σH (2 : Fin 10) := relP (Γ := orderOneWilsonGraph f left anti) (9 : Fin 10)
  cases left
  · exact congrArg (fun e => (t.propMom e H.loops).plus) hp9
  · rfl

/-- **[P4.h8.r2.h28]** The eikonal lines [GE.E32d] of a labelling of [P4.h8.d2]: the single uncut
propagator. -/
theorem eikLinesD_wilson_relabel (t : Term ((orderOneWilsonGraph f left anti).relabel σV σH))
    (H : HardSplit ((orderOneWilsonGraph f left anti).relabel σV σH)) (η : ℝ) :
    eikLinesD t H η =
      Model.SM.eikonalProp left (t.propMom (σH (wilsonPropEnd left)) H.loops).plus η := by
  have hp : ∀ e : Fin 10,
      e = wilsonNear left ∨ e = (orderOneWilsonGraph f left anti).g.pair (wilsonNear left) →
      Model.SM.eikonalProp (((orderOneWilsonGraph f left anti).relabel σV σH).side
          (((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx (σH e)))
          (eikPropagatorPlus t H (σH e)) η =
        Model.SM.eikonalProp left (t.propMom (σH (wilsonPropEnd left)) H.loops).plus η := by
    intro e he
    have hs : ((orderOneWilsonGraph f left anti).relabel σV σH).side
        (((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx (σH e)) = left := by
      refine (side_vtx_relabel ..).trans ?_
      rcases he with rfl | rfl <;> cases left <;> rfl
    rw [hs, eikPropagatorPlus_wilson_relabel f left anti t H e he]
  have hab : wilsonNear left ≠ (orderOneWilsonGraph f left anti).g.pair (wilsonNear left) := by
    cases left
    · exact (show (6 : Fin 10) ≠ 8 by decide)
    · exact (show (4 : Fin 10) ≠ 7 by decide)
  refine eikLinesD_of_single t H η (a := σH (wilsonNear left))
    (b := σH ((orderOneWilsonGraph f left anti).g.pair (wilsonNear left))) (σH.injective.ne hab)
    (relP _) ((relP _).trans (congrArg σH ((orderOneWilsonGraph f left anti).g.pair_invol _)))
    ((relF _).trans (by cases left <;> cases anti <;> rfl))
    ((relF _).trans (by cases left <;> cases anti <;> rfl))
    ((isCut_relabel ..).trans (by cases left <;> rfl))
    ((isCut_relabel ..).trans (by cases left <;> rfl)) ?_
    (hp _ (Or.inl rfl)) (hp _ (Or.inr rfl))
  · intro y hy
    obtain ⟨e, rfl⟩ := σH.surjective y
    have hf : (orderOneWilsonGraph f left anti).g.field e = .eikonal := (relF e).symm.trans hy
    have hcl : e = wilsonNear left ∨
        e = (orderOneWilsonGraph f left anti).g.pair (wilsonNear left) ∨
        Canon.isCut (orderOneWilsonGraph f left anti) e = true := by
      revert hf
      cases left <;> cases anti <;> fin_cases e <;>
        simp (config := {decide := true}) [wilsonNear, FieldKind.dual, Canon.isCut]
    rcases hcl with h | h | h
    · exact Or.inl (congrArg σH h)
    · exact Or.inr (Or.inl (congrArg σH h))
    · exact Or.inr (Or.inr ((isCut_relabel ..).trans h))

/-- **[P4.h8.r2.d2]** Quark half-edges of the two pieces of the chain [GE.E32] of [P4.h8.d2]: from
the target to the operator it reaches, and from the other operator back. -/
def wilsonChainEnds (anti : Bool) : Fin 10 × Fin 10 := if anti then (1, 3) else (0, 5)

set_option maxHeartbeats 1600000 in
-- The twelve incidence facts of the concrete graph are elaborated against the abstract statement.
/-- **[P4.h8.r2.h29]** The chain [GE.E32] of a labelling of [P4.h8.d2]. -/
theorem pdfChain_wilson_relabel (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (t : Term ((orderOneWilsonGraph f left anti).relabel σV σH)) (ht : t.kin = k)
    (hp : t.pairProj = []) :
    pdfChain t = some ([σH (wilsonChainEnds anti).1], [σH (wilsonChainEnds anti).2], 1) := by
  have hu : ∀ v f', ((hList (orderOneWilsonGraph f left anti) v).filter
      fun h => (orderOneWilsonGraph f left anti).g.field h = .quark f').length ≤ 1 := by
    intro v f'
    cases anti <;> fin_cases v <;> by_cases hf : f = f' <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, hf]
  have hw : ∀ e : Fin 10, walkQuark (Γ := orderOneWilsonGraph f left anti)
      (orderOneWilsonGraph f left anti).g.nH e = [] →
      walkQuark (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
        ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH (σH e) = [] := fun e he =>
    (walkQuark_unrelabel hu _ e).trans (congrArg (List.map σH) he)
  have hq : ∀ (v : Fin 4) (x : Fin 10),
      (hList (orderOneWilsonGraph f left anti) v).filter (fun h =>
        match (orderOneWilsonGraph f left anti).g.field h with | .quark _ => true | _ => false) =
          [x] →
      (hList ((orderOneWilsonGraph f left anti).relabel σV σH) (σV v)).filter (fun h =>
        match ((orderOneWilsonGraph f left anti).relabel σV σH).g.field h with
        | .quark _ => true | _ => false) = [σH x] := fun v x hl =>
    filter_relabel_single (σV := σV) (σH := σH)
      (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl
  have hvp : ∀ e : Fin 10, ((orderOneWilsonGraph f left anti).relabel σV σH).g.vtx
      (((orderOneWilsonGraph f left anti).relabel σV σH).g.pair (σH e)) =
      σV ((orderOneWilsonGraph f left anti).g.vtx ((orderOneWilsonGraph f left anti).g.pair e)) :=
    fun e => relVP (Γ := orderOneWilsonGraph f left anti) (σV := σV) (σH := σH) e
  refine pdfChain_of_direct t (a := if anti then Parton.antiquark f else Parton.quark f) (ξ := ξ)
    (vT := σV (0 : Fin 4)) (vA := σV (if anti then (2 : Fin 4) else (1 : Fin 4)))
    (vB := σV (if anti then (1 : Fin 4) else (2 : Fin 4))) (by rw [ht]; exact hk)
    (by cases anti <;> simp) hp ?_
    (pdfGluonLegTarget_wilson_relabel (σV := σV) (σH := σH) f left anti).1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · intro y
    obtain ⟨v, rfl⟩ := σV.surjective y
    refine Iff.trans (Iff.of_eq (congrArg (· = VertexKind.target) (relK v))) ?_
    refine Iff.trans ?_ σV.injective.eq_iff.symm
    fin_cases v <;> simp
  · intro y
    obtain ⟨v, rfl⟩ := σV.surjective y
    refine Iff.trans (Iff.of_eq (congrArg (· = true) (isPdfOp_relabel v))) ?_
    refine Iff.trans ?_ (or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm)
    cases anti <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  · refine σV.injective.ne ?_
    cases anti
    · exact (show (1 : Fin 4) ≠ 2 by decide)
    · exact (show (2 : Fin 4) ≠ 1 by decide)
  · exact (relK _).trans (by cases anti <;> rfl)
  · exact (relK _).trans (by cases anti <;> rfl)
  · exact hq 0 _ (by cases anti <;> rfl)
  · exact hq _ _ (by cases anti <;> rfl)
  · exact hw _ (by cases anti <;> rfl)
  · exact hw _ (by cases anti <;> rfl)
  · exact (hvp _).trans (congrArg σV (by cases anti <;> rfl))
  · exact (hvp _).trans (congrArg σV (by cases anti <;> rfl))
  · intro y
    obtain ⟨v, rfl⟩ := σV.surjective y
    have h : (orderOneWilsonGraph f left anti).g.kind v = .target ∨
        isPdfOp (Γ := orderOneWilsonGraph f left anti) v = true ∨
        (orderOneWilsonGraph f left anti).g.kind v = .eikonalG := by
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases h with h | h | h
    · exact Or.inl ((relK v).trans h)
    · exact Or.inr (Or.inl ((isPdfOp_relabel v).trans h))
    · exact Or.inr (Or.inr ((relK v).trans h))

/-- **[P4.h8.r2.h42]** The only gluon of [P4.h8.d2] joins the target to the emission. -/
theorem oneTargetGluon_wilson :
    OneTargetGluon (orderOneWilsonGraph f left anti) (2 : Fin 10) (9 : Fin 10) where
  pair_T := rfl
  pair_H := rfl
  ne := (show (2 : Fin 10) ≠ 9 by decide)
  gluon h := by cases anti <;> fin_cases h <;> simp [FieldKind.dual]
  target := rfl
  off_target := by simp

/-- **[P4.h8.r2.h43]** The only Wilson emission of a labelling of [P4.h8.d2]. -/
theorem emission_filter_relabel :
    (List.finRange ((orderOneWilsonGraph f left anti).relabel σV σH).g.nV).filter
      (fun v => ((orderOneWilsonGraph f left anti).relabel σV σH).g.kind v == .eikonalG) =
        [σV (3 : Fin 4)] := by
  refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
  · exact congrArg (fun κ : VertexKind nf => κ == .eikonalG)
      (relabel_kind (Γ := orderOneWilsonGraph f left anti) (σV := σV) (σH := σH) (3 : Fin 4))
  · intro y _ hy
    obtain ⟨v, rfl⟩ := σV.surjective y
    have h := (congrArg (fun κ : VertexKind nf => κ == .eikonalG)
      (relabel_kind (Γ := orderOneWilsonGraph f left anti) (σV := σV) (σH := σH) v)).symm.trans hy
    refine congrArg σV ?_
    revert h
    fin_cases v <;> simp

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.r2.h31]** The pre-integrand [GE.E26a] of a labelling of [P4.h8.d2] in terms of the
representative's labels. -/
theorem pdfPreIntegrandD_wilson_relabel_eq (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (R : MomentumRouting ((orderOneWilsonGraph f left anti).relabel σV σH))
    (L : FullLoop (orderOneWilsonGraph f left anti)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 10 : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) *
        Model.SM.eikonalProp left (lineMomentum R k.q (σH (wilsonPropEnd left)) L).plus η *
        ∑ σ ∈ Finset.univ.filter
            (fun σ : Assign ((orderOneWilsonGraph f left anti).relabel σV σH) => tgtSpinOnly σ),
          colorFactorD (Term.base k R) σ *
            targetFactor (Term.base k R) σ L (σV (0 : Fin 4)) *
            wilsonChainMat (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) ⟨0, L, 0, true⟩ d left
              (spin4 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field (σH (2 : Fin 10)))
                (σ (σH (2 : Fin 10))).1) (fmul (matLine 1) (fmul fone (matLine 1)))
              (fmul (matLine 1) (fmul fone (matLine 1)))
              (spin4 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field
                  (((orderOneWilsonGraph f left anti).relabel σV σH).g.pair
                    (σH (wilsonChainEnds anti).2)))
                (σ (((orderOneWilsonGraph f left anti).relabel σV σH).g.pair
                  (σH (wilsonChainEnds anti).2))).1)
              (spin4 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field
                  (σH (wilsonChainEnds anti).1)) (σ (σH (wilsonChainEnds anti).1)).1) := by
  let G := (orderOneWilsonGraph f left anti).relabel σV σH
  have hft : (Term.base k R).factorTerm = Term.base k R := by
    unfold Term.factorTerm; simp [Term.base]
  have hc := pdfChain_wilson_relabel (σV := σV) (σH := σH) f left anti k hk (Term.base k R) rfl rfl
  have ht : ((List.finRange G.g.nV).find? fun v => G.g.kind v == .target) = some (σV (0 : Fin 4)) :=
    findTarget_relabel (Γ := orderOneWilsonGraph f left anti) (vT := (0 : Fin 4))
      (fun v => by fin_cases v <;> simp)
  have h3 := (pdfGluonLegTarget_wilson_relabel (σV := σV) (σH := σH) f left anti).1
  have hql : ∀ e : Fin 10, e = (wilsonChainEnds anti).1 ∨ e = (wilsonChainEnds anti).2 →
      quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η (σH e) =
        fmul (matLine 1) (fmul fone (matLine 1)) := by
    intro e he
    unfold quarkLineD
    have htg : (G.g.kind (G.g.vtx (σH e)) == .target ||
        G.g.kind (G.g.vtx (G.g.pair (σH e))) == .target) = true := by
      erw [relabel_vtx, relabel_kind, relabel_pair, relabel_vtx, relabel_kind]
      rcases he with rfl | rfl <;> cases anti <;> rfl
    simp only
    rw [ite_eq_left htg]
    rfl
  have hpm : (Term.base k R).propMom (σH (wilsonPropEnd left)) L =
      lineMomentum R k.q (σH (wilsonPropEnd left)) L :=
    congrArg (lineMomentum R k.q (σH (wilsonPropEnd left))) (MomSub.id_apply ..)
  unfold preIntegrandD
  rw [ite_eq_left (by simp [Term.base, hk])]
  unfold pdfPreIntegrandD
  rw [hc, ht]
  simp only [List.head?_cons, List.getLast?_singleton, hft, h3, ite_true]
  erw [eikLinesD_wilson_relabel, hpm]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => congrArg₂ (· * ·) rfl ?_)
  refine congrFun (congrFun ?_ _) _
  refine (pdfTargetMatD_of_one (Term.base k R) ⟨0, L, 0, true⟩ η d
    ((oneTargetGluon_wilson f left anti).relabel σV σH)
    (emission_filter_relabel (σV := σV) (σH := σH) f left anti)
    (emission_slots_relabel (σV := σV) (σH := σH) f left anti).2 _ _ _).trans ?_
  have hsd : ((orderOneWilsonGraph f left anti).relabel σV σH).side (σV (3 : Fin 4)) = left :=
    (relabel_side ..).trans (by cases left <;> rfl)
  rw [hsd]
  exact congrArg₂ (wilsonChainMat _ d left _) (hql _ (Or.inl rfl)) (hql _ (Or.inr rfl))

/-- **[P4.h8.r2.h32]** No labelling of [P4.h8.d2] has a closed fermion loop. -/
theorem closedFermionLoops_wilson_relabel :
    closedFermionLoops (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) = 0 := by
  have hslots : ∀ v f', ((hList (orderOneWilsonGraph f left anti) v).filter
      fun h => (orderOneWilsonGraph f left anti).g.field h = .quark f').length ≤ 1 := by
    intro v f'
    cases anti <;> fin_cases v <;> by_cases hf : f = f' <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, hf]
  have hacyclic : ∀ h : Fin (orderOneWilsonGraph f left anti).g.nH,
      h ∉ walkQuark (orderOneWilsonGraph f left anti).g.nH h := by
    cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hzero (G : CutGraph nf) (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h) :
      closedFermionLoops (Γ := G) = 0 := by
    unfold closedFermionLoops
    rw [filter_eq_nil_of_none]
    · rfl
    · intro h _
      simp [ha h]
  refine hzero _ fun h => ?_
  obtain ⟨a, rfl⟩ := σH.surjective h
  erw [walkQuark_unrelabel hslots]
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact hacyclic a (σH.injective he ▸ hb)

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.r2.h4] Pre-integrand of the Wilson graph along a relabelling**, at equal loop
momenta and the pulled-back routing: both sides are [P4.h8.r2.h31]. -/
theorem preIntegrandD_wilson_relabel (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (R : MomentumRouting ((orderOneWilsonGraph f left anti).relabel σV σH))
    (L : FullLoop (orderOneWilsonGraph f left anti)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  have h0 := pdfPreIntegrandD_wilson_relabel_eq (σV := Equiv.refl _) (σH := Equiv.refl _)
    f left anti k hk R.unrelabel L η d
  refine (pdfPreIntegrandD_wilson_relabel_eq f left anti k hk R L η d).trans (Eq.trans ?_ h0.symm)
  rw [closedFermionLoops_wilson_relabel f left anti, closedFermionLoops_wilson_relabel f left anti,
    sum_assign_unrelabel]
  have key : ∀ (σ : Assign (orderOneWilsonGraph f left anti)) (h x : Fin 10), x = h →
      spin4 ((orderOneWilsonGraph f left anti).g.field x) (σ x).1 =
        spin4 ((orderOneWilsonGraph f left anti).g.field h) (σ h).1 := by
    rintro σ h _ rfl
    rfl
  have hl : (hList (orderOneWilsonGraph f left anti) (0 : Fin 4)).length = 3 := by
    simp (config := {decide := true}) [hList, List.finRange_succ]
  have hkey : ∀ a ∈ hList (orderOneWilsonGraph f left anti) (0 : Fin 4),
      ∀ b ∈ hList (orderOneWilsonGraph f left anti) (0 : Fin 4),
      targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) a =
        targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) b → a = b := by
    have hmem : ∀ a ∈ hList (orderOneWilsonGraph f left anti) (0 : Fin 4),
        a = (0 : Fin 10) ∨ a = (1 : Fin 10) ∨ a = (2 : Fin 10) := by
      intro a ha
      have hva : (orderOneWilsonGraph f left anti).g.vtx a = (0 : Fin 4) := by simpa [hList] using ha
      revert hva
      clear ha
      fin_cases a <;> simp
    have k0 : targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) (0 : Fin 10) =
        if anti then 0 + (nf + f.val) else 0 + f.val := by cases left <;> cases anti <;> rfl
    have k1 : targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) (1 : Fin 10) =
        2 * nf + 4 + if anti then f.val else nf + f.val := by cases left <;> cases anti <;> rfl
    have k2 : targetLegOrderKey (Γ := orderOneWilsonGraph f left anti) (2 : Fin 10) =
        (if left then 0 else 2 * nf + 4) + 2 * nf := by cases left <;> cases anti <;> rfl
    have hf2 := f.isLt
    intro a ha b hb hab
    rcases hmem a ha with rfl | rfl | rfl <;> rcases hmem b hb with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso
         simp only [k0, k1, k2] at hab
         cases left <;> cases anti <;>
           simp only [ite_true, ite_false, Bool.false_eq_true] at hab <;> omega)
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact colorFactorD_wilson_relabel f left anti (Term.base k R.unrelabel) (Term.base k R) σ
  · exact targetFactor_relabel_three (Term.base k R.unrelabel) (Term.base k R) rfl
      (fun h L => by simp only [Term.vertexMom, Term.base]; rfl) rfl rfl σ L (0 : Fin 4) hl hkey
  · have s2 := key σ 2 _ (σH.symm_apply_apply (2 : Fin 10))
    have sA := key σ (wilsonChainEnds anti).1 _ (σH.symm_apply_apply (wilsonChainEnds anti).1)
    have sB := key σ ((orderOneWilsonGraph f left anti).g.pair (wilsonChainEnds anti).2) _
      (σH.symm_apply_apply ((orderOneWilsonGraph f left anti).g.pair (wilsonChainEnds anti).2))
    have hpr : ((orderOneWilsonGraph f left anti).relabel σV σH).g.pair
        (σH (wilsonChainEnds anti).2) =
        σH ((orderOneWilsonGraph f left anti).g.pair (wilsonChainEnds anti).2) := relabel_pair ..
    rw [hpr]
    unfold wilsonChainMat
    erw [s2, sA, sB]
    rfl

end OrderOne

end DISFact
