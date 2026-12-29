import DISFact.Assembly.WilsonTwoGluons
import DISFact.Assembly.OrderOneRelabelWilson

/-!
# [P4.h12.b] Relabelling of the PDF graph with two gluons on the Wilson line

The Wilson-line functions (walk, near end, emissions,
propagators, generators) transport for every graph in which each operator has one Wilson slot and each emission two ([P4.h12.b.u.d1]).
Model: [P4.h8.r2.h4].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne CutGraph

variable {nf : ℕ}

/-- **[P4.h12.b.u.d1]** Wilson lines of a PDF graph: slots, near ends and sides. -/
structure WilsonData (Γ : CutGraph nf) : Prop where
  /-- both ends of a Wilson segment are eikonal -/
  pairE : ∀ e, Γ.g.field e = .eikonal → Γ.g.field (Γ.g.pair e) = .eikonal
  /-- no fixed points -/
  fix : ∀ e, Γ.g.pair e ≠ e
  /-- slots of an emission -/
  emission : ∀ w, Γ.g.kind w = .eikonalG → ∃ x y g, x ≠ y ∧
    (hList Γ w).filter (fun h => decide (Γ.g.field h = .eikonal)) = [x, y] ∧
    (hList Γ w).filter (fun h => decide (Γ.g.field h = .gluon)) = [g] ∧ eikNear (Γ := Γ) x ≠ eikNear (Γ := Γ) y
  /-- slots of an operator -/
  op : ∀ v, isPdfOp (Γ := Γ) v = true → ∃ e p a, Γ.g.field e = .eikonal ∧ Γ.g.kind v = .pdfOp a ∧
    (hList Γ v).filter (fun h => decide (Γ.g.field h = .eikonal)) = [e] ∧
    (hList Γ v).filter (fun h => Γ.g.field h != .eikonal) = [p]
  /-- an uncut segment has one near end, and both ends on one side -/
  uncut : ∀ e, Γ.g.field e = .eikonal → Canon.isCut Γ e = false →
    eikNear (Γ := Γ) e ≠ eikNear (Γ := Γ) (Γ.g.pair e) ∧ Γ.side (Γ.g.vtx (Γ.g.pair e)) = Γ.side (Γ.g.vtx e)
  /-- the cut test does not depend on the end -/
  cutSym : ∀ e, Canon.isCut Γ (Γ.g.pair e) = Canon.isCut Γ e

section Wilson

variable {Γ : CutGraph nf} (W : WilsonData Γ) {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

include W

/-- **[P4.h12.b.u.h1]** The Wilson step transports, and stays on eikonal half-edges. -/
theorem WilsonData.eikNext (e : Fin Γ.g.nH) (he : Γ.g.field e = .eikonal) :
    GE.eikNext (Γ := Γ.relabel σV σH) (σH e) = (GE.eikNext (Γ := Γ) e).map σH ∧
      ∀ e', GE.eikNext (Γ := Γ) e = some e' → Γ.g.field e' = .eikonal := by
  have hw : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH e)) = σV (Γ.g.vtx (Γ.g.pair e)) := relVP e
  by_cases hk : Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) = .eikonalG
  · obtain ⟨x, y, g, hxy, hs, -, -⟩ := W.emission _ hk
    have hR := filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) _ hs
    have hk' : (Γ.relabel σV σH).g.kind (σV (Γ.g.vtx (Γ.g.pair e))) = .eikonalG := (relK _).trans hk
    have f0 : findField Γ (Γ.g.vtx (Γ.g.pair e)) .eikonal 0 = some x := by unfold findField; rw [hs]; rfl
    have f1 : findField Γ (Γ.g.vtx (Γ.g.pair e)) .eikonal 1 = some y := by unfold findField; rw [hs]; rfl
    have hmem : ∀ z, z ∈ [x, y] → Γ.g.field z = .eikonal := fun z hz => by
      rw [← hs] at hz
      simpa using (List.mem_filter.1 hz).2
    have hpe : Γ.g.pair e = x ∨ Γ.g.pair e = y := by
      have : Γ.g.pair e ∈ (hList Γ (Γ.g.vtx (Γ.g.pair e))).filter (fun h => decide (Γ.g.field h = .eikonal)) :=
        List.mem_filter.2 ⟨by simp [hList], by simp [W.pairE e he]⟩
      rw [hs] at this
      simpa using this
    have h1 := eikNext_of_slots (Γ := Γ) rfl hk f0 f1
    have hp : (Γ.relabel σV σH).g.pair (σH e) = σH (Γ.g.pair e) := relP e
    have hne := σH.injective.ne hxy
    refine ⟨?_, fun e' h => ?_⟩
    · have hF : (findField (Γ.relabel σV σH) (σV (Γ.g.vtx (Γ.g.pair e))) .eikonal 0 = some (σH x) ∧
          findField (Γ.relabel σV σH) (σV (Γ.g.vtx (Γ.g.pair e))) .eikonal 1 = some (σH y)) ∨
          (findField (Γ.relabel σV σH) (σV (Γ.g.vtx (Γ.g.pair e))) .eikonal 0 = some (σH y) ∧
          findField (Γ.relabel σV σH) (σV (Γ.g.vtx (Γ.g.pair e))) .eikonal 1 = some (σH x)) := by
        unfold findField
        rcases hR with hR | hR
        · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
        · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
      rcases hF with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · refine (eikNext_of_slots (Γ := Γ.relabel σV σH) hw hk' g0 g1).trans ?_
        rw [h1, hp]
        rcases hpe with h | h <;> rw [h]
        · exact (ite_eq_left rfl).trans (show some (σH y) = Option.map σH (if x = x then some y else some x) by simp)
        · exact (ite_eq_right hne).trans (show some (σH x) = Option.map σH (if x = y then some y else some x) by simp [hxy])
      · refine (eikNext_of_slots (Γ := Γ.relabel σV σH) hw hk' g0 g1).trans ?_
        rw [h1, hp]
        rcases hpe with h | h <;> rw [h]
        · exact (ite_eq_right hne.symm).trans (show some (σH y) = Option.map σH (if x = x then some y else some x) by simp)
        · exact (ite_eq_left rfl).trans (show some (σH x) = Option.map σH (if x = y then some y else some x) by simp [hxy])
    · rw [h1] at h
      split_ifs at h <;> cases h
      · exact hmem _ (by simp)
      · exact hmem _ (by simp)
  · have h1 : GE.eikNext (Γ := Γ) e = none := eikNext_none_of rfl hk
    refine ⟨?_, fun e' h => by rw [h1] at h; cases h⟩
    rw [h1]
    exact eikNext_none_of (Γ := Γ.relabel σV σH) hw fun h => hk ((relK _).symm.trans h)

/-- **[P4.h12.b.u.h2]** Walks along the Wilson line transport. -/
theorem WilsonData.eikChain (e : Fin Γ.g.nH) (he : Γ.g.field e = .eikonal) (n : ℕ) :
    GE.eikChain (Γ := Γ.relabel σV σH) n (σH e) = (GE.eikChain (Γ := Γ) n e).map σH :=
  eikChain_relabel (fun e => Γ.g.field e = .eikonal) (fun e h => (W.eikNext e h).1)
    (fun e e' h => (W.eikNext (σV := σV) (σH := σH) e h).2 e') n e he

/-- **[P4.h12.b.u.h2a]** The walk stays on eikonal half-edges. -/
theorem WilsonData.chain_mem (n : ℕ) (e : Fin Γ.g.nH) (he : Γ.g.field e = .eikonal) :
    ∀ x ∈ GE.eikChain (Γ := Γ) n e, Γ.g.field x = .eikonal := by
  induction n generalizing e with
  | zero => intro x hx; simp [GE.eikChain] at hx
  | succ n ih =>
    intro x hx
    simp only [GE.eikChain, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact he
    · split_ifs at hx with h
      · simp at hx
      · cases hn : GE.eikNext (Γ := Γ) e with
        | none => rw [hn] at hx; simp at hx
        | some e' =>
          rw [hn] at hx
          exact ih e' ((W.eikNext (σV := Equiv.refl _) (σH := Equiv.refl _) e he).2 e' hn) x hx

/-- **[P4.h12.b.u.h3]** First Wilson slot at an operator. -/
theorem WilsonData.findField_op (v : Fin Γ.g.nV) (hv : isPdfOp (Γ := Γ) v = true) :
    ∃ e, Γ.g.field e = .eikonal ∧ findField Γ v .eikonal 0 = some e ∧
      findField (Γ.relabel σV σH) (σV v) .eikonal 0 = some (σH e) := by
  obtain ⟨e, p, a, he, -, hl, -⟩ := W.op v hv
  refine ⟨e, he, by unfold findField; rw [hl]; rfl, ?_⟩
  have h := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hl
  unfold findField
  exact congrArg (fun l => l[0]?) h

/-- **[P4.h12.b.u.h4]** The near-end test transports. -/
theorem WilsonData.eikNear (h : Fin Γ.g.nH) :
    GE.eikNear (Γ := Γ.relabel σV σH) (σH h) = GE.eikNear (Γ := Γ) h := by
  unfold GE.eikNear
  refine any_vertices_relabel _ _ fun v => ?_
  rw [isPdfOp_relabel]
  cases hv : isPdfOp (Γ := Γ) v with
  | false => rfl
  | true =>
    obtain ⟨e, he, h1, h2⟩ := W.findField_op (σV := σV) (σH := σH) v hv
    simp only [Bool.true_and]
    erw [h2, h1]
    dsimp only
    erw [W.eikChain e he]
    exact contains_map_relabel _ _

/-- **[P4.h12.b.u.h5]** The Wilson generator transports. -/
theorem WilsonData.eikonalVertexColor (σ : Assign Γ) (e₁ e₂ g : Fin Γ.g.nH) :
    GE.eikonalVertexColor (Γ := Γ.relabel σV σH) (fun e => σ (σH.symm e)) (σH e₁) (σH e₂) (σH g) =
      GE.eikonalVertexColor (Γ := Γ) σ e₁ e₂ g := by
  have hslot : ∀ x v, isPdfOp (Γ := Γ) v = true →
      ((findField (Γ.relabel σV σH) (σV v) .eikonal 0).any
        fun e => (GE.eikChain (Γ := Γ.relabel σV σH) (Γ.relabel σV σH).g.nH e).contains (σH x)) =
      ((findField Γ v .eikonal 0).any fun e => (GE.eikChain (Γ := Γ) Γ.g.nH e).contains x) := by
    intro x v hv
    obtain ⟨e, he, h1, h2⟩ := W.findField_op (σV := σV) (σH := σH) v hv
    refine (congrArg (Option.any fun e => (GE.eikChain (Γ := Γ.relabel σV σH) (Γ.relabel σV σH).g.nH e).contains (σH x)) h2).trans
      (Eq.trans ?_ (congrArg (Option.any fun e => (GE.eikChain (Γ := Γ) Γ.g.nH e).contains x) h1).symm)
    exact (congrArg (fun l => List.contains l (σH x)) (W.eikChain (σV := σV) (σH := σH) e he _)).trans
      (contains_map_relabel (σV := σV) _ _)
  have hq : ∀ v, ((hList (Γ.relabel σV σH) (σV v)).any fun h =>
        match (Γ.relabel σV σH).g.field h with | .quark _ => true | _ => false) =
      ((hList Γ v).any fun h => match Γ.g.field h with | .quark _ => true | _ => false) := by
    intro v
    refine ((hList_relabel_perm Γ σV σH v).any_eq).trans ?_
    erw [List.any_map]
    refine List.any_congr rfl fun h => ?_
    exact congrArg (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) (relF h)
  have hto : ∀ x, wTowards (Γ.relabel σV σH) (σH x) = wTowards Γ x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    have hq' := hq v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : Γ.g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | gluon => rfl
      | quark g => exact congrArg₂ (· && ·) hq' (hs rfl)
      | antiquark g => exact congrArg₂ (· && ·) hq' (hs rfl)
    | _ => rfl
  have han : ∀ x, wAnti (Γ.relabel σV σH) (σH x) = wAnti Γ x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : Γ.g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | antiquark g => exact hs rfl
      | _ => rfl
    | _ => rfl
  have hw : ∀ x y, wColor (Γ := Γ.relabel σV σH) (fun e => σ (σH.symm e)) (σH x) (σH y) (σH g) = wColor (Γ := Γ) σ x y g := by
    intro x y
    unfold wColor
    rw [hto x, han x]
    erw [(col3_relabel (σV := σV) (σH := σH) σ x).1, (col3_relabel (σV := σV) (σH := σH) σ y).1,
      (col3_relabel (σV := σV) (σH := σH) σ g).2]
  have hite : ∀ (b b' : Bool) (x y x' y' : ℂ), b = b' → x = x' → y = y' →
      (if b = true then x else y) = if b' = true then x' else y' := by
    rintro b _ x y _ _ rfl rfl rfl
    rfl
  exact (eikonalVertexColor_eq_wColor _ _ _ _).trans ((hite _ _ _ _ _ _ (W.eikNear (σV := σV) (σH := σH) e₁) (hw e₁ e₂)
    (hw e₂ e₁)).trans (eikonalVertexColor_eq_wColor _ _ _ _).symm)

/-- **[P4.h12.b.u.h6]** The colour factor of an emission transports. -/
theorem WilsonData.color_emission (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (σ : Assign Γ) (v : Fin Γ.g.nV)
    (hk : Γ.g.kind v = .eikonalG) :
    vertexColorFactor t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) (σV v) = vertexColorFactor t σ v := by
  obtain ⟨x, y, g, hxy, hs, hg, hn⟩ := W.emission v hk
  have hR := filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hs
  have hG := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon)) v hg
  have hG' : findField (Γ.relabel σV σH) (σV v) .gluon 0 = some (σH g) := by
    unfold findField; exact congrArg (fun l => l[0]?) hG
  have h0 : vertexColorFactor t σ v = GE.eikonalVertexColor σ x y g :=
    vertexColorFactor_emission t σ hk (by unfold findField; exact congrArg (fun l => l[0]?) hs)
      (by unfold findField; exact congrArg (fun l => l[1]?) hs) (by unfold findField; exact congrArg (fun l => l[0]?) hg)
  have hn' : GE.eikNear (Γ := Γ.relabel σV σH) (σH x) ≠ GE.eikNear (Γ := Γ.relabel σV σH) (σH y) := by
    rw [W.eikNear, W.eikNear]; exact hn
  refine Eq.trans ?_ ((W.eikonalVertexColor (σV := σV) (σH := σH) σ x y g).trans h0.symm)
  rcases hR with hR | hR
  · exact vertexColorFactor_emission t' _ ((relK v).trans hk) (by unfold findField; exact congrArg (fun l => l[0]?) hR)
      (by unfold findField; exact congrArg (fun l => l[1]?) hR) hG'
  · exact (vertexColorFactor_emission t' _ ((relK v).trans hk) (by unfold findField; exact congrArg (fun l => l[0]?) hR)
      (by unfold findField; exact congrArg (fun l => l[1]?) hR) hG').trans (eikonalVertexColor_swap _ _ _ _ hn')

/-- **[P4.h12.b.u.h7]** The colour factor of an operator transports. -/
theorem WilsonData.color_op (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (σ : Assign Γ) (v : Fin Γ.g.nV)
    (hv : isPdfOp (Γ := Γ) v = true) :
    vertexColorFactor t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) (σV v) = vertexColorFactor t σ v := by
  obtain ⟨x, y, a, -, hk, hx, hy⟩ := W.op v hv
  have hx' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hx
  have hy' := filter_relabel_single (σV := σV) (σH := σH) (fun g => g != .eikonal) v hy
  refine (vertexColorFactor_op t' _ ((relK v).trans hk) (by unfold findField; exact congrArg (fun l => l[0]?) hx') hy').trans
    (Eq.trans ?_ (vertexColorFactor_op t σ hk (by unfold findField; exact congrArg (fun l => l[0]?) hx) hy).symm)
  exact if_congr (Iff.of_eq (congrArg₂ (· = ·) (col3_relabel (σV := σV) (σH := σH) σ x).1
    (col3_relabel (σV := σV) (σH := σH) σ y).1)) rfl rfl

/-- **[P4.h12.b.u.h8]** The plus momentum of a segment transports, and does not depend on the end of an uncut segment. -/
theorem WilsonData.eikPropagatorPlus (t : Term Γ) (t' : Term (Γ.relabel σV σH))
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), t'.propMom (σH h) L = t.propMom h L) (H : HardSplit (Γ.relabel σV σH))
    (e : Fin Γ.g.nH) (he : Γ.g.field e = .eikonal) :
    GE.eikPropagatorPlus t' H (σH e) = GE.eikPropagatorPlus t ⟨H.dir, H.loops, H.lsq, H.extra⟩ e := by
  have hN : eikNearEnd (Γ := Γ.relabel σV σH) (σH e) = σH (eikNearEnd (Γ := Γ) e) := by
    unfold eikNearEnd
    rw [W.eikNear, relP]
    exact (apply_ite σH _ _ _).symm
  have hNe : Γ.g.field (eikNearEnd (Γ := Γ) e) = .eikonal := by
    unfold eikNearEnd
    split_ifs
    · exact he
    · exact W.pairE e he
  have hO : eikOuterGluons (Γ := Γ.relabel σV σH) (σH e) = (eikOuterGluons (Γ := Γ) e).map σH := by
    unfold eikOuterGluons
    erw [hN, W.eikChain _ hNe, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    have hc : Canon.isCut (Γ.relabel σV σH) (σH x) = Canon.isCut Γ x := isCut_relabel ..
    have hvp : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH x)) = σV (Γ.g.vtx (Γ.g.pair x)) := relVP x
    have hkp : (Γ.relabel σV σH).g.kind (σV (Γ.g.vtx (Γ.g.pair x))) = Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) := relK _
    change (if Canon.isCut (Γ.relabel σV σH) (σH x) = true then none else
      if ((Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH x))) == .eikonalG) = true then
        findField (Γ.relabel σV σH) ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH x))) .gluon 0 else none) =
      Option.map σH (if Canon.isCut Γ x = true then none else
        if (Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) == .eikonalG) = true then findField Γ (Γ.g.vtx (Γ.g.pair x)) .gluon 0 else none)
    rw [hc, hvp, hkp]
    split_ifs with h1 h2
    · rfl
    · obtain ⟨_, _, g, -, -, hg, -⟩ := W.emission _ (by simpa using h2)
      have hG := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon)) _ hg
      have a1 : findField (Γ.relabel σV σH) (σV (Γ.g.vtx (Γ.g.pair x))) .gluon 0 = some (σH g) := by
        unfold findField; exact congrArg (fun l => l[0]?) hG
      have a2 : findField Γ (Γ.g.vtx (Γ.g.pair x)) .gluon 0 = some g := by
        unfold findField; exact congrArg (fun l => l[0]?) hg
      exact a1.trans (congrArg (Option.map σH) a2).symm
    · rfl
  have hE : eikEmissions (Γ := Γ.relabel σV σH) (σH e) = (eikEmissions (Γ := Γ) e).map σH := by
    unfold eikEmissions
    erw [hO, List.map_map, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    have hsd : (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx (σH g)) = Γ.side (Γ.g.vtx g) := side_vtx_relabel ..
    have hpg : (Γ.relabel σV σH).g.pair (σH g) = σH (Γ.g.pair g) := relP g
    change (if (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx (σH g)) = true then σH g else (Γ.relabel σV σH).g.pair (σH g)) = _
    rw [hsd, hpg]
    exact (apply_ite σH _ _ _).symm
  unfold GE.eikPropagatorPlus eikPlusAt
  rw [hE, hN]
  generalize eikEmissions (Γ := Γ) e = E
  cases E with
  | nil => exact congrArg LC.plus (hp _ _)
  | cons a l =>
    exact congrArg List.sum ((List.map_map (l := a :: l)).trans (List.map_congr_left fun g _ => congrArg LC.plus (hp g _)))

/-- **[P4.h12.b.u.h9]** The eikonal lines [GE.E32d] transport along a relabelling. -/
theorem WilsonData.eikLinesD (t : Term Γ) (t' : Term (Γ.relabel σV σH))
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), t'.propMom (σH h) L = t.propMom h L) (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) :
    GE.eikLinesD t' H η = GE.eikLinesD t ⟨H.dir, H.loops, H.lsq, H.extra⟩ η := by
  let H₀ : HardSplit Γ := ⟨H.dir, H.loops, H.lsq, H.extra⟩
  let F : Fin Γ.g.nH → ℂ := fun h => if Canon.isCut Γ h then 1 else
    Model.SM.eikonalProp (Γ.side (Γ.g.vtx h)) (GE.eikPropagatorPlus t H₀ h) η
  let F' : Fin (Γ.relabel σV σH).g.nH → ℂ := fun h => if Canon.isCut (Γ.relabel σV σH) h then 1 else
    Model.SM.eikonalProp ((Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx h)) (GE.eikPropagatorPlus t' H h) η
  have hF' : ∀ h, Γ.g.field h = .eikonal → F' (σH h) = F h := by
    intro h hh
    simp only [F, F']
    erw [isCut_relabel, side_vtx_relabel, W.eikPropagatorPlus t t' hp H h hh]
  have hF : ∀ h, Γ.g.field h = .eikonal → F (Γ.g.pair h) = F h := by
    intro h hh
    simp only [F, W.cutSym h]
    cases hc : Canon.isCut Γ h with
    | true => rfl
    | false =>
      obtain ⟨hn, hs⟩ := W.uncut h hh hc
      have hN : eikNearEnd (Γ := Γ) (Γ.g.pair h) = eikNearEnd (Γ := Γ) h := by
        unfold eikNearEnd
        rw [Γ.g.pair_invol]
        revert hn
        cases GE.eikNear (Γ := Γ) h <;> cases GE.eikNear (Γ := Γ) (Γ.g.pair h) <;> simp
      have hP : GE.eikPropagatorPlus t H₀ (Γ.g.pair h) = GE.eikPropagatorPlus t H₀ h := by
        unfold GE.eikPropagatorPlus eikPlusAt eikEmissions eikOuterGluons
        rw [hN]
      rw [hs, hP]
  have hfld : ∀ h, (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h := relF
  have hpr : ∀ h, (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := relP
  change ∏ h ∈ Finset.univ.filter (fun h => h < (Γ.relabel σV σH).g.pair h ∧ ((Γ.relabel σV σH).g.field h == .eikonal) = true), F' h =
    ∏ h ∈ Finset.univ.filter (fun h => h < Γ.g.pair h ∧ (Γ.g.field h == .eikonal) = true), F h
  symm
  let m : Fin Γ.g.nH → Fin (Γ.relabel σV σH).g.nH := fun h => if σH h < σH (Γ.g.pair h) then σH h else σH (Γ.g.pair h)
  have m1 : ∀ h, (m h = σH h ∧ σH h < σH (Γ.g.pair h)) ∨ (m h = σH (Γ.g.pair h) ∧ ¬ σH h < σH (Γ.g.pair h)) := fun h => by
    by_cases hl : σH h < σH (Γ.g.pair h)
    · exact Or.inl ⟨ite_eq_left hl, hl⟩
    · exact Or.inr ⟨ite_eq_right hl, hl⟩
  have mem : ∀ {h}, h ∈ Finset.univ.filter (fun h => h < Γ.g.pair h ∧ (Γ.g.field h == .eikonal) = true) →
      h < Γ.g.pair h ∧ Γ.g.field h = .eikonal := fun hh =>
    ⟨(Finset.mem_filter.1 hh).2.1, beq_iff_eq.1 (Finset.mem_filter.1 hh).2.2⟩
  have memR : ∀ h, σH h < σH (Γ.g.pair h) → Γ.g.field h = .eikonal →
      σH h ∈ Finset.univ.filter (fun h => h < (Γ.relabel σV σH).g.pair h ∧ ((Γ.relabel σV σH).g.field h == .eikonal) = true) :=
    fun h h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.trans_eq (hpr h).symm, beq_iff_eq.2 ((hfld h).trans h2)⟩
  refine Finset.prod_bij (fun h _ => m h) ?_ ?_ ?_ ?_
  · intro h hh
    have hh' := mem hh
    change m h ∈ _
    rcases m1 h with ⟨e, hlt⟩ | ⟨e, hlt⟩
    · rw [e]; exact memR h hlt hh'.2
    · rw [e]
      refine memR _ ?_ (W.pairE h hh'.2)
      rw [Γ.g.pair_invol]
      exact lt_of_le_of_ne (not_lt.1 hlt) (σH.injective.ne (W.fix h))
  · intro a ha b hb hab
    have ha' := mem ha
    have hb' := mem hb
    change m a = m b at hab
    have hcase : a = b ∨ a = Γ.g.pair b := by
      rcases m1 a with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rcases m1 b with ⟨eb, -⟩ | ⟨eb, -⟩ <;> rw [ea, eb] at hab
      · exact Or.inl (σH.injective hab)
      · exact Or.inr (σH.injective hab)
      · right
        have := congrArg Γ.g.pair (σH.injective hab)
        rwa [Γ.g.pair_invol] at this
      · left
        have := congrArg Γ.g.pair (σH.injective hab)
        rwa [Γ.g.pair_invol, Γ.g.pair_invol] at this
    rcases hcase with h | h
    · exact h
    · exfalso
      have h1 := ha'.1
      rw [h, Γ.g.pair_invol] at h1
      exact lt_asymm h1 hb'.1
  · intro y hy
    obtain ⟨a, rfl⟩ := σH.surjective y
    have h1 : σH a < σH (Γ.g.pair a) := (Finset.mem_filter.1 hy).2.1.trans_eq (hpr a)
    have h2 : Γ.g.field a = .eikonal := (hfld a).symm.trans (beq_iff_eq.1 (Finset.mem_filter.1 hy).2.2)
    by_cases hlt : a < Γ.g.pair a
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, beq_iff_eq.2 h2⟩, ite_eq_left h1⟩
    · refine ⟨Γ.g.pair a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, beq_iff_eq.2 (W.pairE a h2)⟩, ?_⟩
      · rw [Γ.g.pair_invol]
        exact lt_of_le_of_ne (not_lt.1 hlt) (W.fix a)
      · rcases m1 (Γ.g.pair a) with ⟨-, hl⟩ | ⟨e, -⟩
        · rw [Γ.g.pair_invol] at hl
          exact absurd hl (not_lt.2 h1.le)
        · rw [Γ.g.pair_invol] at e
          exact e
  · intro h hh
    have hh' := mem hh
    change F h = F' (m h)
    rcases m1 h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (hF' h hh'.2).symm
    · exact ((hF' _ (W.pairE h hh'.2)).trans (hF h hh'.2)).symm

end Wilson

/-! ### The Dirac matrix -/

section Mat

variable {Γ : CutGraph nf} {a₁ b₁ a₂ b₂ : Fin Γ.g.nH}

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.u.h10]** The Dirac matrix [GE.E32f] of a graph with two target gluons on the Wilson line and no other vertex on the quark
line: couplings of the two emissions `v₁`, `v₂`, `n·A` for both gluons, and `γ⁺/2`. -/
theorem pdfTargetMatD_two (h : TwoTargetGluons Γ a₁ b₁ a₂ b₂) (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {v₁ v₂ : Fin Γ.g.nV} (hv : v₁ ≠ v₂) (hE : ∀ v, Γ.g.kind v = .eikonalG ↔ v = v₁ ∨ v = v₂)
    (hf₁ : findField Γ v₁ .gluon 0 = some b₁) (hf₂ : findField Γ v₂ .gluon 0 = some b₂) {e₁ e₂ : Fin Γ.g.nH}
    (q₁ : quarkLineD t H η e₁ = fone) (q₂ : quarkLineD t H η e₂ = fone) (μT : Fin Γ.g.nH → Fin 4) :
    pdfTargetMatD t H η d [e₁] [e₂] 1 μT =
      ((Chain.sideConj (Γ.side v₁) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT a₁))) *
        (Chain.sideConj (Γ.side v₂) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT a₂)))) • ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) := by
  obtain ⟨p1, p2, n1, n2, n3, n4, n5⟩ := h.facts
  let E : Fin 4 → ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ)) := fun μ =>
    (1, [(1, [Chain.Atom.vec (Chain.basisSlot μ)])], [(1, [Chain.Atom.vec (Chain.basisSlot μ)])])
  have ent : ∀ {a b : Fin Γ.g.nH}, Γ.g.pair a = b → Γ.g.kind (Γ.g.vtx a) = .target → Γ.g.kind (Γ.g.vtx b) ≠ .target →
      tgtGluonEntry μT (lineRep a b) = lineEntry a b (E (μT a)) := by
    intro a b hp hT hO
    have hp' : Γ.g.pair b = a := by rw [← hp, Γ.g.pair_invol]
    unfold lineRep lineEntry
    split_ifs <;> simp [tgtGluonEntry, hT, hO, hp', E]
  have x1 := ent h.pair₁ h.target₁ h.off₁
  have x2 := ent h.pair₂ h.target₂ h.off₂
  have hch : (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) = [lineEntry a₁ b₁ (E (μT a₁)), lineEntry a₂ b₂ (E (μT a₂))] ∨
      (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) = [lineEntry a₂ b₂ (E (μT a₂)), lineEntry a₁ b₁ (E (μT a₁))] := by
    rcases (tgtGluonReps_of_two h).1 with e | e <;> rw [e]
    · left; simp only [List.map_cons, List.map_nil, x1, x2]
    · right; simp only [List.map_cons, List.map_nil, x1, x2]
  obtain ⟨ch, hcd⟩ : ∃ ch, ch = (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) := ⟨_, rfl⟩
  rw [← hcd] at hch
  have nd : ∀ μ : Fin 4, ndotLine [((1 : ℂ), [Chain.Atom.vec (Chain.basisSlot μ)])] =
      DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ) := by
    intro μ
    simp only [ndotLine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  have ev : ∀ (v : Fin Γ.g.nV) (b : Fin Γ.g.nH) (μ : Fin 4), findField Γ v .gluon 0 = some b →
      (∃ r c x, ch.find? (fun e => e.1 == b || Γ.g.pair e.1 == b) =
        some (r, (c, .lin [((1 : ℂ), [Chain.Atom.vec (Chain.basisSlot μ)])], .lin [((1 : ℂ), [Chain.Atom.vec (Chain.basisSlot μ)])])) ∧
          x = r) →
      eikVertexD ch v = Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ) := by
    rintro v b μ hfv ⟨r, c, -, hr, -⟩
    unfold eikVertexD
    rw [hfv]
    dsimp only
    erw [hr]
    dsimp only
    rw [ite_self]
    exact congrArg _ (nd μ)
  have w1 := ev v₁ b₁ (μT a₁) hf₁ (by
    have ne := h.ne
    rcases hch with rfl | rfl <;> unfold lineEntry <;> split_ifs <;>
      simp [h.pair₁, h.pair₂, p1, p2, n1, n2, n3, n4, n5, ne, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, ne.symm, E])
  have w2 := ev v₂ b₂ (μT a₂) hf₂ (by
    have ne := h.ne
    rcases hch with rfl | rfl <;> unfold lineEntry <;> split_ifs <;>
      simp [h.pair₁, h.pair₂, p1, p2, n1, n2, n3, n4, n5, ne, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, ne.symm, E])
  have hprod : (ch.map fun e => e.2.1).prod = 1 := by
    rcases hch with rfl | rfl <;> unfold lineEntry <;> split_ifs <;> simp [E]
  have hvs : (((List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG).map (eikVertexD ch)).prod =
      eikVertexD ch v₁ * eikVertexD ch v₂ := by
    have hp : ((List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG).Perm [v₁, v₂] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp [hv])).2 fun x => by simp [hE x]
    rw [(hp.map _).prod_eq]
    simp
  have hl : pdfLineD t H η [e₁] [e₂] 1 ch = [((eikVertexD ch v₁ * eikVertexD ch v₂) * (1 / 2 : ℂ), [Chain.Atom.vec (cvec ⟨0, 1, 0⟩)])] := by
    unfold pdfLineD
    rw [hprod, hvs]
    simp only [chainElemsD, List.reverse_nil, List.flatMap_nil, List.nil_append, q₁, q₂]
    simp only [fmul, fone, fsmul, pdfJunction, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul, mul_one]
  unfold pdfTargetMatD
  rw [(tgtGluonReps_of_two h).2]
  simp only [List.map_nil, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [← hcd, hl, flatMatD_vec, mul_smul, w1, w2]
  rfl

end Mat

/-! ### The graph `wilG` -/

section Graph

variable (f : Fin nf) (anti : Bool) (c : Option Bool)

set_option maxHeartbeats 8000000 in
/-- **[P4.h12.b.u.h11]** The Wilson lines of `wilG`. -/
theorem wilsonData_wilG : WilsonData (wilG f anti c) where
  pairE e he := by
    revert he
    change Fin 14 at e
    rcases c with _ | _ | _ <;> cases anti <;> fin_cases e <;> simp [FieldKind.dual]
  fix e := by
    change Fin 14 at e
    rcases c with _ | _ | _ <;> fin_cases e <;> simp (config := {decide := true})
  emission w hw := by
    have hc : w = (3 : Fin 5) ∨ w = (4 : Fin 5) := by
      revert hw; change Fin 5 at w; fin_cases w <;> simp
    rcases hc with rfl | rfl
    · refine ⟨(8 : Fin 14), (9 : Fin 14), (10 : Fin 14), (by decide : (8 : Fin 14) ≠ 9), ?_, ?_, ?_⟩
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> intro h <;>
          first | exact Bool.noConfusion (show (true : Bool) = false from h) | exact Bool.noConfusion (show (false : Bool) = true from h)
    · refine ⟨(11 : Fin 14), (12 : Fin 14), (13 : Fin 14), (by decide : (11 : Fin 14) ≠ 12), ?_, ?_, ?_⟩
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> intro h <;>
          first | exact Bool.noConfusion (show (true : Bool) = false from h) | exact Bool.noConfusion (show (false : Bool) = true from h)
  op v hv := by
    have hc : v = (1 : Fin 5) ∨ v = (2 : Fin 5) := by
      revert hv; change Fin 5 at v; fin_cases v <;> simp [isPdfOp]
    rcases hc with rfl | rfl
    · refine ⟨(5 : Fin 14), (4 : Fin 14), ladderParton f anti, ?_, rfl, ?_, ?_⟩
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
    · refine ⟨(7 : Fin 14), (6 : Fin 14), ladderParton f anti, ?_, rfl, ?_, ?_⟩
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
      · rcases c with _ | _ | _ <;> cases anti <;> rfl
  uncut e he hu := by
    have hc : e = (5 : Fin 14) ∨ e = (7 : Fin 14) ∨ e = (8 : Fin 14) ∨ e = (9 : Fin 14) ∨ e = (11 : Fin 14) ∨ e = (12 : Fin 14) := by
      revert he; clear hu; change Fin 14 at e
      rcases c with _ | _ | _ <;> cases anti <;> fin_cases e <;> simp [FieldKind.dual]
    rcases c with _ | _ | _ <;> cases anti <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact Bool.noConfusion (show (true : Bool) = false from hu)
        | (refine ⟨fun h => ?_, rfl⟩
           first | exact Bool.noConfusion (show (true : Bool) = false from h) | exact Bool.noConfusion (show (false : Bool) = true from h))
  cutSym e := by
    change Fin 14 at e
    rcases c with _ | _ | _ <;> cases anti <;> fin_cases e <;> rfl

/-- **[P4.h12.b.u.h12]** The gluon lines of `wilG`. -/
theorem twoTargetGluons_wilG : TwoTargetGluons (wilG f anti c) (2 : Fin 14) (10 : Fin 14) (3 : Fin 14) (13 : Fin 14) where
  pair₁ := by rcases c with _ | _ | _ <;> rfl
  pair₂ := by rcases c with _ | _ | _ <;> rfl
  ne := (by decide : (2 : Fin 14) ≠ 3)
  gluon h := by cases anti <;> fin_cases h <;> simp [FieldKind.dual]
  target₁ := rfl
  target₂ := rfl
  off₁ := by simp
  off₂ := by simp

variable {σV : Equiv.Perm (Fin (wilG f anti c).g.nV)} {σH : Equiv.Perm (Fin (wilG f anti c).g.nH)}

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.u.h13]** The colour factor of `wilG` transports along a relabelling. -/
theorem colorFactorD_wilG_relabel (t : Term (wilG f anti c)) (t' : Term ((wilG f anti c).relabel σV σH))
    (σ : Assign (wilG f anti c)) :
    colorFactorD t' (fun e => σ (σH.symm e) : Assign ((wilG f anti c).relabel σV σH)) = colorFactorD t σ := by
  have W := wilsonData_wilG f anti c
  have hpair : ∀ h, pairColorFactor σ ((wilG f anti c).g.pair h) = pairColorFactor σ h := by
    intro h
    change Fin 14 at h
    unfold pairColorFactor
    rcases c with _ | _ | _ <;> cases anti <;> fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  have h0 : ∀ (G : CutGraph nf) (t : Term G) (τ : Assign G) (w : Fin G.g.nV), G.g.kind w = .target → vertexColorFactor t τ w = 1 := by
    intro G t τ w hw
    unfold vertexColorFactor
    simp only [hw, ite_true]
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ W.fix hpair]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  have hk : (wilG f anti c).g.kind v = .target ∨ isPdfOp (Γ := wilG f anti c) v = true ∨ (wilG f anti c).g.kind v = .eikonalG := by
    change Fin 5 at v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hk with hk | hk | hk
  · exact (h0 _ t σ _ hk).trans (h0 _ t' _ _ ((relK v).trans hk)).symm
  · exact (W.color_op t t' σ v hk).symm
  · exact (W.color_emission t t' σ v hk).symm

/-- **[P4.h12.b.u.h14]** Quark species occur once at each vertex. -/
theorem quark_slots_wilG (v : Fin (wilG f anti c).g.nV) (f' : Fin nf) :
    ((hList (wilG f anti c) v).filter fun h => (wilG f anti c).g.field h = .quark f').length ≤ 1 := by
  change Fin 5 at v
  cases anti <;> fin_cases v <;> by_cases hf : f = f' <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, hf]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.u.h15]** The chain [GE.E32] of a labelling of `wilG`. -/
theorem pdfChain_wilG_relabel (t : Term ((wilG f anti c).relabel σV σH)) {ξ : ℝ} (hk : t.kin.pdf = some (ladderParton f anti, ξ))
    (hp : t.pairProj = []) : pdfChain t = some ([σH (wilEnds anti).1], [σH (wilEnds anti).2], 1) := by
  have hw : ∀ e : Fin 14, walkQuark (Γ := wilG f anti c) (wilG f anti c).g.nH e = [] →
      walkQuark (Γ := (wilG f anti c).relabel σV σH) ((wilG f anti c).relabel σV σH).g.nH (σH e) = [] := fun e he =>
    (walkQuark_unrelabel (quark_slots_wilG f anti c) _ e).trans (congrArg (List.map σH) he)
  have hq : ∀ (v : Fin 5) (x : Fin 14), (hList (wilG f anti c) v).filter (fun h =>
        match (wilG f anti c).g.field h with | .quark _ => true | _ => false) = [x] →
      (hList ((wilG f anti c).relabel σV σH) (σV v)).filter (fun h =>
        match ((wilG f anti c).relabel σV σH).g.field h with | .quark _ => true | _ => false) = [σH x] := fun v x hl =>
    filter_relabel_single (σV := σV) (σH := σH) (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl
  have hvp : ∀ e : Fin 14, ((wilG f anti c).relabel σV σH).g.vtx (((wilG f anti c).relabel σV σH).g.pair (σH e)) =
      σV ((wilG f anti c).g.vtx ((wilG f anti c).g.pair e)) := fun e => relVP (Γ := wilG f anti c) (σV := σV) (σH := σH) e
  refine pdfChain_of_direct t (a := ladderParton f anti) (ξ := ξ) (vT := σV (0 : Fin 5))
    (vA := σV (if anti then (2 : Fin 5) else (1 : Fin 5))) (vB := σV (if anti then (1 : Fin 5) else (2 : Fin 5))) hk
    (by cases anti <;> simp [ladderParton]) hp ?_
    ((pdfGluonLegTarget_relabel (σV := σV) (σH := σH) (0 : Fin 5)).trans (by rcases c with _ | _ | _ <;> cases anti <;> rfl))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y
    obtain ⟨v, rfl⟩ := σV.surjective y
    refine Iff.trans (Iff.of_eq (congrArg (· = VertexKind.target) (relK v))) ?_
    refine Iff.trans ?_ σV.injective.eq_iff.symm
    change Fin 5 at v
    fin_cases v <;> simp
  · intro y
    obtain ⟨v, rfl⟩ := σV.surjective y
    refine Iff.trans (Iff.of_eq (congrArg (· = true) (isPdfOp_relabel v))) ?_
    refine Iff.trans ?_ (or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm)
    change Fin 5 at v
    cases anti <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  · refine σV.injective.ne ?_
    cases anti
    · exact (show (1 : Fin 5) ≠ 2 by decide)
    · exact (show (2 : Fin 5) ≠ 1 by decide)
  · exact (relK _).trans (by cases anti <;> rfl)
  · exact (relK _).trans (by cases anti <;> rfl)
  · exact hq 0 _ (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  · exact hq _ _ (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  · exact hw _ (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  · exact hw _ (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  · exact (hvp _).trans (congrArg σV (by rcases c with _ | _ | _ <;> cases anti <;> rfl))
  · exact (hvp _).trans (congrArg σV (by rcases c with _ | _ | _ <;> cases anti <;> rfl))
  · intro y
    obtain ⟨v, rfl⟩ := σV.surjective y
    have h : (wilG f anti c).g.kind v = .target ∨ isPdfOp (Γ := wilG f anti c) v = true ∨ (wilG f anti c).g.kind v = .eikonalG := by
      change Fin 5 at v
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
    rcases h with h | h | h
    · exact Or.inl ((relK v).trans h)
    · exact Or.inr (Or.inl ((isPdfOp_relabel v).trans h))
    · exact Or.inr (Or.inr ((relK v).trans h))

/-- **[P4.h12.b.u.h16]** No labelling of `wilG` has a closed fermion loop. -/
theorem closedFermionLoops_wilG_relabel : closedFermionLoops (Γ := (wilG f anti c).relabel σV σH) = 0 := by
  have hacyclic : ∀ h : Fin (wilG f anti c).g.nH, h ∉ walkQuark (wilG f anti c).g.nH h := by
    rcases c with _ | _ | _ <;> cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  refine (closedFermionLoops_relabel_of_acyclic σV σH (fun h => ?_) hacyclic).trans (closedFermionLoops_wilG f anti c)
  obtain ⟨a, rfl⟩ := σH.surjective h
  erw [walkQuark_unrelabel (quark_slots_wilG f anti c)]
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact hacyclic a (σH.injective he ▸ hb)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.u.h17]** The Dirac matrix of a labelling of `wilG` at corresponding target labels. -/
theorem pdfTargetMatD_wilG_relabel (k : Kin nf) (R : MomentumRouting ((wilG f anti c).relabel σV σH))
    (H : HardSplit ((wilG f anti c).relabel σV σH)) (H₀ : HardSplit (wilG f anti c)) (η : ℝ) (d : ℂ) (μT' μT : Fin 14 → Fin 4)
    (hμ : ∀ h, μT' (σH h) = μT h) :
    pdfTargetMatD (Term.base k R) H η d [σH (wilEnds anti).1] [σH (wilEnds anti).2] 1 μT' =
      pdfTargetMatD (Term.base k R.unrelabel) H₀ η d [(wilEnds anti).1] [(wilEnds anti).2] 1 μT := by
  have h2 := twoTargetGluons_wilG f anti c
  have h2' := h2.relabel σV σH
  have hE : ∀ v : Fin 5, (wilG f anti c).g.kind v = .eikonalG ↔ v = (3 : Fin 5) ∨ v = (4 : Fin 5) := by
    intro v; fin_cases v <;> simp
  have g3 : (hList (wilG f anti c) (3 : Fin 5)).filter (fun h => decide ((wilG f anti c).g.field h = .gluon)) = [(10 : Fin 14)] := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  have g4 : (hList (wilG f anti c) (4 : Fin 5)).filter (fun h => decide ((wilG f anti c).g.field h = .gluon)) = [(13 : Fin 14)] := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon)) (3 : Fin 5) g3
  have g4' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon)) (4 : Fin 5) g4
  have tq : ∀ e : Fin 14, e = (wilEnds anti).1 ∨ e = (wilEnds anti).2 →
      ((wilG f anti c).g.kind ((wilG f anti c).g.vtx e) == .target ||
        (wilG f anti c).g.kind ((wilG f anti c).g.vtx ((wilG f anti c).g.pair e)) == .target) = true := by
    rintro e (rfl | rfl) <;> rcases c with _ | _ | _ <;> cases anti <;> rfl
  have q₀ : ∀ e : Fin 14, e = (wilEnds anti).1 ∨ e = (wilEnds anti).2 → quarkLineD (Term.base k R.unrelabel) H₀ η e = fone :=
    fun e he => quarkLineD_target (Term.base k R.unrelabel) (fun _ => rfl) H₀ η (tq e he)
  have qR : ∀ e : Fin 14, e = (wilEnds anti).1 ∨ e = (wilEnds anti).2 → quarkLineD (Term.base k R) H η (σH e) = fone :=
    fun e he => quarkLineD_target (Term.base k R) (fun _ => rfl) H η (by
      erw [relabel_vtx, relabel_kind, relabel_pair, relabel_vtx, relabel_kind]
      exact tq e he)
  have r1 := pdfTargetMatD_two h2' (Term.base k R) H η d (v₁ := σV (3 : Fin 5)) (v₂ := σV (4 : Fin 5))
    (σV.injective.ne (by decide : (3 : Fin 5) ≠ 4)) (fun y => by
      obtain ⟨v, rfl⟩ := σV.surjective y
      refine Iff.trans (Iff.of_eq (congrArg (· = VertexKind.eikonalG) (relK v))) ?_
      exact (hE v).trans (or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm))
    (by unfold findField; exact congrArg (fun l => l[0]?) g3') (by unfold findField; exact congrArg (fun l => l[0]?) g4')
    (qR _ (Or.inl rfl)) (qR _ (Or.inr rfl)) μT'
  have r0 := pdfTargetMatD_two h2 (Term.base k R.unrelabel) H₀ η d (v₁ := (3 : Fin 5)) (v₂ := (4 : Fin 5)) (show (3 : Fin 5) ≠ 4 by decide) hE
    (by unfold findField; exact congrArg (fun l => l[0]?) g3) (by unfold findField; exact congrArg (fun l => l[0]?) g4)
    (q₀ _ (Or.inl rfl)) (q₀ _ (Or.inr rfl)) μT
  refine r1.trans (Eq.trans ?_ r0.symm)
  rw [hμ, hμ]
  erw [relabel_side, relabel_side]

end Graph

end OrderTwo

end DISFact
