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

/-- **[P4.h8.r2.h15]** The Wilson generator does not depend on the order of the two slots of an
emission when exactly one of them is a near end ([GE.E9e]). -/
theorem eikonalVertexColor_swap (σ : Assign Γ) (e₁ e₂ hg : Fin Γ.g.nH)
    (h : eikNear (Γ := Γ) e₁ ≠ eikNear (Γ := Γ) e₂) :
    eikonalVertexColor σ e₂ e₁ hg = eikonalVertexColor σ e₁ e₂ hg := by
  unfold eikonalVertexColor eikonalColorSlots
  cases h1 : eikNear (Γ := Γ) e₁ <;> cases h2 : eikNear (Γ := Γ) e₂ <;> simp_all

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
  have h78 : σH (7 : Fin 10) ≠ σH (8 : Fin 10) := σH.injective.ne (by decide)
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
  have step : ∀ e y z : Fin 10, (orderOneWilsonGraph f left anti).g.pair e = y →
      (y = 7 ∧ z = 8 ∨ y = 8 ∧ z = 7) →
      eikNext (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH e) = some (σH z) ∧
        eikNext (Γ := orderOneWilsonGraph f left anti) e = some z := by
    intro e y z hy hz
    have hv : (orderOneWilsonGraph f left anti).g.vtx y = (3 : Fin 4) := by
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    obtain ⟨p1, p2, p3⟩ := kin e y 3 hy hv
    have hk : (orderOneWilsonGraph f left anti).g.kind (3 : Fin 4) = .eikonalG := rfl
    constructor
    · unfold eikNext
      simp only [p1, p2, p3, hk, ite_true]
      unfold findField
      rcases hR with hR | hR <;> erw [hR] <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [h78, h78.symm]
    · unfold eikNext
      simp only [hy, hv, hk, ite_true, f0, f1]
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have stop : ∀ (e y : Fin 10) (v : Fin 4), (orderOneWilsonGraph f left anti).g.pair e = y →
      (orderOneWilsonGraph f left anti).g.vtx y = v →
      (orderOneWilsonGraph f left anti).g.kind v ≠ .eikonalG →
      eikNext (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH e) = none ∧
        eikNext (Γ := orderOneWilsonGraph f left anti) e = none := by
    intro e y v hy hv hk
    obtain ⟨p1, p2, p3⟩ := kin e y v hy hv
    constructor
    · unfold eikNext; simp only [p1, p2, p3, hk, ite_false]
    · unfold eikNext; simp only [hy, hv, hk, ite_false]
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
    erw [h2, h1]
    simp only [Option.any_some]
    erw [eikChain_wilson_relabel f left anti e he]
    exact contains_map_relabel _ _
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
    dsimp only [Function.comp_apply]
    erw [relabel_field]
  have hto : ∀ x : Fin 10,
      ((List.finRange ((orderOneWilsonGraph f left anti).relabel σV σH).g.nV).any fun v =>
        match ((orderOneWilsonGraph f left anti).relabel σV σH).g.kind v with
        | .pdfOp (.quark _) | .pdfOp (.antiquark _) =>
          ((hList ((orderOneWilsonGraph f left anti).relabel σV σH) v).any fun h =>
            match ((orderOneWilsonGraph f left anti).relabel σV σH).g.field h with
            | .quark _ => true | _ => false) &&
          (findField ((orderOneWilsonGraph f left anti).relabel σV σH) v .eikonal 0).any fun e =>
            (eikChain (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
              ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH e).contains (σH x)
        | _ => false) =
      ((List.finRange (orderOneWilsonGraph f left anti).g.nV).any fun v =>
        match (orderOneWilsonGraph f left anti).g.kind v with
        | .pdfOp (.quark _) | .pdfOp (.antiquark _) =>
          ((hList (orderOneWilsonGraph f left anti) v).any fun h =>
            match (orderOneWilsonGraph f left anti).g.field h with
            | .quark _ => true | _ => false) &&
          (findField (orderOneWilsonGraph f left anti) v .eikonal 0).any fun e =>
            (eikChain (Γ := orderOneWilsonGraph f left anti)
              (orderOneWilsonGraph f left anti).g.nH e).contains x
        | _ => false) := by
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
      | quark g => simp only; erw [hs rfl, hq']
      | antiquark g => simp only; erw [hs rfl, hq']
    | _ => rfl
  have han : ∀ x : Fin 10,
      ((List.finRange ((orderOneWilsonGraph f left anti).relabel σV σH).g.nV).any fun v =>
        match ((orderOneWilsonGraph f left anti).relabel σV σH).g.kind v with
        | .pdfOp (.antiquark _) =>
          (findField ((orderOneWilsonGraph f left anti).relabel σV σH) v .eikonal 0).any fun e =>
            (eikChain (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
              ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH e).contains (σH x)
        | _ => false) =
      ((List.finRange (orderOneWilsonGraph f left anti).g.nV).any fun v =>
        match (orderOneWilsonGraph f left anti).g.kind v with
        | .pdfOp (.antiquark _) =>
          (findField (orderOneWilsonGraph f left anti) v .eikonal 0).any fun e =>
            (eikChain (Γ := orderOneWilsonGraph f left anti)
              (orderOneWilsonGraph f left anti).g.nH e).contains x
        | _ => false) := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (orderOneWilsonGraph f left anti).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | antiquark g => simp only; exact hs rfl
      | _ => rfl
    | _ => rfl
  obtain ⟨n7, n8, -, -⟩ := eikNear_wilson f left anti
  have n7' := (eikNear_wilson_relabel (σV := σV) (σH := σH) f left anti 7).trans n7
  have n8' := (eikNear_wilson_relabel (σV := σV) (σH := σH) f left anti 8).trans n8
  unfold eikonalVertexColor eikonalColorSlots
  simp only [n7, n7']
  cases left
  · simp only [Bool.not_false, ite_true]
    erw [hto 7, han 7]
    split_ifs <;> simp only [hcol, hadj]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    erw [hto 8, han 8]
    split_ifs <;> simp only [hcol, hadj]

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
  have hcol (e : Fin 10) :
      col3 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        col3 ((orderOneWilsonGraph f left anti).g.field e) (σ e).2 := by
    change col3 ((orderOneWilsonGraph f left anti).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hop : ∀ (v : Fin 4) (x y : Fin 10),
      isPdfOp (Γ := orderOneWilsonGraph f left anti) v = true →
      (orderOneWilsonGraph f left anti).g.kind v ≠ .target →
      (hList (orderOneWilsonGraph f left anti) v).filter
        (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .eikonal)) = [x] →
      (hList (orderOneWilsonGraph f left anti) v).filter
        (fun h => (orderOneWilsonGraph f left anti).g.field h != .eikonal) = [y] →
      vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((orderOneWilsonGraph f left anti).relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
    intro v x y hv hk hx hy
    have hx' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hx
    have hy' := filter_relabel_single (σV := σV) (σH := σH) (fun g => g != .eikonal) v hy
    unfold vertexColorFactor findField
    erw [relabel_kind, isPdfOp_relabel, hx', hy']
    rw [hx, hy, hv]
    simp only [hk, ite_false, ite_true]
    change (if col3 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field (σH x))
        (σ (σH.symm (σH x))).2 =
      col3 (((orderOneWilsonGraph f left anti).relabel σV σH).g.field (σH y))
        (σ (σH.symm (σH y))).2 then (1 : ℂ) else 0) = _
    rw [hcol, hcol]
    rfl
  obtain ⟨e1, e2, e3⟩ := eikonal_slots_wilson f left anti
  have hvert : ∀ v : Fin 4, vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((orderOneWilsonGraph f left anti).relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
    intro v
    fin_cases v
    · unfold vertexColorFactor
      erw [relabel_kind]
      rfl
    · exact hop 1 4 3 rfl (by simp) e1 (by
        cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ,
          FieldKind.dual])
    · exact hop 2 6 5 rfl (by simp) e2 (by
        cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ,
          FieldKind.dual])
    · have g3 : (hList (orderOneWilsonGraph f left anti) (3 : Fin 4)).filter
          (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .gluon)) =
            [(9 : Fin 10)] := by
        cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ,
          FieldKind.dual]
      have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon))
        (3 : Fin 4) g3
      have hk : (orderOneWilsonGraph f left anti).g.kind (3 : Fin 4) = .eikonalG := rfl
      have ho : isPdfOp (Γ := orderOneWilsonGraph f left anti) (3 : Fin 4) = false := rfl
      have hne : eikNear (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH (7 : Fin 10)) ≠
          eikNear (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH (8 : Fin 10)) := by
        obtain ⟨n7, n8, -, -⟩ := eikNear_wilson f left anti
        rw [eikNear_wilson_relabel, eikNear_wilson_relabel, n7, n8]
        cases left <;> simp
      have hR : vertexColorFactor t σ (3 : Fin 4) =
          eikonalVertexColor σ (7 : Fin 10) (8 : Fin 10) (9 : Fin 10) := by
        unfold vertexColorFactor findField
        simp only [hk, ho, e3, g3]
        rfl
      change vertexColorFactor t' _ (σV (3 : Fin 4)) = vertexColorFactor t σ (3 : Fin 4)
      rw [hR, ← eikonalVertexColor_wilson_relabel (σV := σV) (σH := σH) f left anti σ]
      unfold vertexColorFactor findField
      erw [relabel_kind, isPdfOp_relabel, g3']
      rcases filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
        (3 : Fin 4) e3 with h | h
      · erw [h]; rfl
      · erw [h]
        exact eikonalVertexColor_swap _ _ _ _ hne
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
theorem pdfThreeLegTarget_wilson_relabel :
    pdfThreeLegTarget (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σV (0 : Fin 4)) = true ∧
      pdfThreeLegTarget (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4) = true := by
  have hg := orderOneWilsonGraph_gPower f left anti
  have hperm := hList_relabel_perm (orderOneWilsonGraph f left anti) σV σH (0 : Fin 4)
  have h0 : pdfThreeLegTarget (Γ := orderOneWilsonGraph f left anti) (0 : Fin 4) = true := by
    unfold pdfThreeLegTarget
    simp only [hg]
    cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  refine ⟨?_, h0⟩
  rw [← h0]
  unfold pdfThreeLegTarget
  simp only [CutGraph.gPower_relabel, hperm.length_eq, hperm.all_eq, hperm.any_eq, List.length_map]
  erw [List.all_map, List.any_map, List.any_map, List.any_map]
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_)
    ?_) ?_
  · refine List.all_congr rfl fun h => ?_
    dsimp only [Function.comp_apply]; erw [relabel_field]
  · refine List.any_congr rfl fun h => ?_
    dsimp only [Function.comp_apply]; erw [relabel_field]
  · refine List.any_congr rfl fun h => ?_
    dsimp only [Function.comp_apply]; erw [relabel_field]
  · refine List.any_congr rfl fun h => ?_
    dsimp only [Function.comp_apply]
    erw [relabel_field, relabel_pair, relabel_vtx]
    refine congrArg₂ (· && ·) rfl ?_
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq]
    exact not_congr σV.injective.eq_iff

/-- **[P4.h8.r2.h27]** The propagator half-edge [GE.E32d] of both ends of the uncut segment. -/
theorem eikPropagatorEnd_wilson_relabel (h : Fin 10)
    (hh : h = wilsonNear left ∨ h = (orderOneWilsonGraph f left anti).g.pair (wilsonNear left)) :
    eikPropagatorEnd (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH h) =
        σH (wilsonPropEnd left) ∧
      eikPropagatorEnd (Γ := orderOneWilsonGraph f left anti) h = wilsonPropEnd left := by
  obtain ⟨n7, n8, n4, n6⟩ := eikNear_wilson f left anti
  obtain ⟨t1, t2⟩ := pdfThreeLegTarget_wilson_relabel (σV := σV) (σH := σH) f left anti
  have g3 : (hList (orderOneWilsonGraph f left anti) (3 : Fin 4)).filter
      (fun h => decide ((orderOneWilsonGraph f left anti).g.field h = .gluon)) = [(9 : Fin 10)] := by
    cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon))
    (3 : Fin 4) g3
  have key : ∀ (G : CutGraph nf) (h near hg hT : Fin G.g.nH) (v vT : Fin G.g.nV),
      (if eikNear (Γ := G) h then h else G.g.pair h) = near →
      G.g.vtx (G.g.pair near) = v → G.g.kind v = .eikonalG → findField G v .gluon 0 = some hg →
      G.g.pair hg = hT → G.g.vtx hT = vT → G.g.kind vT = .target →
      pdfThreeLegTarget (Γ := G) vT = true →
      eikPropagatorEnd (Γ := G) h = if G.side v then hg else hT := by
    rintro G h near hg hT v vT rfl rfl h3 h4 rfl rfl h7 h8
    unfold eikPropagatorEnd
    simp only [h3, h4, h7, h8, beq_self_eq_true, Bool.and_self, ite_true]
  have hnear : (if eikNear (Γ := orderOneWilsonGraph f left anti) h then h
      else (orderOneWilsonGraph f left anti).g.pair h) = wilsonNear left := by
    rcases hh with rfl | rfl
    · cases left <;> simp only [wilsonNear, n4, n6, Bool.false_eq_true, ite_true, ite_false]
    · cases left
      · change (if eikNear (Γ := orderOneWilsonGraph f false anti) (8 : Fin 10) then _ else _) = _
        rw [n8]; rfl
      · change (if eikNear (Γ := orderOneWilsonGraph f true anti) (7 : Fin 10) then _ else _) = _
        rw [n7]; rfl
  have hnear' : (if eikNear (Γ := (orderOneWilsonGraph f left anti).relabel σV σH) (σH h) then σH h
      else ((orderOneWilsonGraph f left anti).relabel σV σH).g.pair (σH h)) =
        σH (wilsonNear left) := by
    rw [eikNear_wilson_relabel, relabel_pair, ← hnear]
    exact (apply_ite σH _ _ _).symm
  have hvw : (orderOneWilsonGraph f left anti).g.vtx
      ((orderOneWilsonGraph f left anti).g.pair (wilsonNear left)) = (3 : Fin 4) := by
    cases left <;> rfl
  constructor
  · refine (key ((orderOneWilsonGraph f left anti).relabel σV σH) (σH h) _ (σH (9 : Fin 10))
      (σH (2 : Fin 10)) (σV (3 : Fin 4)) (σV (0 : Fin 4)) hnear' ?_ (relabel_kind ..) ?_
      (relabel_pair ..) (relabel_vtx ..) (relabel_kind ..) t1).trans ?_
    · erw [relabel_pair, relabel_vtx, hvw]
    · unfold findField; erw [g3']; rfl
    · erw [relabel_side]
      cases left <;> rfl
  · refine (key (orderOneWilsonGraph f left anti) h _ (9 : Fin 10) (2 : Fin 10) (3 : Fin 4)
      (0 : Fin 4) hnear hvw rfl ?_ rfl rfl rfl t2).trans ?_
    · unfold findField; rw [g3]; rfl
    · cases left <;> rfl

/-- **[P4.h8.r2.h28]** The eikonal lines [GE.E32d] of a labelling of [P4.h8.d2]: the single uncut
propagator. -/
theorem eikLinesD_wilson_relabel (t : Term ((orderOneWilsonGraph f left anti).relabel σV σH))
    (H : HardSplit ((orderOneWilsonGraph f left anti).relabel σV σH)) (η : ℝ) :
    eikLinesD t H η =
      Model.SM.eikonalProp left (t.propMom (σH (wilsonPropEnd left)) H.loops).plus η := by
  classical
  let G := (orderOneWilsonGraph f left anti).relabel σV σH
  let a : Fin 10 := wilsonNear left
  let b : Fin 10 := (orderOneWilsonGraph f left anti).g.pair a
  have hab : a ≠ b := by cases left <;> decide
  have hpa : G.g.pair (σH a) = σH b := relabel_pair ..
  have hpb : G.g.pair (σH b) = σH a := by
    erw [relabel_pair]; exact congrArg σH (by cases left <;> rfl)
  have hfa : ∀ e : Fin 10, G.g.field (σH e) = (orderOneWilsonGraph f left anti).g.field e :=
    fun e => relabel_field ..
  have hca : ∀ e : Fin 10, Canon.isCut G (σH e) = Canon.isCut (orderOneWilsonGraph f left anti) e :=
    fun e => isCut_relabel ..
  let r : Fin G.g.nH := if σH a < σH b then σH a else σH b
  have hval : ∀ e : Fin 10, e = a ∨ e = b →
      (if Canon.isCut G (σH e) then (1 : ℂ) else
        Model.SM.eikonalProp (G.side (G.g.vtx (σH e))) (eikPropagatorPlus t H (σH e)) η) =
      Model.SM.eikonalProp left (t.propMom (σH (wilsonPropEnd left)) H.loops).plus η := by
    intro e he
    have hcut : Canon.isCut (orderOneWilsonGraph f left anti) e = false := by
      rcases he with rfl | rfl <;> cases left <;> rfl
    have hside : G.side (G.g.vtx (σH e)) = left := by
      erw [relabel_vtx, relabel_side]
      rcases he with rfl | rfl <;> cases left <;> rfl
    rw [hca, hcut, hside]
    simp only [Bool.false_eq_true, ite_false]
    unfold eikPropagatorPlus
    erw [(eikPropagatorEnd_wilson_relabel (σV := σV) (σH := σH) f left anti e he).1]
  unfold eikLinesD
  rw [Finset.prod_eq_single r]
  · dsimp only [r]
    split_ifs with hlt
    · exact hval a (Or.inl rfl)
    · exact hval b (Or.inr rfl)
  · intro y hy hyr
    obtain ⟨e, rfl⟩ := σH.surjective y
    obtain ⟨-, hlt, hf⟩ := Finset.mem_filter.1 hy
    erw [hfa e] at hf
    change σH e < G.g.pair (σH e) at hlt
    have hcl : e = a ∨ e = b ∨ Canon.isCut (orderOneWilsonGraph f left anti) e = true := by
      revert hf
      dsimp only [a, b]
      cases left <;> cases anti <;> fin_cases e <;>
        simp (config := {decide := true}) [wilsonNear, FieldKind.dual, Canon.isCut]
    rcases hcl with rfl | rfl | hc
    · refine absurd ?_ hyr
      rw [hpa] at hlt
      exact (ite_eq_left hlt).symm
    · refine absurd ?_ hyr
      rw [hpb] at hlt
      exact (ite_eq_right (not_lt.2 hlt.le)).symm
    · rw [ite_eq_left]
      exact (hca e).trans hc
  · intro hr
    refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩) hr
    · dsimp only [r]
      split_ifs with hlt
      · rw [hpa]; exact hlt
      · rw [hpb]
        exact lt_of_le_of_ne (not_lt.1 hlt) (σH.injective.ne hab.symm)
    · dsimp only [r]
      split_ifs
      · erw [hfa a]; cases left <;> cases anti <;> rfl
      · erw [hfa b]; cases left <;> cases anti <;> rfl

/-- **[P4.h8.r2.d2]** Quark half-edges of the two pieces of the chain [GE.E32] of [P4.h8.d2]: from
the target to the operator it reaches, and from the other operator back. -/
def wilsonChainEnds (anti : Bool) : Fin 10 × Fin 10 := if anti then (1, 3) else (0, 5)

/-- **[P4.h8.r2.h29]** The chain [GE.E32] of a labelling of [P4.h8.d2]. -/
theorem pdfChain_wilson_relabel (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (t : Term ((orderOneWilsonGraph f left anti).relabel σV σH)) (ht : t.kin = k)
    (hp : t.pairProj = []) :
    pdfChain t = some ([σH (wilsonChainEnds anti).1], [σH (wilsonChainEnds anti).2], 1) := by
  let Γ := orderOneWilsonGraph f left anti
  let G := Γ.relabel σV σH
  let isQ : FieldKind nf → Bool := fun g => match g with | .quark _ => true | _ => false
  let vA : Fin 4 := if anti then 2 else 1
  let vB : Fin 4 := if anti then 1 else 2
  have hu : ∀ v f', ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1 := by
    intro v f'
    cases anti <;> fin_cases v <;> by_cases hf : f = f' <;>
      simp (config := {decide := true}) [Γ, hList, List.finRange_succ, FieldKind.dual, hf]
  have hw : ∀ e : Fin 10, e = (wilsonChainEnds anti).1 ∨ e = (wilsonChainEnds anti).2 →
      walkQuark (Γ := G) G.g.nH (σH e) = [] := by
    intro e he
    refine (walkQuark_unrelabel hu Γ.g.nH e).trans ?_
    have : walkQuark (Γ := Γ) Γ.g.nH e = [] := by
      rcases he with rfl | rfl <;> cases anti <;>
        simp (config := {decide := true}) [Γ, wilsonChainEnds, walkQuark, nextQuark]
    rw [this]; rfl
  have hq : ∀ (v : Fin 4) (x : Fin 10),
      (hList Γ v).filter (fun h => isQ (Γ.g.field h)) = [x] →
      (hList G (σV v)).find? (fun h => match G.g.field h with | .quark _ => true | _ => false) =
        some (σH x) := by
    intro v x hl
    rw [← List.head?_filter]
    exact congrArg List.head? (filter_relabel_single (σV := σV) (σH := σH) isQ v hl)
  have hq0 := hq 0 (wilsonChainEnds anti).1 (by
    cases anti <;> simp (config := {decide := true}) [Γ, isQ, wilsonChainEnds, hList,
      List.finRange_succ, FieldKind.dual])
  have hq2 := hq vB (wilsonChainEnds anti).2 (by
    cases anti <;> simp (config := {decide := true}) [Γ, isQ, vB, wilsonChainEnds, hList,
      List.finRange_succ, FieldKind.dual])
  have hv1 : G.g.vtx (G.g.pair (σH (wilsonChainEnds anti).1)) = σV vA := by
    erw [relabel_pair, relabel_vtx]; cases anti <;> rfl
  have hv2 : G.g.vtx (G.g.pair (σH (wilsonChainEnds anti).2)) = σV (0 : Fin 4) := by
    erw [relabel_pair, relabel_vtx]; cases anti <;> rfl
  have hAB : vA ≠ vB := by cases anti <;> decide
  have hop : ∀ v : Fin 4, isPdfOp (Γ := Γ) v = true ↔ v = vA ∨ v = vB := by
    intro v; cases anti <;> fin_cases v <;> simp (config := {decide := true}) [Γ, isPdfOp, vA, vB]
  have hmem : ∀ y, y ∈ (List.finRange G.g.nV).filter (fun v => isPdfOp (Γ := G) v) ↔
      y = σV vA ∨ y = σV vB := by
    intro y
    obtain ⟨z, rfl⟩ := σV.surjective y
    simp only [List.mem_filter, List.mem_finRange, true_and]
    erw [isPdfOp_relabel, hop z]
    exact or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm
  have hlen : ((List.finRange G.g.nV).filter (fun v => isPdfOp (Γ := G) v)).length = 2 := by
    have hperm : ((List.finRange G.g.nV).filter (fun v => isPdfOp (Γ := G) v)).Perm
        [σV vA, σV vB] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
        (by simpa using σV.injective.ne hAB)).2 fun y => by
          rw [hmem]; simp
    rw [hperm.length_eq]; rfl
  have hfind : ((List.finRange G.g.nV).filter (fun v => isPdfOp (Γ := G) v)).find?
      (fun v => v != σV vA) = some (σV vB) := by
    refine find?_eq_some_of_unique ((hmem _).2 (Or.inr rfl)) ?_ ?_
    · simpa using fun e => hAB (σV.injective e).symm
    · intro y hy hy1
      rcases (hmem y).1 hy with rfl | rfl
      · simp at hy1
      · rfl
  have htgt : ∀ v, Γ.g.kind v = .target ↔ v = (0 : Fin 4) := by
    intro v; fin_cases v <;> simp [Γ]
  have hkA : G.g.kind (σV vA) = .pdfOp (if anti then Parton.antiquark f else Parton.quark f) := by
    erw [relabel_kind]; cases anti <;> rfl
  have hkB : G.g.kind (σV vB) = .pdfOp (if anti then Parton.antiquark f else Parton.quark f) := by
    erw [relabel_kind]; cases anti <;> rfl
  have hk0 : G.g.kind (σV (0 : Fin 4)) = .target := relabel_kind ..
  have h3 := (pdfThreeLegTarget_wilson_relabel (σV := σV) (σH := σH) f left anti).1
  have hall : (List.finRange G.g.nV).all (fun v => G.g.kind v == .target || isPdfOp (Γ := G) v ||
      G.g.kind v == .eikonalG) = true := by
    rw [List.all_eq_true]
    intro y _
    obtain ⟨z, rfl⟩ := σV.surjective y
    erw [relabel_kind, isPdfOp_relabel]
    fin_cases z <;> rfl
  unfold pdfChain
  simp only [ht, hk]
  rw [show ((List.finRange G.g.nV).find? fun v => G.g.kind v == .target) = some (σV (0 : Fin 4)) from
    findTarget_relabel htgt]
  have hsgn : (match (if anti then Parton.antiquark f else Parton.quark f : Parton nf) with
      | .quark _ => some (1 : ℂ) | .antiquark _ => some antiquarkOpSign | .gluon => none) =
      some 1 := by cases anti <;> rfl
  simp only [hsgn]
  erw [hq0]
  simp only [hw _ (Or.inl rfl)]
  erw [hv1, hfind]
  simp only
  erw [hq2]
  simp only [hw _ (Or.inr rfl), List.tail_cons, List.append_nil, List.any_nil, Bool.false_and,
    Bool.or_false]
  refine ite_eq_left ?_
  erw [hv2, hkA, hkB, hk0, h3, hlen, hall]
  simp [hp]

/-- **[P4.h8.r2.d3]** Chain matrix of [P4.h8.d2] with target gluon slot `μ`: target lines, the
operator junction and the eikonal vertex. -/
noncomputable def wilsonChainMat {Γ : CutGraph nf} (H : HardSplit Γ) (d : ℂ) (left : Bool)
    (μ : Fin 4) (lA lB : List (Chain.FTerm (Fin 4 → ℂ))) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (fsmul (1 * (Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
      ndotLine [(1, [Chain.Atom.vec (Chain.basisSlot μ)])]))
    ([lB, pdfJunction 1, lA].foldr fmul fone))

/-- **[P4.h8.r2.h30]** The chain matrix [GE.E26a] of a labelling of [P4.h8.d2]. -/
theorem pdfTargetMatD_wilson_relabel (t : Term ((orderOneWilsonGraph f left anti).relabel σV σH))
    (H : HardSplit ((orderOneWilsonGraph f left anti).relabel σV σH)) (η : ℝ) (d : ℂ)
    (a b : Fin 10) (μT : Fin 10 → Fin 4) :
    pdfTargetMatD t H η d [σH a] [σH b] 1 μT =
      wilsonChainMat H d left (μT (σH (2 : Fin 10))) (quarkLineD t H η (σH a))
        (quarkLineD t H η (σH b)) := by
  let Γ := orderOneWilsonGraph f left anti
  let G := Γ.relabel σV σH
  have h1 : OneTargetGluon Γ (2 : Fin 10) (9 : Fin 10) :=
    { pair_T := rfl
      pair_H := rfl
      ne := by decide
      gluon := fun h => by cases anti <;> fin_cases h <;> simp [Γ, FieldKind.dual]
      target := rfl
      off_target := by simp [Γ] }
  have h1' := h1.relabel σV σH
  let e : GEnd := .lin [(1, [Chain.Atom.vec (Chain.basisSlot (μT (σH (2 : Fin 10))))])]
  have hent : ∀ r : Fin G.g.nH, r = σH (2 : Fin 10) ∨ r = σH (9 : Fin 10) →
      tgtGluonEntry (Γ := G) μT r = (r, (1, e, e)) := by
    rintro r (rfl | rfl)
    · unfold tgtGluonEntry
      have : (G.g.kind (G.g.vtx (σH (2 : Fin 10))) == VertexKind.target) = true := by
        rw [h1'.target]; rfl
      simp only [this, ite_true]; rfl
    · unfold tgtGluonEntry
      have : (G.g.kind (G.g.vtx (σH (9 : Fin 10))) == VertexKind.target) = false := by
        simpa using h1'.off_target
      simp only [this, Bool.false_eq_true, ite_false]
      erw [h1'.pair_H]
  have hv : (List.finRange G.g.nV).filter (fun v => G.g.kind v == .eikonalG) = [σV (3 : Fin 4)] := by
    refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
    · erw [relabel_kind]; rfl
    · intro y _ hy
      obtain ⟨z, rfl⟩ := σV.surjective y
      erw [relabel_kind] at hy
      revert hy
      fin_cases z <;> simp
  have g3 : (hList Γ (3 : Fin 4)).filter
      (fun h => decide (Γ.g.field h = .gluon)) = [(9 : Fin 10)] := by
    cases anti <;> simp (config := {decide := true}) [Γ, hList, List.finRange_succ, FieldKind.dual]
  have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon))
    (3 : Fin 4) g3
  have heik : ∀ r : Fin G.g.nH, r = σH (2 : Fin 10) ∨ r = σH (9 : Fin 10) →
      eikVertexD (Γ := G) [(r, (1, e, e))] (σV (3 : Fin 4)) =
        Chain.sideConj left (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
          ndotLine [(1, [Chain.Atom.vec (Chain.basisSlot (μT (σH (2 : Fin 10))))])] := by
    intro r hr
    unfold eikVertexD findField
    erw [g3', relabel_side]
    have hf : (r == σH (9 : Fin 10) || G.g.pair r == σH (9 : Fin 10)) = true := by
      rcases hr with rfl | rfl
      · erw [h1'.pair_T]; simp
      · simp
    simp only [List.getElem?_cons_zero, List.find?_cons, hf, ite_self]
    rfl
  let r : Fin G.g.nH := if σH (2 : Fin 10) < σH (9 : Fin 10) then σH (2 : Fin 10) else σH (9 : Fin 10)
  have hr : r = σH (2 : Fin 10) ∨ r = σH (9 : Fin 10) := by
    dsimp only [r]; split_ifs <;> simp
  have hT : tgtGluonReps (Γ := G) = [r] := (tgtGluonReps_of_one h1').1
  have hI : innerGluonReps (Γ := G) = [] := (tgtGluonReps_of_one h1').2
  unfold pdfTargetMatD wilsonChainMat
  refine congrArg (flatMatD H d) ?_
  erw [hT, hI]
  simp only [List.map_nil, List.map_cons, List.sections, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  erw [hent r hr]
  unfold pdfLineD
  erw [hv]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  erw [heik r hr]
  simp [chainElemsD]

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
  have h3 := (pdfThreeLegTarget_wilson_relabel (σV := σV) (σH := σH) f left anti).1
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
    erw [ite_eq_left htg]
    rfl
  have hpm : (Term.base k R).propMom (σH (wilsonPropEnd left)) L =
      lineMomentum R k.q (σH (wilsonPropEnd left)) L := by
    simp [Term.propMom, Term.base, MomSub.id_apply]
  unfold preIntegrandD
  rw [ite_eq_left (by simp [Term.base, hk])]
  unfold pdfPreIntegrandD
  rw [hc, ht]
  simp only [List.head?_cons, List.getLast?_singleton, hft, h3, ite_true]
  erw [eikLinesD_wilson_relabel, hpm]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => congrArg₂ (· * ·) rfl ?_)
  refine congrFun (congrFun ?_ _) _
  erw [pdfTargetMatD_wilson_relabel f left anti (Term.base k R) ⟨0, L, 0, true⟩ η d
    (wilsonChainEnds anti).1 (wilsonChainEnds anti).2, hql _ (Or.inl rfl), hql _ (Or.inr rfl)]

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
  unfold closedFermionLoops
  rw [filter_eq_nil_of_none]
  · rfl
  · intro h _
    obtain ⟨a, rfl⟩ := σH.surjective h
    have : σH a ∉ walkQuark (Γ := (orderOneWilsonGraph f left anti).relabel σV σH)
        ((orderOneWilsonGraph f left anti).relabel σV σH).g.nH (σH a) := by
      erw [walkQuark_unrelabel hslots]
      intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact hacyclic a (σH.injective he ▸ hb)
    simp [this]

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
    intro a ha b hb hab
    have hva : (orderOneWilsonGraph f left anti).g.vtx a = (0 : Fin 4) := by simpa [hList] using ha
    have hvb : (orderOneWilsonGraph f left anti).g.vtx b = (0 : Fin 4) := by simpa [hList] using hb
    have hf2 := f.isLt
    revert ha hb hab hva hvb
    cases left <;> cases anti <;> fin_cases a <;> fin_cases b <;>
      simp [targetLegOrderKey, FieldKind.dual] <;> omega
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
