import DISFact.Assembly.HardKernelRealPdfRelabel
import DISFact.Assembly.PdfTwoGraphs

/-!
# [P4.h12.a.t] Colour, Wilson lines and quark chain of the graphs `mixG` on a labelling

[P4.h13.reg.c.w] for all graphs with one gluon between quark line and Wilson line [P4.h10.c.d42]: both flows `a`, quark-gluon vertex on the
side `m` and Wilson-line vertex on the side `s` of the cut.
-/

namespace DISFact.WilsonOne

open Complex _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderOne
  _root_.DISFact.RegionReal CutGraph

variable {nf : ℕ}

/-- **[P4.h12.a.t.d1]** The graphs with one gluon between quark line and Wilson line. -/
abbrev xG (a : Bool) (f : Fin nf) (m s : Bool) : CutGraph nf := PdfTwo.mixG f a m s

/-- **[P4.h12.a.t.d1a]** The end of the gluon that enters the Wilson-line propagator. -/
def es (s : Bool) : Fin 12 := bif s then 8 else 11

variable (a : Bool) (f : Fin nf) (m s : Bool) {σV : Equiv.Perm (Fin (xG a f m s).g.nV)} {σH : Equiv.Perm (Fin (xG a f m s).g.nH)}

/-- **[P4.h12.a.t.g2]** Each vertex carries each species at most once, apart from the Wilson vertex. -/
theorem xG_slots (v : Fin 5) (g : FieldKind nf) (hv : v ≠ 3 ∨ g ≠ .eikonal := by first | exact .inl (by decide) | exact .inr (by simp)) :
    ((hList (xG a f m s) v).filter fun h => (xG a f m s).g.field h = g).length ≤ 1 := by
  by_cases h3 : v = 3
  · subst h3
    have hg := hv.resolve_left (fun h => h rfl)
    cases a <;> cases g <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual] at hg ⊢
  · refine slots_of_nodup ?_ g
    cases a <;> fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual] at h3 ⊢

/-- **[P4.h12.a.t.h17]** The eikonal slots of [P4.h12.a.t.d1]: one at each operator, two at the
emission. -/
theorem eikonal_slots_xG :
    (hList (xG a f m s) (1 : Fin 5)).filter
        (fun h => decide ((xG a f m s).g.field h = .eikonal)) = [(3 : Fin 12)] ∧
      (hList (xG a f m s) (2 : Fin 5)).filter
        (fun h => decide ((xG a f m s).g.field h = .eikonal)) = [(5 : Fin 12)] ∧
      (hList (xG a f m s) (3 : Fin 5)).filter
        (fun h => decide ((xG a f m s).g.field h = .eikonal)) =
          [(6 : Fin 12), (7 : Fin 12)] := by
  cases a <;> cases m <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]

/-- **[P4.h12.a.t.h18]** The Wilson steps of [P4.h12.a.t.d1] transport along a relabelling. -/
theorem eikNext_xG_relabel (e : Fin 12) (he : RegionReal.IsWilsonEnd e) :
    eikNext (Γ := (xG a f m s).relabel σV σH) (σH e) =
        (eikNext (Γ := xG a f m s) e).map σH ∧
      ∀ e', eikNext (Γ := xG a f m s) e = some e' → RegionReal.IsWilsonEnd e' := by
  obtain ⟨-, -, h3⟩ := eikonal_slots_xG a f m s
  have hR := filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
    (3 : Fin 5) h3
  have h78 : σH (6 : Fin 12) ≠ σH (7 : Fin 12) :=
    σH.injective.ne (show (6 : Fin 12) ≠ 7 by decide)
  have f0 : findField (xG a f m s) (3 : Fin 5) .eikonal 0 = some (6 : Fin 12) := by
    unfold findField; rw [h3]; rfl
  have f1 : findField (xG a f m s) (3 : Fin 5) .eikonal 1 = some (7 : Fin 12) := by
    unfold findField; rw [h3]; rfl
  have kin : ∀ (e y : Fin 12) (v : Fin 5), (xG a f m s).g.pair e = y →
      (xG a f m s).g.vtx y = v →
      ((xG a f m s).relabel σV σH).g.pair (σH e) = σH y ∧
      ((xG a f m s).relabel σV σH).g.vtx (σH y) = σV v ∧
      ((xG a f m s).relabel σV σH).g.kind (σV v) =
        (xG a f m s).g.kind v := by
    rintro e y v rfl rfl
    exact ⟨relabel_pair .., relabel_vtx .., relabel_kind ..⟩
  have hR0 : (findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (6 : Fin 12)) ∧
      findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (7 : Fin 12))) ∨
      (findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (7 : Fin 12)) ∧
      findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (6 : Fin 12))) := by
    unfold findField
    rcases hR with hR | hR
    · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
    · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
  have step : ∀ e y z : Fin 12, (xG a f m s).g.pair e = y →
      (y = 6 ∧ z = 7 ∨ y = 7 ∧ z = 6) →
      eikNext (Γ := (xG a f m s).relabel σV σH) (σH e) = some (σH z) ∧
        eikNext (Γ := xG a f m s) e = some z := by
    intro e y z hy hz
    have hv : (xG a f m s).g.vtx y = (3 : Fin 5) := by
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    obtain ⟨p1, p2, p3⟩ := kin e y 3 hy hv
    have hw' : ((xG a f m s).relabel σV σH).g.vtx
        (((xG a f m s).relabel σV σH).g.pair (σH e)) = σV (3 : Fin 5) :=
      (congrArg _ p1).trans p2
    have h1 := eikNext_of_slots (Γ := xG a f m s)
      ((congrArg _ hy).trans hv) rfl f0 f1
    rw [hy] at h1
    constructor
    · rcases hR0 with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · have h2 := eikNext_of_slots (Γ := (xG a f m s).relabel σV σH)
          hw' p3 g0 g1
        rw [p1] at h2
        refine h2.trans ?_
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_left rfl
        · exact ite_eq_right h78
      · have h2 := eikNext_of_slots (Γ := (xG a f m s).relabel σV σH)
          hw' p3 g0 g1
        rw [p1] at h2
        refine h2.trans ?_
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_right h78.symm
        · exact ite_eq_left rfl
    · refine h1.trans ?_
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ite_eq_left rfl
      · exact ite_eq_right (show (6 : Fin 12) ≠ 7 by decide)
  have stop : ∀ (e y : Fin 12) (v : Fin 5), (xG a f m s).g.pair e = y →
      (xG a f m s).g.vtx y = v →
      (xG a f m s).g.kind v ≠ .eikonalG →
      eikNext (Γ := (xG a f m s).relabel σV σH) (σH e) = none ∧
        eikNext (Γ := xG a f m s) e = none := by
    intro e y v hy hv hk
    obtain ⟨p1, p2, p3⟩ := kin e y v hy hv
    exact ⟨eikNext_none_of (Γ := (xG a f m s).relabel σV σH)
        ((congrArg _ p1).trans p2) (fun h => hk (p3.symm.trans h)),
      eikNext_none_of (Γ := xG a f m s) ((congrArg _ hy).trans hv) hk⟩
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨a, b⟩ := step 3 6 7 (by cases a <;> cases m <;> cases s <;> rfl) (Or.inl ⟨rfl, rfl⟩)
    refine ⟨a.trans (by rw [b]; rfl), fun e' h => ?_⟩
    rw [b] at h; cases h; exact Or.inr (Or.inr (Or.inr rfl))
  · obtain ⟨a, b⟩ := step 5 7 6 (by cases a <;> cases m <;> cases s <;> rfl) (Or.inr ⟨rfl, rfl⟩)
    refine ⟨a.trans (by rw [b]; rfl), fun e' h => ?_⟩
    rw [b] at h; cases h; exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨a, b⟩ := stop 6 3 1 (by cases a <;> cases m <;> cases s <;> rfl) rfl (by simp)
    exact ⟨a.trans (by rw [b]; rfl), fun e' h => by rw [b] at h; cases h⟩
  · obtain ⟨a, b⟩ := stop 7 5 2 (by cases a <;> cases m <;> cases s <;> rfl) rfl (by simp)
    exact ⟨a.trans (by rw [b]; rfl), fun e' h => by rw [b] at h; cases h⟩

/-- **[P4.h12.a.t.h19]** Walks from the operators of [P4.h12.a.t.d1] transport along a relabelling. -/
theorem eikChain_xG_relabel (e : Fin 12) (he : RegionReal.IsWilsonEnd e) (n : ℕ) :
    eikChain (Γ := (xG a f m s).relabel σV σH) n (σH e) =
      (eikChain (Γ := xG a f m s) n e).map σH :=
  eikChain_relabel (Γ := xG a f m s) (fun e => RegionReal.IsWilsonEnd e)
    (fun e h => (eikNext_xG_relabel a f m s e h).1)
    (fun e e' h => (eikNext_xG_relabel (σV := σV) (σH := σH) a f m s e h).2 e') n e he

/-- **[P4.h12.a.t.h20]** First eikonal slot at an operator of [P4.h12.a.t.d1]. -/
theorem findField_op_xG (v : Fin 5)
    (hv : isPdfOp (Γ := xG a f m s) v = true) :
    ∃ e : Fin 12, RegionReal.IsWilsonEnd e ∧
      findField (xG a f m s) v .eikonal 0 = some e ∧
      findField ((xG a f m s).relabel σV σH) (σV v) .eikonal 0 =
        some (σH e) := by
  obtain ⟨h1, h2, -⟩ := eikonal_slots_xG a f m s
  have key : ∀ (v : Fin 5) (x : Fin 12), RegionReal.IsWilsonEnd x →
      (hList (xG a f m s) v).filter
        (fun h => decide ((xG a f m s).g.field h = .eikonal)) = [x] →
      ∃ e : Fin 12, RegionReal.IsWilsonEnd e ∧
        findField (xG a f m s) v .eikonal 0 = some e ∧
        findField ((xG a f m s).relabel σV σH) (σV v) .eikonal 0 =
          some (σH e) := by
    intro v x hx hl
    refine ⟨x, hx, by unfold findField; rw [hl]; rfl, ?_⟩
    unfold findField
    erw [filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hl]
    rfl
  fin_cases v
  · simp [isPdfOp] at hv
  · exact key 1 3 (Or.inl rfl) h1
  · exact key 2 5 (Or.inr (Or.inl rfl)) h2
  · simp [isPdfOp] at hv
  · simp [isPdfOp] at hv

/-- **[P4.h12.a.t.h21]** The near-end test [GE.E9a] transports along a relabelling. -/
theorem eikNear_xG_relabel (h : Fin 12) :
    eikNear (Γ := (xG a f m s).relabel σV σH) (σH h) =
      eikNear (Γ := xG a f m s) h := by
  unfold eikNear
  refine any_vertices_relabel _ _ fun v => ?_
  rw [isPdfOp_relabel]
  cases hv : isPdfOp (Γ := xG a f m s) v with
  | false => rfl
  | true =>
    obtain ⟨e, he, h1, h2⟩ := findField_op_xG (σV := σV) (σH := σH) a f m s v hv
    simp only [Bool.true_and]
    erw [h2, h1]
    dsimp only
    erw [eikChain_xG_relabel a f m s e he]
    exact contains_map_relabel _ _

/-- **[P4.h12.a.t.h22]** The near slot at the emission: `7` for an emission left of the cut, `6` for
one on the right. -/
theorem eikNear_xG :
    eikNear (Γ := xG a f m s) (6 : Fin 12) = !s ∧
      eikNear (Γ := xG a f m s) (7 : Fin 12) = s ∧
      eikNear (Γ := xG a f m s) (3 : Fin 12) = true ∧
      eikNear (Γ := xG a f m s) (5 : Fin 12) = true := by
  cases a <;> cases m <;> cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **[P4.h12.a.t.h23]** The Wilson generator of [P4.h12.a.t.d1] transports along a relabelling. -/
theorem eikonalVertexColor_xG_relabel (σ : Assign (xG a f m s)) :
    eikonalVertexColor (Γ := (xG a f m s).relabel σV σH)
        (fun e => σ (σH.symm e)) (σH (6 : Fin 12)) (σH (7 : Fin 12)) (σH (8 : Fin 12)) =
      eikonalVertexColor (Γ := xG a f m s) σ
        (6 : Fin 12) (7 : Fin 12) (8 : Fin 12) := by
  have hcol (e : Fin 12) :
      col3 (((xG a f m s).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        col3 ((xG a f m s).g.field e) (σ e).2 := by
    change col3 ((xG a f m s).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hadj (e : Fin 12) :
      adjOf (((xG a f m s).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        adjOf ((xG a f m s).g.field e) (σ e).2 := by
    change adjOf ((xG a f m s).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hslot : ∀ x : Fin 12, ∀ v : Fin 5,
      isPdfOp (Γ := xG a f m s) v = true →
      ((findField ((xG a f m s).relabel σV σH) (σV v) .eikonal 0).any
        fun e => (eikChain (Γ := (xG a f m s).relabel σV σH)
          ((xG a f m s).relabel σV σH).g.nH e).contains (σH x)) =
      ((findField (xG a f m s) v .eikonal 0).any
        fun e => (eikChain (Γ := xG a f m s)
          (xG a f m s).g.nH e).contains x) := by
    intro x v hv
    obtain ⟨e, he, h1, h2⟩ := findField_op_xG (σV := σV) (σH := σH) a f m s v hv
    refine (congrArg (Option.any fun e => (eikChain
      (Γ := (xG a f m s).relabel σV σH)
      ((xG a f m s).relabel σV σH).g.nH e).contains (σH x)) h2).trans
      (Eq.trans ?_ (congrArg (Option.any fun e => (eikChain (Γ := xG a f m s)
        (xG a f m s).g.nH e).contains x) h1).symm)
    exact (congrArg (fun l => List.contains l (σH x))
      (eikChain_xG_relabel (σV := σV) (σH := σH) a f m s e he _)).trans
        (contains_map_relabel (σV := σV) _ _)
  have hq : ∀ v : Fin 5,
      ((hList ((xG a f m s).relabel σV σH) (σV v)).any fun h =>
        match ((xG a f m s).relabel σV σH).g.field h with
        | .quark _ => true | _ => false) =
      ((hList (xG a f m s) v).any fun h =>
        match (xG a f m s).g.field h with
        | .quark _ => true | _ => false) := by
    intro v
    refine ((hList_relabel_perm (xG a f m s) σV σH v).any_eq).trans ?_
    erw [List.any_map]
    refine List.any_congr rfl fun h => ?_
    exact congrArg (fun g : FieldKind nf => match g with | .quark _ => true | _ => false)
      (relabel_field (Γ := xG a f m s) (σV := σV) (σH := σH) h)
  have hto : ∀ x : Fin 12, wTowards ((xG a f m s).relabel σV σH) (σH x) =
      wTowards (xG a f m s) x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    have hq' := hq v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (xG a f m s).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | gluon => rfl
      | quark g => exact congrArg₂ (· && ·) hq' (hs rfl)
      | antiquark g => exact congrArg₂ (· && ·) hq' (hs rfl)
    | _ => rfl
  have han : ∀ x : Fin 12, wAnti ((xG a f m s).relabel σV σH) (σH x) =
      wAnti (xG a f m s) x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (xG a f m s).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | antiquark g => exact hs rfl
      | _ => rfl
    | _ => rfl
  obtain ⟨n7, n8, -, -⟩ := eikNear_xG a f m s
  have n7' := (eikNear_xG_relabel (σV := σV) (σH := σH) a f m s 6).trans n7
  have n8' := (eikNear_xG_relabel (σV := σV) (σH := σH) a f m s 7).trans n8
  have hw : ∀ x y : Fin 12, wColor (Γ := (xG a f m s).relabel σV σH)
      (fun e => σ (σH.symm e)) (σH x) (σH y) (σH (8 : Fin 12)) =
      wColor (Γ := xG a f m s) σ x y (8 : Fin 12) := by
    intro x y
    unfold wColor
    rw [hto x, han x, hcol x, hcol y, hadj 8]
  have hite : ∀ (b b' : Bool) (x y x' y' : ℂ), b = b' → x = x' → y = y' →
      (if b = true then x else y) = if b' = true then x' else y' := by
    rintro b _ x y _ _ rfl rfl rfl
    rfl
  exact (eikonalVertexColor_eq_wColor _ _ _ _).trans ((hite _ _ _ _ _ _
    (eikNear_xG_relabel (σV := σV) (σH := σH) a f m s 6) (hw 6 7) (hw 7 6)).trans
      (eikonalVertexColor_eq_wColor _ _ _ _).symm)

/-- **[P4.h12.a.t.h41]** Slots of the Wilson emission and of the gluon in a labelling. -/
theorem emission_slots_relabel :
    ((findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (6 : Fin 12)) ∧
      findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (7 : Fin 12))) ∨
      (findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (7 : Fin 12)) ∧
      findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (6 : Fin 12)))) ∧
      findField ((xG a f m s).relabel σV σH) (σV (3 : Fin 5)) .gluon 0 =
        some (σH (8 : Fin 12)) := by
  obtain ⟨-, -, h3⟩ := eikonal_slots_xG a f m s
  have g3 : (hList (xG a f m s) (3 : Fin 5)).filter
      (fun h => decide ((xG a f m s).g.field h = .gluon)) = [(8 : Fin 12)] := by
    cases a <;> cases m <;> cases s <;> rfl
  have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon))
    (3 : Fin 5) g3
  refine ⟨?_, by unfold findField; exact congrArg (fun l => l[0]?) g3'⟩
  unfold findField
  rcases filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
    (3 : Fin 5) h3 with hR | hR
  · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
  · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩

/-- **[P4.h12.a.t.h23a]** The line colour factors are symmetric. -/
theorem xG_colour (σ : Assign (xG a f m s)) (h : Fin 12) :
    pairColorFactor σ ((xG a f m s).g.pair h) = pairColorFactor σ h := by
  have C : ∀ x y : Fin 12, (xG a f m s).g.pair x = y → Tri f ((xG a f m s).g.field x) → pairColorFactor σ x =
      if col3 ((xG a f m s).g.field x) (σ x).2 = col3 ((xG a f m s).g.field y) (σ y).2 then 1 else 0 := by
    rintro x _ rfl ht
    unfold pairColorFactor
    split <;> first
      | rfl
      | (rename_i e
         rcases ht with h | h | h <;> rw [h] at e <;> exact absurd e (by simp))
  have A : ∀ x y : Fin 12, (xG a f m s).g.pair x = y → (xG a f m s).g.field x = .gluon → pairColorFactor σ x =
      if adjOf ((xG a f m s).g.field x) (σ x).2 = adjOf ((xG a f m s).g.field y) (σ y).2 then 1 else 0 := by
    rintro x _ rfl ht
    unfold pairColorFactor
    split <;> first
      | rfl
      | (rename_i e
         rw [ht] at e
         exact absurd e (by simp))
  have hi : (xG a f m s).g.pair ((xG a f m s).g.pair h) = h := (xG a f m s).g.pair_invol h
  have hf : (Tri f ((xG a f m s).g.field h) ∧ Tri f ((xG a f m s).g.field ((xG a f m s).g.pair h))) ∨
      ((xG a f m s).g.field h = .gluon ∧ (xG a f m s).g.field ((xG a f m s).g.pair h) = .gluon) := by
    cases a <;> cases m <;> cases s <;> fin_cases h <;> simp [Tri, FieldKind.dual]
  rcases hf with ⟨x, y⟩ | ⟨x, y⟩
  · rw [C _ _ hi y, C h _ rfl x]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  · rw [A _ _ hi y, A h _ rfl x]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.t.h24]** The colour factor of [P4.h12.a.t.d1] transports along a relabelling. -/
theorem colorFactorD_xG_relabel (t : Term (xG a f m s))
    (t' : Term ((xG a f m s).relabel σV σH))
    (hkin : t'.kin = t.kin) (σ : Assign (xG a f m s)) :
    colorFactorD t' (fun e => σ (σH.symm e) :
      Assign ((xG a f m s).relabel σV σH)) = colorFactorD t σ := by
  have hfix : ∀ h, (xG a f m s).g.pair h ≠ h := by
    intro h; cases a <;> cases m <;> cases s <;> fin_cases h <;> simp (config := {decide := true})
  have hpair := xG_colour a f m s σ
  obtain ⟨e1, e2, e3⟩ := eikonal_slots_xG a f m s
  have hop : ∀ (v : Fin 5) (x y : Fin 12),
      (xG a f m s).g.kind v =
        .pdfOp (ladderParton f a) →
      (hList (xG a f m s) v).filter
        (fun h => decide ((xG a f m s).g.field h = .eikonal)) = [x] →
      (hList (xG a f m s) v).filter
        (fun h => (xG a f m s).g.field h != .eikonal) = [y] →
      vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((xG a f m s).relabel σV σH)) (σV v) =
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
  have hvert : ∀ v : Fin 5, vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((xG a f m s).relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
    intro v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · have h0 : ∀ (G : CutGraph nf) (t : Term G) (τ : Assign G) (w : Fin G.g.nV),
          G.g.kind w = .target → vertexColorFactor t τ w = 1 := by
        intro G t τ w hw
        unfold vertexColorFactor
        simp only [hw, ite_true]
      exact (h0 _ t' _ _ (relabel_kind ..)).trans (h0 _ t σ _ rfl).symm
    · exact hop 1 3 2 (by cases a <;> cases m <;> cases s <;> rfl) e1 (by cases a <;> cases m <;> cases s <;> rfl)
    · exact hop 2 5 4 (by cases a <;> cases m <;> cases s <;> rfl) e2 (by cases a <;> cases m <;> cases s <;> rfl)
    · obtain ⟨h78, h9⟩ := emission_slots_relabel (σV := σV) (σH := σH) a f m s
      have hne : eikNear (Γ := (xG a f m s).relabel σV σH) (σH (6 : Fin 12)) ≠
          eikNear (Γ := (xG a f m s).relabel σV σH) (σH (7 : Fin 12)) := by
        obtain ⟨n7, n8, -, -⟩ := eikNear_xG a f m s
        intro h
        have h' := ((eikNear_xG_relabel a f m s 6).symm.trans h).trans
          (eikNear_xG_relabel a f m s 7)
        rw [n7, n8] at h'
        cases a <;> cases m <;> cases s <;> simp at h'
      have hR : vertexColorFactor t σ (3 : Fin 5) =
          eikonalVertexColor σ (6 : Fin 12) (7 : Fin 12) (8 : Fin 12) :=
        vertexColorFactor_emission t σ rfl
          (by unfold findField; exact congrArg (fun l => l[0]?) e3)
          (by unfold findField; exact congrArg (fun l => l[1]?) e3) (by cases a <;> cases m <;> cases s <;> rfl)
      refine Eq.trans ?_ ((eikonalVertexColor_xG_relabel (σV := σV) (σH := σH)
        a f m s σ).trans hR.symm)
      rcases h78 with ⟨a, b⟩ | ⟨a, b⟩
      · exact vertexColorFactor_emission t' _ (relabel_kind ..) a b h9
      · exact (vertexColorFactor_emission t' _ (relabel_kind ..) a b h9).trans
          (eikonalVertexColor_swap _ _ _ _ hne)
    · exact vertexColorFactor_unrelabel t t' hkin σ (4 : Fin 5) rfl (by simp) fun g => xG_slots a f m s 4 g
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix hpair]
  congr 1
  exact (Fintype.prod_equiv σV _ _ fun v => (hvert v).symm).symm

/-- **[P4.h12.a.t.d2]** The end of the uncut Wilson line at an operator. -/
def une (s : Bool) : Fin 12 := bif s then 3 else 5

set_option maxHeartbeats 800000 in
/-- **[P4.h12.a.t.e1]** The plus momentum of the uncut Wilson line in a labelling: that of the gluon. -/
theorem eikPropagatorPlus_xG_relabel (t : Term ((xG a f m s).relabel σV σH)) (H : HardSplit ((xG a f m s).relabel σV σH)) (y : Fin 12)
    (hy : y = une s ∨ y = (xG a f m s).g.pair (une s)) :
    eikPropagatorPlus t H (σH y) = (t.propMom (σH (es s)) H.loops).plus := by
  have hnear : ∀ y : Fin 12, y = une s ∨ y = (xG a f m s).g.pair (une s) →
      eikNearEnd (Γ := (xG a f m s).relabel σV σH) (σH y) = σH (une s) := by
    intro y hy
    have h0 : eikNearEnd (Γ := xG a f m s) y = une s := by rcases hy with rfl | rfl <;> cases a <;> cases m <;> cases s <;> rfl
    unfold eikNearEnd at h0 ⊢
    rw [eikNear_xG_relabel, relP, ← h0]
    exact (apply_ite σH _ _ _).symm
  obtain ⟨e1, e2, -⟩ := eikonal_slots_xG a f m s
  have hf : ∀ v x : _, (hList (xG a f m s) v).filter (fun h => decide ((xG a f m s).g.field h = .eikonal)) = [x] →
      findField ((xG a f m s).relabel σV σH) (σV v) .eikonal 0 = some (σH x) := fun v x hl => by
    have h1 := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hl
    unfold findField
    exact congrArg (fun l => l[0]?) h1
  have hu : RegionReal.IsWilsonEnd (une s) := by cases s <;> simp [RegionReal.IsWilsonEnd, une]
  have ho : eikOuterGluons (Γ := (xG a f m s).relabel σV σH) (σH (une s)) = [σH (8 : Fin 12)] := by
    refine eikOuterGluons_one (Γ := (xG a f m s).relabel σV σH) (v := σV (bif s then 1 else 2 : Fin 5)) (w := σV (3 : Fin 5))
      (e' := σH (bif s then 7 else 6 : Fin 12)) (Nat.le_of_ble_eq_true rfl) ((isPdfOp_relabel _).trans (by cases a <;> cases m <;> cases s <;> rfl))
      (hf _ _ ?_) ((isCut_relabel ..).trans (by cases a <;> cases m <;> cases s <;> rfl)) ((eikNext_xG_relabel a f m s (une s) hu).1.trans ?_)
      ((isCut_relabel ..).trans (by cases a <;> cases m <;> cases s <;> rfl)) ((relVP (Γ := xG a f m s) (une s)).trans (congrArg σV (by cases a <;> cases m <;> cases s <;> rfl)))
      (relK (Γ := xG a f m s) (3 : Fin 5)) (emission_slots_relabel a f m s).2
    · cases s
      · exact e2
      · exact e1
    · cases a <;> cases m <;> cases s <;> rfl
  have ho' : eikOuterGluons (Γ := (xG a f m s).relabel σV σH) (σH y) = [σH (8 : Fin 12)] := by
    refine Eq.trans ?_ ho
    unfold eikOuterGluons
    rw [hnear y hy, hnear _ (.inl rfl)]
  have hE : eikEmissions (Γ := (xG a f m s).relabel σV σH) (σH y) = [σH (es s)] := by
    unfold eikEmissions
    rw [ho']
    refine congrArg (fun x => [x]) (?_ : (if ((xG a f m s).relabel σV σH).side (((xG a f m s).relabel σV σH).g.vtx (σH (8 : Fin 12))) = true
      then σH (8 : Fin 12) else ((xG a f m s).relabel σV σH).g.pair (σH (8 : Fin 12))) = σH (es s))
    have hs : ((xG a f m s).relabel σV σH).side (((xG a f m s).relabel σV σH).g.vtx (σH (8 : Fin 12))) = s :=
      (side_vtx_relabel ..).trans rfl
    rw [hs, relP]
    cases a <;> cases m <;> cases s <;> rfl
  unfold eikPropagatorPlus eikPlusAt
  rw [hE]
  exact (ite_eq_right Bool.false_ne_true).trans (add_zero _)

/-- **[P4.h12.a.t.e2]** The eikonal lines [GE.E32d] of a labelling: the single uncut propagator. -/
theorem eikLinesD_xG_relabel (t : Term ((xG a f m s).relabel σV σH)) (H : HardSplit ((xG a f m s).relabel σV σH)) (η : ℝ) :
    eikLinesD t H η = Model.SM.eikonalProp s (t.propMom (σH (es s)) H.loops).plus η := by
  have hp : ∀ e : Fin 12, e = une s ∨ e = (xG a f m s).g.pair (une s) →
      Model.SM.eikonalProp (((xG a f m s).relabel σV σH).side (((xG a f m s).relabel σV σH).g.vtx (σH e)))
          (eikPropagatorPlus t H (σH e)) η = Model.SM.eikonalProp s (t.propMom (σH (es s)) H.loops).plus η := by
    intro e he
    have hs : ((xG a f m s).relabel σV σH).side (((xG a f m s).relabel σV σH).g.vtx (σH e)) = s := by
      refine (side_vtx_relabel ..).trans ?_
      rcases he with rfl | rfl <;> cases a <;> cases m <;> cases s <;> rfl
    rw [hs, eikPropagatorPlus_xG_relabel a f m s t H e he]
  have hab : une s ≠ (xG a f m s).g.pair (une s) := by
    cases m <;> cases s <;> first | exact (show (5 : Fin 12) ≠ 7 by decide) | exact (show (3 : Fin 12) ≠ 6 by decide)
  refine eikLinesD_of_single t H η (a := σH (une s)) (b := σH ((xG a f m s).g.pair (une s))) (σH.injective.ne hab)
    (relP _) ((relP _).trans (congrArg σH ((xG a f m s).g.pair_invol _)))
    ((relF _).trans (by cases a <;> cases m <;> cases s <;> rfl)) ((relF _).trans (by cases a <;> cases m <;> cases s <;> rfl))
    ((isCut_relabel ..).trans (by cases a <;> cases m <;> cases s <;> rfl)) ((isCut_relabel ..).trans (by cases a <;> cases m <;> cases s <;> rfl)) ?_
    (hp _ (Or.inl rfl)) (hp _ (Or.inr rfl))
  intro y hy
  obtain ⟨e, rfl⟩ := σH.surjective y
  have hf : (xG a f m s).g.field e = .eikonal := (relF e).symm.trans hy
  have hcl : e = une s ∨ e = (xG a f m s).g.pair (une s) ∨ Canon.isCut (xG a f m s) e = true := by
    revert hf
    change Fin 12 at e
    cases a <;> cases m <;> cases s <;> fin_cases e <;> simp (config := {decide := true}) [une, Canon.isCut, FieldKind.dual]
  rcases hcl with h | h | h
  · exact Or.inl (congrArg σH h)
  · exact Or.inr (Or.inl (congrArg σH h))
  · exact Or.inr (Or.inr ((isCut_relabel ..).trans h))

/-- **[P4.h12.a.t.d3]** The quark half-edge at the target. -/
def ha (a : Bool) : Fin 12 := bif a then 1 else 0

/-- **[P4.h12.a.t.d3]** The quark half-edge at the second operator of the chain. -/
def hb (a : Bool) : Fin 12 := bif a then 2 else 4

/-- **[P4.h12.a.t.d3]** The quark half-edge at the emission. -/
def md (a : Bool) : Fin 12 := bif a then 9 else 10

/-- **[P4.h12.a.t.d3]** The quark half-edges after the first one on the two pieces of the chain. -/
def xa (a m : Bool) : List (Fin 12) := bif xor a m then [md a] else []

/-- **[P4.h12.a.t.d3]** The second piece. -/
def xb (a m : Bool) : List (Fin 12) := bif xor a m then [] else [md a]

/-- **[P4.h12.a.t.d3]** Last half-edge of the first piece. -/
def la (a m : Bool) : Fin 12 := bif xor a m then md a else ha a

/-- **[P4.h12.a.t.d3]** Last half-edge of the second piece. -/
def lb (a m : Bool) : Fin 12 := bif xor a m then hb a else md a

/-- **[P4.h12.a.t.g3]** The walks [GE.E12a]. -/
theorem xG_walks : walkQuark (Γ := xG a f m s) 12 (ha a) = xa a m ∧ walkQuark (Γ := xG a f m s) 12 (hb a) = xb a m := by
  cases a <;> cases m <;> cases s <;> constructor <;> simp (config := {decide := true})
    [xa, xb, ha, hb, md, FieldKind.dual, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]

/-- **[P4.h12.a.t.g4]** No quark walk is closed. -/
theorem xG_acyclic (h : Fin 12) : h ∉ walkQuark (Γ := xG a f m s) 12 h := by
  cases a <;> cases m <;> cases s <;> fin_cases h <;> simp (config := {decide := true})
    [FieldKind.dual, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]

/-- **[P4.h12.a.t.g5]** The kinds of the vertices. -/
theorem xG_kinds (v : Fin 5) : ((xG a f m s).g.kind v = .target ↔ v = 0) ∧
    (isPdfOp (Γ := xG a f m s) v = true ↔ v = (bif a then 2 else 1 : Fin 5) ∨ v = (bif a then 1 else 2 : Fin 5)) ∧
      ((xG a f m s).g.kind v = .target ∨ isPdfOp (Γ := xG a f m s) v = true ∨ (xG a f m s).g.kind v = .eikonalG ∨
        ((xa a m ++ xb a m).any (fun h : Fin 12 => (xG a f m s).g.vtx h == v) = true ∧ ∃ g, (xG a f m s).g.kind v = .qqg g)) := by
  cases a <;> cases m <;> cases s <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp, xa, xb, md, ladderParton]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.t.g6]** The chain [GE.E32] of a labelling. -/
theorem pdfChain_xG_relabel (t : Term ((xG a f m s).relabel σV σH)) {ξ : ℝ}
    (hk : t.kin.pdf = some (ladderParton f a, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some (((ha a :: xa a m).map σH : List (Fin 12)), ((hb a :: xb a m).map σH : List (Fin 12)), 1) := by
  have hu : ∀ v g, ((hList (xG a f m s) v).filter fun h => (xG a f m s).g.field h = .quark g).length ≤ 1 :=
    fun v g => xG_slots a f m s v _ (.inr (by simp))
  obtain ⟨w1, w2⟩ := xG_walks a f m s
  have hq : ∀ (v : Fin 5) (x : Fin 12),
      (hList (xG a f m s) v).filter (fun h => match (xG a f m s).g.field h with | .quark _ => true | _ => false) = [x] →
      (hList ((xG a f m s).relabel σV σH) (σV v)).filter (fun h =>
        match ((xG a f m s).relabel σV σH).g.field h with | .quark _ => true | _ => false) = [σH x] := fun v x hl =>
    filter_relabel_single (σV := σV) (σH := σH)
      (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl
  have hvp : ∀ e : Fin 12, ((xG a f m s).relabel σV σH).g.vtx (((xG a f m s).relabel σV σH).g.pair (σH e)) =
      σV ((xG a f m s).g.vtx ((xG a f m s).g.pair e)) := fun e => relVP (Γ := xG a f m s) (σV := σV) (σH := σH) e
  have hk1 : ∀ y, ∃ v : Fin 5, σV v = y := σV.surjective
  refine pdfChain_of_walksW t hk (by cases a <;> simp [ladderParton]) hp
    (vT := σV (0 : Fin 5)) (vA := σV (bif a then 2 else 1 : Fin 5)) (vB := σV (bif a then 1 else 2 : Fin 5)) (qA := σH (ha a)) (qB := σH (hb a))
    (wA := (xa a m).map σH) (wB := (xb a m).map σH)
    (lA := σH (la a m)) (lB := σH (lb a m))
    ?_ ?_ ?_ ?_ ?_ ?_ (hq _ _ ?_) (hq _ _ ?_) ?_ ?_ (by cases a <;> cases m <;> cases s <;> rfl) (by cases a <;> cases m <;> cases s <;> rfl) ?_ ?_ ?_
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    exact (Iff.of_eq (congrArg (· = VertexKind.target) (relK (Γ := xG a f m s) (σV := σV) (σH := σH) v))).trans
      ((xG_kinds a f m s v).1.trans σV.injective.eq_iff.symm)
  · exact ((hList_relabel_perm (xG a f m s) σV σH (0 : Fin 5)).length_eq.trans (List.length_map _)).trans rfl
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    exact (Iff.of_eq (congrArg (· = true) (isPdfOp_relabel (Γ := xG a f m s) (σV := σV) (σH := σH) v))).trans
      ((xG_kinds a f m s v).2.1.trans (or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm))
  · exact σV.injective.ne (show (bif a then 2 else 1 : Fin 5) ≠ (bif a then 1 else 2 : Fin 5) by cases a <;> decide)
  · exact (relK _).trans (by cases a <;> rfl)
  · exact (relK _).trans (by cases a <;> rfl)
  · cases a <;> simp (config := {decide := true}) [ha, hList, List.finRange_succ, List.filter, FieldKind.dual]
  · cases a <;> simp (config := {decide := true}) [hb, hList, List.finRange_succ, List.filter, FieldKind.dual]
  · exact (walkQuark_unrelabel hu _ _).trans (congrArg (List.map σH) w1)
  · exact (walkQuark_unrelabel hu _ _).trans (congrArg (List.map σH) w2)
  · exact (hvp _).trans (congrArg σV (by cases a <;> cases m <;> cases s <;> rfl))
  · exact (hvp _).trans (congrArg σV (by cases a <;> cases m <;> cases s <;> rfl))
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    rcases (xG_kinds a f m s v).2.2 with h | h | h | ⟨h, g, h'⟩
    · exact .inl ((relK (Γ := xG a f m s) (σV := σV) (σH := σH) v).trans h)
    · exact .inr (.inl ((isPdfOp_relabel (Γ := xG a f m s) (σV := σV) (σH := σH) v).trans h))
    · exact .inr (.inr (.inl ((relK (Γ := xG a f m s) (σV := σV) (σH := σH) v).trans h)))
    · refine .inr (.inr (.inr ⟨?_, g, (relK (Γ := xG a f m s) (σV := σV) (σH := σH) v).trans h'⟩))
      rw [List.any_eq_true] at h ⊢
      obtain ⟨x, hx, hxv⟩ := h
      refine ⟨σH x, by have h := List.mem_map_of_mem (f := σH) hx; rwa [List.map_append] at h, ?_⟩
      exact beq_iff_eq.2 ((relV (Γ := xG a f m s) (σV := σV) (σH := σH) x).trans (congrArg σV (beq_iff_eq.1 hxv)))

end DISFact.WilsonOne
