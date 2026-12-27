import DISFact.Assembly.HardKernelRealPdfRoute
import DISFact.Assembly.OrderOneRelabelWilson
import DISFact.Assembly.PdfTwoEmission

/-!
# [P4.h13.reg.c.w] Colour, Wilson lines and quark chain of the one-gluon PDF graphs on a labelling

As [P4.h8.r2] for the graphs with one Wilson emission and one quark-gluon vertex, `wG f b` [P4.h13.reg.c.v.d2].
-/

namespace DISFact.RegionReal

open Complex _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderOne CutGraph

variable {nf : ℕ}

section Chain

variable {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.w.g1]** The chain [GE.E32] of a PDF graph with a two-leg target, from the two operators `vA`,
`vB`, the quark half-edges `qA`, `qB` and their walks. -/
theorem pdfChain_of_walksW (t : Term Γ) {a : Parton nf} {ξ : ℝ} (hk : t.kin.pdf = some (a, ξ))
    (ha : a ≠ .gluon) (hp : t.pairProj = []) {vT vA vB : Fin Γ.g.nV} {qA qB lA lB : Fin Γ.g.nH}
    {wA wB : List (Fin Γ.g.nH)} (hT : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (h2 : (hList Γ vT).length = 2)
    (hop : ∀ v, isPdfOp (Γ := Γ) v = true ↔ v = vA ∨ v = vB) (hAB : vA ≠ vB)
    (hkA : Γ.g.kind vA = .pdfOp a) (hkB : Γ.g.kind vB = .pdfOp a)
    (hqA : (hList Γ vT).filter (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      [qA])
    (hqB : (hList Γ vB).filter (fun h => match Γ.g.field h with | .quark _ => true | _ => false) =
      [qB])
    (hwA : walkQuark (Γ := Γ) Γ.g.nH qA = wA) (hwB : walkQuark (Γ := Γ) Γ.g.nH qB = wB)
    (hlA : (qA :: wA).getLast?.getD qA = lA) (hlB : (qB :: wB).getLast?.getD qB = lB)
    (hvA : Γ.g.vtx (Γ.g.pair lA) = vA) (hvB : Γ.g.vtx (Γ.g.pair lB) = vT)
    (hall : ∀ v, Γ.g.kind v = .target ∨ isPdfOp (Γ := Γ) v = true ∨ Γ.g.kind v = .eikonalG ∨
      ((wA ++ wB).any (fun h => Γ.g.vtx h == v) = true ∧ ∃ f, Γ.g.kind v = .qqg f)) :
    pdfChain t = some (qA :: wA, qB :: wB, 1) := by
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
  cases a with
  | gluon => exact absurd rfl ha
  | quark g =>
    unfold pdfChain
    simp only [hk, hT']
    erw [f1]
    simp only [hwA, hlA, hvA, hfind]
    erw [f2]
    simp only [hwB, hlB]
    refine ite_eq_left ?_
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨by simp [h2], by simp [hp]⟩, by simp [hlen]⟩, by simp [hkA]⟩, by simp [hkB]⟩,
      by simp [hvB, (hT vT).2 rfl]⟩, List.all_eq_true.2 fun v _ => ?_⟩
    rcases hall v with h | h | h | ⟨h, f, h'⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp only [List.tail_cons, h, h', Bool.true_and, Bool.or_true]
  | antiquark g =>
    unfold pdfChain
    simp only [hk, hT', antiquarkOpSign]
    erw [f1]
    simp only [hwA, hlA, hvA, hfind]
    erw [f2]
    simp only [hwB, hlB]
    refine ite_eq_left ?_
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨by simp [h2], by simp [hp]⟩, by simp [hlen]⟩, by simp [hkA]⟩, by simp [hkB]⟩,
      by simp [hvB, (hT vT).2 rfl]⟩, List.all_eq_true.2 fun v _ => ?_⟩
    rcases hall v with h | h | h | ⟨h, f, h'⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp only [List.tail_cons, h, h', Bool.true_and, Bool.or_true]

end Chain

/-- **[P4.h13.reg.c.w.d1]** The eikonal half-edges. -/
def IsWilsonEnd (h : Fin 12) : Prop := h = 3 ∨ h = 5 ∨ h = 6 ∨ h = 7

variable (f : Fin nf) (b : Bool) {σV : Equiv.Perm (Fin (wG f b).g.nV)} {σH : Equiv.Perm (Fin (wG f b).g.nH)}

/-- **[P4.h13.reg.c.w.g2]** Each vertex carries each species at most once, apart from the Wilson vertex. -/
theorem wG_slots (v : Fin 5) (g : FieldKind nf) (hv : v ≠ 3 ∨ g ≠ .eikonal := by first | exact .inl (by decide) | exact .inr (by simp)) :
    ((hList (wG f b) v).filter fun h => (wG f b).g.field h = g).length ≤ 1 := by
  by_cases h3 : v = 3
  · subst h3
    have hg := hv.resolve_left (fun h => h rfl)
    cases g <;> simp (config := {decide := true}) [hList, List.finRange_succ] at hg ⊢
  · refine slots_of_nodup ?_ g
    fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ] at h3 ⊢

/-- **[P4.h13.reg.c.w.h17]** The eikonal slots of [P4.h13.reg.c.v.d2]: one at each operator, two at the
emission. -/
theorem eikonal_slots_wG :
    (hList (wG f b) (1 : Fin 5)).filter
        (fun h => decide ((wG f b).g.field h = .eikonal)) = [(3 : Fin 12)] ∧
      (hList (wG f b) (2 : Fin 5)).filter
        (fun h => decide ((wG f b).g.field h = .eikonal)) = [(5 : Fin 12)] ∧
      (hList (wG f b) (3 : Fin 5)).filter
        (fun h => decide ((wG f b).g.field h = .eikonal)) =
          [(6 : Fin 12), (7 : Fin 12)] := by
  cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]

/-- **[P4.h13.reg.c.w.h18]** The Wilson steps of [P4.h13.reg.c.v.d2] transport along a relabelling. -/
theorem eikNext_wG_relabel (e : Fin 12) (he : IsWilsonEnd e) :
    eikNext (Γ := (wG f b).relabel σV σH) (σH e) =
        (eikNext (Γ := wG f b) e).map σH ∧
      ∀ e', eikNext (Γ := wG f b) e = some e' → IsWilsonEnd e' := by
  obtain ⟨-, -, h3⟩ := eikonal_slots_wG f b
  have hR := filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
    (3 : Fin 5) h3
  have h78 : σH (6 : Fin 12) ≠ σH (7 : Fin 12) :=
    σH.injective.ne (show (6 : Fin 12) ≠ 7 by decide)
  have f0 : findField (wG f b) (3 : Fin 5) .eikonal 0 = some (6 : Fin 12) := by
    unfold findField; rw [h3]; rfl
  have f1 : findField (wG f b) (3 : Fin 5) .eikonal 1 = some (7 : Fin 12) := by
    unfold findField; rw [h3]; rfl
  have kin : ∀ (e y : Fin 12) (v : Fin 5), (wG f b).g.pair e = y →
      (wG f b).g.vtx y = v →
      ((wG f b).relabel σV σH).g.pair (σH e) = σH y ∧
      ((wG f b).relabel σV σH).g.vtx (σH y) = σV v ∧
      ((wG f b).relabel σV σH).g.kind (σV v) =
        (wG f b).g.kind v := by
    rintro e y v rfl rfl
    exact ⟨relabel_pair .., relabel_vtx .., relabel_kind ..⟩
  have hR0 : (findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (6 : Fin 12)) ∧
      findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (7 : Fin 12))) ∨
      (findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (7 : Fin 12)) ∧
      findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (6 : Fin 12))) := by
    unfold findField
    rcases hR with hR | hR
    · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
    · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
  have step : ∀ e y z : Fin 12, (wG f b).g.pair e = y →
      (y = 6 ∧ z = 7 ∨ y = 7 ∧ z = 6) →
      eikNext (Γ := (wG f b).relabel σV σH) (σH e) = some (σH z) ∧
        eikNext (Γ := wG f b) e = some z := by
    intro e y z hy hz
    have hv : (wG f b).g.vtx y = (3 : Fin 5) := by
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    obtain ⟨p1, p2, p3⟩ := kin e y 3 hy hv
    have hw' : ((wG f b).relabel σV σH).g.vtx
        (((wG f b).relabel σV σH).g.pair (σH e)) = σV (3 : Fin 5) :=
      (congrArg _ p1).trans p2
    have h1 := eikNext_of_slots (Γ := wG f b)
      ((congrArg _ hy).trans hv) rfl f0 f1
    rw [hy] at h1
    constructor
    · rcases hR0 with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · have h2 := eikNext_of_slots (Γ := (wG f b).relabel σV σH)
          hw' p3 g0 g1
        rw [p1] at h2
        refine h2.trans ?_
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_left rfl
        · exact ite_eq_right h78
      · have h2 := eikNext_of_slots (Γ := (wG f b).relabel σV σH)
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
  have stop : ∀ (e y : Fin 12) (v : Fin 5), (wG f b).g.pair e = y →
      (wG f b).g.vtx y = v →
      (wG f b).g.kind v ≠ .eikonalG →
      eikNext (Γ := (wG f b).relabel σV σH) (σH e) = none ∧
        eikNext (Γ := wG f b) e = none := by
    intro e y v hy hv hk
    obtain ⟨p1, p2, p3⟩ := kin e y v hy hv
    exact ⟨eikNext_none_of (Γ := (wG f b).relabel σV σH)
        ((congrArg _ p1).trans p2) (fun h => hk (p3.symm.trans h)),
      eikNext_none_of (Γ := wG f b) ((congrArg _ hy).trans hv) hk⟩
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨a, b⟩ := step 3 6 7 (by cases b <;> rfl) (Or.inl ⟨rfl, rfl⟩)
    refine ⟨a.trans (by rw [b]; rfl), fun e' h => ?_⟩
    rw [b] at h; cases h; exact Or.inr (Or.inr (Or.inr rfl))
  · obtain ⟨a, b⟩ := step 5 7 6 (by cases b <;> rfl) (Or.inr ⟨rfl, rfl⟩)
    refine ⟨a.trans (by rw [b]; rfl), fun e' h => ?_⟩
    rw [b] at h; cases h; exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨a, b⟩ := stop 6 3 1 (by cases b <;> rfl) rfl (by simp)
    exact ⟨a.trans (by rw [b]; rfl), fun e' h => by rw [b] at h; cases h⟩
  · obtain ⟨a, b⟩ := stop 7 5 2 (by cases b <;> rfl) rfl (by simp)
    exact ⟨a.trans (by rw [b]; rfl), fun e' h => by rw [b] at h; cases h⟩

/-- **[P4.h13.reg.c.w.h19]** Walks from the operators of [P4.h13.reg.c.v.d2] transport along a relabelling. -/
theorem eikChain_wG_relabel (e : Fin 12) (he : IsWilsonEnd e) (n : ℕ) :
    eikChain (Γ := (wG f b).relabel σV σH) n (σH e) =
      (eikChain (Γ := wG f b) n e).map σH :=
  eikChain_relabel (Γ := wG f b) (fun e => IsWilsonEnd e)
    (fun e h => (eikNext_wG_relabel f b e h).1)
    (fun e e' h => (eikNext_wG_relabel (σV := σV) (σH := σH) f b e h).2 e') n e he

/-- **[P4.h13.reg.c.w.h20]** First eikonal slot at an operator of [P4.h13.reg.c.v.d2]. -/
theorem findField_op_wG (v : Fin 5)
    (hv : isPdfOp (Γ := wG f b) v = true) :
    ∃ e : Fin 12, IsWilsonEnd e ∧
      findField (wG f b) v .eikonal 0 = some e ∧
      findField ((wG f b).relabel σV σH) (σV v) .eikonal 0 =
        some (σH e) := by
  obtain ⟨h1, h2, -⟩ := eikonal_slots_wG f b
  have key : ∀ (v : Fin 5) (x : Fin 12), IsWilsonEnd x →
      (hList (wG f b) v).filter
        (fun h => decide ((wG f b).g.field h = .eikonal)) = [x] →
      ∃ e : Fin 12, IsWilsonEnd e ∧
        findField (wG f b) v .eikonal 0 = some e ∧
        findField ((wG f b).relabel σV σH) (σV v) .eikonal 0 =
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

/-- **[P4.h13.reg.c.w.h21]** The near-end test [GE.E9a] transports along a relabelling. -/
theorem eikNear_wG_relabel (h : Fin 12) :
    eikNear (Γ := (wG f b).relabel σV σH) (σH h) =
      eikNear (Γ := wG f b) h := by
  unfold eikNear
  refine any_vertices_relabel _ _ fun v => ?_
  rw [isPdfOp_relabel]
  cases hv : isPdfOp (Γ := wG f b) v with
  | false => rfl
  | true =>
    obtain ⟨e, he, h1, h2⟩ := findField_op_wG (σV := σV) (σH := σH) f b v hv
    simp only [Bool.true_and]
    erw [h2, h1]
    dsimp only
    erw [eikChain_wG_relabel f b e he]
    exact contains_map_relabel _ _

/-- **[P4.h13.reg.c.w.h22]** The near slot at the emission: `7` for an emission left of the cut, `6` for
one on the right. -/
theorem eikNear_wG :
    eikNear (Γ := wG f b) (6 : Fin 12) = b ∧
      eikNear (Γ := wG f b) (7 : Fin 12) = !b ∧
      eikNear (Γ := wG f b) (3 : Fin 12) = true ∧
      eikNear (Γ := wG f b) (5 : Fin 12) = true := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **[P4.h13.reg.c.w.h23]** The Wilson generator of [P4.h13.reg.c.v.d2] transports along a relabelling. -/
theorem eikonalVertexColor_wG_relabel (σ : Assign (wG f b)) :
    eikonalVertexColor (Γ := (wG f b).relabel σV σH)
        (fun e => σ (σH.symm e)) (σH (6 : Fin 12)) (σH (7 : Fin 12)) (σH (8 : Fin 12)) =
      eikonalVertexColor (Γ := wG f b) σ
        (6 : Fin 12) (7 : Fin 12) (8 : Fin 12) := by
  have hcol (e : Fin 12) :
      col3 (((wG f b).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        col3 ((wG f b).g.field e) (σ e).2 := by
    change col3 ((wG f b).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hadj (e : Fin 12) :
      adjOf (((wG f b).relabel σV σH).g.field (σH e))
          (σ (σH.symm (σH e))).2 =
        adjOf ((wG f b).g.field e) (σ e).2 := by
    change adjOf ((wG f b).g.field (σH.symm (σH e)))
      (σ (σH.symm (σH e))).2 = _
    rw [Equiv.symm_apply_apply]
  have hslot : ∀ x : Fin 12, ∀ v : Fin 5,
      isPdfOp (Γ := wG f b) v = true →
      ((findField ((wG f b).relabel σV σH) (σV v) .eikonal 0).any
        fun e => (eikChain (Γ := (wG f b).relabel σV σH)
          ((wG f b).relabel σV σH).g.nH e).contains (σH x)) =
      ((findField (wG f b) v .eikonal 0).any
        fun e => (eikChain (Γ := wG f b)
          (wG f b).g.nH e).contains x) := by
    intro x v hv
    obtain ⟨e, he, h1, h2⟩ := findField_op_wG (σV := σV) (σH := σH) f b v hv
    refine (congrArg (Option.any fun e => (eikChain
      (Γ := (wG f b).relabel σV σH)
      ((wG f b).relabel σV σH).g.nH e).contains (σH x)) h2).trans
      (Eq.trans ?_ (congrArg (Option.any fun e => (eikChain (Γ := wG f b)
        (wG f b).g.nH e).contains x) h1).symm)
    exact (congrArg (fun l => List.contains l (σH x))
      (eikChain_wG_relabel (σV := σV) (σH := σH) f b e he _)).trans
        (contains_map_relabel (σV := σV) _ _)
  have hq : ∀ v : Fin 5,
      ((hList ((wG f b).relabel σV σH) (σV v)).any fun h =>
        match ((wG f b).relabel σV σH).g.field h with
        | .quark _ => true | _ => false) =
      ((hList (wG f b) v).any fun h =>
        match (wG f b).g.field h with
        | .quark _ => true | _ => false) := by
    intro v
    refine ((hList_relabel_perm (wG f b) σV σH v).any_eq).trans ?_
    erw [List.any_map]
    refine List.any_congr rfl fun h => ?_
    exact congrArg (fun g : FieldKind nf => match g with | .quark _ => true | _ => false)
      (relabel_field (Γ := wG f b) (σV := σV) (σH := σH) h)
  have hto : ∀ x : Fin 12, wTowards ((wG f b).relabel σV σH) (σH x) =
      wTowards (wG f b) x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    have hq' := hq v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (wG f b).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | gluon => rfl
      | quark g => exact congrArg₂ (· && ·) hq' (hs rfl)
      | antiquark g => exact congrArg₂ (· && ·) hq' (hs rfl)
    | _ => rfl
  have han : ∀ x : Fin 12, wAnti ((wG f b).relabel σV σH) (σH x) =
      wAnti (wG f b) x := by
    intro x
    refine any_vertices_relabel _ _ fun v => ?_
    have hs := hslot x v
    rw [relabel_kind]
    unfold isPdfOp at hs
    cases hk : (wG f b).g.kind v with
    | pdfOp a =>
      rw [hk] at hs
      cases a with
      | antiquark g => exact hs rfl
      | _ => rfl
    | _ => rfl
  obtain ⟨n7, n8, -, -⟩ := eikNear_wG f b
  have n7' := (eikNear_wG_relabel (σV := σV) (σH := σH) f b 6).trans n7
  have n8' := (eikNear_wG_relabel (σV := σV) (σH := σH) f b 7).trans n8
  have hw : ∀ x y : Fin 12, wColor (Γ := (wG f b).relabel σV σH)
      (fun e => σ (σH.symm e)) (σH x) (σH y) (σH (8 : Fin 12)) =
      wColor (Γ := wG f b) σ x y (8 : Fin 12) := by
    intro x y
    unfold wColor
    rw [hto x, han x, hcol x, hcol y, hadj 8]
  have hite : ∀ (b b' : Bool) (x y x' y' : ℂ), b = b' → x = x' → y = y' →
      (if b = true then x else y) = if b' = true then x' else y' := by
    rintro b _ x y _ _ rfl rfl rfl
    rfl
  exact (eikonalVertexColor_eq_wColor _ _ _ _).trans ((hite _ _ _ _ _ _
    (eikNear_wG_relabel (σV := σV) (σH := σH) f b 6) (hw 6 7) (hw 7 6)).trans
      (eikonalVertexColor_eq_wColor _ _ _ _).symm)

/-- **[P4.h13.reg.c.w.h41]** Slots of the Wilson emission and of the gluon in a labelling. -/
theorem emission_slots_relabel :
    ((findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (6 : Fin 12)) ∧
      findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (7 : Fin 12))) ∨
      (findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 0 = some (σH (7 : Fin 12)) ∧
      findField ((wG f b).relabel σV σH) (σV (3 : Fin 5))
        .eikonal 1 = some (σH (6 : Fin 12)))) ∧
      findField ((wG f b).relabel σV σH) (σV (3 : Fin 5)) .gluon 0 =
        some (σH (8 : Fin 12)) := by
  obtain ⟨-, -, h3⟩ := eikonal_slots_wG f b
  have g3 : (hList (wG f b) (3 : Fin 5)).filter
      (fun h => decide ((wG f b).g.field h = .gluon)) = [(8 : Fin 12)] := by
    cases b <;> rfl
  have g3' := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .gluon))
    (3 : Fin 5) g3
  refine ⟨?_, by unfold findField; exact congrArg (fun l => l[0]?) g3'⟩
  unfold findField
  rcases filter_relabel_pair (σV := σV) (σH := σH) (fun g => decide (g = .eikonal))
    (3 : Fin 5) h3 with hR | hR
  · exact Or.inl ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩
  · exact Or.inr ⟨congrArg (fun l => l[0]?) hR, congrArg (fun l => l[1]?) hR⟩

/-- **[P4.h13.reg.c.w.h23a]** The line colour factors are symmetric. -/
theorem wG_colour (σ : Assign (wG f b)) (h : Fin 12) :
    pairColorFactor σ ((wG f b).g.pair h) = pairColorFactor σ h := by
  have C : ∀ x y : Fin 12, (wG f b).g.pair x = y → Tri f ((wG f b).g.field x) → pairColorFactor σ x =
      if col3 ((wG f b).g.field x) (σ x).2 = col3 ((wG f b).g.field y) (σ y).2 then 1 else 0 := by
    rintro x _ rfl ht
    unfold pairColorFactor
    split <;> first
      | rfl
      | (rename_i e
         rcases ht with h | h | h <;> rw [h] at e <;> exact absurd e (by simp))
  have A : ∀ x y : Fin 12, (wG f b).g.pair x = y → (wG f b).g.field x = .gluon → pairColorFactor σ x =
      if adjOf ((wG f b).g.field x) (σ x).2 = adjOf ((wG f b).g.field y) (σ y).2 then 1 else 0 := by
    rintro x _ rfl ht
    unfold pairColorFactor
    split <;> first
      | rfl
      | (rename_i e
         rw [ht] at e
         exact absurd e (by simp))
  have hi : (wG f b).g.pair ((wG f b).g.pair h) = h := (wG f b).g.pair_invol h
  have hf : (Tri f ((wG f b).g.field h) ∧ Tri f ((wG f b).g.field ((wG f b).g.pair h))) ∨
      ((wG f b).g.field h = .gluon ∧ (wG f b).g.field ((wG f b).g.pair h) = .gluon) := by
    cases b <;> fin_cases h <;> simp [Tri]
  rcases hf with ⟨x, y⟩ | ⟨x, y⟩
  · rw [C _ _ hi y, C h _ rfl x]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  · rw [A _ _ hi y, A h _ rfl x]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.reg.c.w.h24]** The colour factor of [P4.h13.reg.c.v.d2] transports along a relabelling. -/
theorem colorFactorD_wG_relabel (t : Term (wG f b))
    (t' : Term ((wG f b).relabel σV σH))
    (hkin : t'.kin = t.kin) (σ : Assign (wG f b)) :
    colorFactorD t' (fun e => σ (σH.symm e) :
      Assign ((wG f b).relabel σV σH)) = colorFactorD t σ := by
  have hfix : ∀ h, (wG f b).g.pair h ≠ h := by
    intro h; cases b <;> fin_cases h <;> simp (config := {decide := true})
  have hpair := wG_colour f b σ
  obtain ⟨e1, e2, e3⟩ := eikonal_slots_wG f b
  have hop : ∀ (v : Fin 5) (x y : Fin 12),
      (wG f b).g.kind v =
        .pdfOp (Parton.quark f) →
      (hList (wG f b) v).filter
        (fun h => decide ((wG f b).g.field h = .eikonal)) = [x] →
      (hList (wG f b) v).filter
        (fun h => (wG f b).g.field h != .eikonal) = [y] →
      vertexColorFactor t' (fun e => σ (σH.symm e) :
        Assign ((wG f b).relabel σV σH)) (σV v) =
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
        Assign ((wG f b).relabel σV σH)) (σV v) =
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
    · exact hop 1 3 2 (by cases b <;> rfl) e1 (by cases b <;> rfl)
    · exact hop 2 5 4 (by cases b <;> rfl) e2 (by cases b <;> rfl)
    · obtain ⟨h78, h9⟩ := emission_slots_relabel (σV := σV) (σH := σH) f b
      have hne : eikNear (Γ := (wG f b).relabel σV σH) (σH (6 : Fin 12)) ≠
          eikNear (Γ := (wG f b).relabel σV σH) (σH (7 : Fin 12)) := by
        obtain ⟨n7, n8, -, -⟩ := eikNear_wG f b
        intro h
        have h' := ((eikNear_wG_relabel f b 6).symm.trans h).trans
          (eikNear_wG_relabel f b 7)
        rw [n7, n8] at h'
        cases b <;> simp at h'
      have hR : vertexColorFactor t σ (3 : Fin 5) =
          eikonalVertexColor σ (6 : Fin 12) (7 : Fin 12) (8 : Fin 12) :=
        vertexColorFactor_emission t σ rfl
          (by unfold findField; exact congrArg (fun l => l[0]?) e3)
          (by unfold findField; exact congrArg (fun l => l[1]?) e3) (by cases b <;> rfl)
      refine Eq.trans ?_ ((eikonalVertexColor_wG_relabel (σV := σV) (σH := σH)
        f b σ).trans hR.symm)
      rcases h78 with ⟨a, b⟩ | ⟨a, b⟩
      · exact vertexColorFactor_emission t' _ (relabel_kind ..) a b h9
      · exact (vertexColorFactor_emission t' _ (relabel_kind ..) a b h9).trans
          (eikonalVertexColor_swap _ _ _ _ hne)
    · exact vertexColorFactor_unrelabel t t' hkin σ (4 : Fin 5) rfl (by simp) fun g => wG_slots f b 4 g
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix hpair]
  congr 1
  exact (Fintype.prod_equiv σV _ _ fun v => (hvert v).symm).symm

/-- **[P4.h13.reg.c.w.d1]** Half-edge whose plus component enters the uncut Wilson propagator [GE.E32d] of
[P4.h13.reg.c.v.d2]: the gluon's end at the emission on the left, at the target on the right. -/
def wilsonPropEnd (left : Bool) : Fin 12 := if left then 8 else 2

/-- **[P4.h13.reg.c.w.d2]** The end of the uncut Wilson line at an operator. -/
def un (b : Bool) : Fin 12 := bif b then 5 else 3

set_option maxHeartbeats 800000 in
/-- **[P4.h13.reg.c.w.e1]** The plus momentum of the uncut Wilson line in a labelling: that of the gluon. -/
theorem eikPropagatorPlus_wG_relabel (t : Term ((wG f b).relabel σV σH)) (H : HardSplit ((wG f b).relabel σV σH)) (y : Fin 12)
    (hy : y = un b ∨ y = (wG f b).g.pair (un b)) :
    eikPropagatorPlus t H (σH y) = (t.propMom (σH (gl b)) H.loops).plus := by
  have hnear : ∀ y : Fin 12, y = un b ∨ y = (wG f b).g.pair (un b) →
      eikNearEnd (Γ := (wG f b).relabel σV σH) (σH y) = σH (un b) := by
    intro y hy
    have h0 : eikNearEnd (Γ := wG f b) y = un b := by rcases hy with rfl | rfl <;> cases b <;> rfl
    unfold eikNearEnd at h0 ⊢
    rw [eikNear_wG_relabel, relP, ← h0]
    exact (apply_ite σH _ _ _).symm
  obtain ⟨e1, e2, -⟩ := eikonal_slots_wG f b
  have hf : ∀ v x : _, (hList (wG f b) v).filter (fun h => decide ((wG f b).g.field h = .eikonal)) = [x] →
      findField ((wG f b).relabel σV σH) (σV v) .eikonal 0 = some (σH x) := fun v x hl => by
    have h1 := filter_relabel_single (σV := σV) (σH := σH) (fun g => decide (g = .eikonal)) v hl
    unfold findField
    exact congrArg (fun l => l[0]?) h1
  have hu : IsWilsonEnd (un b) := by cases b <;> simp [IsWilsonEnd, un]
  have ho : eikOuterGluons (Γ := (wG f b).relabel σV σH) (σH (un b)) = [σH (8 : Fin 12)] := by
    refine eikOuterGluons_one (Γ := (wG f b).relabel σV σH) (v := σV (bif b then 2 else 1 : Fin 5)) (w := σV (3 : Fin 5))
      (e' := σH (bif b then 6 else 7 : Fin 12)) (Nat.le_of_ble_eq_true rfl) ((isPdfOp_relabel _).trans (by cases b <;> rfl))
      (hf _ _ ?_) ((isCut_relabel ..).trans (by cases b <;> rfl)) ((eikNext_wG_relabel f b (un b) hu).1.trans ?_)
      ((isCut_relabel ..).trans (by cases b <;> rfl)) ((relVP (Γ := wG f b) (un b)).trans (congrArg σV (by cases b <;> rfl)))
      (relK (Γ := wG f b) (3 : Fin 5)) (emission_slots_relabel f b).2
    · cases b
      · exact e1
      · exact e2
    · cases b <;> rfl
  have ho' : eikOuterGluons (Γ := (wG f b).relabel σV σH) (σH y) = [σH (8 : Fin 12)] := by
    refine Eq.trans ?_ ho
    unfold eikOuterGluons
    rw [hnear y hy, hnear _ (.inl rfl)]
  have hE : eikEmissions (Γ := (wG f b).relabel σV σH) (σH y) = [σH (gl b)] := by
    unfold eikEmissions
    rw [ho']
    refine congrArg (fun x => [x]) (?_ : (if ((wG f b).relabel σV σH).side (((wG f b).relabel σV σH).g.vtx (σH (8 : Fin 12))) = true
      then σH (8 : Fin 12) else ((wG f b).relabel σV σH).g.pair (σH (8 : Fin 12))) = σH (gl b))
    have hs : ((wG f b).relabel σV σH).side (((wG f b).relabel σV σH).g.vtx (σH (8 : Fin 12))) = !b :=
      (side_vtx_relabel ..).trans rfl
    rw [hs, relP]
    cases b <;> rfl
  unfold eikPropagatorPlus eikPlusAt
  rw [hE]
  exact (ite_eq_right Bool.false_ne_true).trans (add_zero _)

/-- **[P4.h13.reg.c.w.e2]** The eikonal lines [GE.E32d] of a labelling: the single uncut propagator. -/
theorem eikLinesD_wG_relabel (t : Term ((wG f b).relabel σV σH)) (H : HardSplit ((wG f b).relabel σV σH)) (η : ℝ) :
    eikLinesD t H η = Model.SM.eikonalProp (!b) (t.propMom (σH (gl b)) H.loops).plus η := by
  have hp : ∀ e : Fin 12, e = un b ∨ e = (wG f b).g.pair (un b) →
      Model.SM.eikonalProp (((wG f b).relabel σV σH).side (((wG f b).relabel σV σH).g.vtx (σH e)))
          (eikPropagatorPlus t H (σH e)) η = Model.SM.eikonalProp (!b) (t.propMom (σH (gl b)) H.loops).plus η := by
    intro e he
    have hs : ((wG f b).relabel σV σH).side (((wG f b).relabel σV σH).g.vtx (σH e)) = !b := by
      refine (side_vtx_relabel ..).trans ?_
      rcases he with rfl | rfl <;> cases b <;> rfl
    rw [hs, eikPropagatorPlus_wG_relabel f b t H e he]
  have hab : un b ≠ (wG f b).g.pair (un b) := by
    cases b
    · exact (show (3 : Fin 12) ≠ 6 by decide)
    · exact (show (5 : Fin 12) ≠ 7 by decide)
  refine eikLinesD_of_single t H η (a := σH (un b)) (b := σH ((wG f b).g.pair (un b))) (σH.injective.ne hab)
    (relP _) ((relP _).trans (congrArg σH ((wG f b).g.pair_invol _)))
    ((relF _).trans (by cases b <;> rfl)) ((relF _).trans (by cases b <;> rfl))
    ((isCut_relabel ..).trans (by cases b <;> rfl)) ((isCut_relabel ..).trans (by cases b <;> rfl)) ?_
    (hp _ (Or.inl rfl)) (hp _ (Or.inr rfl))
  intro y hy
  obtain ⟨e, rfl⟩ := σH.surjective y
  have hf : (wG f b).g.field e = .eikonal := (relF e).symm.trans hy
  have hcl : e = un b ∨ e = (wG f b).g.pair (un b) ∨ Canon.isCut (wG f b) e = true := by
    revert hf
    change Fin 12 at e
    cases b <;> fin_cases e <;> simp (config := {decide := true}) [un, Canon.isCut]
  rcases hcl with h | h | h
  · exact Or.inl (congrArg σH h)
  · exact Or.inr (Or.inl (congrArg σH h))
  · exact Or.inr (Or.inr ((isCut_relabel ..).trans h))

/-- **[P4.h13.reg.c.w.d3]** The quark half-edges after the first one on the two pieces of the chain. -/
def wa (b : Bool) : List (Fin 12) := bif b then [10] else []

/-- **[P4.h13.reg.c.w.d3]** The second piece. -/
def wb (b : Bool) : List (Fin 12) := bif b then [] else [10]

/-- **[P4.h13.reg.c.w.g3]** The walks [GE.E12a]. -/
theorem wG_walks : walkQuark (Γ := wG f b) 12 (0 : Fin 12) = wa b ∧ walkQuark (Γ := wG f b) 12 (4 : Fin 12) = wb b := by
  cases b <;> constructor <;> simp (config := {decide := true})
    [wa, wb, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]

/-- **[P4.h13.reg.c.w.g4]** No quark walk is closed. -/
theorem wG_acyclic (h : Fin 12) : h ∉ walkQuark (Γ := wG f b) 12 h := by
  cases b <;> fin_cases h <;> simp (config := {decide := true})
    [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]

/-- **[P4.h13.reg.c.w.g5]** The kinds of the vertices. -/
theorem wG_kinds (v : Fin 5) : ((wG f b).g.kind v = .target ↔ v = 0) ∧
    (isPdfOp (Γ := wG f b) v = true ↔ v = 1 ∨ v = 2) ∧
      ((wG f b).g.kind v = .target ∨ isPdfOp (Γ := wG f b) v = true ∨ (wG f b).g.kind v = .eikonalG ∨
        ((wa b ++ wb b).any (fun h : Fin 12 => (wG f b).g.vtx h == v) = true ∧ ∃ g, (wG f b).g.kind v = .qqg g)) := by
  cases b <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp, wa, wb]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.w.g6]** The chain [GE.E32] of a labelling. -/
theorem pdfChain_wG_relabel (t : Term ((wG f b).relabel σV σH)) {ξ : ℝ}
    (hk : t.kin.pdf = some (.quark f, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ((((0 : Fin 12) :: wa b).map σH : List (Fin 12)), (((4 : Fin 12) :: wb b).map σH : List (Fin 12)), 1) := by
  have hu : ∀ v g, ((hList (wG f b) v).filter fun h => (wG f b).g.field h = .quark g).length ≤ 1 :=
    fun v g => wG_slots f b v _ (.inr (by simp))
  obtain ⟨w1, w2⟩ := wG_walks f b
  have hq : ∀ (v : Fin 5) (x : Fin 12),
      (hList (wG f b) v).filter (fun h => match (wG f b).g.field h with | .quark _ => true | _ => false) = [x] →
      (hList ((wG f b).relabel σV σH) (σV v)).filter (fun h =>
        match ((wG f b).relabel σV σH).g.field h with | .quark _ => true | _ => false) = [σH x] := fun v x hl =>
    filter_relabel_single (σV := σV) (σH := σH)
      (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl
  have hvp : ∀ e : Fin 12, ((wG f b).relabel σV σH).g.vtx (((wG f b).relabel σV σH).g.pair (σH e)) =
      σV ((wG f b).g.vtx ((wG f b).g.pair e)) := fun e => relVP (Γ := wG f b) (σV := σV) (σH := σH) e
  have hk1 : ∀ y, ∃ v : Fin 5, σV v = y := σV.surjective
  refine pdfChain_of_walksW t hk (by simp) hp
    (vT := σV (0 : Fin 5)) (vA := σV (1 : Fin 5)) (vB := σV (2 : Fin 5)) (qA := σH (0 : Fin 12)) (qB := σH (4 : Fin 12))
    (wA := (wa b).map σH) (wB := (wb b).map σH)
    (lA := σH (bif b then 10 else 0 : Fin 12)) (lB := σH (bif b then 4 else 10 : Fin 12))
    ?_ ?_ ?_ ?_ ?_ ?_ (hq _ _ ?_) (hq _ _ ?_) ?_ ?_ (by cases b <;> rfl) (by cases b <;> rfl) ?_ ?_ ?_
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    exact (Iff.of_eq (congrArg (· = VertexKind.target) (relK (Γ := wG f b) (σV := σV) (σH := σH) v))).trans
      ((wG_kinds f b v).1.trans σV.injective.eq_iff.symm)
  · exact ((hList_relabel_perm (wG f b) σV σH (0 : Fin 5)).length_eq.trans (List.length_map _)).trans rfl
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    exact (Iff.of_eq (congrArg (· = true) (isPdfOp_relabel (Γ := wG f b) (σV := σV) (σH := σH) v))).trans
      ((wG_kinds f b v).2.1.trans (or_congr σV.injective.eq_iff.symm σV.injective.eq_iff.symm))
  · exact σV.injective.ne (show (1 : Fin 5) ≠ 2 by decide)
  · exact (relK _).trans rfl
  · exact (relK _).trans rfl
  · simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  · simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  · exact (walkQuark_unrelabel hu _ _).trans (congrArg (List.map σH) w1)
  · exact (walkQuark_unrelabel hu _ _).trans (congrArg (List.map σH) w2)
  · exact (hvp _).trans (congrArg σV (by cases b <;> rfl))
  · exact (hvp _).trans (congrArg σV (by cases b <;> rfl))
  · intro y
    obtain ⟨v, rfl⟩ := hk1 y
    rcases (wG_kinds f b v).2.2 with h | h | h | ⟨h, g, h'⟩
    · exact .inl ((relK (Γ := wG f b) (σV := σV) (σH := σH) v).trans h)
    · exact .inr (.inl ((isPdfOp_relabel (Γ := wG f b) (σV := σV) (σH := σH) v).trans h))
    · exact .inr (.inr (.inl ((relK (Γ := wG f b) (σV := σV) (σH := σH) v).trans h)))
    · refine .inr (.inr (.inr ⟨?_, g, (relK (Γ := wG f b) (σV := σV) (σH := σH) v).trans h'⟩))
      rw [List.any_eq_true] at h ⊢
      obtain ⟨x, hx, hxv⟩ := h
      refine ⟨σH x, by have h := List.mem_map_of_mem (f := σH) hx; rwa [List.map_append] at h, ?_⟩
      exact beq_iff_eq.2 ((relV (Γ := wG f b) (σV := σV) (σH := σH) x).trans (congrArg σV (beq_iff_eq.1 hxv)))

end DISFact.RegionReal
