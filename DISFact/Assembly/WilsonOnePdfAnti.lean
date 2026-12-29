import DISFact.Assembly.WilsonOnePdfTransport
import DISFact.Assembly.WilsonOnePdfRoute

/-!
# [P4.h12.a.v] The pre-integrand of the antiquark graphs with one gluon between quark line and Wilson line

As [P4.h13.reg.c.y] for the antiquark operator. The Wilson generator has the opposite sign, and so has the momentum along the quark flow, so
the pre-integrand is that of the quark with the tree antiquark density.
-/

namespace DISFact.WilsonOne

open Complex Chain _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal _root_.DISFact.OrderOne CutGraph

variable {nf : ℕ}

/-- **[P4.h12.a.v.d1]** The antiquark graphs `mixG f true` with a free pairing. -/
abbrev wilsonA (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.antiquark f), .pdfOp (.antiquark f), .eikonalG, .qqg f]
      pair := p
      pair_invol := hp
      field := fun h => ((![.quark f, .antiquark f, .antiquark f, .eikonal, .quark f, .eikonal,
        .eikonal, .eikonal, .gluon, .antiquark f, .quark f, .gluon] : Fin 12 → FieldKind nf) h).dual }
  side := ![true, true, false, sx, sy]

/-! ### Colour -/

section Colour

variable (f : Fin nf) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h12.a.v6]** The fields of `wilsonA`. -/
theorem field_wilsonA (h : Fin 12) :
    (Tri f ((wilsonA f p hp sx sy).g.field h) ∨ (wilsonA f p hp sx sy).g.field h = .gluon) ∧
      (h ≠ 8 → h ≠ 11 → Tri f ((wilsonA f p hp sx sy).g.field h)) ∧
      ((wilsonA f p hp sx sy).g.field h = .gluon → h = 8 ∨ h = 11) := by
  fin_cases h <;> simp [Tri, FieldKind.dual]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.v7]** The colour factors of the vertices of `wilsonA`, with the Wilson generator in quark-flow order. -/
theorem vertexColor_wilsonA (t : Term (wilsonA f p hp sx sy))
    (hsl : eikonalColorSlots (Γ := wilsonA f p hp sx sy) 6 7 = (6, 7))
    (han : wAnti (wilsonA f p hp sx sy) (if eikNear (Γ := wilsonA f p hp sx sy) 6 then 6 else 7) = true) (σ : Assign (wilsonA f p hp sx sy)) :
    vertexColor t σ (0 : Fin 5) = 1 ∧
    vertexColor t σ (1 : Fin 5) = (if colAt σ (2 : Fin 12) = colAt σ (3 : Fin 12) then 1 else 0) ∧
    vertexColor t σ (2 : Fin 5) = (if colAt σ (4 : Fin 12) = colAt σ (5 : Fin 12) then 1 else 0) ∧
    vertexColor t σ (3 : Fin 5) = -SU3.su3.t (adjAt σ (8 : Fin 12)) (colAt σ (6 : Fin 12)) (colAt σ (7 : Fin 12)) ∧
    vertexColor t σ (4 : Fin 5) = SU3.su3.t (adjAt σ (11 : Fin 12)) (colAt σ (9 : Fin 12)) (colAt σ (10 : Fin 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [vertexColor]
  · refine Eq.trans (b := if colAt σ (3 : Fin 12) = colAt σ (2 : Fin 12) then 1 else 0) ?_ (if_congr eq_comm rfl rfl)
    simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList, List.finRange_succ, FieldKind.dual]
    simp (config := {decide := true}) [FieldKind.dual]
    rfl
  · refine Eq.trans (b := if colAt σ (5 : Fin 12) = colAt σ (4 : Fin 12) then 1 else 0) ?_ (if_congr eq_comm rfl rfl)
    simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList, List.finRange_succ, FieldKind.dual]
    simp (config := {decide := true}) [FieldKind.dual]
    rfl
  · have h1 : vertexColor t σ (3 : Fin 5) = eikonalVertexColor (Γ := wilsonA f p hp sx sy) σ 6 7 8 := by
      simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList, List.finRange_succ, FieldKind.dual]
      simp (config := {decide := true}) [FieldKind.dual]
    rw [h1]
    unfold eikonalVertexColor
    rw [hsl]
    dsimp only
    refine (congrArg (fun b : Bool => (if b = true then (-1 : ℂ) else 1) * _) han).trans ?_
    exact neg_one_mul _
  · simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList,
      List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField, id, FieldKind.dual]
    simp (config := {decide := true}) [FieldKind.dual]
    rfl

/-- **[P4.h12.a.v.d5]** Labels of the assignment with target spins `s`, `r`, line colours by the classes `lab` and gluon
colour `A`. -/
def antiAssign (lab : Fin 12 → Fin 3)
    (x : Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3 × Model.SM.Adj) : Assign (wilsonA f p hp sx sy) :=
  fun h => fillIdx ((wilsonA f p hp sx sy).g.field h)
    ((![x.1, x.2.1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → Fin 4) h)
    ((![x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] : Fin 3 → Fin 3) (lab h)) x.2.2.2.2.2

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.v8] Colour and spin sum of a PDF graph `wilsonA`:** `C_F` times the sum over spins and one colour, as
[P4.h13.d5b] for the DIS graphs. -/
theorem colourSum_wilsonA (t : Term (wilsonA f p hp sx sy)) (lab : Fin 12 → Fin 3) (b : Fin 12)
    (hb8 : b ≠ 8) (hb11 : b ≠ 11) (hb : lab b = 1) (h0 : lab 0 = 0) (h1 : lab 1 = 2)
    (hp8 : p 8 = 11) (hp11 : p 11 = 8) (hlab : ∀ h, lab (p h) = lab h) (h23 : lab 2 = lab 3)
    (h45 : lab 4 = lab 5)
    (hsl : eikonalColorSlots (Γ := wilsonA f p hp sx sy) 6 7 = (6, 7))
    (han : wAnti (wilsonA f p hp sx sy) (if eikNear (Γ := wilsonA f p hp sx sy) 6 then 6 else 7) = true)
    (hxy : (lab 7 = 1 ∧ lab 6 = 0 ∧ lab 10 = 2 ∧ lab 9 = 1) ∨
      (lab 7 = 2 ∧ lab 6 = 1 ∧ lab 10 = 1 ∧ lab 9 = 0))
    (hconn : ∀ c : Fin 12 → Fin 3, (∀ h, h ≠ 8 → h ≠ 11 → c h = c (p h)) → c 2 = c 3 → c 4 = c 5 →
      ∀ h, h ≠ 8 → h ≠ 11 → c h = (![c 0, c b, c 1] : Fin 3 → Fin 3) (lab h))
    (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonA f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (spin4 (.quark f) (σ (1 : Fin 12)).1)
        (col3 (.antiquark f) (σ (0 : Fin 12)).2) (col3 (.quark f) (σ (1 : Fin 12)).2) =
      -(4 / 3) * ∑ s, ∑ r, ∑ i, F s r i i := by
  classical
  have pne : ∀ h, h ≠ 8 → h ≠ 11 → p h ≠ 8 ∧ p h ≠ 11 := by
    intro h h8 h11
    constructor
    · intro e; apply h11; rw [← hp h, e, hp8]
    · intro e; apply h8; rw [← hp h, e, hp11]
  have colE : ∀ x h, h ≠ (8 : Fin 12) → h ≠ (11 : Fin 12) →
      colAt (antiAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h =
        (![x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] : Fin 3 → Fin 3) (lab h) := fun x h a b =>
    col3_fillW ((field_wilsonA f h).2.1 a b) _ _ _
  have adjE : ∀ x h, h = (8 : Fin 12) ∨ h = (11 : Fin 12) →
      adjAt (antiAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h = x.2.2.2.2.2 := by
    rintro x h (rfl | rfl) <;> exact adjOf_fillIdx rfl _ _ _
  -- the value on the assignments `antiAssign`
  have hval : ∀ x, colorFactorD t (antiAssign f lab x) =
      -(SU3.su3.t x.2.2.2.2.2 x.2.2.1 x.2.2.2.1 * SU3.su3.t x.2.2.2.2.2 x.2.2.2.1 x.2.2.2.2.1) := by
    intro x
    obtain ⟨v0, v1, v2, v3, v4⟩ := vertexColor_wilsonA f t hsl han (antiAssign f lab x)
    have hv := Fin.prod_univ_five (fun v : Fin 5 => vertexColor t (antiAssign f lab x) v)
    have hl : (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < p h),
        lineColor (antiAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h) = 1 := by
      refine Finset.prod_eq_one fun h _ => ?_
      by_cases h8 : h = 8
      · subst h8
        rw [lineColor_gluon _ rfl]
        exact ite_eq_left ((adjE x 8 (.inl rfl)).trans (adjE x _ (.inr hp8)).symm)
      by_cases h11 : h = 11
      · subst h11
        rw [lineColor_gluon _ rfl]
        exact ite_eq_left ((adjE x 11 (.inr rfl)).trans (adjE x _ (.inl hp11)).symm)
      rw [lineColor_col _ ((field_wilsonA f h).2.1 h8 h11)]
      refine ite_eq_left ((colE x h h8 h11).trans
        (Eq.trans ?_ (colE x (p h) (pne h h8 h11).1 (pne h h8 h11).2).symm))
      rw [hlab]
    rw [colorFactorD_eq_vertexLine]
    refine (congrArg₂ (· * ·) hv hl).trans ?_
    rw [v0, v1, v2, v3, v4, colE x 2 (by decide) (by decide), colE x 3 (by decide) (by decide),
      colE x 4 (by decide) (by decide), colE x 5 (by decide) (by decide),
      colE x 6 (by decide) (by decide), colE x 7 (by decide) (by decide),
      colE x 9 (by decide) (by decide), colE x 10 (by decide) (by decide),
      adjE x 8 (.inl rfl), adjE x 11 (.inr rfl), h23, h45, ite_eq_left rfl, ite_eq_left rfl]
    rcases hxy with ⟨e7, e6, e10, e9⟩ | ⟨e7, e6, e10, e9⟩ <;> rw [e6, e7, e9, e10] <;> simp [mul_comm]
  -- a nonzero colour factor fixes the classes
  have hzero : ∀ σ : Assign (wilsonA f p hp sx sy), colorFactorD t σ ≠ 0 →
      (∀ h, h ≠ (8 : Fin 12) → h ≠ (11 : Fin 12) → colAt σ h =
        (![colAt σ (0 : Fin 12), colAt σ b, colAt σ (1 : Fin 12)] : Fin 3 → Fin 3) (lab h)) ∧
      adjAt σ (11 : Fin 12) = adjAt σ (8 : Fin 12) := by
    intro σ hne
    obtain ⟨-, v1, v2, -, -⟩ := vertexColor_wilsonA f t hsl han σ
    rw [colorFactorD_eq_vertexLine] at hne
    have hV := left_ne_zero_of_mul hne
    have hL := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne)
    have c23 : colAt σ (2 : Fin 12) = colAt σ (3 : Fin 12) := by
      by_contra hc
      exact Finset.prod_ne_zero_iff.1 hV (1 : Fin 5) (Finset.mem_univ _) (v1.trans (ite_eq_right hc))
    have c45 : colAt σ (4 : Fin 12) = colAt σ (5 : Fin 12) := by
      by_contra hc
      exact Finset.prod_ne_zero_iff.1 hV (2 : Fin 5) (Finset.mem_univ _) (v2.trans (ite_eq_right hc))
    have hlt : ∀ h : Fin 12, h ≠ 8 → h ≠ 11 → h < p h → colAt σ h = colAt σ (p h) := by
      intro h h8 h11 hlt
      by_contra hc
      exact hL h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        ((lineColor_col σ ((field_wilsonA f h).2.1 h8 h11)).trans (ite_eq_right hc))
    have hcp : ∀ h : Fin 12, h ≠ 8 → h ≠ 11 → colAt σ h = colAt σ (p h) := by
      intro h h8 h11
      rcases lt_trichotomy h (p h) with hh | hh | hh
      · exact hlt h h8 h11 hh
      · exact congrArg _ hh
      · have := hlt (p h) (pne h h8 h11).1 (pne h h8 h11).2 (by rw [hp]; exact hh)
        rw [hp] at this
        exact this.symm
    refine ⟨hconn (colAt σ) hcp c23 c45, ?_⟩
    by_contra hc
    refine hL (8 : Fin 12) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      ((lineColor_gluon σ rfl).trans (ite_eq_right ?_))
    · change (8 : Fin 12) < p 8
      rw [hp8]; decide
    · change ¬ adjAt σ (8 : Fin 12) = adjAt σ (p 8)
      rw [hp8]; exact fun e => hc e.symm
  let G : Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3 × Model.SM.Adj → ℂ := fun x =>
    -(SU3.su3.t x.2.2.2.2.2 x.2.2.1 x.2.2.2.1 * SU3.su3.t x.2.2.2.2.2 x.2.2.2.1 x.2.2.2.2.1) *
      F x.1 x.2.1 x.2.2.1 x.2.2.2.2.1
  have hsum : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonA f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (spin4 (.quark f) (σ (1 : Fin 12)).1)
        (col3 (.antiquark f) (σ (0 : Fin 12)).2) (col3 (.quark f) (σ (1 : Fin 12)).2) = ∑ x, G x := by
    rw [Finset.sum_filter]
    symm
    refine Fintype.sum_of_injective (antiAssign f lab) ?_ _ _ ?_ ?_
    · intro x y hxy'
      have a0 := congrArg (fun σ : Assign (wilsonA f p hp sx sy) => spin4 _ (σ (0 : Fin 12)).1) hxy'
      have a1 := congrArg (fun σ : Assign (wilsonA f p hp sx sy) => spin4 _ (σ (1 : Fin 12)).1) hxy'
      have c0 := congrArg (fun σ : Assign (wilsonA f p hp sx sy) => colAt σ (0 : Fin 12)) hxy'
      have cb := congrArg (fun σ : Assign (wilsonA f p hp sx sy) => colAt σ b) hxy'
      have c1 := congrArg (fun σ : Assign (wilsonA f p hp sx sy) => colAt σ (1 : Fin 12)) hxy'
      have g8 := congrArg (fun σ : Assign (wilsonA f p hp sx sy) => adjAt σ (8 : Fin 12)) hxy'
      simp only [colE _ _ hb8 hb11, colE _ (0 : Fin 12) (by decide) (by decide),
        colE _ (1 : Fin 12) (by decide) (by decide), adjE _ (8 : Fin 12) (.inl rfl), h0, h1, hb]
        at c0 cb c1 g8
      have a0' : x.1 = y.1 := a0
      have a1' : x.2.1 = y.2.1 := a1
      have c0' : x.2.2.1 = y.2.2.1 := c0
      have cb' : x.2.2.2.1 = y.2.2.2.1 := cb
      have c1' : x.2.2.2.2.1 = y.2.2.2.2.1 := c1
      exact Prod.ext a0' (Prod.ext a1' (Prod.ext c0' (Prod.ext cb' (Prod.ext c1' g8))))
    · intro σ hσ
      by_contra hne
      have hs : tgtSpinOnly σ := by
        by_contra hs
        exact hne (ite_eq_right hs)
      rw [ite_eq_left hs] at hne
      have hc := left_ne_zero_of_mul hne
      obtain ⟨hcol, hadj⟩ := hzero σ hc
      refine hσ ⟨(spin4 _ (σ (0 : Fin 12)).1, spin4 _ (σ (1 : Fin 12)).1, colAt σ (0 : Fin 12),
        colAt σ b, colAt σ (1 : Fin 12), adjAt σ (8 : Fin 12)), ?_⟩
      funext h
      refine eq_fillW (field_wilsonA f h).1 (σ h) ?_ ?_ ?_
      · have hs' := hs h
        clear hcol hadj hc hne hσ hs hval hzero colE adjE
        fin_cases h
        · exact fun _ => rfl
        · exact fun _ => rfl
        all_goals exact fun _ => hs' (by simp)
      · intro hg
        exact hcol h (fun e => hg (by subst e; rfl)) (fun e => hg (by subst e; rfl))
      · intro hg
        rcases (field_wilsonA f (p := p) (hp := hp) (sx := sx) (sy := sy) h).2.2 hg with rfl | rfl
        · rfl
        · exact hadj
    · intro x
      have hs : tgtSpinOnly (antiAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) := by
        intro h hh
        refine (spin4_fillW (field_wilsonA f h).1 _ _ _).trans ?_
        fin_cases h
        · exact absurd rfl hh
        · exact absurd rfl hh
        all_goals simp [FieldKind.dual]
      rw [ite_eq_left hs, hval]
      have e0 := colE x (0 : Fin 12) (by decide) (by decide)
      have e1 := colE x (1 : Fin 12) (by decide) (by decide)
      rw [h0] at e0
      rw [h1] at e1
      have e0' : col3 (.antiquark f) (antiAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x (0 : Fin 12)).2 =
          x.2.2.1 := e0
      have e1' : col3 (.quark f) (antiAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x (1 : Fin 12)).2 =
          x.2.2.2.2.1 := e1
      rw [e0', e1']
      rfl
  rw [hsum]
  simp only [G, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hk : ∀ l : Fin 3, (∑ j : Fin 3, ∑ A : Model.SM.Adj, -(SU3.su3.t A i j * SU3.su3.t A j l) * F s r i l) =
      if i = l then -(4 / 3) * F s r i l else 0 := by
    intro l
    have hc : (∑ j : Fin 3, ∑ A : Model.SM.Adj, SU3.su3.t A i j * SU3.su3.t A j l) = if l = i then 4 / 3 else 0 :=
      (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => mul_comm _ _).trans (colour_sum_open l i)
    simp only [← Finset.sum_mul, Finset.sum_neg_distrib, hc]
    by_cases h : i = l
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [hk, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Colour

/-! ### Target sum -/

section Target

open PartonicEval

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h12.a.v9]** The target sum of a PDF graph `wilsonA`, as [P4.h13.reg.c3.e]. -/
theorem sum_target_wilsonA (hs0 : (wilsonA f p hp sx sy).side ((wilsonA f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (wilsonA f p hp sx sy).side ((wilsonA f p hp sx sy).g.vtx (p 1)) = false)
    (t t' : Term (wilsonA f p hp sx sy)) (hb : t.blobMap = none) (L : FullLoop (wilsonA f p hp sx sy))
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m) (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonA f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t' σ * F (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (spin4 (.quark f) (σ (1 : Fin 12)).1)
          (col3 (.antiquark f) (σ (0 : Fin 12)).2) (col3 (.quark f) (σ (1 : Fin 12)).2) =
        -(4 / 3) * ∑ s, ∑ r, ∑ i, F s r i i) (c : ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonA f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (.antiquark f) (σ (0 : Fin 12)).1)
          (spin4 (.quark f) (σ (1 : Fin 12)).1)) = c * (-(4 / 3) * t.kin.T.treeAntiquarkDensity f m) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    have hl : hList (wilsonA f p hp sx sy) (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
      simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
    have a0 : (wilsonA f p hp sx sy).side ((wilsonA f p hp sx sy).g.vtx ((wilsonA f p hp sx sy).g.pair (0 : Fin 12))) =
        true := hs0
    have a1 : (wilsonA f p hp sx sy).side ((wilsonA f p hp sx sy).g.vtx ((wilsonA f p hp sx sy).g.pair (1 : Fin 12))) =
        false := hs1
    unfold targetFactorEdges
    rw [hl]
    simp at a0 a1
    simp [a0, a1]
  have h1 := hcol fun s r i i' => t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) *
      (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s r)
  have h2 := (sum_handbagAmp_gammaPlus t.kin f m).2
  have h3 : flowDensity false t.kin.T f m = t.kin.T.treeAntiquarkDensity f m := rfl
  rw [h3] at h2
  have htf : ∀ σ : Assign (wilsonA f p hp sx sy), targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    have aux : ∀ b0 b1 : Bool, b0 = true → b1 = false → t.kin.T.amp [(.antiquark f, b0), (.quark f, b1)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) =
      t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
      rintro _ _ rfl rfl
      rfl
    rw [targetFactor_eq_on_of_edges he (by simp), ← aux _ _ hs0 hs1]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact (ite_eq_left (show (wilsonA f p hp sx sy).side ((wilsonA f p hp sx sy).g.vtx (p 0)) = true
          from hs0)).trans m0
      | ⟨1, _⟩ => exact (ite_eq_right (show ¬ (wilsonA f p hp sx sy).side ((wilsonA f p hp sx sy).g.vtx (p 1)) = true by
          rw [hs1]; exact Bool.false_ne_true)).trans e1
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h1.trans ?_)
  · rw [htf σ, mul_assoc]
  · have h4 : ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp t.kin f m m x *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.1 x.2.2 = ∑ s, ∑ r, ∑ i, antiHandbagAmp t.kin f m m (i, s, r) *
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s r := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [← h2, h4, mul_left_comm]
    refine congrArg _ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

end Target

/-! ### The pre-integrand -/

section Pre

variable {f : Fin nf} {m s : Bool}

/-- **[P4.h12.a.v.d2]** The half-edge of the uncut quark line along the quark flow. -/
def ae (m : Bool) : Fin 12 := bif m then 2 else 9

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.v.h1a]** The quark-gluon vertex of the antiquark graphs, free pairing. -/
theorem vertex_wilsonA {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} (t : Term (wilsonA f p hp sx sy))
    (H : HardSplit (wilsonA f p hp sx sy)) (pm : PhotonMode) (p8 : p 8 = 11) (p11 : p 11 = 8) (c : ℂ) :
    vertexLineD t pm [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++ ctVertexLineD t H pm (9 : Fin 12) =
      [(Chain.sideConj sy (I * (4 * Real.pi : ℝ)), [.vec (cvec wilsonDir)])] := by
  have hf : findField (wilsonA f p hp sx sy) (4 : Fin 5) .gluon 0 = some (11 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]
  simp (config := {decide := true}) [vertexLineD, ctVertexLineD, hf, p8, p11, Model.SM.lineRule, fsmul]
  refine Eq.trans (b := Chain.sideConj sy (I * ((4 * Real.pi : ℝ) : ℂ))) rfl ?_
  push_cast
  rfl

/-- **[P4.h12.a.v.h2a]** The Wilson vertex of the antiquark graphs, free pairing. -/
theorem eikVertex_wilsonA {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} (p8 : p 8 = 11) (c : ℂ) :
    (((List.finRange (wilsonA f p hp sx sy).g.nV).filter fun v => (wilsonA f p hp sx sy).g.kind v == .eikonalG).map
      (eikVertexD [((8 : Fin 12), (c, .label, .label))])).prod = Chain.sideConj sx (I * (4 * Real.pi : ℝ)) := by
  have hE : ((List.finRange (wilsonA f p hp sx sy).g.nV).filter fun v => (wilsonA f p hp sx sy).g.kind v == .eikonalG) =
      [(3 : Fin 5)] := by simp (config := {decide := true}) [List.finRange_succ]
  have hf : findField (wilsonA f p hp sx sy) (3 : Fin 5) .gluon 0 = some (8 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]
  rw [hE]
  simp (config := {decide := true}) [eikVertexD, hf, p8]

/-- **[P4.h12.a.v.h1]** The quark-gluon vertex of the antiquark graphs. -/
theorem vertex_xA (t : Term (xG true f m s)) (H : HardSplit (xG true f m s)) (pm : PhotonMode) (c : ℂ) :
    vertexLineD t pm [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++ ctVertexLineD t H pm (9 : Fin 12) =
      [(Chain.sideConj m (I * (4 * Real.pi : ℝ)), [.vec (cvec wilsonDir)])] := by
  cases m
  · exact vertex_wilsonA (p := ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8]) (hp := by decide) (sx := s) (sy := false) t H pm rfl rfl c
  · exact vertex_wilsonA (p := ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8]) (hp := by decide) (sx := s) (sy := true) t H pm rfl rfl c

/-- **[P4.h12.a.v.h2]** The Wilson vertex of the antiquark graphs. -/
theorem eikVertex_xA (c : ℂ) :
    (((List.finRange (xG true f m s).g.nV).filter fun v => (xG true f m s).g.kind v == .eikonalG).map
      (eikVertexD [((8 : Fin 12), (c, .label, .label))])).prod = Chain.sideConj s (I * (4 * Real.pi : ℝ)) := by
  cases m
  · exact eikVertex_wilsonA (f := f) (p := ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8]) (hp := by decide) (sx := s) (sy := false) rfl c
  · exact eikVertex_wilsonA (f := f) (p := ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8]) (hp := by decide) (sx := s) (sy := true) rfl c

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.v.m]** The Dirac matrix [GE.E32f] of the antiquark graphs, Feynman gauge. -/
theorem pdfMatD_xA (K : Kin nf) (hg : K.gaugeParam = 1) (R : MomentumRouting (xG true f m s)) (H : HardSplit (xG true f m s))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    pdfMatD (Term.base K R) H η d (ha true :: xa true m) (hb true :: xb true m) 1 =
      (2 * (((Term.base K R).propMom (ae m) H.loops).plus : ℂ) * ((glCoeff (Term.base K R) H η (8 : Fin 12) *
        Chain.sideConj s (I * (4 * Real.pi : ℝ)) * propFac (Term.base K R) H η (ae m)) * Chain.sideConj m (I * (4 * Real.pi : ℝ)))) •
          ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) := by
  have ho := xG_oneGluonLine (a := true) (f := f) (m := m) (s := s)
  rw [pdfMatD_base_one K hg R ho.inner ho.tgt]
  set t := Term.base K R with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  refine Eq.trans (congrArg (flatMatD H d) ?_) (flatMatD_rungFlat H hx
    (glCoeff t H η (8 : Fin 12) * Chain.sideConj s (I * (4 * Real.pi : ℝ)) * propFac t H η (ae m)) (ltCoeff t H.dir (ae m))
    (Chain.sideConj m (I * (4 * Real.pi : ℝ))) (t.propMom (ae m) H.loops))
  unfold pdfLineD
  rw [eikVertex_xA]
  have V := vertex_xA t H .metric (glCoeff t H η (8 : Fin 12))
  cases m
  · have L1 := line_target t hins H η (ho := (1 : Fin 12)) rfl
    have L2 := line_target t hins H η (ho := (2 : Fin 12)) rfl
    have L9 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
    have hE1 : ∀ c : ℂ, chainElemsD t H η .metric [(1 : Fin 12), (9 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
        [quarkLineD t H η (9 : Fin 12), vertexLineD t .metric [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++
          ctVertexLineD t H .metric (9 : Fin 12), quarkLineD t H η (1 : Fin 12)] := fun _ => rfl
    have hE2 : ∀ c : ℂ, chainElemsD t H η .metric [(2 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
        [quarkLineD t H η (2 : Fin 12)] := fun _ => rfl
    rw [show ha true :: xa true false = [(1 : Fin 12), (9 : Fin 12)] from rfl, show hb true :: xb true false = [(2 : Fin 12)] from rfl,
      show ae false = (9 : Fin 12) from rfl, hE1, hE2, L1, L2, L9, V]
    generalize propFac t H η _ = pf
    generalize glCoeff t H η _ = s₀
    simp [fmul, fsmul, fone, pdfJunction, wilsonDir]
    try first | (constructor <;> ring) | ring
  · have L1 := line_target t hins H η (ho := (1 : Fin 12)) rfl
    have L9 := line_target t hins H η (ho := (9 : Fin 12)) rfl
    have L2 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
    have hE1 : ∀ c : ℂ, chainElemsD t H η .metric [(2 : Fin 12), (9 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
        [quarkLineD t H η (9 : Fin 12), vertexLineD t .metric [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++
          ctVertexLineD t H .metric (9 : Fin 12), quarkLineD t H η (2 : Fin 12)] := fun _ => rfl
    have hE2 : ∀ c : ℂ, chainElemsD t H η .metric [(1 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
        [quarkLineD t H η (1 : Fin 12)] := fun _ => rfl
    rw [show ha true :: xa true true = [(1 : Fin 12)] from rfl, show hb true :: xb true true = [(2 : Fin 12), (9 : Fin 12)] from rfl,
      show ae true = (2 : Fin 12) from rfl, hE1, hE2, L1, L2, L9, V]
    generalize propFac t H η _ = pf
    generalize glCoeff t H η _ = s₀
    simp [fmul, fsmul, fone, pdfJunction, wilsonDir]
    try first | (constructor <;> ring) | ring

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.v.s]** The colour and target sum of the antiquark graphs. -/
theorem sum_xA (K : Kin nf) (R : MomentumRouting (xG true f m s)) (L : FullLoop (xG true f m s)) {k : LC}
    (m0 : (Term.base K R).vertexMom (0 : Fin 12) L = k) (m1 : (Term.base K R).vertexMom (1 : Fin 12) L = lcNeg k) (c : ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (xG true f m s) => tgtSpinOnly σ),
      colorFactorD (Term.base K R) σ * targetFactor (Term.base K R) σ L (0 : Fin 5) *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (.antiquark f) (σ (0 : Fin 12)).1)
          (spin4 (.quark f) (σ (1 : Fin 12)).1)) = c * (-(4 / 3) * K.T.treeAntiquarkDensity f k) := by
  cases m
  · refine sum_target_wilsonA (p := ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8]) (hp := by decide) (sx := s) (sy := false) rfl rfl
      (Term.base K R) (Term.base K R) rfl L m0 m1
      (colourSum_wilsonA f _ ![0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 2, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by cases s <;> rfl) (by cases s <;> rfl) (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e3 := hc 3 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      simp at e0 e1 e3 e4 e5
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)) c
  · refine sum_target_wilsonA (p := ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8]) (hp := by decide) (sx := s) (sy := true) rfl rfl
      (Term.base K R) (Term.base K R) rfl L m0 m1
      (colourSum_wilsonA f _ ![0, 2, 1, 1, 2, 2, 1, 2, 0, 0, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by cases s <;> rfl) (by cases s <;> rfl) (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e3 := hc 3 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      simp at e0 e1 e2 e3 e5
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)) c

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.v.p] Pre-integrand of the antiquark graphs**, all four, Feynman gauge. -/
theorem preIntegrandD_xA (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (.antiquark f, ξ)) (hg : K.gaugeParam = 1)
    (R : MomentumRouting (xG true f m s)) (H : HardSplit (xG true f m s)) (hx : H.extra = true) (η : ℝ) (d : ℂ) {k : LC}
    (m0 : (Term.base K R).vertexMom (0 : Fin 12) H.loops = k) (m1 : (Term.base K R).vertexMom (1 : Fin 12) H.loops = lcNeg k) :
    preIntegrandD (Term.base K R) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp s ((Term.base K R).propMom (es s) H.loops).plus η *
        ((2 * (((Term.base K R).propMom (ae m) H.loops).plus : ℂ) * ((glCoeff (Term.base K R) H η (8 : Fin 12) *
          Chain.sideConj s (I * (4 * Real.pi : ℝ)) * propFac (Term.base K R) H η (ae m)) * Chain.sideConj m (I * (4 * Real.pi : ℝ)))) *
          (-(4 / 3) * K.T.treeAntiquarkDensity f k)) := by
  have h0 := xG_pre_eq (a := true) (f := f) (m := m) (s := s) (σV := Equiv.refl _) (σH := Equiv.refl _) K hK R H η d
  refine h0.trans (congrArg _ (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (sum_xA K R H.loops m0 m1 _)))
  refine congrArg₂ (· * ·) rfl ?_
  have hM := pdfMatD_xA K hg R H hx η d
  have hM' := (congrArg₂ (fun L₁ L₂ : List (Fin (xG true f m s).g.nH) => pdfMatD (Term.base K R) H η d L₁ L₂ 1)
    (List.map_id (ha true :: xa true m)) (List.map_id (hb true :: xb true m))).trans hM
  have hl : ∀ e : Fin 12, e = 0 → spin4 ((xG true f m s).g.field e) (σ e).1 = spin4 (.antiquark f) (σ (0 : Fin 12)).1 := by
    rintro _ rfl; rfl
  have key2 : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (i i' j j' : Fin 4), A = B → i = i' → j = j' → A i j = B i' j' := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact (key2 _ _ _ _ _ _ hM' (hl _ (by cases m <;> rfl))
    (show _ = spin4 (.quark f) (σ (1 : Fin 12)).1 from rfl)).trans (by rw [Matrix.smul_apply, smul_eq_mul]; first | rfl | simp [Matrix.smul_apply])

/-- **[P4.h12.a.v.q]** The virtual antiquark graphs have the form [P4.h12.a3.p.d5]. -/
theorem preForm_antiquark (f : Fin nf) (s : Bool) : PreForm true f s := by
  intro K ξ hK hg R H hx η d k m0 m1
  refine (preIntegrandD_xA (m := s) (s := s) K hK hg R H hx η d m0 m1).trans ?_
  have hp : (xG true f s s).g.pair (ql s) = ae s := by cases s <;> rfl
  have e1 : ((Term.base K R).propMom (ae s) H.loops).plus = -((Term.base K R).propMom (ql s) H.loops).plus := by
    rw [← hp, propMom_pair_term _ _ rfl]
    rfl
  have e2 : sqD (Term.base K R) H (ae s) = sqD (Term.base K R) H (ql s) := by rw [← hp]; exact sqD_pair_term _ _ _ rfl
  have e3 : glCoeff (Term.base K R) H η (8 : Fin 12) =
      Chain.sideConj s (-I) / Model.SM.feynmanDenom s (sqD (Term.base K R) H (8 : Fin 12)) η := by
    unfold glCoeff
    exact if_neg (by cases s <;> exact Bool.false_ne_true)
  have e4 : propFac (Term.base K R) H η (ae s) = Chain.sideConj s I / Model.SM.feynmanDenom s (sqD (Term.base K R) H (ql s)) η := by
    unfold propFac
    rw [e2, show (xG true f s s).side ((xG true f s s).g.vtx (ae s)) = s by cases s <;> rfl]
  rw [e1, e3, e4]
  have h := coupling_same s (((Term.base K R).propMom (ql s) H.loops).plus : ℂ)
    (Model.SM.feynmanDenom s (sqD (Term.base K R) H (8 : Fin 12)) η) (Model.SM.feynmanDenom s (sqD (Term.base K R) H (ql s)) η)
  unfold virGraphFac
  rw [← h, show flowDensity (!true) K.T f k = K.T.treeAntiquarkDensity f k from rfl]
  push_cast
  ring

end Pre

end DISFact.WilsonOne
