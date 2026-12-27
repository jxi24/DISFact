import DISFact.Assembly.PdfChainGluonMem
import DISFact.Assembly.HardKernelRealNestedForms
import DISFact.Assembly.OrderTwoLadderPoint

/-!
# [P4.h13.reg.c.y] The pre-integrand of the one-gluon PDF graphs of the interference cuts

`chainWilsonGraph f true` [GE.E32m] and its mirror [P4.h13.reg.c.x.d1] as `wilsonG`: colour factor `C_F` and the pre-integrand
[GE.E26a] of any term with Feynman gluon numerator and without projections.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-- **[P4.h13.reg.c.y.d1]** PDF graph with the half-edges of `chainWilsonGraph`, `p` its pairing; the Wilson vertex `3` on the
side `sx`, the quark-gluon vertex `4` on the side `sy`. -/
abbrev wilsonG (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark f), .pdfOp (.quark f), .eikonalG, .qqg f]
      pair := p
      pair_invol := hp
      field := ![.quark f, .antiquark f, .antiquark f, .eikonal, .quark f, .eikonal,
        .eikonal, .eikonal, .gluon, .antiquark f, .quark f, .gluon] }
  side := ![true, true, false, sx, sy]

/-- **[P4.h13.reg.c.y.d2]** The PDF graph of `outerLeftG`. -/
abbrev wilsonLeftG (f : Fin nf) : CutGraph nf := wilsonG f ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] (by decide) false true

/-- **[P4.h13.reg.c.y.d3]** The PDF graph of `outerRightG`. -/
abbrev wilsonRightG (f : Fin nf) : CutGraph nf := wilsonG f ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8] (by decide) true false

/-- **[P4.h13.reg.c.y1]** They are `chainWilsonGraph f true` [GE.E32m] and its mirror. -/
theorem wilsonG_eq (f : Fin nf) : wilsonLeftG f = chainWilsonGraph f true ∧ wilsonRightG f = chainWilsonMirror f := ⟨rfl, rfl⟩

/-! ### Labels -/

section Labels

variable {f : Fin nf} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.y.d4]** Quark, antiquark or Wilson line. -/
def Tri (f : Fin nf) (k : FieldKind nf) : Prop := k = .quark f ∨ k = .antiquark f ∨ k = .eikonal

/-- **[P4.h13.reg.c.y2]** The colour of `fillIdx`. -/
theorem col3_fillW {k : FieldKind nf} (hk : Tri f k) (s : Fin 4) (c : Fin 3) (A : Model.SM.Adj) :
    col3 k (fillIdx k s c A).2 = c := by
  rcases hk with rfl | rfl | rfl <;> rfl

/-- **[P4.h13.reg.c.y3]** The spin of `fillIdx`; `0` on a Wilson line. -/
theorem spin4_fillW {k : FieldKind nf} (hk : Tri f k ∨ k = .gluon) (s : Fin 4) (c : Fin 3) (A : Model.SM.Adj) :
    spin4 k (fillIdx k s c A).1 = if k = .eikonal then 0 else s := by
  rcases hk with (rfl | rfl | rfl) | rfl <;> simp <;> rfl

/-- **[P4.h13.reg.c.y4]** An index is determined by its labels. -/
theorem eq_fillW {k : FieldKind nf} (hk : Tri f k ∨ k = .gluon) (x : k.spinIdx × evColor k) {s : Fin 4} {c : Fin 3}
    {A : Model.SM.Adj} (hs : k ≠ .eikonal → spin4 k x.1 = s) (hc : k ≠ .gluon → col3 k x.2 = c)
    (hA : k = .gluon → adjOf k x.2 = A) : fillIdx k s c A = x := by
  rcases hk with (rfl | rfl | rfl) | rfl
  · rw [← hc (by simp), ← hs (by simp)]; rfl
  · rw [← hc (by simp), ← hs (by simp)]; rfl
  · rw [← hc (by simp)]; rfl
  · rw [← hA rfl, ← hs (by simp)]; rfl

/-- **[P4.h13.reg.c.y5]** The colour `δ` of a quark or Wilson line. -/
theorem lineColor_col (σ : Assign Γ) {h : Fin Γ.g.nH} (hk : Tri f (Γ.g.field h)) :
    lineColor σ h = if colAt σ h = colAt σ (Γ.g.pair h) then 1 else 0 := by
  unfold lineColor colAt
  split
  · rfl
  · rfl
  · rename_i e; exact absurd hk (by simp [Tri, e])
  · rename_i e; exact absurd hk (by simp [Tri, e])
  · rename_i e; exact absurd hk (by simp [Tri, e])
  · rfl

end Labels

/-! ### Colour -/

section Colour

variable (f : Fin nf) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.y6]** The fields of `wilsonG`. -/
theorem field_wilson (h : Fin 12) :
    (Tri f ((wilsonG f p hp sx sy).g.field h) ∨ (wilsonG f p hp sx sy).g.field h = .gluon) ∧
      (h ≠ 8 → h ≠ 11 → Tri f ((wilsonG f p hp sx sy).g.field h)) ∧
      ((wilsonG f p hp sx sy).g.field h = .gluon → h = 8 ∨ h = 11) := by
  fin_cases h <;> simp [Tri]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y7]** The colour factors of the vertices of `wilsonG`, with the Wilson generator in quark-flow order. -/
theorem vertexColor_wilson (t : Term (wilsonG f p hp sx sy))
    (hsl : eikonalColorSlots (Γ := wilsonG f p hp sx sy) 6 7 = (7, 6)) (σ : Assign (wilsonG f p hp sx sy)) :
    vertexColor t σ (0 : Fin 5) = 1 ∧
    vertexColor t σ (1 : Fin 5) = (if colAt σ (2 : Fin 12) = colAt σ (3 : Fin 12) then 1 else 0) ∧
    vertexColor t σ (2 : Fin 5) = (if colAt σ (4 : Fin 12) = colAt σ (5 : Fin 12) then 1 else 0) ∧
    vertexColor t σ (3 : Fin 5) = SU3.su3.t (adjAt σ (8 : Fin 12)) (colAt σ (7 : Fin 12)) (colAt σ (6 : Fin 12)) ∧
    vertexColor t σ (4 : Fin 5) = SU3.su3.t (adjAt σ (11 : Fin 12)) (colAt σ (10 : Fin 12)) (colAt σ (9 : Fin 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [vertexColor]
  · refine Eq.trans (b := if colAt σ (3 : Fin 12) = colAt σ (2 : Fin 12) then 1 else 0) ?_ (if_congr eq_comm rfl rfl)
    simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList, List.finRange_succ]
    simp (config := {decide := true})
    rfl
  · refine Eq.trans (b := if colAt σ (5 : Fin 12) = colAt σ (4 : Fin 12) then 1 else 0) ?_ (if_congr eq_comm rfl rfl)
    simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList, List.finRange_succ]
    simp (config := {decide := true})
    rfl
  · have h1 : vertexColor t σ (3 : Fin 5) = eikonalVertexColor (Γ := wilsonG f p hp sx sy) σ 6 7 8 := by
      simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList, List.finRange_succ]
      simp (config := {decide := true})
    have h2 : ((List.finRange (wilsonG f p hp sx sy).g.nV).any fun v =>
        match (wilsonG f p hp sx sy).g.kind v with
        | .pdfOp (.antiquark _) => (findField (wilsonG f p hp sx sy) v .eikonal 0).any fun e =>
            (eikChain (Γ := wilsonG f p hp sx sy) 12 e).contains
              (if eikNear (Γ := wilsonG f p hp sx sy) 6 then 6 else 7)
        | _ => false) = false := by
      simp [List.finRange_succ]
    rw [h1]
    unfold eikonalVertexColor
    rw [hsl]
    dsimp only
    refine (congrArg (fun b : Bool => (if b = true then (-1 : ℂ) else 1) * _) h2).trans ?_
    exact one_mul _
  · simp (config := {decide := true}) only [vertexColor, isPdfOp, findField, hList,
      List.finRange_succ, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField, id]
    simp (config := {decide := true})
    rfl

/-- **[P4.h13.reg.c.y.d5]** Labels of the assignment with target spins `s`, `r`, line colours by the classes `lab` and gluon
colour `A`. -/
def wilsonAssign (lab : Fin 12 → Fin 3)
    (x : Fin 4 × Fin 4 × Fin 3 × Fin 3 × Fin 3 × Model.SM.Adj) : Assign (wilsonG f p hp sx sy) :=
  fun h => fillIdx ((wilsonG f p hp sx sy).g.field h)
    ((![x.1, x.2.1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → Fin 4) h)
    ((![x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] : Fin 3 → Fin 3) (lab h)) x.2.2.2.2.2

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y8] Colour and spin sum of a PDF graph `wilsonG`:** `C_F` times the sum over spins and one colour, as
[P4.h13.d5b] for the DIS graphs. -/
theorem colourSum_wilson (t : Term (wilsonG f p hp sx sy)) (lab : Fin 12 → Fin 3) (b : Fin 12)
    (hb8 : b ≠ 8) (hb11 : b ≠ 11) (hb : lab b = 1) (h0 : lab 0 = 0) (h1 : lab 1 = 2)
    (hp8 : p 8 = 11) (hp11 : p 11 = 8) (hlab : ∀ h, lab (p h) = lab h) (h23 : lab 2 = lab 3)
    (h45 : lab 4 = lab 5)
    (hsl : eikonalColorSlots (Γ := wilsonG f p hp sx sy) 6 7 = (7, 6))
    (hxy : (lab 7 = 1 ∧ lab 6 = 0 ∧ lab 10 = 2 ∧ lab 9 = 1) ∨
      (lab 7 = 2 ∧ lab 6 = 1 ∧ lab 10 = 1 ∧ lab 9 = 0))
    (hconn : ∀ c : Fin 12 → Fin 3, (∀ h, h ≠ 8 → h ≠ 11 → c h = c (p h)) → c 2 = c 3 → c 4 = c 5 →
      ∀ h, h ≠ 8 → h ≠ 11 → c h = (![c 0, c b, c 1] : Fin 3 → Fin 3) (lab h))
    (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
        (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) =
      4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i := by
  classical
  have pne : ∀ h, h ≠ 8 → h ≠ 11 → p h ≠ 8 ∧ p h ≠ 11 := by
    intro h h8 h11
    constructor
    · intro e; apply h11; rw [← hp h, e, hp8]
    · intro e; apply h8; rw [← hp h, e, hp11]
  have colE : ∀ x h, h ≠ (8 : Fin 12) → h ≠ (11 : Fin 12) →
      colAt (wilsonAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h =
        (![x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] : Fin 3 → Fin 3) (lab h) := fun x h a b =>
    col3_fillW ((field_wilson f h).2.1 a b) _ _ _
  have adjE : ∀ x h, h = (8 : Fin 12) ∨ h = (11 : Fin 12) →
      adjAt (wilsonAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h = x.2.2.2.2.2 := by
    rintro x h (rfl | rfl) <;> exact adjOf_fillIdx rfl _ _ _
  -- the value on the assignments `wilsonAssign`
  have hval : ∀ x, colorFactorD t (wilsonAssign f lab x) =
      SU3.su3.t x.2.2.2.2.2 x.2.2.2.1 x.2.2.1 * SU3.su3.t x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1 := by
    intro x
    obtain ⟨v0, v1, v2, v3, v4⟩ := vertexColor_wilson f t hsl (wilsonAssign f lab x)
    have hv := Fin.prod_univ_five (fun v : Fin 5 => vertexColor t (wilsonAssign f lab x) v)
    have hl : (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < p h),
        lineColor (wilsonAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) h) = 1 := by
      refine Finset.prod_eq_one fun h _ => ?_
      by_cases h8 : h = 8
      · subst h8
        rw [lineColor_gluon _ rfl]
        exact ite_eq_left ((adjE x 8 (.inl rfl)).trans (adjE x _ (.inr hp8)).symm)
      by_cases h11 : h = 11
      · subst h11
        rw [lineColor_gluon _ rfl]
        exact ite_eq_left ((adjE x 11 (.inr rfl)).trans (adjE x _ (.inl hp11)).symm)
      rw [lineColor_col _ ((field_wilson f h).2.1 h8 h11)]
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
  have hzero : ∀ σ : Assign (wilsonG f p hp sx sy), colorFactorD t σ ≠ 0 →
      (∀ h, h ≠ (8 : Fin 12) → h ≠ (11 : Fin 12) → colAt σ h =
        (![colAt σ (0 : Fin 12), colAt σ b, colAt σ (1 : Fin 12)] : Fin 3 → Fin 3) (lab h)) ∧
      adjAt σ (11 : Fin 12) = adjAt σ (8 : Fin 12) := by
    intro σ hne
    obtain ⟨-, v1, v2, -, -⟩ := vertexColor_wilson f t hsl σ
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
        ((lineColor_col σ ((field_wilson f h).2.1 h8 h11)).trans (ite_eq_right hc))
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
    SU3.su3.t x.2.2.2.2.2 x.2.2.2.1 x.2.2.1 * SU3.su3.t x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1 *
      F x.1 x.2.1 x.2.2.1 x.2.2.2.2.1
  have hsum : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
        (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = ∑ x, G x := by
    rw [Finset.sum_filter]
    symm
    refine Fintype.sum_of_injective (wilsonAssign f lab) ?_ _ _ ?_ ?_
    · intro x y hxy'
      have a0 := congrArg (fun σ : Assign (wilsonG f p hp sx sy) => spin4 _ (σ (0 : Fin 12)).1) hxy'
      have a1 := congrArg (fun σ : Assign (wilsonG f p hp sx sy) => spin4 _ (σ (1 : Fin 12)).1) hxy'
      have c0 := congrArg (fun σ : Assign (wilsonG f p hp sx sy) => colAt σ (0 : Fin 12)) hxy'
      have cb := congrArg (fun σ : Assign (wilsonG f p hp sx sy) => colAt σ b) hxy'
      have c1 := congrArg (fun σ : Assign (wilsonG f p hp sx sy) => colAt σ (1 : Fin 12)) hxy'
      have g8 := congrArg (fun σ : Assign (wilsonG f p hp sx sy) => adjAt σ (8 : Fin 12)) hxy'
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
      refine eq_fillW (field_wilson f h).1 (σ h) ?_ ?_ ?_
      · have hs' := hs h
        clear hcol hadj hc hne hσ hs hval hzero colE adjE
        fin_cases h
        · exact fun _ => rfl
        · exact fun _ => rfl
        all_goals exact fun _ => hs' (by simp)
      · intro hg
        exact hcol h (fun e => hg (by subst e; rfl)) (fun e => hg (by subst e; rfl))
      · intro hg
        rcases (field_wilson f (p := p) (hp := hp) (sx := sx) (sy := sy) h).2.2 hg with rfl | rfl
        · rfl
        · exact hadj
    · intro x
      have hs : tgtSpinOnly (wilsonAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x) := by
        intro h hh
        refine (spin4_fillW (field_wilson f h).1 _ _ _).trans ?_
        fin_cases h
        · exact absurd rfl hh
        · exact absurd rfl hh
        all_goals simp
      rw [ite_eq_left hs, hval]
      have e0 := colE x (0 : Fin 12) (by decide) (by decide)
      have e1 := colE x (1 : Fin 12) (by decide) (by decide)
      rw [h0] at e0
      rw [h1] at e1
      have e0' : col3 (.quark f) (wilsonAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x (0 : Fin 12)).2 =
          x.2.2.1 := e0
      have e1' : col3 (.antiquark f) (wilsonAssign f (p := p) (hp := hp) (sx := sx) (sy := sy) lab x (1 : Fin 12)).2 =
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
  have hk : ∀ l : Fin 3, (∑ j : Fin 3, ∑ A : Model.SM.Adj, SU3.su3.t A j i * SU3.su3.t A l j * F s r i l) =
      if i = l then 4 / 3 * F s r i l else 0 := by
    intro l
    simp only [← Finset.sum_mul, colour_sum_open]
    split_ifs <;> simp
  simp only [hk, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Colour

/-! ### Target sum -/

section Target

open PartonicEval

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.y9]** The target sum of a PDF graph `wilsonG`, as [P4.h13.reg.c3.e]. -/
theorem sum_target_wilson (hs0 : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (p 1)) = false)
    (t t' : Term (wilsonG f p hp sx sy)) (hb : t.blobMap = none) (L : FullLoop (wilsonG f p hp sx sy))
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m) (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t' σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) =
        4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i) (c : ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (spin4 (.quark f) (σ (0 : Fin 12)).1)) = c * (4 / 3 * t.kin.T.treeQuarkDensity f m) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    have hl : hList (wilsonG f p hp sx sy) (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
      simp (config := {decide := true}) [hList, List.finRange_succ]
    have a0 : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx ((wilsonG f p hp sx sy).g.pair (0 : Fin 12))) =
        true := hs0
    have a1 : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx ((wilsonG f p hp sx sy).g.pair (1 : Fin 12))) =
        false := hs1
    unfold targetFactorEdges
    rw [hl]
    simp at a0 a1
    simp [a0, a1]
  have h1 := hcol fun s r i i' => t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) *
      (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) r s)
  have h2 := (sum_handbagAmp_gammaPlus t.kin f m).1
  have h3 : flowDensity true t.kin.T f m = t.kin.T.treeQuarkDensity f m := rfl
  rw [h3] at h2
  have htf : ∀ σ : Assign (wilsonG f p hp sx sy), targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    have aux : ∀ b0 b1 : Bool, b0 = true → b1 = false → t.kin.T.amp [(.quark f, b0), (.antiquark f, b1)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
      rintro _ _ rfl rfl
      rfl
    rw [targetFactor_eq_on_of_edges he (by simp), ← aux _ _ hs0 hs1]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact (ite_eq_left (show (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (p 0)) = true
          from hs0)).trans m0
      | ⟨1, _⟩ => exact (ite_eq_right (show ¬ (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (p 1)) = true by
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
  · have h4 : ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp t.kin f m m x *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.2 x.2.1 = ∑ s, ∑ r, ∑ i, handbagAmp t.kin f m m (i, s, r) *
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) r s := by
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

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.y10]** The cut gluon without a K mark. -/
theorem gluonTermsD_wilson (p8 : p 8 = 11) (hcut : Canon.isCut (wilsonG f p hp sx sy) (8 : Fin 12) = true)
    (t : Term (wilsonG f p hp sx sy)) (H : HardSplit (wilsonG f p hp sx sy)) (η : ℝ)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .feynman) :
    gluonTermsD t H η (8 : Fin 12) = [(-1, .label, .label)] := by
  unfold gluonTermsD
  dsimp only
  rw [ite_eq_left hcut, p8, g8, g11]

/-- **[P4.h13.reg.c.y11]** The quark-gluon vertex of `wilsonG`: `n̸` from the Wilson end of the gluon. -/
theorem vertex_wilson (t : Term (wilsonG f p hp sx sy)) (H : HardSplit (wilsonG f p hp sx sy)) (pm : PhotonMode)
    (p8 : p 8 = 11) (p11 : p 11 = 8) :
    vertexLineD t pm [((8 : Fin 12), (-1, .label, .label))] (4 : Fin 5) ++ ctVertexLineD t H pm (10 : Fin 12) =
      [(Chain.sideConj sy (I * (4 * Real.pi : ℝ)), [.vec (cvec wilsonDir)])] := by
  have hf : findField (wilsonG f p hp sx sy) (4 : Fin 5) .gluon 0 = some (11 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ]
  simp (config := {decide := true}) [vertexLineD, ctVertexLineD, hf, p8, p11, Model.SM.lineRule, fsmul]
  refine Eq.trans (b := Chain.sideConj sy (I * ((4 * Real.pi : ℝ) : ℂ))) rfl ?_
  push_cast
  rfl

/-- **[P4.h13.reg.c.y12]** The Wilson vertex of `wilsonG`. -/
theorem eikVertex_wilson (p8 : p 8 = 11) :
    (((List.finRange (wilsonG f p hp sx sy).g.nV).filter fun v => (wilsonG f p hp sx sy).g.kind v == .eikonalG).map
      (eikVertexD [((8 : Fin 12), (-1, .label, .label))])).prod = Chain.sideConj sx (I * (4 * Real.pi : ℝ)) := by
  have hE : ((List.finRange (wilsonG f p hp sx sy).g.nV).filter fun v => (wilsonG f p hp sx sy).g.kind v == .eikonalG) =
      [(3 : Fin 5)] := by simp (config := {decide := true}) [List.finRange_succ]
  have hf : findField (wilsonG f p hp sx sy) (3 : Fin 5) .gluon 0 = some (8 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ]
  rw [hE]
  simp (config := {decide := true}) [eikVertexD, hf, p8]

/-- **[P4.h13.reg.c.y13]** The gluon line of `wilsonG`. -/
theorem gluonReps_wilson (p8 : p 8 = 11) (p11 : p 11 = 8) : gluonReps (Γ := wilsonG f p hp sx sy) = [(8 : Fin 12)] := by
  simp (config := {decide := true}) [gluonReps, List.finRange_succ, p8, p11]

/-- **[P4.h13.reg.c.y.d6]** The factor of the chain: `−(4π)² · 2S⁺` times the propagator factor of the quark line `S`. -/
noncomputable def wilsonFac {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (e : Fin Γ.g.nH) : ℂ :=
  -(4 * Real.pi : ℂ) ^ 2 * (2 * (t.propMom e H.loops).plus) * propFac t H η e

/-- **[P4.h13.reg.c.y14]** The couplings of the two vertices on opposite sides of the cut. -/
theorem coupling_pair (s : Bool) (a b : ℂ) :
    2 * a * ((-1 * Chain.sideConj (!s) (I * (4 * Real.pi : ℝ)) * b) * Chain.sideConj s (I * (4 * Real.pi : ℝ))) =
      -(4 * Real.pi : ℂ) ^ 2 * (2 * a) * b := by
  cases s <;> simp only [Chain.sideConj, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Complex.star_def, map_mul,
    conj_I, conj_ofReal] <;> push_cast <;> linear_combination (16 * Real.pi ^ 2 * (2 * a) * b : ℂ) * I_sq

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y15]** The Dirac matrix [GE.E32f] of `wilsonLeftG`. -/
theorem pdfMatD_wilsonLeft (t : Term (wilsonLeftG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .feynman) (H : HardSplit (wilsonLeftG f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    pdfMatD t H η d [(0 : Fin 12), (10 : Fin 12)] [(4 : Fin 12)] 1 =
      wilsonFac t H η (10 : Fin 12) • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) := by
  have L0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have L4 := line_target t hins H η (ho := (4 : Fin 12)) rfl
  have L10 := line_prop t hins hres H η (ho := (10 : Fin 12)) rfl rfl
  have V := vertex_wilson t H .metric rfl rfl
  unfold pdfMatD
  rw [gluonReps_wilson rfl rfl, gluon_choice (gluonTermsD_wilson rfl rfl t H η g8 g11), List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  refine Eq.trans (congrArg (flatMatD H d) ?_) ((flatMatD_rungFlat H hx
    (-1 * Chain.sideConj (!true) (I * (4 * Real.pi : ℝ)) * propFac t H η (10 : Fin 12)) (ltCoeff t H.dir (10 : Fin 12))
    (Chain.sideConj true (I * (4 * Real.pi : ℝ))) (t.propMom (10 : Fin 12) H.loops)).trans
      (congrArg (· • _) (coupling_pair true _ _)))
  unfold pdfLineD
  rw [eikVertex_wilson rfl]
  have hE1 : chainElemsD t H η .metric [(0 : Fin 12), (10 : Fin 12)] [((8 : Fin 12), (-1, .label, .label))] =
      [quarkLineD t H η (10 : Fin 12), vertexLineD t .metric [((8 : Fin 12), (-1, .label, .label))] (4 : Fin 5) ++
        ctVertexLineD t H .metric (10 : Fin 12), quarkLineD t H η (0 : Fin 12)] := rfl
  have hE2 : chainElemsD t H η .metric [(4 : Fin 12)] [((8 : Fin 12), (-1, .label, .label))] =
      [quarkLineD t H η (4 : Fin 12)] := rfl
  rw [hE1, hE2, L0, L4, L10, V]
  simp [fmul, fsmul, fone, pdfJunction]
  constructor <;> ring

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y16]** The Dirac matrix [GE.E32f] of `wilsonRightG`. -/
theorem pdfMatD_wilsonRight (t : Term (wilsonRightG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .feynman) (H : HardSplit (wilsonRightG f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    pdfMatD t H η d [(0 : Fin 12)] [(4 : Fin 12), (10 : Fin 12)] 1 =
      wilsonFac t H η (4 : Fin 12) • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) := by
  have L0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have L4 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have L10 := line_target t hins H η (ho := (10 : Fin 12)) rfl
  have V := vertex_wilson t H .metric rfl rfl
  unfold pdfMatD
  rw [gluonReps_wilson rfl rfl, gluon_choice (gluonTermsD_wilson rfl rfl t H η g8 g11), List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  refine Eq.trans (congrArg (flatMatD H d) ?_) ((flatMatD_rungFlat H hx
    (-1 * Chain.sideConj (!false) (I * (4 * Real.pi : ℝ)) * propFac t H η (4 : Fin 12)) (ltCoeff t H.dir (4 : Fin 12))
    (Chain.sideConj false (I * (4 * Real.pi : ℝ))) (t.propMom (4 : Fin 12) H.loops)).trans
      (congrArg (· • _) (coupling_pair false _ _)))
  unfold pdfLineD
  rw [eikVertex_wilson rfl]
  have hE1 : chainElemsD t H η .metric [(4 : Fin 12), (10 : Fin 12)] [((8 : Fin 12), (-1, .label, .label))] =
      [quarkLineD t H η (10 : Fin 12), vertexLineD t .metric [((8 : Fin 12), (-1, .label, .label))] (4 : Fin 5) ++
        ctVertexLineD t H .metric (10 : Fin 12), quarkLineD t H η (4 : Fin 12)] := rfl
  have hE2 : chainElemsD t H η .metric [(0 : Fin 12)] [((8 : Fin 12), (-1, .label, .label))] =
      [quarkLineD t H η (0 : Fin 12)] := rfl
  rw [hE1, hE2, L0, L4, L10, V]
  simp [fmul, fsmul, fone, pdfJunction, wilsonDir]
  constructor <;> ring

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y17]** The pre-integrand [GE.E26a] of a PDF graph `wilsonG` from its chain and Dirac matrix. -/
theorem preIntegrandD_wilson (hs0 : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (p 1)) = false)
    (t : Term (wilsonG f p hp sx sy)) {a : Parton nf × ℝ} (hpdf : t.kin.pdf = some a) (hb : t.blobMap = none)
    (H : HardSplit (wilsonG f p hp sx sy)) (η : ℝ) (d : ℂ) {hs₁ hs₂ : List (Fin 12)}
    (hc : pdfChain t = some (hs₁, hs₂, 1)) (hh : hs₁.head? = some 0) (hl : hs₂.getLast? = some (p 1))
    (hcl : closedFermionLoops (Γ := wilsonG f p hp sx sy) = 0)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (wilsonG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1)
          (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (col3 (.quark f) (σ (0 : Fin 12)).2)
            (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    {κ E : ℂ} (hM : pdfMatD t.factorTerm H η d hs₁ hs₂ 1 = κ • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)))
    (hE : eikLinesD t.factorTerm H η = E)
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * E * (κ * (4 / 3 * t.kin.T.treeQuarkDensity f m)) := by
  have hT : (List.finRange (wilsonG f p hp sx sy).g.nV).find? (fun v => (wilsonG f p hp sx sy).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hG : pdfGluonLegTarget (Γ := wilsonG f p hp sx sy) (0 : Fin 5) = false := by
    simp (config := {decide := true}) [pdfGluonLegTarget, hList, List.finRange_succ]
  have hk1 : ∀ (σ : Assign (wilsonG f p hp sx sy)) (e : Fin 12), e = 1 →
      spin4 ((wilsonG f p hp sx sy).g.field e) (σ e).1 = spin4 (.antiquark f) (σ (1 : Fin 12)).1 := by
    rintro σ _ rfl; rfl
  unfold preIntegrandD
  rw [ite_eq_left (by rw [hpdf]; rfl)]
  unfold pdfPreIntegrandD
  rw [hc, hT]
  dsimp only
  rw [hh, hl]
  dsimp only
  rw [hG, hE, hcl, pow_zero, mul_one]
  simp only [Bool.false_eq_true, ↓reduceIte, hM]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_target_wilson hs0 hs1 t t.factorTerm hb H.loops m0 m1 hcol κ))
  rw [Matrix.smul_apply, smul_eq_mul]
  exact congrArg (fun z => colorFactorD t.factorTerm σ * targetFactor t σ H.loops (0 : Fin 5) *
    (κ * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) z (spin4 (.quark f) (σ (0 : Fin 12)).1))) (hk1 σ _ (hp 1))

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y18] Pre-integrand of the PDF graph of `outerLeftG`:** `C_F` times the target density, the eikonal factor of
the cut gluon and the uncut quark line `10`. -/
theorem preIntegrandD_wilsonLeft (t : Term (wilsonLeftG f)) {ξ : ℝ} (hpdf : t.kin.pdf = some (.quark f, ξ)) (hpp : t.pairProj = [])
    (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (hg : ∀ h, t.gnum h = .feynman) (hb : t.blobMap = none)
    (H : HardSplit (wilsonLeftG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) {m : LC}
    (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp false (t.factorTerm.propMom (11 : Fin 12) H.loops).plus η *
        (wilsonFac t.factorTerm H η (10 : Fin 12) * (4 / 3 * t.kin.T.treeQuarkDensity f m)) :=
  preIntegrandD_wilson rfl rfl t hpdf hb H η d (chainWilsonReal_pdfChain f t ξ hpdf hpp) rfl rfl (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_wilson f _ ![0, 2, 1, 1, 2, 2, 1, 2, 0, 0, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e3 := hc 3 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      simp at e0 e1 e2 e3 e5
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (pdfMatD_wilsonLeft t.factorTerm hins hres (hg _) (hg _) H hx η d)
    (eikLinesD_chainWilson_real f t.factorTerm H η) m0 m1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.y19] Pre-integrand of the PDF graph of `outerRightG`,** uncut quark line `4`. -/
theorem preIntegrandD_wilsonRight (t : Term (wilsonRightG f)) {ξ : ℝ} (hpdf : t.kin.pdf = some (.quark f, ξ)) (hpp : t.pairProj = [])
    (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (hg : ∀ h, t.gnum h = .feynman) (hb : t.blobMap = none)
    (H : HardSplit (wilsonRightG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) {m : LC}
    (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp true (t.factorTerm.propMom (8 : Fin 12) H.loops).plus η *
        (wilsonFac t.factorTerm H η (4 : Fin 12) * (4 / 3 * t.kin.T.treeQuarkDensity f m)) :=
  preIntegrandD_wilson rfl rfl t hpdf hb H η d (chainWilsonMirror_pdfChain f t ξ hpdf hpp) rfl rfl (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_wilson f _ ![0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 2, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e3 := hc 3 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      simp at e0 e1 e3 e4 e5
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (pdfMatD_wilsonRight t.factorTerm hins hres (hg _) (hg _) H hx η d)
    (eikLinesD_chainWilsonMirror f t.factorTerm H η) m0 m1

end Pre

end DISFact.RegionReal
