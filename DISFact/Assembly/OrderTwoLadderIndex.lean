import DISFact.Assembly.OrderTwoLadderChain
import DISFact.Assembly.OrderTwoLadderPdfPre

/-!
# [P4.h11.c3.f] Index sums of the ladder

The colour and spin sums of the DIS ladder and of the PDF ladder agree: the struck quark line of the DIS
graph has the colour `δ` of the cut Wilson line of the PDF graph.
-/

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h11.c3.f.d4a]** The colour matrix [GE.E9e] of a Wilson emission as a function of the colour
labels. -/
noncomputable def wilsonColorOf (Γ : CutGraph nf) (a : Fin Γ.g.nH → Fin 3) (b : Fin Γ.g.nH → Model.SM.Adj)
    (e₁ e₂ hg : Fin Γ.g.nH) : ℂ :=
  let eInf := if eikNear e₁ then e₁ else e₂
  let anti := (List.finRange Γ.g.nV).any fun v =>
    match Γ.g.kind v with
    | .pdfOp (.antiquark _) =>
      (findField Γ v .eikonal 0).any fun e => (eikChain Γ.g.nH e).contains eInf
    | _ => false
  let (eOut, eIn) := eikonalColorSlots e₁ e₂
  (if anti then -1 else 1) * Model.SM.eikonalColor (b hg) (a eOut) (a eIn)

/-- **[P4.h11.c3.f.d4]** The colour factor [GE.E25] as a function of the fundamental and adjoint colour
labels of the half-edges. -/
noncomputable def colorOf (Γ : CutGraph nf) (ch : Fin nf → ℝ) (ξ : ℝ) (a : Fin Γ.g.nH → Fin 3)
    (b : Fin Γ.g.nH → Model.SM.Adj) : ℂ :=
  let th : QCDTheory := ⟨nf, ch, ξ⟩
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  (∏ v : Fin Γ.g.nV, if Γ.g.kind v = .target then 1 else
    if isPdfOp v then
      match findField Γ v .eikonal 0,
        ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with
      | some e, some hp =>
        if a e = a hp then 1 else 0
      | _, _ => 0
    else if Γ.g.kind v = .eikonalG then
      match findField Γ v .eikonal 0, findField Γ v .eikonal 1, findField Γ v .gluon 0 with
      | some e1, some e2, some hg =>
        wilsonColorOf Γ a b e1 e2 hg
      | _, _, _ => 0
    else
    match Model.SM.slotKinds (Γ.g.kind v) with
    | none => 0
    | some l =>
      let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v l
      let a' : ℕ → Model.SM.Adj := fun i => match he i with
        | some h => b h
        | none => 0
      match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v)
          zero zero 0, he 1, he 0 with
      | some (_, colF), some hOut, some hIn =>
        colF a' (a hOut) (a hIn)
      | none, _, _ =>
        match Model.SM.bosonColor (Γ.g.kind v) with
        | some c => c a'
        | none => 0
      | _, _, _ => 0) *
  ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h),
    match Γ.g.field h with
    | .quark _ | .antiquark _ =>
      if a h = a (Γ.g.pair h) then 1
      else 0
    | .gluon | .ghost | .antighost =>
      if b h = b (Γ.g.pair h) then 1
      else 0
    | .eikonal =>
      if a h = a (Γ.g.pair h) then 1
      else 0

/-- **[P4.h11.c3.f.h19a]** The colour factor reads the colour labels only. -/
theorem colorFactorD_eq_colorOf {Γ : CutGraph nf} (t : Term Γ) (σ : Assign Γ) :
    colorFactorD t σ = colorOf Γ t.kin.charge t.kin.gaugeParam
      (fun h => col3 (Γ.g.field h) (σ h).2) (fun h => adjOf (Γ.g.field h) (σ h).2) := rfl

set_option maxHeartbeats 1600000 in
/-- **[P4.h11.c3.f.h19b]** The two ladders have the same colour factor: the `δ` of the struck quark line is
that of the cut Wilson line. -/
theorem colorOf_ladder (f : Fin nf) (anti : Bool) (ch ch' : Fin nf → ℝ) (ξ ξ' : ℝ) (a : Fin 12 → Fin 3)
    (b : Fin 12 → Model.SM.Adj) : colorOf (ladderLit f anti) ch ξ a b = colorOf (pdfLit f anti) ch' ξ' a b := by
  have hs : ∀ i j : Fin 12, (if a i = a j then (1 : ℂ) else 0) = if a j = a i then 1 else 0 := fun i j => by
    simp only [eq_comm (a := a i)]
  unfold colorOf
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => ?_) (Finset.prod_congr rfl fun h _ => ?_)
  · change Fin 5 at v
    cases anti <;> fin_cases v <;>
      simp (config := {decide := true}) [isPdfOp, findField, hList, List.finRange_succ, slotHE,
        Model.SM.slotKinds, Model.SM.lineRule, slotField, Matrix.one_apply, repField, FieldKind.dual,
        ladderParton, List.filter] <;>
      first | rfl | exact hs _ _
  · change Fin 12 at h
    cases anti <;> fin_cases h <;> rfl

/-- **[P4.h11.c3.f.d5]** Change of species of a half-edge's label: colour is kept between quark and Wilson
lines, the spin label of a Wilson line becomes `0`. -/
def conv : (g g' : FieldKind nf) → g.spinIdx × evColor g → g'.spinIdx × evColor g'
  | .quark _, .quark _, x => x
  | .antiquark _, .antiquark _, x => x
  | .gluon, .gluon, x => x
  | .eikonal, .eikonal, x => x
  | .eikonal, .quark _, x => ((0 : Fin 4), x.2)
  | .eikonal, .antiquark _, x => ((0 : Fin 4), x.2)
  | .quark _, .eikonal, x => ((), x.2)
  | .antiquark _, .eikonal, x => ((), x.2)
  | _, .quark _, _ => ((0 : Fin 4), (0 : Fin 3))
  | _, .antiquark _, _ => ((0 : Fin 4), (0 : Fin 3))
  | _, .gluon, _ => ((0 : Fin 4), (0 : Fin 8))
  | _, .eikonal, _ => ((), (0 : Fin 3))
  | _, .ghost, _ => ((), (0 : Fin 8))
  | _, .antighost, _ => ((), (0 : Fin 8))

/-- **[P4.h11.c3.f.d6]** Two species that may stand on the same half-edge of the two ladders. -/
def Same : FieldKind nf → FieldKind nf → Prop
  | .quark _, .quark _ | .antiquark _, .antiquark _ | .gluon, .gluon | .eikonal, .quark _
  | .eikonal, .antiquark _ => True
  | _, _ => False

/-- **[P4.h11.c3.f.h19c]** The change of species keeps the colours, and is a bijection on spin label `0`. -/
theorem conv_spec {g g' : FieldKind nf} (h : Same g g') (x : g.spinIdx × evColor g)
    (y : g'.spinIdx × evColor g') :
    col3 g' (conv g g' x).2 = col3 g x.2 ∧ adjOf g' (conv g g' x).2 = adjOf g x.2 ∧
      conv g' g (conv g g' x) = x ∧ (spin4 g x.1 = 0 → spin4 g' (conv g g' x).1 = 0) ∧
      (spin4 g' y.1 = 0 → spin4 g (conv g' g y).1 = 0) ∧
      (spin4 g' y.1 = 0 ∨ g ≠ .eikonal → conv g g' (conv g' g y) = y) := by
  cases g <;> cases g' <;> try exact h.elim
  · exact ⟨rfl, rfl, rfl, id, id, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, id, id, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, id, id, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun h => h.elim
      (fun h => Prod.ext h.symm rfl) fun h => absurd rfl h⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun h => h.elim
      (fun h => Prod.ext h.symm rfl) fun h => absurd rfl h⟩

/-- **[P4.h11.c3.f.h19d]** The species of the half-edges of the two ladders. -/
theorem ladder_same (f : Fin nf) (anti : Bool) (h : Fin 12) :
    Same ((pdfLit f anti).g.field h) ((ladderLit f anti).g.field h) ∧
      ((ladderLit f anti).g.kind ((ladderLit f anti).g.vtx h) = .target →
        (pdfLit f anti).g.field h ≠ .eikonal) ∧
      ((pdfLit f anti).g.kind ((pdfLit f anti).g.vtx h) = .target ↔
        (ladderLit f anti).g.kind ((ladderLit f anti).g.vtx h) = .target) := by
  cases anti <;> fin_cases h <;>
    exact ⟨trivial, by first | (intro h; cases h; done) | (intro _ h; cases h; done),
      by first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩

/-- **[P4.h11.c3.f.h20] The index sums of the two ladders agree** for a summand that reads the target's
labels only. -/
theorem sum_ladder_assign (f : Fin nf) (anti : Bool) (t : Term (ladderLit f anti)) (u : Term (pdfLit f anti))
    (G : Assign (ladderLit f anti) → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ladderLit f anti) => tgtSpinOnly σ), colorFactorD t σ * G σ =
      ∑ τ ∈ Finset.univ.filter (fun τ : Assign (pdfLit f anti) => tgtSpinOnly τ),
        colorFactorD u τ * G (fun h => conv ((pdfLit f anti).g.field h) ((ladderLit f anti).g.field h) (τ h)) := by
  symm
  refine Finset.sum_nbij' (fun τ h => conv ((pdfLit f anti).g.field h) ((ladderLit f anti).g.field h) (τ h))
    (fun σ h => conv ((ladderLit f anti).g.field h) ((pdfLit f anti).g.field h) (σ h)) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro h hh
    obtain ⟨s1, -, s3⟩ := ladder_same f anti h
    exact (conv_spec s1 (τ h) (conv _ _ (τ h))).2.2.2.1 (hτ h fun e => hh (s3.1 e))
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro h hh
    obtain ⟨s1, -, s3⟩ := ladder_same f anti h
    exact (conv_spec s1 (conv _ _ (σ h)) (σ h)).2.2.2.2.1 (hσ h fun e => hh (s3.2 e))
  · intro τ _
    funext h
    exact (conv_spec (ladder_same f anti h).1 (τ h) (conv _ _ (τ h))).2.2.1
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    funext h
    obtain ⟨s1, s2, -⟩ := ladder_same f anti h
    refine (conv_spec s1 (conv _ _ (σ h)) (σ h)).2.2.2.2.2 ?_
    by_cases hh : (ladderLit f anti).g.kind ((ladderLit f anti).g.vtx h) = .target
    · exact .inr (s2 hh)
    · exact .inl (hσ h hh)
  · intro τ _
    refine congrArg (· * _) ?_
    rw [colorFactorD_eq_colorOf, colorFactorD_eq_colorOf]
    refine (colorOf_ladder f anti t.kin.charge _ t.kin.gaugeParam _ _ _).symm.trans ?_
    refine congrArg₂ (colorOf (ladderLit f anti) _ _) (funext fun h => ?_) (funext fun h => ?_)
    · exact (conv_spec (ladder_same f anti h).1 (τ h) (conv _ _ (τ h))).1.symm
    · exact (conv_spec (ladder_same f anti h).1 (τ h) (conv _ _ (τ h))).2.1.symm

end OrderTwo

end DISFact
