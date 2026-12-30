import DISFact.Graphs.GluonPdfOperator
import DISFact.Graphs.GluonPdfNet

/-!
# [G.38] Gluon PDF pre-integrand, staged for #288

The eikonal colour sum belongs to the adjoint Wilson path. The two gluon
edges at the operators enter a single numerator. No change to [GE.E26a].
The scope is bare terms through two powers, without region marks.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E25]** Keep the existing target spin convention and choose one
representative for every unused fundamental Wilson colour. -/
def gluonPdfIndex (σ : Assign Γ) : Prop :=
  tgtSpinOnly σ ∧ ∀ h, Γ.g.field h = .eikonal → col3 (Γ.g.field h) (σ h).2 = 0

/-- **[GE.E25]** Adjoint indices on a gluon propagator and fundamental
indices on a quark propagator must agree at both ends. Applying this
test at both ends avoids choosing a representative by its label. -/
def gluonPdfLinesMatch (σ : Assign Γ) : Prop :=
  ∀ h, Γ.g.field h ≠ .eikonal →
    adjOf (Γ.g.field h) (σ h).2 = adjOf (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 ∧
    col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2

/-- **[GE.E25]** Vertex colours in the slot order of [N.R1].
The operator and Wilson colours are contracted together in [G.21b]. -/
noncomputable def gluonPdfVertexColor (σ : Assign Γ) (v : Fin Γ.g.nV) : ℂ :=
  let adj := fun h => adjOf (Γ.g.field h) (σ h).2
  let fund := fun h => col3 (Γ.g.field h) (σ h).2
  match Γ.g.kind v with
  | .target | .pdfOp .gluon | .eikonalG => 1
  | .qqg f =>
    match findField Γ v (.quark f) 0, findField Γ v (.antiquark f) 0, findField Γ v .gluon 0 with
    | some o, some i, some g => SU3.su3.t (adj g) (fund o) (fund i)
    | _, _, _ => 0
  | .ggg =>
    let slot := slotHE Γ v [.gluon, .gluon, .gluon]
    match slot 0, slot 1, slot 2 with
    | some a, some b, some c => SU3.su3.structConst (adj a) (adj b) (adj c)
    | _, _, _ => 0
  | _ => 0

open Classical in
/-- **[GE.E25]** Colour contraction for the bare single-endpoint operator.
The external gluon slots hL and hR belong to the two PDF vertices. -/
noncomputable def gluonColorD (σ : Assign Γ) (hL hR : Fin Γ.g.nH) : ℂ :=
  if gluonPdfLinesMatch σ then wilsonColor σ hL hR * ∏ v, gluonPdfVertexColor σ v
  else 0

/-- **[GE.E24f]** Insert the Lorentz network slot at an ordinary quark
vertex. Its generator belongs to the colour product. -/
noncomputable def gluonPdfQuarkVertex (net : GluonNetResult Γ) (v : Fin Γ.g.nV) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  match findField Γ v .gluon 0 with
  | some g => fsmul (Chain.sideConj (Γ.side v) (Complex.I * (4 * Real.pi : ℂ)))
      ((net.slot g).getD [])
  | none => []

/-- **[GE.E24g]** A chain ordered along the flow contributes matrices in
reverse order. At the initial target leg there is no quark vertex. -/
noncomputable def gluonPdfChain (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (net : GluonNetResult Γ) (hs : List (Fin Γ.g.nH)) (closed : Bool) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let elems := hs.reverse.flatMap fun h =>
    if closed || Γ.g.kind (Γ.g.vtx h) != .target then
      [quarkLineD t H η h, gluonPdfQuarkVertex net (Γ.g.vtx h)]
    else [quarkLineD t H η h]
  flatMatD H d (elems.foldr fmul fone)

/-- **[GE.E12b]** Start a closed chain at its least quark half-edge,
stopping before the first return. The sign is supplied by [GE.E12b]. -/
def gluonPdfCycle (Γ : CutGraph nf) (h : Fin Γ.g.nH) : List (Fin Γ.g.nH) :=
  h :: (walkQuark (Γ := Γ) Γ.g.nH h).takeWhile (· != h)

/-- **[GE.E24q]** Open-chain entries and closed-chain traces for a single
network resolution. The vertex at the end of an open chain must be T. -/
noncomputable def gluonPdfFermions (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (net : GluonNetResult Γ) : ℂ :=
  let quarks := (List.finRange Γ.g.nH).filter fun h =>
    match Γ.g.field h with | .quark _ => true | _ => false
  let paths := quarks.filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
  let cycles := quarks.filter fun h =>
    let w := walkQuark (Γ := Γ) Γ.g.nH h
    w.contains h && w.all (fun j => decide (h ≤ j))
  let entry := fun h =>
    let hs := h :: walkQuark (Γ := Γ) Γ.g.nH h
    let last := hs.getLast?.getD h
    if Γ.g.kind (Γ.g.vtx (Γ.g.pair last)) == .target then
      chainEntryD (gluonPdfChain t H η d net hs false) σ hs
    else 0
  (paths.map entry).prod * (cycles.map fun h =>
    Matrix.trace (gluonPdfChain t H η d net (gluonPdfCycle Γ h) true)).prod

/-- **[G.38]** Contract the endpoint pair and all Lorentz choices with
the quark chains, keeping the full dependence on the regulated length. -/
noncomputable def lorentzNetD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (hL hR : Fin Γ.g.nH) : Option ℂ := do
  let μT := fun h => spin4 (Γ.g.field h) (σ h).1
  let choices ← gluonNetChoices? t H η d μT hL hR (gluonOpTerms t H K hL hR)
  return (choices.map fun net => net.coeff * gluonPdfFermions t H η d σ net).sum

/-- **[G.38]** Find the gluon half-edge at the unique operator on this side. -/
def gluonPdfEnd (Γ : CutGraph nf) (left : Bool) : Option (Fin Γ.g.nH) :=
  ((List.finRange Γ.g.nV).find? fun v =>
    Γ.side v == left && Γ.g.kind v == .pdfOp .gluon).bind fun v => findField Γ v .gluon 0

open Classical in
/-- **[G.38]** Sum over the physical spin and colour assignments. Abort
if a required contraction is outside the supported scope. -/
noncomputable def gluonPdfSum (Γ : CutGraph nf) (F : Assign Γ → Option ℂ) : Option ℂ :=
  let S := Finset.univ.filter fun σ : Assign Γ => gluonPdfIndex σ
  if ∀ σ ∈ S, (F σ).isSome = true then some (∑ σ ∈ S, (F σ).getD 0) else none

open Classical in
/-- **[G.38]** Bare gluon PDF pre-integrand for the supported unmarked
Feynman-gauge graphs. The optional result distinguishes missing scope
from a zero integrand. Mixed angular averaging is left open in N0 §8.
This definition is unused by the active evaluator. -/
noncomputable def gluonOpPre (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : Option ℂ :=
  match t.kin.pdf, gluonPdfEnd Γ true, gluonPdfEnd Γ false,
      (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some (.gluon, ξ), some hL, some hR, some vT =>
    let u := t.factorTerm
    if t.kin.gaugeParam = 1 ∧ Γ.g.gPower ≤ 2 ∧ (H.extra = true ∨ ∀ j, H.dir j = 0) ∧
        (∀ v, match Γ.g.kind v with
          | .target | .qqg _ | .ggg | .eikonalG | .pdfOp .gluon => True
          | _ => False) then
      let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
      let total := gluonPdfSum Γ fun σ =>
        (lorentzNetD u H η d σ (ξ * t.kin.T.Pplus) hL hR).map fun L =>
          gluonColorD σ hL hR * targetFactor t σ H.loops vT * L
      total.map fun z =>
        label * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * eikLinesD u H η * z
    else none
  | _, _, _, _ => none

/-- **[G.38]** The representative tree has the two expected gluon slots. -/
theorem gluonPdfEnd_tree :
    gluonPdfEnd (pdfTree (.gluon : Parton nf)) true = some 2 ∧
    gluonPdfEnd (pdfTree (.gluon : Parton nf)) false = some 4 := by
  constructor <;> rfl

open Classical in
/-- **[GE.E25]** On the representative tree the two propagator tests
and the adjoint Wilson delta leave exactly one common gluon colour. -/
theorem gluonColorD_tree (σ : Assign (pdfTree (.gluon : Parton nf))) :
    gluonColorD σ 2 4 =
      if (σ 0).2 = (σ 2).2 ∧ (σ 1).2 = (σ 4).2 ∧ (σ 2).2 = (σ 4).2
      then 1 else 0 := by
  classical
  have hv : ∀ v, gluonPdfVertexColor σ v = 1 := by
    intro v
    change Fin 3 at v
    fin_cases v <;> rfl
  have hm : gluonPdfLinesMatch σ ↔ (σ 0).2 = (σ 2).2 ∧ (σ 1).2 = (σ 4).2 := by
    constructor
    · intro h
      exact ⟨(h 0 (by change (FieldKind.gluon : FieldKind nf) ≠ .eikonal; exact nofun)).1,
        (h 1 (by change (FieldKind.gluon : FieldKind nf) ≠ .eikonal; exact nofun)).1⟩
    · rintro ⟨a,b⟩ i
      change Fin 6 at i
      fin_cases i
      · exact fun _ => ⟨a, rfl⟩
      · exact fun _ => ⟨b, rfl⟩
      · exact fun _ => ⟨a.symm, rfl⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨b.symm, rfl⟩
      · exact fun h => (h rfl).elim
  simp only [gluonColorD, hm, hv, Finset.prod_const_one, mul_one, wilsonColor_pdfTree]
  by_cases h : (σ 0).2 = (σ 2).2 ∧ (σ 1).2 = (σ 4).2
  · rw [ite_eq_left h, if_congr (show ((σ 0).2 = (σ 2).2 ∧ (σ 1).2 = (σ 4).2 ∧
        (σ 2).2 = (σ 4).2) ↔ (σ 2).2 = (σ 4).2 from
          ⟨fun k => k.2.2, fun k => ⟨h.1,h.2,k⟩⟩) rfl rfl]
    congr 1
  · rw [ite_eq_right h, ite_eq_right (fun k => h ⟨k.1, k.2.1⟩)]

/-- **[GE.E25]** Populate a gluon tree slot, fixing the dummy Wilson colour. -/
private def treeGluonIdx : (f : FieldKind nf) → Fin 4 → Fin 8 → f.spinIdx × evColor f
  | .gluon, s, c => (s, c)
  | .eikonal, _, _ => ((), (0 : Fin 3))
  | .quark _, s, _ | .antiquark _, s, _ => (s, (0 : Fin 3))
  | .ghost, _, _ | .antighost, _, _ => ((), (0 : Fin 8))

/-- **[GE.E25]** One common colour and two target spins determine the
entire tree assignment on the support of the colour factor. -/
def treeGluonAssign (nf : ℕ) (x : Fin 8 × Fin 4 × Fin 4) :
    Assign (pdfTree (.gluon : Parton nf)) := fun h =>
  treeGluonIdx ((pdfTree (.gluon : Parton nf)).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1

-- The constructor-name linter times out traversing the dependent six-slot assignment.
set_option linter.constructorNameAsVariable false in
/-- **[G.38]** Reduce the optional tree sum to 128 colour and spin assignments.
The success condition includes zero-colour contributions because the
evaluator checks the Lorentz contraction before multiplying by colour. -/
theorem gluonPdfSum_tree
    (F : Assign (pdfTree (.gluon : Parton nf)) → Option ℂ)
    (ok : ∀ σ, gluonPdfIndex σ → (F σ).isSome = true) :
    gluonPdfSum (pdfTree (.gluon : Parton nf))
      (fun σ => (F σ).map fun z => gluonColorD σ 2 4 * z) =
      some (∑ x, (F (treeGluonAssign nf x)).getD 0) := by
  classical
  unfold gluonPdfSum
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_map]
  rw [ite_eq_left ok]
  apply congrArg some
  symm
  have val (x : Fin 8 × Fin 4 × Fin 4) :
      (F (treeGluonAssign nf x)).getD 0 =
        ((F (treeGluonAssign nf x)).map fun z =>
          gluonColorD (treeGluonAssign nf x) 2 4 * z).getD 0 := by
    rw [gluonColorD_tree, ite_eq_left ⟨rfl,rfl,rfl⟩]
    cases F (treeGluonAssign nf x) <;> simp
  refine Finset.sum_bij_ne_zero (fun x _ _ => treeGluonAssign nf x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h hh
      fin_cases h <;> first | rfl | exact absurd rfl hh
    · intro h hh
      fin_cases h <;> rfl
  · intro x _ _ y _ _ hxy
    have a : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have b : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at a b
    exact Prod.ext a.2 (Prod.ext a.1 b.1)
  · intro σ hσ hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : (σ 0).2 = (σ 2).2 ∧ (σ 1).2 = (σ 4).2 ∧ (σ 2).2 = (σ 4).2 := by
      by_contra h
      apply hn
      rw [gluonColorD_tree, ite_eq_right h]
      cases F σ <;> simp
    have he : treeGluonAssign nf ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ.1 2 (by exact nofun)
      have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ.1 4 (by exact nofun)
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (hc.1.trans (hc.2.2.trans hc.2.1.symm))
      · exact Prod.ext s2.symm hc.1
      · exact Prod.ext rfl (hσ.2 3 rfl).symm
      · exact Prod.ext s4.symm (hc.1.trans hc.2.2)
      · exact Prod.ext rfl (hσ.2 5 rfl).symm
    refine ⟨_, Finset.mem_univ _, ?_, he⟩
    rw [val, he]
    exact hn
  · intro x _ _
    exact val x

/-- **[G.38]** On a supported gluon tree the pre-integrand is the
label weight times a sum over one colour and the two target indices.
The Lorentz evaluator must succeed on every tested assignment. -/
theorem gluonOpPre_tree (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η ξ : ℝ) (d : ℂ)
    (pdf : t.kin.pdf = some (.gluon, ξ)) (gauge : t.kin.gaugeParam = 1)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (ok : ∀ σ, gluonPdfIndex σ →
      (lorentzNetD t.factorTerm H η d σ (ξ * t.kin.T.Pplus) 2 4).isSome = true) :
    gluonOpPre t H η d = some (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
      ∑ x, ((lorentzNetD t.factorTerm H η d (treeGluonAssign nf x)
        (ξ * t.kin.T.Pplus) 2 4).map fun z =>
          targetFactor t (treeGluonAssign nf x) H.loops 0 * z).getD 0) := by
  classical
  let G := pdfTree (.gluon : Parton nf)
  have ht : (List.finRange G.g.nV).find? (fun v => G.g.kind v == .target) = some 0 := rfl
  have hp : G.g.gPower ≤ 2 := by
    simp [G, FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hc : closedFermionLoops (Γ := G) = 0 := rfl
  have he : eikLinesD t.factorTerm H η = 1 := by
    simp (config := {decide := true}) [eikLinesD, Finset.prod_filter, Fin.prod_univ_succ,
      Canon.isCut, Parton.toField, FieldKind.dual]
  have hs := gluonPdfSum_tree (nf := nf) (fun σ =>
    (lorentzNetD t.factorTerm H η d σ (ξ * t.kin.T.Pplus) 2 4).map fun z =>
      targetFactor t σ H.loops 0 * z) (by simpa only [Option.isSome_map] using ok)
  simp only [Option.map_map, Function.comp_def] at hs
  unfold gluonOpPre
  rw [pdf, gluonPdfEnd_tree.1, gluonPdfEnd_tree.2, ht]
  simp only [gauge, splitH, true_and, hc, he, pow_zero, mul_one, mul_assoc]
  rw [ite_eq_left (by refine ⟨hp, ?_⟩; intro v; fin_cases v <;> trivial), hs]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- **[G.38]** The six tree terms always contract in the supported split.
The target slots can be arbitrary and no colour constraint is needed. -/
theorem lorentzNetD_tree_isSome (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η K : ℝ) (d : ℂ)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (σ : Assign (pdfTree (.gluon : Parton nf))) :
    (lorentzNetD t H η d σ K 2 4).isSome = true := by
  have h : (H.extra || (List.finRange (pdfTree (.gluon : Parton nf)).g.loops).all
      fun i => H.dir i == 0) = true := by
    rcases splitH with h | h <;> simp [h]
  unfold lorentzNetD gluonNetChoices?
  rw [h]
  simp only [guard, ↓reduceIte, pure_bind, bind_pure_comp, Option.map_eq_map,
    Option.isSome_map]
  have inner : innerGluonReps (Γ := pdfTree (.gluon : Parton nf)) = [] := rfl
  rw [inner]
  let G := pdfTree (.gluon : Parton nf)
  have hv : (List.finRange G.g.nV).filter (fun v => G.g.kind v == .ggg) = [] := rfl
  have hh : (List.finRange G.g.nH).filter (fun i =>
      G.g.field i == .gluon && !(G.g.kind (G.g.vtx i) == .target)) = [2,4] := rfl
  rw [hv, hh]
  simp only [List.mapM_nil, gluonOpTerms, gluonOpExpansion,
    gluonOpTransverse, List.mapM_cons, GluonNet.pair?, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have chain {α β : Type} (a : Option α) (f : α → Option β)
      (ha : a.isSome = true) (hf : ∀ x, (f x).isSome = true) :
      (a.bind f).isSome = true := by
    cases a with
    | none => cases ha
    | some x => exact hf x
  repeat' first | (with_reducible apply chain _ _) | (intro _)
  all_goals rfl

/-- **[G.38]** The supported tree sum has 128 terms with no additional
Lorentz success hypothesis. -/
theorem gluonOpPre_tree_sum (t : Term (pdfTree (.gluon : Parton nf)))
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η ξ : ℝ) (d : ℂ)
    (pdf : t.kin.pdf = some (.gluon, ξ)) (gauge : t.kin.gaugeParam = 1)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0) :
    gluonOpPre t H η d = some (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
      ∑ x, ((lorentzNetD t.factorTerm H η d (treeGluonAssign nf x)
        (ξ * t.kin.T.Pplus) 2 4).map fun z =>
          targetFactor t (treeGluonAssign nf x) H.loops 0 * z).getD 0) := by
  exact gluonOpPre_tree t H η ξ d pdf gauge splitH fun σ _ =>
    lorentzNetD_tree_isSome t.factorTerm H η _ d splitH σ

end DISFact.GE
