import DISFact.Assembly.FermionOrderCatEars
import DISFact.Assembly.UVCatEarsTreeBridge
import DISFact.Assembly.UVCatEarsCtFGHintChain

/-!
# [R.15a.3.E.h2x8]–[R.15a.3.E.h2x9] S9 T3: ct current skeletons to the tree cut (B67)

The two-flavour cat's-ears skeletons with the current counterterm `ctCurrent f 1` at one photon
vertex (CL: vertex `1`, CR: vertex `2`) differ from tree cut 1 of `(catEarsFG · ·).g` only in the
kind of that vertex. Their base-term pre-integrands [GE.E26] agree pointwise (same loop point).
Each side is computed to the same explicit normal form separately (cross-graph `rfl` times out).
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

-- [R.15a.3.E.h2x8a] `catEarsFGCut1` moved to `UVCatEarsTreeBridge`.

/-- **[R.15a.3.E.h2x8b]** The routing of `catEarsCtCurrentLeftFG f g` copied to tree cut 1 (the two
graphs differ only in the kind of vertex `1`). -/
def routingCLtoTree (f g : Fin nf) (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) :
    MomentumRouting (catEarsFGCut1 f g) where
  loopCoeff := R.loopCoeff
  qCoeff := R.qCoeff
  pair_loop := R.pair_loop
  pair_q := R.pair_q
  cons_loop := R.cons_loop
  cons_q := fun v => (R.cons_q v).trans (by fin_cases v <;> rfl)
  coord := R.coord
  coord_loop := R.coord_loop

/-- **[R.15a.3.E.h2x8c]** The colour factor [GE.E25] of `catEarsCtCurrentLeftFG f g` equals that
of tree cut 1 (both photon vertices have the unit colour matrix). -/
theorem colorFactorD_catEarsCtCurrentLeftFG_eq (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) (σ : Assign (catEarsFGCut1 f g)) :
    colorFactorD (Term.base k R) σ = colorFactorD (Term.base k (routingCLtoTree f g R)) σ := by
  rw [colorFactorD_eq_prod, colorFactorD_eq_prod]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsCtCurrentLeftFG f g).g.nH =>
      h < (catEarsCtCurrentLeftFG f g).g.pair h), pairColorFactor σ h) =
      ∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsFGCut1 f g).g.nH =>
      h < (catEarsFGCut1 f g).g.pair h), pairColorFactor (Γ := catEarsFGCut1 f g) σ h := rfl
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have h0 : vertexColorFactor (Term.base k R) σ 0 =
      vertexColorFactor (Term.base k (routingCLtoTree f g R)) σ 0 := rfl
  have h2a : vertexColorFactor (Term.base k R) σ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (σ 6).2) (col3 (.antiquark g) (σ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have h2b : vertexColorFactor (Term.base k (routingCLtoTree f g R)) σ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (σ 6).2) (col3 (.antiquark g) (σ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have h1a : vertexColorFactor (Term.base k R) σ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (σ 4).2) (col3 (.antiquark f) (σ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have h1b : vertexColorFactor (Term.base k (routingCLtoTree f g R)) σ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (σ 4).2) (col3 (.antiquark f) (σ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  rw [h0, h2a, h2b, h1a, h1b]
  exact congrArg _ hp

/-- **[R.15a.3.E.h2x8] S9 T3 for CL** (B67): the `d`-dimensional pre-integrand [GE.E26] of a base
term of `catEarsCtCurrentLeftFG f g` equals that of tree cut 1 at the same loop point, for all
`η, d` (ratio `1`: the line element of `ctCurrent f 1` at `ct = 0` is the photon vertex). -/
theorem preIntegrandD_catEarsCtCurrentLeftFG_eq_tree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g))
    (L : FullLoop (catEarsCtCurrentLeftFG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k (routingCLtoTree f g R)) ⟨0, L, 0, true⟩ η d := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  obtain ⟨hg, hT, hR⟩ := catEarsCtCurrentLeftFG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e4]
  have hch' : openChains (Term.base k (routingCLtoTree f g R)) = some [[0, 4], [2, 6]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hoc' : openChain (Term.base k (routingCLtoTree f g R)) = none := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  have hT' : (List.finRange (catEarsFGCut1 f g).g.nV).find?
      (fun v => (catEarsFGCut1 f g).g.kind v == .target) = some 0 := by
    simp [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := catEarsCtCurrentLeftFG f g) =
      closedFermionLoops (Γ := catEarsFGCut1 f g) :=
    (closedFermionLoops_eq_uncut (a := false) rfl).trans
      (Eq.trans rfl (closedFermionLoops_eq_uncut (Γ := catEarsFGCut1 f g) (a := false) rfl).symm)
  rw [preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) (hR R).1,
    preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) hoc']
  unfold preIntegrandMCD
  rw [hch, hT, hch', hT']
  simp only [Term.factorTerm_base, hcl]
  have key : ∀ σ : Assign (catEarsFGCut1 f g),
      tgtSpinOnly (Γ := catEarsCtCurrentLeftFG f g) σ ↔ tgtSpinOnly (Γ := catEarsFGCut1 f g) σ := by
    intro σ
    simp only [tgtSpinOnly, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
    simp
  have hset : (Finset.univ.filter (fun σ : Assign (catEarsCtCurrentLeftFG f g) => tgtSpinOnly σ)) =
      (Finset.univ.filter (fun σ : Assign (catEarsFGCut1 f g) => tgtSpinOnly σ)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key σ
  have hcol : ∀ σ : Assign (catEarsFGCut1 f g), colorFactorD (Term.base k R) σ =
      colorFactorD (Term.base k (routingCLtoTree f g R)) σ := colorFactorD_catEarsCtCurrentLeftFG_eq f g k R
  have htf : ∀ σ : Assign (catEarsFGCut1 f g), targetFactor (Term.base k R) σ L 0 =
      targetFactor (Term.base k (routingCLtoTree f g R)) σ L 0 := by
    intro σ
    refine congrArg₂ (fun x y : ℂ => x * y) (congrArg₂ (fun hs cs => (-1 : ℂ) ^ chainCrossings hs cs)
      rfl ((legChains_catEarsCtCurrentLeftFG f g).trans (legChains_catEarsFGCut1 f g).symm)) ?_
    unfold targetFactorOn targetFactorEdges
    rfl
  have hc : ∀ hs ∈ ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 f g).g.nH))),
      ∀ pm μT ρ, (pm = .momenta ∨ ρ ≠ none) →
      chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm hs μT ρ =
        chainMatMD (Term.base k (routingCLtoTree f g R)) ⟨0, L, 0, true⟩ η d pm hs μT ρ := by
    intro hs hh pm μT ρ hcase
    rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hcase,
      chainMatMD_eq_prod_fval _ rfl _ _ (fun h => by fin_cases h <;> simp) pm hs μT ρ hcase]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;>
    · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have hq1 : ∀ h, quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η h =
          fmul (matLine 1) (fmul fone (matLine 1)) := by
        intro h; fin_cases h <;> simp [quarkLineD, Term.base]
      have hq2 : ∀ h, quarkLineD (Term.base k (routingCLtoTree f g R)) ⟨0, L, 0, true⟩ η h =
          fmul (matLine 1) (fmul fone (matLine 1)) := by
        intro h; fin_cases h <;> simp [quarkLineD, Term.base]
      simp only [hq1, hq2]
      congr 2 <;>
      simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, Model.SM.ctCurrent, findField, hList,
        List.finRange_succ, fsmul, Term.base]
  have hmc : ∀ σ : Assign (catEarsFGCut1 f g),
      multiChainAmpD (Term.base k R) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ =
      multiChainAmpD (Term.base k (routingCLtoTree f g R)) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ := by
    intro σ
    have hE : ∀ pm ρ, (pm = .momenta ∨ ρ ≠ none) →
        ∀ hs ∈ ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 f g).g.nH))),
        chainEntryD (Γ := catEarsCtCurrentLeftFG f g) (chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm hs
          (fun h => spin4 ((catEarsCtCurrentLeftFG f g).g.field h) (σ h).1) ρ) σ hs =
        chainEntryD (Γ := catEarsFGCut1 f g) (chainMatMD (Term.base k (routingCLtoTree f g R))
          ⟨0, L, 0, true⟩ η d pm hs (fun h => spin4 ((catEarsFGCut1 f g).g.field h) (σ h).1) ρ) σ hs := by
      intro pm ρ hcase hs hh
      rw [hc hs hh pm _ ρ hcase]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> rfl
    have hany1 : ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 f g).g.nH))).any
        (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtCurrentLeftFG f g) hs)) = false := by
      rfl
    have hany2 : ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 f g).g.nH))).any
        (fun hs => decide (2 ≤ photonCount (Γ := catEarsFGCut1 f g) hs)) = false := by
      rfl
    unfold multiChainAmpD
    simp only [hany1, hany2, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have m1 := hE .momenta none (Or.inl rfl) [0, 4] (by simp)
    have m2 := hE .momenta none (Or.inl rfl) [2, 6] (by simp)
    have m3 : ∀ ρ : Fin 4, _ := fun ρ => hE .metric (some ρ) (Or.inr (by simp)) [0, 4] (by simp)
    have m4 : ∀ ρ : Fin 4, _ := fun ρ => hE .metric (some ρ) (Or.inr (by simp)) [2, 6] (by simp)
    have k1 : (Term.base k R).kin = k := rfl
    have k2 : (Term.base k (routingCLtoTree f g R)).kin = k := rfl
    simp only [m1, m2, m3, m4, k1, k2]
  have hS : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtCurrentLeftFG f g) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        multiChainAmpD (Term.base k R) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsFGCut1 f g) => tgtSpinOnly σ),
      colorFactorD (Term.base k (routingCLtoTree f g R)) σ *
        targetFactor (Term.base k (routingCLtoTree f g R)) σ L 0 *
        multiChainAmpD (Term.base k (routingCLtoTree f g R)) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ := by
    rw [hset]
    exact Finset.sum_congr rfl fun σ _ => by rw [hcol σ, htf σ, hmc σ]
  rw [hS]

/-- **[R.15a.3.E.h2x9b]** The routing of `catEarsCtCurrentRightFG f g` copied to tree cut 1 (the two
graphs differ only in the kind of vertex `2`). -/
def routingCRtoTree (f g : Fin nf) (R : MomentumRouting (catEarsCtCurrentRightFG f g)) :
    MomentumRouting (catEarsFGCut1 g f) where
  loopCoeff := R.loopCoeff
  qCoeff := R.qCoeff
  pair_loop := R.pair_loop
  pair_q := R.pair_q
  cons_loop := R.cons_loop
  cons_q := fun v => (R.cons_q v).trans (by fin_cases v <;> rfl)
  coord := R.coord
  coord_loop := R.coord_loop

/-- **[R.15a.3.E.h2x9c]** The colour factor [GE.E25] of `catEarsCtCurrentRightFG f g` equals that
of tree cut 1 (both photon vertices have the unit colour matrix). -/
theorem colorFactorD_catEarsCtCurrentRightFG_eq (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtCurrentRightFG f g)) (σ : Assign (catEarsFGCut1 g f)) :
    colorFactorD (Term.base k R) σ = colorFactorD (Term.base k (routingCRtoTree f g R)) σ := by
  rw [colorFactorD_eq_prod, colorFactorD_eq_prod]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsCtCurrentRightFG f g).g.nH =>
      h < (catEarsCtCurrentRightFG f g).g.pair h), pairColorFactor σ h) =
      ∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsFGCut1 g f).g.nH =>
      h < (catEarsFGCut1 g f).g.pair h), pairColorFactor (Γ := catEarsFGCut1 g f) σ h := rfl
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have h0 : vertexColorFactor (Term.base k R) σ 0 =
      vertexColorFactor (Term.base k (routingCRtoTree f g R)) σ 0 := rfl
  have h2a : vertexColorFactor (Term.base k R) σ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (σ 6).2) (col3 (.antiquark f) (σ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have h2b : vertexColorFactor (Term.base k (routingCRtoTree f g R)) σ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (σ 6).2) (col3 (.antiquark f) (σ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have h1a : vertexColorFactor (Term.base k R) σ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (σ 4).2) (col3 (.antiquark g) (σ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have h1b : vertexColorFactor (Term.base k (routingCRtoTree f g R)) σ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (σ 4).2) (col3 (.antiquark g) (σ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  rw [h0, h2a, h2b, h1a, h1b]
  exact congrArg _ hp

/-- **[R.15a.3.E.h2x9] S9 T3 for CR** (B67): the `d`-dimensional pre-integrand [GE.E26] of a base
term of `catEarsCtCurrentRightFG f g` equals that of tree cut 1 at the same loop point, for all
`η, d` (ratio `1`: the line element of `ctCurrent f 1` at `ct = 0` is the photon vertex). -/
theorem preIntegrandD_catEarsCtCurrentRightFG_eq_tree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtCurrentRightFG f g))
    (L : FullLoop (catEarsCtCurrentRightFG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k (routingCRtoTree f g R)) ⟨0, L, 0, true⟩ η d := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  obtain ⟨hg, hT, hR⟩ := catEarsCtCurrentRightFG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e4]
  have hch' : openChains (Term.base k (routingCRtoTree f g R)) = some [[0, 4], [2, 6]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hoc' : openChain (Term.base k (routingCRtoTree f g R)) = none := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  have hT' : (List.finRange (catEarsFGCut1 g f).g.nV).find?
      (fun v => (catEarsFGCut1 g f).g.kind v == .target) = some 0 := by
    simp [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := catEarsCtCurrentRightFG f g) =
      closedFermionLoops (Γ := catEarsFGCut1 g f) :=
    (closedFermionLoops_eq_uncut (a := false) rfl).trans
      (Eq.trans rfl (closedFermionLoops_eq_uncut (Γ := catEarsFGCut1 g f) (a := false) rfl).symm)
  rw [preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) (hR R).1,
    preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) hoc']
  unfold preIntegrandMCD
  rw [hch, hT, hch', hT']
  simp only [Term.factorTerm_base, hcl]
  have key : ∀ σ : Assign (catEarsFGCut1 g f),
      tgtSpinOnly (Γ := catEarsCtCurrentRightFG f g) σ ↔ tgtSpinOnly (Γ := catEarsFGCut1 g f) σ := by
    intro σ
    simp only [tgtSpinOnly, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
    simp
  have hset : (Finset.univ.filter (fun σ : Assign (catEarsCtCurrentRightFG f g) => tgtSpinOnly σ)) =
      (Finset.univ.filter (fun σ : Assign (catEarsFGCut1 g f) => tgtSpinOnly σ)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key σ
  have hcol : ∀ σ : Assign (catEarsFGCut1 g f), colorFactorD (Term.base k R) σ =
      colorFactorD (Term.base k (routingCRtoTree f g R)) σ := colorFactorD_catEarsCtCurrentRightFG_eq f g k R
  have htf : ∀ σ : Assign (catEarsFGCut1 g f), targetFactor (Term.base k R) σ L 0 =
      targetFactor (Term.base k (routingCRtoTree f g R)) σ L 0 := by
    intro σ
    refine congrArg₂ (fun x y : ℂ => x * y) (congrArg₂ (fun hs cs => (-1 : ℂ) ^ chainCrossings hs cs)
      rfl ((legChains_catEarsCtCurrentRightFG f g).trans (legChains_catEarsFGCut1 g f).symm)) ?_
    unfold targetFactorOn targetFactorEdges
    rfl
  have hc : ∀ hs ∈ ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 g f).g.nH))),
      ∀ pm μT ρ, (pm = .momenta ∨ ρ ≠ none) →
      chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm hs μT ρ =
        chainMatMD (Term.base k (routingCRtoTree f g R)) ⟨0, L, 0, true⟩ η d pm hs μT ρ := by
    intro hs hh pm μT ρ hcase
    rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hcase,
      chainMatMD_eq_prod_fval _ rfl _ _ (fun h => by fin_cases h <;> simp) pm hs μT ρ hcase]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;>
    · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have hq1 : ∀ h, quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η h =
          fmul (matLine 1) (fmul fone (matLine 1)) := by
        intro h; fin_cases h <;> simp [quarkLineD, Term.base]
      have hq2 : ∀ h, quarkLineD (Term.base k (routingCRtoTree f g R)) ⟨0, L, 0, true⟩ η h =
          fmul (matLine 1) (fmul fone (matLine 1)) := by
        intro h; fin_cases h <;> simp [quarkLineD, Term.base]
      simp only [hq1, hq2]
      congr 2 <;>
      simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, Model.SM.ctCurrent, findField, hList,
        List.finRange_succ, fsmul, Term.base]
  have hmc : ∀ σ : Assign (catEarsFGCut1 g f),
      multiChainAmpD (Term.base k R) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ =
      multiChainAmpD (Term.base k (routingCRtoTree f g R)) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ := by
    intro σ
    have hE : ∀ pm ρ, (pm = .momenta ∨ ρ ≠ none) →
        ∀ hs ∈ ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 g f).g.nH))),
        chainEntryD (Γ := catEarsCtCurrentRightFG f g) (chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm hs
          (fun h => spin4 ((catEarsCtCurrentRightFG f g).g.field h) (σ h).1) ρ) σ hs =
        chainEntryD (Γ := catEarsFGCut1 g f) (chainMatMD (Term.base k (routingCRtoTree f g R))
          ⟨0, L, 0, true⟩ η d pm hs (fun h => spin4 ((catEarsFGCut1 g f).g.field h) (σ h).1) ρ) σ hs := by
      intro pm ρ hcase hs hh
      rw [hc hs hh pm _ ρ hcase]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> rfl
    have hany1 : ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 g f).g.nH))).any
        (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtCurrentRightFG f g) hs)) = false := by
      rfl
    have hany2 : ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 g f).g.nH))).any
        (fun hs => decide (2 ≤ photonCount (Γ := catEarsFGCut1 g f) hs)) = false := by
      rfl
    unfold multiChainAmpD
    simp only [hany1, hany2, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have m1 := hE .momenta none (Or.inl rfl) [0, 4] (by simp)
    have m2 := hE .momenta none (Or.inl rfl) [2, 6] (by simp)
    have m3 : ∀ ρ : Fin 4, _ := fun ρ => hE .metric (some ρ) (Or.inr (by simp)) [0, 4] (by simp)
    have m4 : ∀ ρ : Fin 4, _ := fun ρ => hE .metric (some ρ) (Or.inr (by simp)) [2, 6] (by simp)
    have k1 : (Term.base k R).kin = k := rfl
    have k2 : (Term.base k (routingCRtoTree f g R)).kin = k := rfl
    simp only [m1, m2, m3, m4, k1, k2]
  have hS : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtCurrentRightFG f g) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        multiChainAmpD (Term.base k R) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsFGCut1 g f) => tgtSpinOnly σ),
      colorFactorD (Term.base k (routingCRtoTree f g R)) σ *
        targetFactor (Term.base k (routingCRtoTree f g R)) σ L 0 *
        multiChainAmpD (Term.base k (routingCRtoTree f g R)) ⟨0, L, 0, true⟩ η d [[0, 4], [2, 6]] σ := by
    rw [hset]
    exact Finset.sum_congr rfl fun σ _ => by rw [hcol σ, htf σ, hmc σ]
  rw [hS]

end DISFact.CtGraphs
