import DISFact.Assembly.CtHandbagRelabelApproxEval
import DISFact.Assembly.OrderOneClassify

/-! # Relabelling invariance of the order-one Ward representatives

Transport of the fixed-loop dim-reg evaluator [GE.E29] along a relabelling for any number of loops,
and relabelling invariance of the projected cut-adjacent DIS term [P4.h8.d1]. Used by the Ward
matching [P4.h8.s3] (`OrderOneMatch.lean`). -/

namespace DISFact

namespace OrderOne

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-! ### Routings whose target legs span the loops -/

/-- **[P4.h8.r1.h1]** No direction in loop space avoids the target legs. -/
def TargetSpans {Γ : CutGraph nf} (R : MomentumRouting Γ) : Prop :=
  ∀ c : Fin Γ.g.loops → ℚ, (∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
    ∑ k, (R.loopCoeff h k : ℚ) * c k = 0) → c = 0

/-- **[P4.h8.r1.h2]** A routing whose target legs span the loops has the tree shape [GE.E27g]. -/
theorem hardShape_eq_tree_of_spans {Γ : CutGraph nf} {R : MomentumRouting Γ}
    (h : TargetSpans R) : hardShape R = .tree := by
  classical
  have hann : ∀ c : Fin Γ.g.loops → ℤ, annihTarget R c = true → c = 0 := by
    intro c hc
    have h0 := h (fun k => (c k : ℚ)) (fun e he => by
      have := List.all_eq_true.1 hc e (List.mem_finRange e)
      have h1 : ∑ k, R.loopCoeff e k * c k = 0 := by simpa [he] using this
      exact_mod_cast h1)
    funext k
    have h1 : (c k : ℚ) = 0 := congrFun h0 k
    have h2 : c k = 0 := by exact_mod_cast h1
    exact h2
  have hD : hardDirs R = [] := by
    unfold hardDirs
    rw [List.filter_eq_nil_iff]
    intro c hc ha
    have h0 := hann c ha
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨j, rfl⟩ | ⟨j, k, hjk, hc⟩
    · simpa using congrFun h0 j
    · have hne : j ≠ k := hjk.ne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simpa [Pi.single_apply, hne] using congrFun h0 j
  have hrank : (targetRows R).rank = Γ.g.loops := by
    have hinj : Function.Injective (targetRows R).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      refine h c fun e he => ?_
      have := congrFun hc e
      simpa [Matrix.mulVec, dotProduct, targetRows, he] using this
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
    simp
  unfold hardShape
  rw [hD]
  simp only
  rw [ite_eq_left hrank]

/-- **[P4.h8.r1.h3]** If the target legs span the loops, no loop is a UV subgraph [GE.19a]. -/
theorem uvSubsOf_eq_nil_of_spans {Γ : CutGraph nf} {R : MomentumRouting Γ}
    (hne : ∀ h, Γ.g.pair h ≠ h) (h : TargetSpans R) : uvSubsOf R = [] := by
  classical
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  obtain ⟨e, he, heu⟩ : ∃ e, Γ.g.kind (Γ.g.vtx e) = .target ∧ R.loopCoeff e u ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 := h (Pi.single u 1) (fun e he => by simp [Pi.single_apply, hno e he])
    simpa using congrFun h0 u
  dsimp only
  rw [ite_eq_left]
  rw [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  rcases lt_or_gt_of_ne (hne e) with hlt | hlt
  · refine ⟨Γ.g.pair e, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, ?_⟩
    · simp [Γ.g.pair_invol, hlt, R.pair_loop, heu]
    · simp [Γ.g.pair_invol, he]
  · refine ⟨e, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, ?_⟩
    · simp [hlt, heu]
    · simp [he]

/-- **[P4.h8.r1.h4]** The target legs span the loops if every line is a combination of them. -/
theorem targetSpans_of_lines {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (h : ∀ S : Fin Γ.g.nH → ℚ, (∀ e, S (Γ.g.pair e) = -S e) →
      (∀ v, ∑ e ∈ Γ.g.halfEdgesAt v, S e = 0) →
      (∀ e, Γ.g.kind (Γ.g.vtx e) = .target → S e = 0) → ∀ e, S e = 0) : TargetSpans R := by
  classical
  intro c hc
  have := h (fun e => ∑ k, (R.loopCoeff e k : ℚ) * c k)
    (fun e => by simp [R.pair_loop, Finset.sum_neg_distrib])
    (fun v => by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have := congrFun (R.cons_loop v) k
      rw [Finset.sum_apply] at this
      have h' : ∑ e ∈ Γ.g.halfEdgesAt v, (R.loopCoeff e k : ℚ) = 0 := by exact_mod_cast this
      rw [h', zero_mul]) hc
  funext j
  simpa [R.coord_loop, Pi.single_apply] using this (R.coord j)

/-- **[P4.h8.r1.h5]** Spanning passes from the pulled-back routing to the relabelled graph. -/
theorem targetSpans_of_unrelabel {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (R : MomentumRouting (Γ.relabel σV σH))
    (h : TargetSpans R.unrelabel) : TargetSpans R := by
  intro c hc
  refine h c fun e he => ?_
  exact hc (σH e) (by erw [relabel_vtx, relabel_kind]; exact he)

/-- **[P4.h8.r1.h6]** Target legs span the loops of the cut-adjacent graph [P4.h8.d1]. -/
theorem targetSpans_adjacent (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti)) : TargetSpans R := by
  refine targetSpans_of_lines R fun S hp hv hT => ?_
  have h0 := hT (0 : Fin 10) rfl
  have h1 := hT (1 : Fin 10) rfl
  have h2 := hT (2 : Fin 10) rfl
  have p0 : S (3 : Fin 10) = -S (0 : Fin 10) := hp (0 : Fin 10)
  have p1 : S (6 : Fin 10) = -S (1 : Fin 10) := hp (1 : Fin 10)
  have p2 : S (9 : Fin 10) = -S (2 : Fin 10) := hp (2 : Fin 10)
  have p3 : S (7 : Fin 10) = -S (4 : Fin 10) := hp (4 : Fin 10)
  have p4 : S (8 : Fin 10) = -S (5 : Fin 10) := hp (5 : Fin 10)
  have s1 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (1 : Fin 4) =
      ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (2 : Fin 4) =
      ({5, 6} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := hv (1 : Fin 4)
  have v2 := hv (2 : Fin 4)
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s2, Finset.sum_pair (show (5 : Fin 10) ≠ 6 by decide)] at v2
  intro e
  fin_cases e
  all_goals first
    | exact h0 | exact h1 | exact h2
    | (change S (3 : Fin 10) = 0; linarith) | (change S (4 : Fin 10) = 0; linarith)
    | (change S (5 : Fin 10) = 0; linarith) | (change S (6 : Fin 10) = 0; linarith)
    | (change S (7 : Fin 10) = 0; linarith) | (change S (8 : Fin 10) = 0; linarith)
    | (change S (9 : Fin 10) = 0; linarith)

/-- **[P4.h8.r2.h1]** Target legs span the loops of the one-emission Wilson graph [P4.h8.d2]. -/
theorem targetSpans_wilson (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneWilsonGraph f left anti)) : TargetSpans R := by
  refine targetSpans_of_lines R fun S hp hv hT => ?_
  have h0 := hT (0 : Fin 10) rfl
  have h1 := hT (1 : Fin 10) rfl
  have h2 := hT (2 : Fin 10) rfl
  have p0 : S (3 : Fin 10) = -S (0 : Fin 10) := hp (0 : Fin 10)
  have p1 : S (5 : Fin 10) = -S (1 : Fin 10) := hp (1 : Fin 10)
  have p2 : S (9 : Fin 10) = -S (2 : Fin 10) := hp (2 : Fin 10)
  have p3 : S (7 : Fin 10) = -S (4 : Fin 10) := hp (4 : Fin 10)
  have p4 : S (8 : Fin 10) = -S (6 : Fin 10) := hp (6 : Fin 10)
  have s1 : (orderOneWilsonGraph f left anti).g.halfEdgesAt (1 : Fin 4) =
      ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (orderOneWilsonGraph f left anti).g.halfEdgesAt (2 : Fin 4) =
      ({5, 6} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := hv (1 : Fin 4)
  have v2 := hv (2 : Fin 4)
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s2, Finset.sum_pair (show (5 : Fin 10) ≠ 6 by decide)] at v2
  intro e
  fin_cases e
  all_goals first
    | exact h0 | exact h1 | exact h2
    | (change S (3 : Fin 10) = 0; linarith) | (change S (4 : Fin 10) = 0; linarith)
    | (change S (5 : Fin 10) = 0; linarith) | (change S (6 : Fin 10) = 0; linarith)
    | (change S (7 : Fin 10) = 0; linarith) | (change S (8 : Fin 10) = 0; linarith)
    | (change S (9 : Fin 10) = 0; linarith)

/-! ### Transport of the evaluator at fixed loops, any number of loops -/

section TreeValue

variable {n m : ℕ} (N : ℕ) (r : Fin N → Fin n) (s : List (Fin m)) (lc : Fin n → Fin m → ℤ)
  (mom momF : Fin n → (Fin m → LC) → LC) (lt : Fin n → ℂ) (pc : Fin m → Fin n → ℝ)
  (hp : Option (Fin m))

/-- **[P4.h8.r1.d1a]** Cut matrix [GE.E14h] of the cut lines `r` and solve loops `s`. -/
noncomputable def treeMat : Matrix (Fin N) (Fin N) ℝ := fun i i' => match s[(i' : ℕ)]? with
  | some j => (lc (r i) j : ℝ)
  | none => 0

/-- **[P4.h8.r1.d1b]** On-shell target [GE.E14] of a cut line at `l_reg² = 0`. -/
noncomputable def treeTgt (L : Fin m → LC) (h : Fin n) : ℝ :=
  let p := mom h L
  LF.onShellMinus p.plus p.perp - (lt h).re ^ 2 * 0 / (2 * p.plus)

/-- **[P4.h8.r1.d1c]** Full loop momenta [GE.E14c]. -/
noncomputable def treeAsm (ℓ : Fin m → LF.Momentum)
    (x : {j : Fin m // s.contains j = false} → ℝ) : Fin m → LC :=
  let L0 : Fin m → LC := fun j =>
    ⟨(ℓ j).1, if h : s.contains j = true then 0 else x ⟨j, by simpa using h⟩, (ℓ j).2⟩
  fun j => ⟨(ℓ j).1,
    if h : s.contains j = true then
      (if hi : s.idxOf j < N then
        Matrix.mulVec (treeMat N r s lc)⁻¹
          (fun i => treeTgt mom lt L0 (r i) - (mom (r i) L0).minus) ⟨_, hi⟩ else 0)
    else x ⟨j, by simpa using h⟩, (ℓ j).2⟩

/-- **[P4.h8.r1.d1d]** Hard cut line [GE.E14n]. -/
noncomputable def treeHardCut (k : Fin m) : Option (Fin N) :=
  open Classical in
  match (List.finRange N).filter (fun i => decide (pc k (r i) ≠ 0)) with
  | [i] => if (List.finRange N).all (fun i' => i' == i || lc (r i') k == 0) then some i else none
  | _ => none

/-- **[P4.h8.r1.d1e]** On-shell hard kinematics and Jacobian [GE.E14m]. -/
noncomputable def treeHardMap (ℓ : Fin m → LF.Momentum)
    (x : {j : Fin m // s.contains j = false} → ℝ) : (Fin m → LC) × ℝ :=
  let L := treeAsm N r s lc mom lt ℓ x
  match hp with
  | none => (L, 1)
  | some k =>
    match treeHardCut N r lc pc k with
    | none => (L, 0)
    | some i =>
      let h := r i
      let L0 : Fin m → LC := Function.update L k ⟨0, (L k).minus, (L k).perp⟩
      let p0 := momF h L0
      let α := pc k h
      let khat : ℝ := ((‖p0.perp‖ ^ 2 - (lt h).re ^ 2 * 0) / (2 * p0.minus) - p0.plus) / α
      let slope : ℝ :=
        if s.contains k then
          (if hi : s.idxOf k < N then
            Matrix.mulVec (treeMat N r s lc)⁻¹ (fun i =>
              (treeTgt mom lt L (r i) / (mom (r i) L).plus) * (-(lc (r i) k : ℝ))) ⟨_, hi⟩ else 0)
        else 0
      (Function.update L k ⟨khat, (L k).minus, (L k).perp⟩,
        |(lc h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) * |slope| /
          (|α| * |p0.minus|))

/-- **[P4.h8.r1.d1f]** Cut Jacobian [GE.E14a]. -/
noncomputable def treeJac (ℓ : Fin m → LF.Momentum) : ℝ :=
  (∏ i, if hp.bind (treeHardCut N r lc pc) = some i then 1 else
      LF.cutFactor (mom (r i) (fun j => ⟨(ℓ j).1, 0, (ℓ j).2⟩)).plus) *
    |(treeMat N r s lc).det|⁻¹

/-- **[P4.h8.r1.d1]** The value [GE.E29] of a tree term at fixed light-front variables as a
function of its cut lines `r` (indexed by `Fin N`) and of the data read off the routing and the
substitutions: loop coefficients `lc`, exact momenta `mom`, hard momenta `momF`, transverse
coefficients `lt`, plus coefficients `pc`, hard loop `hp`, solve loops `s`, virtual loops `vf`
and pre-integrand `pre`. Every graph label enters through these arguments. -/
noncomputable def treeValueAt (vf : Fin m → Bool) (pre : (Fin m → LC) → ℂ)
    (ℓ : Fin m → LF.Momentum) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * m))⁻¹ * (treeJac N r s lc mom pc hp ℓ : ℂ) *
    LF.minusValue (fun j : {j : Fin m // s.contains j = false} => vf j.1) fun x =>
      ((treeHardMap N r s lc mom momF lt pc hp ℓ x).2 : ℂ) *
        pre (treeHardMap N r s lc mom momF lt pc hp ℓ x).1

end TreeValue

/-- **[P4.h8.r1.h7]** [GE.E29] at zero hard direction is [P4.h8.r1.d1] of the term's data. -/
theorem termEvalDAt_eq_treeValueAt {Γ : CutGraph nf} (t : Term Γ) (hu : ∀ i, cutTerm t i = t) (ℓ : LoopMomenta Γ) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt t false 0 0 ℓ η ε =
      treeValueAt (cutReps (Γ := Γ)).length (cutReps (Γ := Γ)).get (solveLoops t)
        t.route.loopCoeff (lineMomentum t.route t.kin.q) t.factorTerm.propMom (ltCoeff t 0)
        (plusCoeff t) t.hardPlus (fun j => !tgtLoop t j && !eikCoord t.route j)
        (fun L => preIntegrandD t ⟨0, L, 0, true⟩ η (4 - 2 * ε)) ℓ := by
  let N := (cutReps (Γ := Γ)).length
  let r := (cutReps (Γ := Γ)).get
  let mom := lineMomentum t.route t.kin.q
  have hMat : cutMat t = treeMat N r (solveLoops t) t.route.loopCoeff := by
    funext i i'
    unfold cutMat treeMat
    cases (solveLoops t)[(i' : ℕ)]? <;> rfl
  have hS : ∀ m : FreeLoop t → ℝ, cutSolve t 0 0 ℓ m =
      Matrix.mulVec (treeMat N r (solveLoops t) t.route.loopCoeff)⁻¹ (fun i =>
        treeTgt mom (ltCoeff t 0) (freePart t ℓ m) (r i) - (mom (r i) (freePart t ℓ m)).minus) := by
    intro m
    unfold cutSolve
    simp only [hu]
    rw [hMat]
    rfl
  have hA : ∀ m : FreeLoop t → ℝ, assembleD t 0 0 ℓ m =
      treeAsm N r (solveLoops t) t.route.loopCoeff mom (ltCoeff t 0) ℓ m := by
    intro m
    unfold assembleD
    rw [hS]
    rfl
  have hSl : ∀ L k, cutSlope t 0 0 L k =
      Matrix.mulVec (treeMat N r (solveLoops t) t.route.loopCoeff)⁻¹ (fun i =>
        (treeTgt mom (ltCoeff t 0) L (r i) / (mom (r i) L).plus) *
          (-(t.route.loopCoeff (r i) k : ℝ))) := by
    intro L k
    unfold cutSlope
    rw [hMat]
    rfl
  have hC : hardCut t = treeHardCut N r t.route.loopCoeff (plusCoeff t) := by
    funext k
    unfold hardCut treeHardCut
    dsimp only [N, r]
    generalize (List.finRange (cutReps (Γ := Γ)).length).filter _ = l
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
  have hJ : cutJac t ℓ =
      treeJac N r (solveLoops t) t.route.loopCoeff mom (plusCoeff t) t.hardPlus ℓ := by
    unfold cutJac
    simp only [hu]
    unfold treeJac hardCutOf
    rw [hC, hMat]
    rfl
  have hM : ∀ m : FreeLoop t → ℝ, hardMap t 0 0 ℓ m =
      treeHardMap N r (solveLoops t) t.route.loopCoeff mom t.factorTerm.propMom (ltCoeff t 0)
        (plusCoeff t) t.hardPlus ℓ m := by
    intro m
    unfold hardMap treeHardMap
    simp only [hC, hA, hSl]
    cases t.hardPlus with
    | none => rfl
    | some k =>
      dsimp only
      cases treeHardCut N r t.route.loopCoeff (plusCoeff t) k <;> rfl
  unfold termEvalDAt treeValueAt
  rw [ite_eq_right Bool.false_ne_true, mul_one, hJ]
  simp only [hM]
  rfl

/-- **[P4.h8.r1.h8]** [P4.h8.r1.d1] depends on the cut list through the labels it reads. -/
theorem treeValueAt_congr_cut {n m : ℕ} {l l' : List (Fin n)} (σ : Fin n → Fin n)
    (hl : l' = l.map σ) (s : List (Fin m)) (lc : Fin n → Fin m → ℤ)
    (mom momF : Fin n → (Fin m → LC) → LC) (lt : Fin n → ℂ) (pc : Fin m → Fin n → ℝ)
    (hp : Option (Fin m)) (vf : Fin m → Bool) (pre : (Fin m → LC) → ℂ)
    (ℓ : Fin m → LF.Momentum) :
    treeValueAt l'.length l'.get s lc mom momF lt pc hp vf pre ℓ =
      treeValueAt l.length l.get s (fun h => lc (σ h)) (fun h => mom (σ h)) (fun h => momF (σ h))
        (fun h => lt (σ h)) (fun j h => pc j (σ h)) hp vf pre ℓ := by
  subst hl
  have key : ∀ (N : ℕ) (r : Fin N → Fin n) (e : N = l.length)
      (_ : ∀ i, r i = σ (l.get (Fin.cast e i))),
      treeValueAt N r s lc mom momF lt pc hp vf pre ℓ =
        treeValueAt l.length l.get s (fun h => lc (σ h)) (fun h => mom (σ h))
          (fun h => momF (σ h)) (fun h => lt (σ h)) (fun j h => pc j (σ h)) hp vf pre ℓ := by
    rintro N r rfl hr
    obtain rfl : r = fun i => σ (l.get i) := funext fun i => hr i
    rfl
  exact key _ _ (List.length_map _) fun i => by simp

/-- **[P4.h8.r1.h9]** The target-loop test [GE.E8a] of a relabelled term. -/
theorem tgtLoop_unrelabel {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (t₀ : Term Γ) (tR : Term (Γ.relabel σV σH))
    (hr : t₀.route = tR.route.unrelabel) (j : Fin Γ.g.loops) :
    tgtLoop tR j = tgtLoop t₀ j := by
  apply Bool.eq_iff_iff.mpr
  simp only [tgtLoop, hr, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨a, rfl⟩ := σH.surjective h
    exact ⟨a, by simpa only [relabel_vtx, relabel_kind, MomentumRouting.unrelabel] using! hh⟩
  · rintro ⟨a, hh⟩
    exact ⟨σH a, by simpa only [relabel_vtx, relabel_kind, MomentumRouting.unrelabel] using! hh⟩

/-- **[P4.h8.r1.h10] Transport of [GE.E29] along a relabelling, for any number of loops**: two
terms with corresponding routing, cut list, solve loops, `hardPlus`, propagator momenta and equal
pre-integrands at equal loop momenta have equal values at fixed light-front variables. `hu₀`, `huR` (added for B126 (B)):
every cut line reads the photon momentum of the term itself [GE.E14u], as for a single cut line. -/
theorem termEvalDAt_unrelabel_of {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (t₀ : Term Γ) (tR : Term (Γ.relabel σV σH))
    (hr : t₀.route = tR.route.unrelabel) (hkin : tR.kin = t₀.kin)
    (hc : cutReps (Γ := Γ.relabel σV σH) = (cutReps (Γ := Γ)).map σH)
    (hs : solveLoops tR = solveLoops t₀) (hp : tR.hardPlus = t₀.hardPlus)
    (hu₀ : ∀ i, cutTerm t₀ i = t₀) (huR : ∀ i, cutTerm tR i = tR)
    (hprop : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hpropF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hpre : ∀ L : FullLoop Γ, preIntegrandD tR ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      preIntegrandD t₀ ⟨0, L, 0, true⟩ η (4 - 2 * ε)) :
    termEvalDAt tR false 0 0 ℓ η ε = termEvalDAt t₀ false 0 0 ℓ η ε := by
  have h1 : (fun h => ltCoeff tR 0 (σH h)) = ltCoeff t₀ 0 := by
    funext h
    unfold ltCoeff
    exact congrArg (fun z : ℝ => (z : ℂ))
      (congrArg₂ (· - ·) (congrArg (fun p : LC => p.perp 0) (hprop h _))
        (congrArg (fun p : LC => p.perp 0) (hprop h _)))
  have h2 : (fun j h => plusCoeff tR j (σH h)) = plusCoeff t₀ := by
    funext j h
    unfold plusCoeff
    exact congrArg₂ (· - ·) (congrArg LC.plus (hprop h _)) (congrArg LC.plus (hprop h _))
  have h3 : (fun j => !tgtLoop tR j && !eikCoord tR.route j) =
      fun j => !tgtLoop t₀ j && !eikCoord t₀.route j := by
    funext j
    rw [tgtLoop_unrelabel t₀ tR hr j, hr]
    exact congrArg _ (congrArg _ (eikCoord_unrelabel tR.route j))
  have h4 : (fun h => tR.factorTerm.propMom (σH h)) = t₀.factorTerm.propMom :=
    funext fun h => funext fun L => hpropF h L
  have h5 : (fun L => preIntegrandD tR ⟨0, L, 0, true⟩ η (4 - 2 * ε)) =
      fun L => preIntegrandD t₀ ⟨0, L, 0, true⟩ η (4 - 2 * ε) := funext hpre
  have h6 : (fun h => tR.route.loopCoeff (σH h)) = t₀.route.loopCoeff := by rw [hr]; rfl
  have h7 : (fun h => lineMomentum tR.route tR.kin.q (σH h)) =
      lineMomentum t₀.route t₀.kin.q := by rw [hr, hkin]; rfl
  refine (termEvalDAt_eq_treeValueAt tR huR ℓ η ε).trans
    (Eq.trans ?_ (termEvalDAt_eq_treeValueAt t₀ hu₀ ℓ η ε).symm)
  refine (treeValueAt_congr_cut (l := cutReps (Γ := Γ)) (l' := cutReps (Γ := Γ.relabel σV σH))
    σH hc _ _ _ _ _ _ _ _ _ _).trans ?_
  erw [h1, h2, h3, h4, h5, h6, h7, hs, hp]
  rfl

end OrderOne

end DISFact
