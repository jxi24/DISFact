import DISFact.Assembly.NonVacuityVertexMirrorLoop

/-!
# [P5.V.1.X8.8] The exact virtual cut of the second vertex order is the conjugate of that of the first

Pre-integrand of `vertexRG` for every routing of its class, the form [P5.V.1.X8.7d] of both virtual cuts on every labelling, and
`evalD(vertexRG) ε = conj (evalD(vertexG) (conj ε))` for every `ε`, in Feynman gauge, if the target density is real.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo
open scoped ComplexConjugate

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X8.8a]** The cut line of `vertexRG`. -/
theorem cutReps_vertexRG : cutReps (Γ := vertexRG f) = [(2 : Fin 12)] := by
  simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]

/-- **[P5.V.1.X8.8a]** The coefficients of the lines of `vertexRG`: cut quark `K = k + q`, uncut quarks `K - l`, `k - l`. -/
theorem virt_lines_right {R : MomentumRouting (vertexRG f)} {k j : Fin (vertexRG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (11 : Fin 12) k j) :
    (∀ i, R.loopCoeff (2 : Fin 12) i = R.loopCoeff (0 : Fin 12) i) ∧ R.qCoeff (2 : Fin 12) = 1 ∧
      (∀ i, R.loopCoeff (9 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (11 : Fin 12) i) ∧
      (∀ i, R.loopCoeff (4 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (11 : Fin 12) i) ∧
      R.qCoeff (9 : Fin 12) = 1 - R.qCoeff (11 : Fin 12) ∧ R.qCoeff (4 : Fin 12) = -R.qCoeff (11 : Fin 12) ∧
      (∀ i, R.loopCoeff (8 : Fin 12) i = -R.loopCoeff (11 : Fin 12) i) ∧ R.qCoeff (8 : Fin 12) = -R.qCoeff (11 : Fin 12) := by
  have F : ∀ i, R.loopCoeff (2 : Fin 12) i = R.loopCoeff (0 : Fin 12) i ∧
      R.loopCoeff (9 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (11 : Fin 12) i ∧
      R.loopCoeff (4 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (11 : Fin 12) i ∧
      R.loopCoeff (8 : Fin 12) i = -R.loopCoeff (11 : Fin 12) i := fun i => by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R i
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p4 := pr 4
    have p5 := pr 5
    have p8 := pr 8
    simp at p0 p1 p2 p4 p5 p8 v0 v1 v2 v3 v4 ⊢
    omega
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have q0 := h.q0
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p4 := pr 4
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p4 p5 p8 v0 v1 v2 v3 v4 q0
  exact ⟨fun i => (F i).1, by omega, fun i => (F i).2.1, fun i => (F i).2.2.1, by omega, by omega, fun i => (F i).2.2.2, by omega⟩

/-- **[P5.V.1.X8.8a]** The loop of the gluon does not meet the target. -/
theorem tgtLoop_virt_right {R : MomentumRouting (vertexRG f)} {k j : Fin (vertexRG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (11 : Fin 12) k j) (t : Term (vertexRG f)) (ht : t.route = R) : tgtLoop t j = false := by
  unfold tgtLoop
  rw [List.any_eq_false]
  intro e _
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not]
  intro he
  rw [ht]
  rcases (kind_target (f := f) (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (hp := by decide) (sx := false) (sy := false) e).1 he with rfl | rfl
  · exact h.pj
  · rw [h.one, h.pj]; rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8a]** One gluon line on one open chain [R.15a.3.p2.v59w]: the virtual vertex right of the cut. -/
theorem vertexRG_oneGluonChain (f : Fin nf) :
    OneGluonChain (vertexRG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 2, 9, 4, 6] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(0 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

/-- **[P5.V.1.X8.8b]** The two target legs of the exact term. -/
theorem leg_virt_right {R : MomentumRouting (vertexRG f)} {k j : Fin (vertexRG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (vertexRG f))) (L : FullLoop (vertexRG f)) :
    (exactT K R l).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (exactT K R l).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have q1 : R.qCoeff (1 : Fin 12) = 0 := by
    have := (flow_q f R).v0
    have := h.q0
    omega
  have hv : ∀ e, (exactT K R l).vertexMom e L = lineMomentum R K.q e L := fun e => by
    unfold Term.vertexMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply])
  constructor
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.pj, h.q0]; simp
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.one, h.one, h.pj, q1]; simp [lcNeg]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8c]** The pre-integrand of the exact virtual vertex cut in terms of the matrices [P5.V.1.X8.5a]. -/
theorem preIntegrandD_virt_right {R : MomentumRouting (vertexRG f)} {k j : Fin (vertexRG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (hT : GammaTarget K.T f) (l : List (UVSub (vertexRG f))) (H : HardSplit (vertexRG f)) (η : ℝ) (d : ℂ)
    {c : ℂ} (hc : c = I / Model.SM.feynmanDenom false (sqD (exactT K R l) H (8 : Fin 12)) η) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • virtMatR (exactT K R l) H η d c .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • virtMatR (exactT K R l) H η d c .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  set t := exactT K R l with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), 2, 9, 4, 6] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  have hin : innerGluonReps (Γ := vertexRG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have htg : tgtGluonReps (Γ := vertexRG f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := vertexRG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  obtain ⟨e1, e2, hgt⟩ := gluonTermsD_uncut t H η (h := (8 : Fin 12)) rfl (fun _ => rfl) hG
  have hgt : gluonTermsD t H η (8 : Fin 12) = [(c, .label, .label), (0, e1, e2)] := by
    have hI : Chain.sideConj false (-I) = I := by simp
    rw [hc]
    refine Eq.trans ?_ (congrArg (fun z => [(z / Model.SM.feynmanDenom false (sqD t H (8 : Fin 12)) η, GEnd.label, GEnd.label), (0, e1, e2)]) hI)
    exact hgt
  have L0 : quarkLineD t H η (0 : Fin 12) = fone := line_target t hins H η (by simp)
  have L6 : quarkLineD t H η (6 : Fin 12) = fone := line_target t hins H η (by simp)
  have hM : ∀ pm μT, chainMatTD t H η d pm [(0 : Fin 12), 2, 9, 4, 6] μT = virtMatR t H η d c pm := by
    intro pm μT
    unfold chainMatTD
    rw [hin, htg]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [chainLineD_eq_hard t H η pm _ L0 L6]
    refine flatMatD_append_zero H d _ _ fun u hu => ?_
    simp only [chainLineD, List.map_cons, List.map_nil, List.prod_cons, zero_mul, GE.fsmul, List.mem_map] at hu
    obtain ⟨x, -, rfl⟩ := hu
    rfl
  have hv : (List.finRange (vertexRG f).g.nV).find? (fun v => (vertexRG f).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hcol := colourSum_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (hp := by decide) (sx := false) (sy := false) f t
      ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)
  obtain ⟨m0, m1⟩ := leg_virt_right h K l H.loops
  unfold preIntegrandD
  rw [hoc, hv, show t.kin.pdf = none from hpdf]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  rw [factorTerm_exactT K R l, hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_exact_target (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (hp := by decide) (sx := false) (sy := false)
      rfl rfl t t rfl hT H.loops m0 m1 hcol _)
  rw [hM, hM]
  rfl

/-- **[P5.V.1.X8.8d]** `vertexRG` is the representative of its shape. -/
theorem graph_outer_vertexR (f : Fin nf) : (OrderTwoShape.outer false false).graph f f false = vertexRG f := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) false =
      ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] := by
    funext h; fin_cases h <;> rfl
  exact congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]
          pair_invol := by decide
          field := F }
      side := ![true, true, false, false, false] } : CutGraph nf)) hF

/-- **[P5.V.1.X8.8d] Every routing [GE.7] of a labelling of `vertexRG`** has the gluon as loop coordinate. -/
theorem exists_loopRoute_vertexR (σV : Equiv.Perm (Fin (vertexRG f).g.nV)) (σH : Equiv.Perm (Fin (vertexRG f).g.nH))
    {R' : MomentumRouting ((vertexRG f).relabel σV σH)} (hR : routing ((vertexRG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (2 : Fin 12) (11 : Fin 12) k j := by
  have e2 : (OrderTwoShape.outer false false).graph f f false = vertexRG f := graph_outer_vertexR f
  have h : UnionIn ((OrderTwoShape.outer false false).graph f f false) True False :=
    ⟨(unionIn_shape (S := .outer false false) (V := (id : Fin 5 → Fin 5))
        (repGraph_hasSkel (nf := nf) _ _ ![.quark f, .antiquark f] (fun _ => f) false _ _ _ _ (by decide) (by decide) rfl rfl)
        (fun _ => rfl) (by decide)).1, fun v hv =>
      ((unionIn_shape (S := .outer false false) (V := (id : Fin 5 → Fin 5))
        (repGraph_hasSkel (nf := nf) _ _ ![.quark f, .antiquark f] (fun _ => f) false _ _ _ _ (by decide) (by decide) rfl rfl)
        (fun _ => rfl) (by decide)).2 v hv).imp_right (Or.imp (And.imp_right fun _ => trivial) (And.imp_right (by decide)))⟩
  have hU : UnionIn (vertexRG f) True False := e2 ▸ h
  refine exists_loopRoute (E := [2, 10, 4, 7, 9, 5]) (EQ := [2, 10, 9, 5]) (vertexRG_isDIS f) (.inr rfl) rfl
    (by decide) (by decide) ?_ (by decide) (hU.1 (0 : Fin 5) rfl) (by decide) (by decide) (by decide) σV σH hR
  have hx : ∀ e ∈ [(2 : Fin 12), 10, 9, 5], ((OrderTwo.repVtx e).1 ≠ 0 ∧ (OrderTwo.repVtx e).1 ≠ 3) ∧
    (OrderTwo.repVtx ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 0 ∧
      (OrderTwo.repVtx ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 3 := by decide
  exact fun e he => ⟨not_mem_union hU _ (hx e he).1.1 (fun h => absurd h (hx e he).1.2) (fun _ => id),
    not_mem_union hU _ (hx e he).2.1 (fun h => absurd h (hx e he).2.2) (fun _ => id)⟩

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8e]** The lines of `vertexG` that contain the loop `j` carry `l`, `K - l` or `k - l`. -/
theorem virt_all_left {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) :
    (∀ e : Fin 12, R.loopCoeff e j ≠ 0 → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff e k = 0 ∧ R.loopCoeff e j = u * R.loopCoeff (8 : Fin 12) j ∧
      R.qCoeff e = u * R.qCoeff (8 : Fin 12)) ∨ (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧
        R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧ R.qCoeff e = u * (1 - R.qCoeff (8 : Fin 12))) ∨
          (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧
            R.qCoeff e = -(u * R.qCoeff (8 : Fin 12))))) ∧
    (R.loopCoeff (2 : Fin 12) k = R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff (2 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j ∧
      R.qCoeff (2 : Fin 12) = 1 - R.qCoeff (8 : Fin 12)) ∧
    (R.loopCoeff (6 : Fin 12) k = R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff (6 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j ∧
      R.qCoeff (6 : Fin 12) = -R.qCoeff (8 : Fin 12)) := by
  obtain ⟨jp, j0, j1, j2, j3, j4⟩ := flow_loop f R j
  obtain ⟨kp, k0, k1, k2, k3, k4⟩ := flow_loop f R k
  obtain ⟨qp, q0, q1, q2, q3, q4⟩ := flow_q f R
  have pj := h.pj
  have gk := h.gk
  have qz := h.q0
  have ja0 := jp 0
  have ka0 := kp 0
  have qa0 := qp 0
  have ja1 := jp 1
  have ka1 := kp 1
  have qa1 := qp 1
  have ja2 := jp 2
  have ka2 := kp 2
  have qa2 := qp 2
  have ja3 := jp 3
  have ka3 := kp 3
  have qa3 := qp 3
  have ja5 := jp 5
  have ka5 := kp 5
  have qa5 := qp 5
  have ja8 := jp 8
  have ka8 := kp 8
  have qa8 := qp 8
  simp at ja0 ka0 qa0 ja1 ka1 qa1 ja2 ka2 qa2 ja3 ka3 qa3 ja5 ka5 qa5 ja8 ka8 qa8 j0 j1 j2 j3 j4 k0 k1 k2 k3 k4 q0 q1 q2 q3 q4
  refine ⟨fun e he => ?_, by omega, by omega⟩
  have hcase : e = 2 ∨ e = 10 ∨ e = 8 ∨ e = 11 ∨ e = 6 ∨ e = 3 := by
    fin_cases e <;> first | decide | (exfalso; apply he; simp; omega)
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, .inl rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨-1, .inr rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨1, .inl rfl, .inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨-1, .inr rfl, .inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨1, .inl rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨-1, .inr rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8e]** The lines of `vertexRG` that contain the loop `j` carry `l`, `K - l` or `k - l`. -/
theorem virt_all_right {R : MomentumRouting (vertexRG f)} {k j : Fin (vertexRG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (11 : Fin 12) k j) :
    (∀ e : Fin 12, R.loopCoeff e j ≠ 0 → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff e k = 0 ∧ R.loopCoeff e j = u * R.loopCoeff (11 : Fin 12) j ∧
      R.qCoeff e = u * R.qCoeff (11 : Fin 12)) ∨ (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧
        R.loopCoeff e j = -(u * R.loopCoeff (11 : Fin 12) j) ∧ R.qCoeff e = u * (1 - R.qCoeff (11 : Fin 12))) ∨
          (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff e j = -(u * R.loopCoeff (11 : Fin 12) j) ∧
            R.qCoeff e = -(u * R.qCoeff (11 : Fin 12))))) ∧
    (R.loopCoeff (9 : Fin 12) k = R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff (9 : Fin 12) j = -R.loopCoeff (11 : Fin 12) j ∧
      R.qCoeff (9 : Fin 12) = 1 - R.qCoeff (11 : Fin 12)) ∧
    (R.loopCoeff (4 : Fin 12) k = R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff (4 : Fin 12) j = -R.loopCoeff (11 : Fin 12) j ∧
      R.qCoeff (4 : Fin 12) = -R.qCoeff (11 : Fin 12)) := by
  obtain ⟨jp, j0, j1, j2, j3, j4⟩ := flow_loop f R j
  obtain ⟨kp, k0, k1, k2, k3, k4⟩ := flow_loop f R k
  obtain ⟨qp, q0, q1, q2, q3, q4⟩ := flow_q f R
  have pj := h.pj
  have gk := h.gk
  have qz := h.q0
  have ja0 := jp 0
  have ka0 := kp 0
  have qa0 := qp 0
  have ja1 := jp 1
  have ka1 := kp 1
  have qa1 := qp 1
  have ja2 := jp 2
  have ka2 := kp 2
  have qa2 := qp 2
  have ja4 := jp 4
  have ka4 := kp 4
  have qa4 := qp 4
  have ja5 := jp 5
  have ka5 := kp 5
  have qa5 := qp 5
  have ja8 := jp 8
  have ka8 := kp 8
  have qa8 := qp 8
  simp at ja0 ka0 qa0 ja1 ka1 qa1 ja2 ka2 qa2 ja4 ka4 qa4 ja5 ka5 qa5 ja8 ka8 qa8 j0 j1 j2 j3 j4 k0 k1 k2 k3 k4 q0 q1 q2 q3 q4
  refine ⟨fun e he => ?_, by omega, by omega⟩
  have hcase : e = 9 ∨ e = 5 ∨ e = 11 ∨ e = 8 ∨ e = 4 ∨ e = 7 := by
    fin_cases e <;> first | decide | (exfalso; apply he; simp; omega)
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, .inl rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨-1, .inr rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨1, .inl rfl, .inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨-1, .inr rfl, .inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨1, .inl rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨-1, .inr rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩

/-- **[P5.V.1.X8.8c']** The algebra of the two photon modes. -/
theorem virt_right_algebra (M₁ M₂ N : Matrix (Fin 4) (Fin 4) ℂ) {c₀ A B d t₁ t₂ : ℂ} (T1 : Matrix.trace (M₁ * N) = t₁)
    (T2 : Matrix.trace (M₂ * N) = t₂) :
    c₀ * (Matrix.trace ((-A • M₁ + B • M₂) * N) * d) = c₀ * ((-A * t₁ + B * t₂) * d) := by
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, T1, T2]
  simp only [smul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8c'] The pre-integrand of `vertexRG`** is the conjugate of that of `vertexG` [P5.V.1.X5.e7], for a real density. -/
theorem virt_pre_right {R : MomentumRouting (vertexRG f)} {k j : Fin (vertexRG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (hT : GammaTarget K.T f) (hden : ∀ m, conj (K.T.treeQuarkDensity f m) = K.T.treeQuarkDensity f m)
    (u : List (UVSub (vertexRG f))) (L : FullLoop (vertexRG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    let a : ℤ := R.loopCoeff (0 : Fin 12) k
    preIntegrandD (exactT K R u) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      conj (virtPre K (virtC (K.charge f)) (K.T.treeQuarkDensity f) (conj ε) η ρ
        ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩ (lineMomentum R K.q (2 : Fin 12) L)
          (lineMomentum R K.q (11 : Fin 12) L)) := by
  intro a
  obtain ⟨c2, q2, c9, c4, q9, q4, c8, q8⟩ := virt_lines_right h
  set k₀ : LC := ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩ with hk₀
  set l := lineMomentum R K.q (11 : Fin 12) L with hl
  set k' := lineMomentum R K.q (2 : Fin 12) L with hk'
  have hr : lineMomentum R K.q (4 : Fin 12) L = lcSub k₀ l := by
    simp only [hl, hk₀, a, lcSub]
    rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, c4, c4, q4, h.pj, h.gk, Kin.q_perp]
    simp only [LC.mk.injEq]
    push_cast
    exact ⟨by ring, by ring, by module⟩
  have hs : lineMomentum R K.q (9 : Fin 12) L = lcSub k' l := by
    simp only [hl, hk', lcSub]
    rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, c9, c9, c2, c2,
      q9, q2, h.pj, h.gk, Kin.q_perp]
    simp only [LC.mk.injEq]
    push_cast
    exact ⟨by ring, by ring, by module⟩
  have h8 : lineMomentum R K.q (8 : Fin 12) L = lcNeg l := by
    simp only [hl, lcNeg]
    rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, c8, c8, q8, Kin.q_perp]
    simp only [LC.mk.injEq]
    push_cast
    exact ⟨by ring, by ring, by module⟩
  set H : HardSplit (vertexRG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R u).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R u) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have hg : (R.loopCoeff (11 : Fin 12) j : ℂ) * (R.loopCoeff (11 : Fin 12) j : ℂ) = 1 := by
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  have a4 : R.loopCoeff (4 : Fin 12) j = -R.loopCoeff (11 : Fin 12) j := by rw [c4, h.pj, zero_sub]
  have a9 : R.loopCoeff (9 : Fin 12) j = -R.loopCoeff (11 : Fin 12) j := by rw [c9, h.pj, zero_sub]
  have hσ : (R.loopCoeff (4 : Fin 12) j : ℂ) * (R.loopCoeff (4 : Fin 12) j : ℂ) = 1 := by
    rw [a4]; push_cast; rw [neg_mul_neg]; exact hg
  have hdn : LC.dot (lcNeg l) (lcNeg l) = LC.dot l l := by simp [LC.dot, lcNeg]
  have s8 : sqD (exactT K R u) H (8 : Fin 12) = ((LC.dot l l - ρ ^ 2 : ℝ) : ℂ) := by
    unfold sqD
    rw [(hprop 8).trans h8, show H.dir = Pi.single j 1 from rfl, hlc, c8, show H.lsq = -ρ ^ 2 from rfl, hdn]
    push_cast
    linear_combination (-(ρ : ℂ) ^ 2) * hg
  obtain ⟨T1, T2⟩ := trace_virt_right (exactT K R u) (fun _ => rfl) (fun _ => rfl) H rfl η hε
    (ll := LC.dot l l - ρ ^ 2) (rr := LC.dot (lcSub k₀ l) (lcSub k₀ l) - ρ ^ 2) (ss := LC.dot (lcSub k' l) (lcSub k' l) - ρ ^ 2)
    (rs := LC.dot (lcSub k₀ l) (lcSub k' l) - ρ ^ 2) hσ
    ((hprop 4).trans hr) ((hprop 9).trans hs) ((hprop 2).trans hk'.symm) (hlc 4) ((hlc 9).trans (by rw [a9, a4]))
    ((hlc 2).trans (by rw [c2, h.pj]; simp)) (by rw [hH]; ring) (by rw [hH]; ring) (by rw [hH]; ring) (P := K.projectorP) rfl
  have hch : (exactT K R u).kin.charge f = K.charge f := rfl
  rw [hch] at T1 T2
  refine (preIntegrandD_virt_right h K hpdf hG hT u H η (4 - 2 * ε)
    (c := I / Model.SM.feynmanDenom false ((LC.dot l l - ρ ^ 2 : ℝ) : ℂ) η) (by rw [s8])).trans ?_
  refine (virt_right_algebra _ _ _ T1 T2).trans ?_
  unfold virtPre virtNumL
  simp only [map_mul, map_div₀, conj_I, virtC_conj, virtNum_conj, hden]
  unfold virtC virtNum
  change _ * (_ * (4 / 3 * K.T.treeQuarkDensity f k₀)) = _
  generalize K.T.treeQuarkDensity f k₀ = dn
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8f] The form [P5.V.1.X8.7d] of `vertexG` on every labelling**. -/
theorem exists_virtGen_left {th : QCDTheory} {f : Fin th.nf} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH)) :
    ∃ (t : Term ((vertexG f).relabel σV σH)) (k j : Fin (vertexG f).g.loops) (a s : ℤ),
      disExpr th ct T ((vertexG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      VirtGen (Γ := (vertexG f).relabel σV σH) t k j (σH (9 : Fin 12)) (σH (8 : Fin 12)) a s
        (disKin th ct T i x Q μ) (virtPre (disKin th ct T i x Q μ) (virtC (th.charge f)) (T.treeQuarkDensity f)) := by
  have hsum : ∑ v, qSource (vertexG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (vertexG f)) rfl
  have hD : (vertexG f).IsDIS := vertexG_isDIS f
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_vertex σV σH hR'
  set K := disKin th ct T i x Q μ with hK
  let t : Term ((vertexG f).relabel σV σH) := { Term.base K R' with uvSub := uvSubsOf R' }
  have hc : PairClass (Γ := vertexG f) (fun a b => (pairOnTargets (Γ := vertexG f) [(0 : Fin 12), 6, 2, 9, 4] [.quark a b] ||
      (pairCuts (Γ := vertexG f) [(0 : Fin 12), 6, 2, 9, 4] [.quark a b]).isSome) = true) (0 : Fin 5) (8 : Fin 12) t.unrelabel :=
    PairClass.base (Γ := vertexG f) _ (0 : Fin 5) (8 : Fin 12) K R'.unrelabel (t.uvSub.map UVSub.unrelabel)
  have hpre : ∀ (L : FullLoop (vertexG f)) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d := fun L lsq η d =>
    hc.preIntegrandD (vertexG_oneGluonChain f) (fun _ _ h => h) rfl ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨c9, q9, -⟩ := virt_lines hL
  have hrepsR : cutReps (Γ := (vertexG f).relabel σV σH) = [σH (9 : Fin 12)] := by
    have h := cutReps_relabel_perm (Γ := vertexG f) (σV := σV) (σH := σH)
    rw [cutReps_vertexG] at h
    exact List.perm_singleton.1 h
  have hons : onShellInsertion t.unrelabel = false :=
    (insertions_of_loop (route_vertex R'.unrelabel)
      (by intro u; fin_cases u <;> simp [Canon.isCut]) ⟨rfl, rfl⟩
      (by intro u; fin_cases u <;> simp [Canon.isCut])).2 t.unrelabel rfl
  have he : ∀ i, eikCoord R'.unrelabel i = false := HardKernelReal.eikCoord_false (Γ := vertexG f) R'.unrelabel
    (LoopRoute.field_ne (f := f) (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (hp := by decide) (sx := true) (sy := true))
  have h1 : tgtLoop t j = tgtLoop t.unrelabel j := OrderOne.tgtLoop_unrelabel (Γ := vertexG f) t.unrelabel t rfl j
  have h2 : tgtLoop t.unrelabel j = false := tgtLoop_virt hL t.unrelabel rfl
  have htgt : tgtLoop t j = false := h1.trans h2
  refine ⟨t, k, j, R'.unrelabel.loopCoeff (0 : Fin 12) k, R'.unrelabel.loopCoeff (8 : Fin 12) j,
    disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, ?_⟩
  · rw [ctCoeff_relabel (vertexG f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · refine
      { one :=
          { reps := hrepsR, ne := hL.ne, all := hL.all
            co := by
              rw [show t.route.loopCoeff (σH (9 : Fin 12)) k = R'.unrelabel.loopCoeff (0 : Fin 12) k from c9 k]; exact hL.pk
            cu := (c9 j).trans hL.pj
            eik := fun i => (eikCoord_unrelabel t.route i).trans (he i)
            tgt := htgt }
        loops := (by simp [FGraph.loops] : (vertexG f).g.loops = 2), ha := hL.pk, hs := hL.gj, ck := c9 k, cq := q9, gk := hL.gk, gj := rfl, hard := rfl
        exact := by simp [t, Term.factorTerm, Term.base], pdf := rfl, kin := rfl, lsub := fun _ => rfl
        pct := rfl, ons := (onShellInsertion_unrelabel_term t).trans hons, shape := (hardShape_unrelabel t.route).trans hL.shape
        lines := fun h hh => by
          obtain ⟨e, rfl⟩ := σH.surjective h
          exact (virt_all_left hL).1 e hh
        l2 := ⟨σH _, (virt_all_left hL).2.1⟩
        l3 := ⟨σH _, (virt_all_left hL).2.2⟩
        pre := fun L ρ η ε hε => ?_ }
    exact (hpre L _ η _).trans (virt_pre_form hL K rfl hξ hT (t.uvSub.map UVSub.unrelabel) L ρ η hε)

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.8g] The form [P5.V.1.X8.7d] of `vertexRG` on every labelling**, with the conjugate pre-integrand. -/
theorem exists_virtGen_right {th : QCDTheory} {f : Fin th.nf} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : GammaTarget T f)
    (hden : ∀ m, conj (T.treeQuarkDensity f m) = T.treeQuarkDensity f m) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin (vertexRG f).g.nV)) (σH : Equiv.Perm (Fin (vertexRG f).g.nH)) :
    ∃ (t : Term ((vertexRG f).relabel σV σH)) (k j : Fin (vertexRG f).g.loops) (a s : ℤ),
      disExpr th ct T ((vertexRG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      VirtGen (Γ := (vertexRG f).relabel σV σH) t k j (σH (2 : Fin 12)) (σH (11 : Fin 12)) a s
        (disKin th ct T i x Q μ) (fun ε η ρ k₀ k' l => conj (virtPre (disKin th ct T i x Q μ) (virtC (th.charge f)) (T.treeQuarkDensity f) (conj ε) η ρ k₀ k' l)) := by
  have hsum : ∑ v, qSource (vertexRG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (vertexRG f)) rfl
  have hD : (vertexRG f).IsDIS := vertexRG_isDIS f
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_vertexR σV σH hR'
  set K := disKin th ct T i x Q μ with hK
  let t : Term ((vertexRG f).relabel σV σH) := { Term.base K R' with uvSub := uvSubsOf R' }
  have hc : PairClass (Γ := vertexRG f) (fun a b => (pairOnTargets (Γ := vertexRG f) [(0 : Fin 12), 2, 9, 4, 6] [.quark a b] ||
      (pairCuts (Γ := vertexRG f) [(0 : Fin 12), 2, 9, 4, 6] [.quark a b]).isSome) = true) (0 : Fin 5) (8 : Fin 12) t.unrelabel :=
    PairClass.base (Γ := vertexRG f) _ (0 : Fin 5) (8 : Fin 12) K R'.unrelabel (t.uvSub.map UVSub.unrelabel)
  have hpre : ∀ (L : FullLoop (vertexRG f)) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d := fun L lsq η d =>
    hc.preIntegrandD (vertexRG_oneGluonChain f) (fun _ _ h => h) rfl ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨c9, q9, -⟩ := virt_lines_right hL
  have hrepsR : cutReps (Γ := (vertexRG f).relabel σV σH) = [σH (2 : Fin 12)] := by
    have h := cutReps_relabel_perm (Γ := vertexRG f) (σV := σV) (σH := σH)
    rw [cutReps_vertexRG] at h
    exact List.perm_singleton.1 h
  have hons : onShellInsertion t.unrelabel = false :=
    (insertions_of_loop (route_vertexR R'.unrelabel)
      (by intro u; fin_cases u <;> simp [Canon.isCut]) ⟨rfl, rfl⟩
      (by intro u; fin_cases u <;> simp [Canon.isCut])).2 t.unrelabel rfl
  have he : ∀ i, eikCoord R'.unrelabel i = false := HardKernelReal.eikCoord_false (Γ := vertexRG f) R'.unrelabel
    (LoopRoute.field_ne (f := f) (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (hp := by decide) (sx := false) (sy := false))
  have h1 : tgtLoop t j = tgtLoop t.unrelabel j := OrderOne.tgtLoop_unrelabel (Γ := vertexRG f) t.unrelabel t rfl j
  have h2 : tgtLoop t.unrelabel j = false := tgtLoop_virt_right hL t.unrelabel rfl
  have htgt : tgtLoop t j = false := h1.trans h2
  refine ⟨t, k, j, R'.unrelabel.loopCoeff (0 : Fin 12) k, R'.unrelabel.loopCoeff (11 : Fin 12) j,
    disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, ?_⟩
  · rw [ctCoeff_relabel (vertexRG f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · refine
      { one :=
          { reps := hrepsR, ne := hL.ne, all := hL.all
            co := by
              rw [show t.route.loopCoeff (σH (2 : Fin 12)) k = R'.unrelabel.loopCoeff (0 : Fin 12) k from c9 k]; exact hL.pk
            cu := (c9 j).trans hL.pj
            eik := fun i => (eikCoord_unrelabel t.route i).trans (he i)
            tgt := htgt }
        loops := (by simp [FGraph.loops] : (vertexRG f).g.loops = 2), ha := hL.pk, hs := hL.gj, ck := c9 k, cq := q9, gk := hL.gk, gj := rfl, hard := rfl
        exact := by simp [t, Term.factorTerm, Term.base], pdf := rfl, kin := rfl, lsub := fun _ => rfl
        pct := rfl, ons := (onShellInsertion_unrelabel_term t).trans hons, shape := (hardShape_unrelabel t.route).trans hL.shape
        lines := fun h hh => by
          obtain ⟨e, rfl⟩ := σH.surjective h
          exact (virt_all_right hL).1 e hh
        l2 := ⟨σH _, (virt_all_right hL).2.1⟩
        l3 := ⟨σH _, (virt_all_right hL).2.2⟩
        pre := fun L ρ η ε hε => ?_ }
    exact (hpre L _ η _).trans (virt_pre_right hL K rfl hξ hT hden (t.uvSub.map UVSub.unrelabel) L ρ η hε)

/-- **[P5.V.1.X8.8h]** The profiles of the two virtual cuts. -/
theorem hasProfile_vertex {th : QCDTheory} {f : Fin th.nf} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ) (hq : (disKin th ct T i x Q μ).q.plus < 0)
    (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH)) :
    let K := disKin th ct T i x Q μ
    HasProfile (disExpr th ct T ((vertexG f).relabel σV σH) i x Q μ) K (fun p => {0, p.1 + K.q.plus, p.1})
      (virtProf K (virtC (th.charge f)) (T.treeQuarkDensity f)) := by
  obtain ⟨t, k, j, a, s, h1, h2, h3, F⟩ := exists_virtGen_left hξ ct T hT i x Q μ σV σH
  exact ⟨t, k, j, a, s, _, h1, h2, h3, VirtGen.profile (Γ := (vertexG f).relabel σV σH) F hq⟩

/-- **[P5.V.1.X8.8h]** -/
theorem hasProfile_vertexR {th : QCDTheory} {f : Fin th.nf} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : GammaTarget T f) (hden : ∀ m, conj (T.treeQuarkDensity f m) = T.treeQuarkDensity f m)
    (i : StructFn) (x Q μ : ℝ) (hq : (disKin th ct T i x Q μ).q.plus < 0)
    (σV : Equiv.Perm (Fin (vertexRG f).g.nV)) (σH : Equiv.Perm (Fin (vertexRG f).g.nH)) :
    let K := disKin th ct T i x Q μ
    HasProfile (disExpr th ct T ((vertexRG f).relabel σV σH) i x Q μ) K (fun p => {0, p.1 + K.q.plus, p.1})
      (fun ε η p y => conj (virtProf K (virtC (th.charge f)) (T.treeQuarkDensity f) (conj ε) η p y)) := by
  obtain ⟨t, k, j, a, s, h1, h2, h3, F⟩ := exists_virtGen_right hξ ct T hT hden i x Q μ σV σH
  exact ⟨t, k, j, a, s, _, h1, h2, h3, VirtGen.profile_conj (Γ := (vertexRG f).relabel σV σH) F hq⟩

/-- **[P5.V.1.X8.8i]** The power of the coupling. -/
theorem coupling_vertex (f : Fin nf) (μ : ℝ) (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH))
    (ε : ℂ) : FR.couplingFactor μ ε (((vertexG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (vertexG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
  rw [couplingFactor_relabel]; rfl

/-- **[P5.V.1.X8.8i]** -/
theorem coupling_vertexR (f : Fin nf) (μ : ℝ) (σV : Equiv.Perm (Fin (vertexRG f).g.nV)) (σH : Equiv.Perm (Fin (vertexRG f).g.nH))
    (ε : ℂ) : FR.couplingFactor μ ε (((vertexRG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (vertexRG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
  rw [couplingFactor_relabel]; rfl

/-- **[P5.V.1.X8.8] The exact virtual cuts of the two orders are conjugate**, on any two labellings, at every `ε`. No statement on
the size or the poles of either value is needed. -/
theorem evalD_vertexR_eq {th : QCDTheory} {f : Fin th.nf} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : GammaTarget T f) (hden : ∀ m, conj (T.treeQuarkDensity f m) = T.treeQuarkDensity f m) (i : StructFn) (x Q : ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hq : (disKin th ct T i x Q μ).q.plus < 0)
    (σV τV : Equiv.Perm (Fin 5)) (σH τH : Equiv.Perm (Fin 12)) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T ((vertexRG f).relabel σV σH) i x Q μ) ε =
      conj (evalD radialDimReg (disExpr th ct T ((vertexG f).relabel τV τH) i x Q μ) (conj ε)) :=
  (hasProfile_vertex hξ ct T hT i x Q μ hq τV τH).evalD_conj (hasProfile_vertexR hξ ct T hT hden i x Q μ hq σV σH) hμ
    (fun _ _ _ _ => rfl) (coupling_vertex f μ τV τH) (coupling_vertexR f μ σV σH) ε

end DISFact.NonVac
