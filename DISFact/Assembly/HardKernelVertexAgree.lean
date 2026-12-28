import DISFact.Assembly.HardKernelVertexRelabel
import DISFact.Graphs.GraphExprExamples

/-!
# [G.37.V6.check]: the vertex correction on either side of the cut (P4.h13)

`data_vertex`, `data_vertexR`, `chain_vertex`, `chain_vertexR`: routing, insertion, numerator and chain data of `vertexG`
(left) and `vertexRG` (right). `disOneLoop_vertex_relabel`: every labelling of both has the value `e_f² F_V/(5! 12!)`.
`disOneLoop_vertexCorr` is the statement for `vertexCorrLeft` [GE.25] and its conjugate, used by [G.37.V6.check].
-/

namespace DISFact.HardKernelReal

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-- **[P4.h13.u44]** Linear relations between the momenta. -/
theorem lc_l (p q l : LC) : lcAdd (lcAdd (lcZsmul 1 p) (lcZsmul (-1) (lcAdd (lcAdd p (lcZsmul 1 q))
    (lcZsmul (-1) l)))) (lcZsmul 1 q) = l := by
  obtain ⟨a, b, w⟩ := l
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u44]** -/
theorem lc_r (p q l : LC) : lcAdd (lcAdd (lcZsmul 0 p) (lcZsmul 1 (lcAdd (lcAdd p (lcZsmul 1 q))
    (lcZsmul (-1) l)))) (lcZsmul (-1) q) = lcAdd p (lcZsmul (-1) l) := by
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u44]** -/
theorem lc_neg (p q l : LC) : lcAdd (lcAdd (lcZsmul (-1) p) (lcZsmul 1 (lcAdd (lcAdd p (lcZsmul 1 q))
    (lcZsmul (-1) l)))) (lcZsmul (-1) q) = lcZsmul (-1) l := by
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u44]** -/
theorem dot_neg_neg (l : LC) : LC.dot (lcZsmul (-1) l) (lcZsmul (-1) l) = LC.dot l l := by
  simp only [LC.dot, lcZsmul, inner_smul_left, inner_smul_right, conj_trivial]
  push_cast
  ring

/-- **[P4.h13.u43]** Photon coefficients of `vertexG`. -/
theorem qc_vertex {f : Fin nf} (R : MomentumRouting (vertexG f)) (h : Fin 12) :
    R.qCoeff h = ((![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
    (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).1 * R.qCoeff (0 : Fin 12) + ((![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
    (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).2 *
      R.qCoeff (2 : Fin 12) + (![0, 0, 0, 1, 0, -1, -1, 0, 1, 1, 0, -1] : Fin 12 → ℤ) h := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p5 := pr 5
  have p8 := pr 8
  simp at p1 p2 p3 p5 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.u43]** Photon coefficients of `vertexRG`. -/
theorem qc_vertexR {f : Fin nf} (R : MomentumRouting (vertexRG f)) (h : Fin 12) :
    R.qCoeff h = ((![(1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (0, -1), (-1, 1), (0, 1),
    (-1, 0), (1, -1)] : Fin 12 → ℤ × ℤ) h).1 * R.qCoeff (0 : Fin 12) + ((![(1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (0, -1), (-1, 1), (0, 1),
    (-1, 0), (1, -1)] : Fin 12 → ℤ × ℤ) h).2 *
      R.qCoeff (9 : Fin 12) + (![0, 0, 1, 0, -1, 0, 0, 1, -1, 0, -1, 1] : Fin 12 → ℤ) h := by
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p1 := pr 1
  have p2 := pr 2
  have p4 := pr 4
  have p5 := pr 5
  have p8 := pr 8
  simp at p1 p2 p4 p5 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.u45]** Routing table of `vertexRG`. -/
theorem route_vertexR {f : Fin nf} (R : MomentumRouting (vertexRG f)) :
    RealRoute f R 9 ![(1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (0, -1), (-1, 1), (0, 1),
    (-1, 0), (1, -1)] := by
  refine ⟨by decide, fun h j => ?_⟩
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p4 := pr 4
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p4 p5 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.u46]** `vertexRG` is the representative `outer false false`, hence a DIS graph. -/
theorem vertexRG_isDIS (f : Fin nf) : (vertexRG f).IsDIS := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) false =
      ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] := by
    funext h; fin_cases h <;> rfl
  have e : (OrderTwoShape.outer false false).graph f f false = vertexRG f :=
    congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]
          pair_invol := by decide
          field := F }
      side := ![true, true, false, false, false] } : CutGraph nf)) hF
  have h := ((Set.Finite.mem_toFinset _).1
    ((OrderTwoShape.outer false false).graph_mem_disGraphs f f false)).1
  rw [e] at h
  exact h

/-- **[P4.h13.u41]** Chain data of `vertexG`. -/
theorem chain_vertex (f : Fin nf) : LoopChain f ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide) true 6 2 9 4 where
  p8 := rfl
  p11 := rfl
  p4 := rfl
  off := by decide
  oc k hpdf R := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  acyc h := by
    fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
      List.finRange_succ, List.filter]
  fix := by decide
  sym σ h := by
    unfold pairColorFactor
    fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  word k R H hH η d c := by
    set t := Term.base k R
    have hins : ∀ h, t.ins h = 1 := fun _ => rfl
    have hres : ∀ h, t.res h = none := fun _ => rfl
    have hL := lead_chain5 t H η (8 : Fin 12) c
      (lead_target t hins H η (ho := (0 : Fin 12)) rfl)
      (lead_prop t hins hres hH η (ho := (6 : Fin 12)) rfl rfl)
      (lead_prop t hins hres hH η (ho := (2 : Fin 12)) rfl rfl)
      (lead_cut t hins hres hH η (ho := (9 : Fin 12)) rfl rfl rfl)
      (lead_target t hins H η (ho := (4 : Fin 12)) rfl)
      (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
    refine ⟨_, [.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8],
      Lead.congr_word hL (by rfl), fun m hm => ?_⟩
    have e1 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (setLab m) =
        [.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] := by simp [setLab]
    have e2 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] := by simp [photonSub, hm]
    have e3 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] := by simp [photonSub]
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [flatMatD_crossed H d _ _ _ _ hm.symm, flatMatD_crossed H d _ _ _ _ (by decide)]
    · exact label_left H d _ _ _ _ _ _ m

/-- **[P4.h13.u41]** Chain data of `vertexRG`. -/
theorem chain_vertexR (f : Fin nf) : LoopChain f ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide) false 2 9 4 6 where
  p8 := rfl
  p11 := rfl
  p4 := rfl
  off := by decide
  oc k hpdf R := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  acyc h := by
    fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
      List.finRange_succ, List.filter]
  fix := by decide
  sym σ h := by
    unfold pairColorFactor
    fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  word k R H hH η d c := by
    set t := Term.base k R
    have hins : ∀ h, t.ins h = 1 := fun _ => rfl
    have hres : ∀ h, t.res h = none := fun _ => rfl
    have hL := lead_chain5 t H η (8 : Fin 12) c
      (lead_target t hins H η (ho := (0 : Fin 12)) rfl)
      (lead_cut t hins hres hH η (ho := (2 : Fin 12)) rfl rfl rfl)
      (lead_prop t hins hres hH η (ho := (9 : Fin 12)) rfl rfl)
      (lead_prop t hins hres hH η (ho := (4 : Fin 12)) rfl rfl)
      (lead_target t hins H η (ho := (6 : Fin 12)) rfl)
      (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    refine ⟨_, [.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12],
      Lead.congr_word hL (by rfl), fun m hm => ?_⟩
    have e1 : ([.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (setLab m) =
        [.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] := by simp [setLab]
    have e2 : ([.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1))] := by simp [photonSub, hm]
    have e3 : ([.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1))] := by simp [photonSub]
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [flatMatD_crossed H d _ _ _ _ hm, flatMatD_crossed H d _ _ _ _ (by decide)]
    · exact label_right H d _ _ _ _ _ _ m

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.u42]** Loop data of `vertexG`. -/
theorem data_vertex (f : Fin nf) : VertexData f ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide) true 2 6
    ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
    (0, -1), (-1, 1)] ![0, 0, 0, 1, 0, -1, -1, 0, 1, 1, 0, -1] where
  dis := vertexG_isDIS f
  s0 := rfl
  s1 := rfl
  route R := route_vertex R
  qc R := qc_vertex R
  br := by decide
  te := by decide
  tu := by decide
  cut := ⟨9, by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]⟩
  ins R := insertions_of_loop (route_vertex R)
    (by intro u; fin_cases u <;> simp [Canon.isCut]) ⟨rfl, rfl⟩
    (by intro u; fin_cases u <;> simp [Canon.isCut])
  num kin hpdf hG R H hH η ε Q X m ρ l hq l1 l2 l3 hp he := by
    have hv := vertexKin_of (Q := Q) l l1 l2 l3
    rw [← hq] at hv
    have hlin := lineMomentum_lin (route_vertex R) (qc_vertex R) kin.q
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    have hn := numerator_vertex f kin hpdf hG R H hH η ε hv
      (by rw [hpm, hlin, hp, he]; exact lc_l _ _ _) (by rw [hpm, hlin, hp, he]; exact lc_r _ _ _)
      (by rw [hpm, he]) (by rw [hpm, hlin, hp, he]; exact lc_nine _ _ _)
    exact hn.trans (numerator_eq_vertexMinus Q X m ρ η ε _ _)

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.u42]** Loop data of `vertexRG`. -/
theorem data_vertexR (f : Fin nf) : VertexData f ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide) false 9 4
    ![(1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (0, -1), (-1, 1), (0, 1),
    (-1, 0), (1, -1)] ![0, 0, 1, 0, -1, 0, 0, 1, -1, 0, -1, 1] where
  dis := vertexRG_isDIS f
  s0 := rfl
  s1 := rfl
  route R := route_vertexR R
  qc R := qc_vertexR R
  br := by decide
  te := by decide
  tu := by decide
  cut := ⟨2, by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]⟩
  ins R := insertions_of_loop (route_vertexR R)
    (by intro u; fin_cases u <;> simp [Canon.isCut]) ⟨rfl, rfl⟩
    (by intro u; fin_cases u <;> simp [Canon.isCut])
  num kin hpdf hG R H hH η ε Q X m ρ l hq l1 l2 l3 hp he := by
    have hv := vertexKin_of (Q := Q) l l1 l2 l3
    rw [← hq] at hv
    have hlin := lineMomentum_lin (route_vertexR R) (qc_vertexR R) kin.q
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    have h8 : lineMomentum R kin.q (8 : Fin 12) H.loops = lcZsmul (-1) l := by
      rw [hlin, hp, he]; exact lc_neg _ _ _
    have hn := numerator_vertexR f kin hpdf hG R H hH η ε hv
      (by rw [hpm, h8, dot_neg_neg]; exact hv.ll) (by rw [hpm, hlin, hp, he]; exact lc_r _ _ _)
      (by rw [hpm, he]) (by rw [hpm, hlin, hp, he]; exact lc_nine _ _ _)
    exact hn.trans (numerator_eq_vertexMR Q X m ρ η ε _ _)

/-- **[P4.h13.u49]** A labelling is a relabelled graph. -/
theorem exists_relabel_of_mem {Γ₀ Γ : CutGraph nf} (h : Γ ∈ labellings Γ₀) : ∃ σV σH, Γ = Γ₀.relabel σV σH := by
  classical
  obtain ⟨⟨σV, σH⟩, -, h⟩ := Finset.mem_image.mp h
  exact ⟨σV, σH, h.symm⟩

-- the kernel-size set of labellings of a concrete graph must not be unfolded by `whnf`
attribute [local irreducible] CtGraphs.labellings

set_option maxRecDepth 16384 in
/-- **[P4.h13.u47.all]** Every labelling of the two vertex graphs has the value `e_f² F_V/(5! 12!)`. -/
theorem disOneLoop_vertex_relabel_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (hG : th.gaugeParam = 1) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ labellings (vertexG f) ∨ Γ ∈ labellings (vertexRG f)) :
    disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε =
      partonicTreeDelta Γ
        (bornWeight sf * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
  rcases hΓ with hΓ | hΓ <;> obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  · exact (data_vertex f).disOneLoop_relabel_all sf th ct hG (chain_vertex f) σV σH μ hQ h0 h1
  · exact (data_vertexR f).disOneLoop_relabel_all sf th ct hG (chain_vertexR f) σV σH μ hQ h0 h1

/-- **[P4.h13.u47]** Every labelling of the two vertex graphs has the value `e_f² F_V/(5! 12!)`. -/
theorem disOneLoop_vertex_relabel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (hG : th.gaugeParam = 1) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ labellings (vertexG f) ∨ Γ ∈ labellings (vertexRG f)) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      partonicTreeDelta Γ
        ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_vertex_relabel_all .F2 th ct f hG μ hQ h0 h1 hΓ

/-- **[P4.h13.u48]** Bijections as in [R.15a.3.p2h.h14] give a relabelling. -/
theorem exists_relabel_of_bijective {Γ₀ Γ : CutGraph nf}
    (V : Fin Γ₀.g.nV → Fin Γ.g.nV) (H : Fin Γ₀.g.nH → Fin Γ.g.nH)
    (hV : Function.Bijective V) (hH : Function.Bijective H)
    (hvtx : ∀ h, Γ.g.vtx (H h) = V (Γ₀.g.vtx h)) (hkind : ∀ v, Γ.g.kind (V v) = Γ₀.g.kind v)
    (hpair : ∀ h, Γ.g.pair (H h) = H (Γ₀.g.pair h)) (hfield : ∀ h, Γ.g.field (H h) = Γ₀.g.field h)
    (hside : ∀ v, Γ.side (V v) = Γ₀.side v) : ∃ σV σH, Γ = Γ₀.relabel σV σH :=
  exists_relabel_of_mem (mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield hside)

/-- **[P4.h13.u48]** The half-edge maps to [GE.25] and its conjugate are bijective. -/
theorem bij_vertexCorr : Function.Bijective (![0, 2, 1, 3, 4] : Fin 5 → Fin 5) ∧
    Function.Bijective (![2, 4, 5, 6, 3, 7, 0, 1, 10, 8, 9, 11] : Fin 12 → Fin 12) ∧
    Function.Bijective (![4, 2, 7, 3, 6, 5, 1, 0, 10, 9, 8, 11] : Fin 12 → Fin 12) :=
  ⟨Finite.injective_iff_bijective.1 (by decide), Finite.injective_iff_bijective.1 (by decide +kernel),
    Finite.injective_iff_bijective.1 (by decide +kernel)⟩

/-- **[P4.h13.u48]** `vertexCorrLeft` [GE.25] is a labelling of `vertexG`. -/
theorem vertexCorrLeft_relabel (f : Fin nf) : ∃ σV σH, vertexCorrLeft f = (vertexG f).relabel σV σH := by
  exact exists_relabel_of_bijective (Γ₀ := vertexG f) (Γ := vertexCorrLeft f) (id : Fin 5 → Fin 5)
    (![2, 4, 5, 6, 3, 7, 0, 1, 10, 8, 9, 11] : Fin 12 → Fin 12) Function.bijective_id bij_vertexCorr.2.1
    (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])

/-- **[P4.h13.u48]** The conjugate of `vertexCorrLeft` is a labelling of `vertexRG`. -/
theorem vertexCorrRight_relabel (f : Fin nf) :
    ∃ σV σH, (⟨{ (vertexCorrLeft f).g with field := fun h => ((vertexCorrLeft f).g.field h).dual },
      fun v => v == 0 || !(vertexCorrLeft f).side v⟩ : CutGraph nf) = (vertexRG f).relabel σV σH := by
  exact exists_relabel_of_bijective (Γ₀ := vertexRG f) (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)
    (![4, 2, 7, 3, 6, 5, 1, 0, 10, 9, 8, 11] : Fin 12 → Fin 12) bij_vertexCorr.1 bij_vertexCorr.2.2
    (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
    (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])

/-- **[P4.h13.u50]** The value of `vertexCorrLeft` [GE.25] and of its conjugate, as used in [G.37.V6.check]. -/
theorem disOneLoop_vertexCorr (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (hG : th.gaugeParam = 1) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    {Γ : CutGraph th.nf} (hΓ : Γ = vertexCorrLeft f ∨
      Γ = ⟨{ (vertexCorrLeft f).g with field := fun h => ((vertexCorrLeft f).g.field h).dual },
        fun v => v == 0 || !(vertexCorrLeft f).side v⟩) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      partonicTreeDelta Γ
        ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
  rcases hΓ with h | h
  · obtain ⟨σV, σH, h'⟩ := vertexCorrLeft_relabel f
    rw [h, h']
    exact (data_vertex f).disOneLoop_relabel th ct hG (chain_vertex f) σV σH μ hQ h0 h1
  · obtain ⟨σV, σH, h'⟩ := vertexCorrRight_relabel f
    rw [h, h']
    exact (data_vertexR f).disOneLoop_relabel th ct hG (chain_vertexR f) σV σH μ hQ h0 h1

end DISFact.HardKernelReal
