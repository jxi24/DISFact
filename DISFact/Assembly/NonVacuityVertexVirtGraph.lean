import DISFact.Assembly.NonVacuityVertexVirtForm

/-!
# [P5.V.1.X5] The exact virtual vertex cut has the exact form on every labelling
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X5.h15]** The cut lines of `vertexG`. -/
theorem cutReps_vertexG : cutReps (Γ := vertexG f) = [(9 : Fin 12)] := by
  simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]

/-- **[P5.V.1.X5.h16]** The coefficients of the lines of `vertexG` on the class of routings. -/
theorem virt_lines {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) :
    (∀ i, R.loopCoeff (9 : Fin 12) i = R.loopCoeff (0 : Fin 12) i) ∧ R.qCoeff (9 : Fin 12) = 1 ∧
      (∀ i, R.loopCoeff (2 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i) ∧
      (∀ i, R.loopCoeff (6 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i) ∧
      R.qCoeff (2 : Fin 12) = 1 - R.qCoeff (8 : Fin 12) ∧ R.qCoeff (6 : Fin 12) = -R.qCoeff (8 : Fin 12) := by
  have F : ∀ i, R.loopCoeff (9 : Fin 12) i = R.loopCoeff (0 : Fin 12) i ∧
      R.loopCoeff (2 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i ∧
      R.loopCoeff (6 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i := fun i => by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R i
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p5 := pr 5
    have p8 := pr 8
    simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4 ⊢
    omega
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have q0 := h.q0
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4 q0
  exact ⟨fun i => (F i).1, by omega, fun i => (F i).2.1, fun i => (F i).2.2, by omega, by omega⟩

/-- **[P5.V.1.X5.h17]** The loop of the gluon does not meet the target. -/
theorem tgtLoop_virt {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (t : Term (vertexG f)) (ht : t.route = R) : tgtLoop t j = false := by
  unfold tgtLoop
  rw [List.any_eq_false]
  intro e _
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not]
  intro he
  rw [ht]
  rcases (kind_target (f := f) (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (hp := by decide) (sx := true) (sy := true) e).1 he with rfl | rfl
  · exact h.pj
  · rw [h.one, h.pj]; rfl

/-- **[P5.V.1.X5.e7] The pre-integrand [P5.V.1.X5.b] in the loop momentum of the gluon.** -/
theorem virt_pre_form {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (hT : GammaTarget K.T f) (u : List (UVSub (vertexG f))) (L : FullLoop (vertexG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    let a : ℤ := R.loopCoeff (0 : Fin 12) k
    let l := lineMomentum R K.q (8 : Fin 12) L
    let k' := lineMomentum R K.q (9 : Fin 12) L
    let k₀ : LC := ⟨a * (L k).plus, a * (L k).minus, (a : ℝ) • (L k).perp⟩
    preIntegrandD (exactT K R u) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      I * virtC (K.charge f) / virtDen (LC.dot l l - ρ ^ 2) (LC.dot (lcSub k₀ l) (lcSub k₀ l) - ρ ^ 2)
        (LC.dot (lcSub k' l) (lcSub k' l) - ρ ^ 2) η * virtNumL K ε ρ k₀ k' l * K.T.treeQuarkDensity f k₀ := by
  intro a l k' k₀
  obtain ⟨-, q9, c2, c6, q2, q6⟩ := virt_lines h
  obtain ⟨c9, -⟩ := virt_lines h
  have hr : lineMomentum R K.q (6 : Fin 12) L = lcSub k₀ l := by
    simp only [l, k₀, a, lcSub]
    rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, c6, c6, q6, h.pj, h.gk, Kin.q_perp]
    simp only [LC.mk.injEq]
    push_cast
    exact ⟨by ring, by ring, by module⟩
  have hs : lineMomentum R K.q (2 : Fin 12) L = lcSub k' l := by
    simp only [l, k', lcSub]
    rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, c2, c2, c9,
      c9, q2, q9, h.pj, h.gk, Kin.q_perp]
    simp only [LC.mk.injEq]
    push_cast
    exact ⟨by ring, by ring, by module⟩
  exact virt_pre h K hpdf hG hT u L ρ η hε rfl hr hs rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X5.h18]** One gluon line on one open chain [R.15a.3.p2.v59w]: the virtual vertex. -/
theorem vertexG_oneGluonChain (f : Fin nf) :
    OneGluonChain (vertexG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 6, 2, 9, 4] where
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

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X5.f1] The exact virtual vertex cut on every labelling** has the form [P5.V.1.X5.d15]: its expression [GE.19]
is one term `t` with coefficient 1, with one hard loop `j` and no insertion. -/
theorem exists_virtForm {th : QCDTheory} {f : Fin th.nf} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH)) :
    ∃ (t : Term ((vertexG f).relabel σV σH)) (k j : Fin (vertexG f).g.loops) (a s : ℤ),
      disExpr th ct T ((vertexG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧ t.pdfCt = none ∧ onShellInsertion t = false ∧
      hardShape t.route = .one j (Pi.single j 1) ∧
      VirtForm (Γ := (vertexG f).relabel σV σH) t k j (σH (9 : Fin 12)) (σH (8 : Fin 12)) a s
        (disKin th ct T i x Q μ) (virtC (th.charge f)) (T.treeQuarkDensity f) := by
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
    disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, rfl,
    (onShellInsertion_unrelabel_term t).trans hons, (hardShape_unrelabel t.route).trans hL.shape, ?_⟩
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
        pre := fun L ρ η ε hε => ?_ }
    exact (hpre L _ η _).trans (virt_pre_form hL K rfl hξ hT (t.uvSub.map UVSub.unrelabel) L ρ η hε)

end DISFact.NonVac
