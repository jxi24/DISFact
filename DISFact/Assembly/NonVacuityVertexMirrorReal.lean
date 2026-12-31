import DISFact.Assembly.NonVacuityVertexMirrorTrace
import DISFact.Assembly.NonVacuityVertexMirrorEval
import DISFact.Assembly.NonVacuityVertexRealForm

/-!
# [P5.V.1.X8.6] The exact real cut of the second vertex order is the conjugate of that of the first

Pre-integrand of `outerRightG` for every routing of its class, the two-cut form on every labelling, and
`evalD(outerRightG) ε = conj (evalD(outerLeftG) (conj ε))` for every `ε`, if the target density is real.
-/

namespace DISFact.NonVac

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal
open scoped ComplexConjugate

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X8.6c]** The pre-integrand of `outerRightG` as a function of the target leg `kk`, the cut quark `c` and the gluon `l`:
as [P5.V.1.X7.d2], with `K' = c + l` left of the cut and `r = kk - l` right of it. -/
noncomputable def realPreR (K : Kin nf) (f : Fin nf) (ε : ℂ) (η ρ : ℝ) (kk c l : LC) : ℂ :=
  let r : LC := ⟨kk.plus - l.plus, kk.minus - l.minus, kk.perp - l.perp⟩
  let K' : LC := ⟨c.plus + l.plus, c.minus + l.minus, c.perp + l.perp⟩
  virtC (K.charge f) / realDen (LC.dot K' K') (LC.dot r r - ρ ^ 2) η * virtNum K ε (LC.dot r c - ρ ^ 2) K' r c *
    K.T.treeQuarkDensity f kk

/-- **[P5.V.1.X8.6c]** It is the conjugate of [P5.V.1.X7.d2] at `conj ε`, for a real target density. -/
theorem realPreR_eq (K : Kin nf) (hden : ∀ m, conj (K.T.treeQuarkDensity f m) = K.T.treeQuarkDensity f m) (ε : ℂ) (η ρ : ℝ)
    (kk c l : LC) : realPreR K f ε η ρ kk c l = conj (realPre K f (conj ε) η ρ kk c l) := by
  have hF : ∀ x : ℝ, conj (Model.SM.feynmanDenom false (x : ℂ) η) = Model.SM.feynmanDenom true (x : ℂ) η := fun x => by
    rw [← conj_feynmanDenom, conj_conj]
  unfold realPreR realPre
  simp only [map_mul, map_div₀, virtC_conj, virtNum_conj, hden]
  unfold realDen
  rw [map_mul, conj_feynmanDenom, hF, mul_comm (Model.SM.feynmanDenom true _ _)]

/-- **[P5.V.1.X8.6a]** The target legs of the exact term. -/
theorem leg_real_right {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (outerRightG f))) (L : FullLoop (outerRightG f)) :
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
/-- **[P5.V.1.X8.6b]** The pre-integrand of the exact real vertex cut in terms of the matrices of the hard line. -/
theorem preIntegrandD_real_right {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (outerRightG f))) (H : HardSplit (outerRightG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • hardMat (exactT K R l) H η d [0, 2, 9, 4, 6] .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • hardMat (exactT K R l) H η d [0, 2, 9, 4, 6] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  refine preIntegrandD_exact (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) (by rfl) (by rfl)
    (exactT K R l) (factorTerm_exactT K R l) hT hpdf rfl (fun _ => rfl) H η d
    (h1 := 2) (h2 := 9) (h3 := 4) ?_ ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl (fun _ => rfl))
    (colourSum_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) f _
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (leg_real_right h K l H.loops).1 (leg_real_right h K l H.loops).2
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.6d] The pre-integrand of the exact cut `outerRightG`**, representative labelling, at `ε ≠ 0`: `K'` on the uncut
line left of the cut, `s` on the cut quark, `r` on the uncut line right of the cut. -/
theorem real_pre_right {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (u : List (UVSub (outerRightG f))) (L : FullLoop (outerRightG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {r s K' : LC} (hr : lineMomentum R K.q (4 : Fin 12) L = r)
    (hs : lineMomentum R K.q (9 : Fin 12) L = s) (hK : lineMomentum R K.q (2 : Fin 12) L = K') :
    preIntegrandD (exactT K R u) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      virtC (K.charge f) / realDen (LC.dot K' K') (LC.dot r r - ρ ^ 2) η * virtNum K ε (LC.dot r s - ρ ^ 2) K' r s *
        K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  obtain ⟨⟨-, a2, -⟩, ⟨-, a9, -⟩, ⟨-, a4, -⟩⟩ := lines_outerRight h
  set H : HardSplit (outerRightG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R u).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R u) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have hσ : (R.loopCoeff (4 : Fin 12) j : ℂ) * (R.loopCoeff (4 : Fin 12) j : ℂ) = 1 := by
    rw [a4]
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  obtain ⟨T1, T2⟩ := trace_real_right (exactT K R u) (fun _ => rfl) (fun _ => rfl) H rfl η hε
    (rr := LC.dot r r - ρ ^ 2) (kk := LC.dot K' K') (rs := LC.dot r s - ρ ^ 2) hσ
    ((hprop 4).trans hr) ((hprop 9).trans hs) ((hprop 2).trans hK) (hlc 4) ((hlc 9).trans (by rw [a9, a4]))
    ((hlc 2).trans (by rw [a2]; simp)) (by rw [hH]; ring) rfl (by rw [hH]; ring) (P := K.projectorP) rfl
  refine (preIntegrandD_real_right h K hpdf hT u H η (4 - 2 * ε)).trans ?_
  refine (real_pre_algebra _ _ _ T1 T2).trans ?_
  unfold virtC virtNum
  rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X8.6e] The exact real vertex cut has the form [P5.V.1.L5.d1]**: representative labelling, UV entries free. -/
theorem cutForm_right {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (outerRightG f))) :
    CutForm (exactT K R l) k j (9 : Fin 12) (11 : Fin 12) (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff (11 : Fin 12) j)
      K.q.plus K.q.minus (realPreR K f) := by
  obtain ⟨⟨w1, w2, w3⟩, ⟨v1, v2, v3⟩, ⟨u1, u2, u3⟩⟩ := lines_outerRight h
  have hc : cutReps (Γ := outerRightG f) = [(9 : Fin 12), (11 : Fin 12)] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  have b2 : R.loopCoeff (9 : Fin 12) j = -R.loopCoeff (11 : Fin 12) j := by rw [v2, one_mul]
  have b3 : R.qCoeff (9 : Fin 12) = 1 - R.qCoeff (11 : Fin 12) := by rw [v3, one_mul]
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (exactT K R l) h.ne h.all (.inl hc) h.gk h.gj
    (by rw [show (exactT K R l).route.loopCoeff (9 : Fin 12) k = _ from v1]; exact h.pk)
    (HardKernelReal.eikCoord_false R LoopRoute.field_ne) h.cg h.cq
  have hq2 : (exactT K R l).kin.q = ⟨K.q.plus, K.q.minus, 0⟩ := by
    change K.q = _
    rw [LC.mk.injEq]
    exact ⟨rfl, rfl, Kin.q_perp K⟩
  refine
    { ne := h.ne, all := h.all, loops := by simp [FGraph.loops], nqg := (by decide : (9 : Fin 12) ≠ 11), reps := ?_, solve := s2, len := s1
      det := s3, ha := h.pk, hs := h.gj, qk := v1, qj := b2, qq := b3, gk := h.gk, gj := rfl, hard := rfl
      exact := factorTerm_exactT K R l, pdf := hpdf, pct := rfl, ons := (insertions_outerRight f R _ rfl).2, shape := h.shape
      q := hq2, lsub := fun _ => rfl, lines := ?_, pre := ?_ }
  · intro e; rw [hc]; simp
  · have Fj := flow_loop f R j
    have Fk := flow_loop f R k
    have Fq := flow_q f R
    have z0 := h.pj
    have gk := h.gk
    have j0 := Fj.pair 0
    have j2 := Fj.pair 2
    have j9 := Fj.pair 9
    have k9 := Fk.pair 9
    have q9 := Fq.pair 9
    have j1 := Fj.pair 1
    have j4 := Fj.pair 4
    have k4 := Fk.pair 4
    have q4 := Fq.pair 4
    have j8 := Fj.pair 8
    have k8 := Fk.pair 8
    have q8 := Fq.pair 8
    have z1 := h.one j
    simp at j0 j1 j2 j9 k9 q9 j4 k4 q4 j8 k8 q8
    intro e he
    change Fin 12 at e
    change R.loopCoeff e j ≠ 0 at he
    change ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff e k = 0 ∧ R.loopCoeff e j = u * R.loopCoeff (11 : Fin 12) j ∧
      R.qCoeff e = u * R.qCoeff (11 : Fin 12)) ∨ (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧
        R.loopCoeff e j = -(u * R.loopCoeff (11 : Fin 12) j) ∧ R.qCoeff e = u * (1 - R.qCoeff (11 : Fin 12))) ∨
          (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff e j = -(u * R.loopCoeff (11 : Fin 12) j) ∧
            R.qCoeff e = -(u * R.qCoeff (11 : Fin 12))))
    have hcase : e = 9 ∨ e = 5 ∨ e = 11 ∨ e = 8 ∨ e = 4 ∨ e = 7 := by
      fin_cases e <;> first | decide | (exfalso; apply he; simp; omega)
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, .inl rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨1, .inl rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨-1, .inr rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨1, .inl rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
  · intro L ρ η ε hε _
    have hr : lineMomentum R K.q (4 : Fin 12) L =
        ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus - (lineMomentum R K.q (11 : Fin 12) L).plus,
          R.loopCoeff (0 : Fin 12) k * (L k).minus - (lineMomentum R K.q (11 : Fin 12) L).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp - (lineMomentum R K.q (11 : Fin 12) L).perp⟩ := by
      rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, u1, u2, u3, h.gk, LC.mk.injEq]
      refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
      push_cast
      simp only [one_mul, neg_smul, zero_smul, zero_sub, zero_add]; abel
    have hK' : lineMomentum R K.q (2 : Fin 12) L =
        ⟨(lineMomentum R K.q (9 : Fin 12) L).plus + (lineMomentum R K.q (11 : Fin 12) L).plus,
          (lineMomentum R K.q (9 : Fin 12) L).minus + (lineMomentum R K.q (11 : Fin 12) L).minus,
          (lineMomentum R K.q (9 : Fin 12) L).perp + (lineMomentum R K.q (11 : Fin 12) L).perp⟩ := by
      rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all,
        v1, v2, v3, w1, w2, w3, h.gk, LC.mk.injEq]
      refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
      push_cast
      simp only [one_mul, zero_mul, neg_smul, zero_smul, neg_zero, sub_zero, one_smul, zero_add, add_zero, sub_smul]; abel
    exact real_pre_right h K hpdf hT l L ρ η hε hr rfl hK'

variable {th : QCDTheory}

/-- **[P5.V.1.X8.6] The exact real cut `outerRightG` on every labelling:** its expression [GE.19] is one term `t` with coefficient `1`, and
`t` has the form [P5.V.1.L5.d1]. The last three facts give the coefficients of an uncut line that carries `k - l`. -/
theorem exists_cutForm_right {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ) (σV : Equiv.Perm (Fin (outerRightG f).g.nV))
    (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    ∃ (t : Term ((outerRightG f).relabel σV σH)) (k j : Fin (outerRightG f).g.loops) (a s : ℤ),
      disExpr th ct T ((outerRightG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      CutForm (Γ := (outerRightG f).relabel σV σH) t k j (σH (9 : Fin 12)) (σH (11 : Fin 12)) a s
        (disKin th ct T i x Q μ).q.plus (disKin th ct T i x Q μ).q.minus (realPreR (disKin th ct T i x Q μ) f) ∧
      t.route.loopCoeff (σH (4 : Fin 12)) k = a ∧ t.route.loopCoeff (σH (4 : Fin 12)) j = -s ∧
      t.route.qCoeff (σH (4 : Fin 12)) = -t.route.qCoeff (σH (11 : Fin 12)) := by
  have hsum : ∑ v, qSource (outerRightG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (outerRightG f)) rfl
  have hD : (outerRightG f).IsDIS := (isDIS_real f).2.2.1
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_outerRight σV σH hR'
  set K := disKin th ct T i x Q μ with hK
  let t : Term ((outerRightG f).relabel σV σH) := { Term.base K R' with uvSub := uvSubsOf R' }
  have F := cutForm_right hL K rfl hT (t.uvSub.map UVSub.unrelabel)
  have hc : PairListClass (Γ := outerRightG f) (0 : Fin 5) (8 : Fin 12) t.unrelabel :=
    PairListClass.base (Γ := outerRightG f) (0 : Fin 5) (8 : Fin 12) K R'.unrelabel (t.uvSub.map UVSub.unrelabel)
  have G := CutForm.of_unrelabel (t := t) F (HardKernelReal.eikCoord_false _ LoopRoute.field_ne) hL.cg hL.cq
    (by simp [t, Term.factorTerm, Term.base]) rfl (fun _ => rfl) fun L lsq η d =>
      hc.preIntegrandD (outerRightG_oneGluonChain f) rfl ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨-, -, ⟨a6, a5, a7⟩⟩ := lines_outerRight hL
  refine ⟨t, k, j, _, _, disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, G, ?_, ?_, ?_⟩
  · rw [ctCoeff_relabel (outerRightG f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · exact a6
  · exact a5.trans (by rw [one_mul])
  · exact a7.trans (by rw [one_mul, zero_sub]; rfl)

/-- **[P5.V.1.X8.6g]** An expression that is one term with coefficient `1`, kinematics `K` and a profile. -/
def HasProfile {Γ : CutGraph nf} (E : GraphExpr Γ) (K : Kin nf) (B : LF.Momentum → Finset ℝ) (Φ : ℂ → ℝ → LF.Momentum → ℝ → ℂ) : Prop :=
  ∃ (t : Term Γ) (k j : Fin Γ.g.loops) (a s : ℤ) (c : ℝ), E = Finsupp.single t 1 ∧ t.kin = K ∧ (∀ ε, ctCoeff t ε = 1) ∧
    LoopProfile t k j a s c B Φ

/-- **[P5.V.1.X8.6g]** Conjugate profiles give conjugate values of the expressions. -/
theorem HasProfile.evalD_conj {Γ Γ' : CutGraph nf} {E : GraphExpr Γ} {E' : GraphExpr Γ'} {K : Kin nf} {B : LF.Momentum → Finset ℝ}
    {Φ Φ' : ℂ → ℝ → LF.Momentum → ℝ → ℂ} (h : HasProfile E K B Φ) (h' : HasProfile E' K B Φ') (hμ : 0 < K.μ)
    (hΦ : ∀ ε η p y, Φ' ε η p y = conj (Φ (conj ε) η p y)) {n : ℕ}
    (hn : ∀ ε, FR.couplingFactor K.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) = FR.couplingFactor K.μ ε n)
    (hn' : ∀ ε, FR.couplingFactor K.μ ε (Γ'.g.gPower - 2 * ctOrderSum (Γ := Γ')) = FR.couplingFactor K.μ ε n) (ε : ℂ) :
    evalD radialDimReg E' ε = conj (evalD radialDimReg E (conj ε)) := by
  obtain ⟨t, k, j, a, s, c, h1, h2, h3, P⟩ := h
  obtain ⟨t', k', j', a', s', c', h1', h2', h3', P'⟩ := h'
  rw [h1, h1', evalD_single, evalD_single, one_smul, one_smul]
  exact termEvalD_conj_of_profile P P' hΦ h3 h3' (by rw [h2]; exact hμ) (by rw [h2, h2']) (fun z => by rw [h2, hn, hn']) ε

/-- **[P5.V.1.X8.6h]** The profile of `outerLeftG`. -/
theorem hasProfile_outerLeft {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : GammaTarget T f)
    (i : StructFn) (x Q μ : ℝ) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    let K := disKin th ct T i x Q μ
    HasProfile (disExpr th ct T ((outerLeftG f).relabel σV σH) i x Q μ) K (fun p => {0, p.1 + K.q.plus, p.1})
      (cutProf K.q.plus K.q.minus (realPre K f)) := by
  obtain ⟨t, k, j, a, s, h1, h2, h3, F, r1, r2, r3⟩ := exists_cutForm_real ct T hT i x Q μ σV σH
  exact ⟨t, k, j, a, s, _, h1, h2, h3, CutForm.profile (Γ := (outerLeftG f).relabel σV σH) F r1 r2 r3⟩

/-- **[P5.V.1.X8.6h]** The profile of `outerRightG`. -/
theorem hasProfile_outerRight {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : GammaTarget T f)
    (i : StructFn) (x Q μ : ℝ) (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    let K := disKin th ct T i x Q μ
    HasProfile (disExpr th ct T ((outerRightG f).relabel σV σH) i x Q μ) K (fun p => {0, p.1 + K.q.plus, p.1})
      (cutProf K.q.plus K.q.minus (realPreR K f)) := by
  obtain ⟨t, k, j, a, s, h1, h2, h3, F, r1, r2, r3⟩ := exists_cutForm_right ct T hT i x Q μ σV σH
  exact ⟨t, k, j, a, s, _, h1, h2, h3, CutForm.profile (Γ := (outerRightG f).relabel σV σH) F r1 r2 r3⟩

/-- **[P5.V.1.X8.6i]** The power of the coupling. -/
theorem coupling_outerLeft (f : Fin nf) (μ : ℝ) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH))
    (ε : ℂ) : FR.couplingFactor μ ε (((outerLeftG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (outerLeftG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
  rw [couplingFactor_relabel]; rfl

/-- **[P5.V.1.X8.6i]** -/
theorem coupling_outerRight (f : Fin nf) (μ : ℝ) (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH))
    (ε : ℂ) : FR.couplingFactor μ ε (((outerRightG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (outerRightG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
  rw [couplingFactor_relabel]; rfl

/-- **[P5.V.1.X8.6f] The exact real cuts of the two orders are conjugate**, on any two labellings, at every `ε`. -/
theorem evalD_outerRight_eq {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : GammaTarget T f)
    (hden : ∀ m, conj (T.treeQuarkDensity f m) = T.treeQuarkDensity f m) (i : StructFn) (x Q : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (σV τV : Equiv.Perm (Fin 5)) (σH τH : Equiv.Perm (Fin 12)) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T ((outerRightG f).relabel σV σH) i x Q μ) ε =
      conj (evalD radialDimReg (disExpr th ct T ((outerLeftG f).relabel τV τH) i x Q μ) (conj ε)) :=
  (hasProfile_outerLeft ct T hT i x Q μ τV τH).evalD_conj (hasProfile_outerRight ct T hT i x Q μ σV σH) hμ
    (cutProf_conj fun ε η ρ kk c l => realPreR_eq (f := f) (disKin th ct T i x Q μ) hden ε η ρ kk c l)
    (coupling_outerLeft f μ τV τH) (coupling_outerRight f μ σV σH) ε

end DISFact.NonVac
