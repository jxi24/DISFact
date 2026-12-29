import DISFact.Assembly.NonVacuityLadderCut
import DISFact.Assembly.NonVacuityLadderExact
import DISFact.Assembly.OrderTwoLadderNestClass

/-!
# [P5.V.1.L5] The exact ladder cut has the two-cut form [P5.V.1.L5.d1], on every labelling
-/

namespace DISFact.NonVac

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.L5.d2]** The pre-integrand [P5.V.1.L2.b] of the exact ladder cut as a function of the target leg `kk`, the cut
quark `c` and the gluon `l`; the uncut lines carry `r = kk - l`. -/
noncomputable def ladPre (K : Kin nf) (f : Fin nf) (ε : ℂ) (η ρ : ℝ) (kk c l : LC) : ℂ :=
  let r : LC := ⟨kk.plus - l.plus, kk.minus - l.minus, kk.perp - l.perp⟩
  let X := LC.dot r r - ρ ^ 2
  let D := LC.dot r c - ρ ^ 2
  struckC (K.charge f) ε / ((X ^ 2 + η ^ 2 : ℝ) : ℂ) *
    ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) * (ladN1 X D r c : ℂ) +
      (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 * (ladN2 X D K.projectorP r c : ℂ)) * K.T.treeQuarkDensity f kk

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L5.c2] The exact ladder cut has the form [P5.V.1.L5.d1]**: representative labelling, UV entries free. -/
theorem cutForm_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (ladderG f))) :
    CutForm (exactT K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff (8 : Fin 12) j)
      K.q.plus K.q.minus (ladPre K f) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ladder_lines h
  have hc : cutReps (Γ := ladderG f) = [(2 : Fin 12), (8 : Fin 12)] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  have b1 : R.loopCoeff (2 : Fin 12) k = R.loopCoeff (0 : Fin 12) k := (a4 k).trans a6
  have b2 : R.loopCoeff (2 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := (a4 j).trans a5
  have b3 : R.qCoeff (2 : Fin 12) = 1 - R.qCoeff (8 : Fin 12) := by rw [a3, a7]; ring
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (exactT K R l) h.ne h.all (.inl hc) h.gk h.gj
    (by rw [show (exactT K R l).route.loopCoeff (2 : Fin 12) k = _ from b1]; exact h.pk)
    (HardKernelReal.eikCoord_false R LoopRoute.field_ne) h.cg h.cq
  have hq2 : (exactT K R l).kin.q = ⟨K.q.plus, K.q.minus, 0⟩ := by
    change K.q = _
    rw [LC.mk.injEq]
    exact ⟨rfl, rfl, Kin.q_perp K⟩
  refine
    { ne := h.ne, all := h.all, loops := by simp [FGraph.loops], nqg := (by decide : (2 : Fin 12) ≠ 8), reps := ?_, solve := s2, len := s1
      det := s3, ha := h.pk, hs := h.gj, qk := b1, qj := b2, qq := b3, gk := h.gk, gj := rfl, hard := rfl
      exact := factorTerm_exactT K R l, pdf := hpdf, pct := rfl, ons := (insertions_ladder f R _ rfl).2, shape := h.shape
      q := hq2, lsub := fun _ => rfl, lines := ?_, pre := ?_ }
  · intro e; rw [hc]; simp
  · have Fj := flow_loop f R j
    have Fk := flow_loop f R k
    have Fq := flow_q f R
    have z0 := h.pj
    have z1 := h.one j
    have gk := h.gk
    have j2 := Fj.pair 2
    have k2 := Fk.pair 2
    have q2 := Fq.pair 2
    have j4 := Fj.pair 4
    have k4 := Fk.pair 4
    have q4 := Fq.pair 4
    have j6 := Fj.pair 6
    have k6 := Fk.pair 6
    have q6 := Fq.pair 6
    have j8 := Fj.pair 8
    have k8 := Fk.pair 8
    have q8 := Fq.pair 8
    have j0 := Fj.pair 0
    have j1 := Fj.pair 1
    have c4 := a1 j
    have d4 := a1 k
    simp at j0 j1 j2 k2 q2 j4 k4 q4 j6 k6 q6 j8 k8 q8
    intro e he
    change Fin 12 at e
    change R.loopCoeff e j ≠ 0 at he
    change ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff e k = 0 ∧ R.loopCoeff e j = u * R.loopCoeff (8 : Fin 12) j ∧
      R.qCoeff e = u * R.qCoeff (8 : Fin 12)) ∨ (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧
        R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧ R.qCoeff e = u * (1 - R.qCoeff (8 : Fin 12))) ∨
          (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧
            R.qCoeff e = -(u * R.qCoeff (8 : Fin 12))))
    have hcase : e = 2 ∨ e = 5 ∨ e = 8 ∨ e = 11 ∨ e = 4 ∨ e = 10 ∨ e = 6 ∨ e = 3 := by
      fin_cases e <;> first | decide | (exfalso; apply he; simp; omega)
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, .inl rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨1, .inl rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨-1, .inr rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨1, .inl rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨1, .inl rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
  · intro L ρ η ε hε _
    have hr : lineMomentum R K.q (6 : Fin 12) L =
        ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus - (lineMomentum R K.q (8 : Fin 12) L).plus,
          R.loopCoeff (0 : Fin 12) k * (L k).minus - (lineMomentum R K.q (8 : Fin 12) L).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp - (lineMomentum R K.q (8 : Fin 12) L).perp⟩ := by
      rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, a5, a6, a7, h.gk, LC.mk.injEq]
      refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
      push_cast
      rw [neg_smul, neg_smul, zero_smul]; abel
    exact ladder_pre h K hpdf hT l L ρ η hε hr rfl rfl rfl

section Relabel

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P5.V.1.L5.c1]** The form [P5.V.1.L5.d1] of a term of a labelling, from that of its pull-back and the transport of
the pre-integrand. -/
theorem CutForm.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ}
    {qp qm : ℝ} {Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ} (F : CutForm t.unrelabel k j hq hg a s qp qm Pre)
    (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hex : t.factorTerm = t) (hct : t.pdfCt = none) (hls : ∀ h, t.lsub h = MomSub.id _)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d) :
    CutForm (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s qp qm Pre := by
  have hreps : ∀ e, e ∈ cutReps (Γ := Γ.relabel σV σH) ↔ e = σH hq ∨ e = σH hg := by
    intro e
    refine (cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)).mem_iff.trans ?_
    refine List.mem_map.trans ?_
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((F.reps u).1 hu).imp (congrArg σH) (congrArg σH)
    · rintro (rfl | rfl)
      · exact ⟨hq, (F.reps _).2 (.inl rfl), rfl⟩
      · exact ⟨hg, (F.reps _).2 (.inr rfl), rfl⟩
  have hnd : (cutReps (Γ := Γ.relabel σV σH)).Nodup := (List.nodup_finRange _).filter _
  have hne : σH hq ≠ σH hg := fun e => F.nqg (σH.injective e)
  have hco : ∀ i, σH (t.unrelabel.route.coord i) = t.route.coord i := fun i => σH.apply_symm_apply _
  have hpair : ∀ e, (Γ.relabel σV σH).g.pair (σH e) = σH (Γ.g.pair e) :=
    fun e => relabel_pair (Γ := Γ) (σV := σV) (σH := σH) e
  have hl : ∀ e, t.route.loopCoeff (σH e) = t.unrelabel.route.loopCoeff e := fun _ => rfl
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (Γ := Γ.relabel σV σH) t (k := k) (j := j) F.ne F.all (eq_pair_of_mem hnd hne hreps)
    F.gk (by rw [hl, F.gj]; exact F.hs) (by rw [hl, F.qk]; exact F.ha)
    (fun i => (eikCoord_unrelabel t.route i).trans (he i))
    (hcg.imp (fun e => (hco j).symm.trans (congrArg σH e))
      fun e => (hco j).symm.trans ((congrArg σH e).trans (hpair _).symm))
    (fun i => ⟨fun e => (hcq i).1 (σH.injective ((hco i).trans e)),
      fun e => (hcq i).2 (σH.injective ((hco i).trans (e.trans (hpair _))))⟩)
  refine
    { ne := F.ne, all := F.all, loops := F.loops, nqg := hne, reps := hreps, solve := s2, len := s1, det := s3
      ha := F.ha, hs := F.hs, qk := F.qk, qj := F.qj, qq := F.qq, gk := F.gk, gj := F.gj, hard := ?_, exact := hex
      pdf := F.pdf, pct := hct, ons := (onShellInsertion_unrelabel_term t).trans F.ons
      shape := (hardShape_unrelabel t.route).trans F.shape, q := F.q, lsub := hls, lines := fun e => ?_
      pre := fun L ρ η ε h1 h2 => (hpre _ _ _ _).trans (F.pre L ρ η ε h1 h2) }
  · exact F.hard
  · obtain ⟨e', rfl⟩ := σH.surjective e
    exact F.lines e'

end Relabel

variable {th : QCDTheory}

/-- **[P5.V.1.L5.c] The exact ladder cut on every labelling:** its expression [GE.19] is one term `t` with coefficient `1`, `t` has
the form [P5.V.1.L5.d1], and one uncut line carries `k - l`. -/
theorem exists_cutForm_ladder {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ) (σV : Equiv.Perm (Fin (ladderG f).g.nV))
    (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    ∃ (t : Term ((ladderG f).relabel σV σH)) (k j : Fin (ladderG f).g.loops) (a s : ℤ),
      disExpr th ct T ((ladderG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      CutForm (Γ := (ladderG f).relabel σV σH) t k j (σH (2 : Fin 12)) (σH (8 : Fin 12)) a s
        (disKin th ct T i x Q μ).q.plus (disKin th ct T i x Q μ).q.minus (ladPre (disKin th ct T i x Q μ) f) ∧
      t.route.loopCoeff (σH (6 : Fin 12)) k = a ∧ t.route.loopCoeff (σH (6 : Fin 12)) j = -s ∧
      t.route.qCoeff (σH (6 : Fin 12)) = -t.route.qCoeff (σH (8 : Fin 12)) := by
  have hsum : ∑ v, qSource (ladderG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (ladderG f)) rfl
  have hD : (ladderG f).IsDIS := (isDIS_real f).1
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_ladder σV σH hR'
  set K := disKin th ct T i x Q μ with hK
  let t : Term ((ladderG f).relabel σV σH) := { Term.base K R' with uvSub := uvSubsOf R' }
  have F := cutForm_ladder hL K rfl hT (t.uvSub.map UVSub.unrelabel)
  have hc : PairListClass (Γ := ladderG f) (0 : Fin 5) (8 : Fin 12) t.unrelabel :=
    PairListClass.base (Γ := ladderG f) (0 : Fin 5) (8 : Fin 12) K R'.unrelabel (t.uvSub.map UVSub.unrelabel)
  have G := CutForm.of_unrelabel (t := t) F (HardKernelReal.eikCoord_false _ LoopRoute.field_ne) hL.cg hL.cq
    (by simp [t, Term.factorTerm, Term.base]) rfl (fun _ => rfl) fun L lsq η d =>
      hc.preIntegrandD (ladderG_oneGluonChain f) rfl ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨-, -, -, -, a5, a6, a7⟩ := ladder_lines hL
  refine ⟨t, k, j, _, _, disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, G, ?_, ?_, ?_⟩
  · rw [ctCoeff_relabel (ladderG f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · exact a6
  · exact a5
  · exact a7

end DISFact.NonVac
