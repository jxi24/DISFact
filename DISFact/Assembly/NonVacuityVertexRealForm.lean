import DISFact.Assembly.NonVacuityVertexRealPre
import DISFact.Assembly.NonVacuityLadderForm

/-!
# [P5.V.1.X7.3] The exact real vertex cut has the two-cut form [P5.V.1.L5.d1], on every labelling
-/

namespace DISFact.NonVac

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X7.d2]** The pre-integrand [P5.V.1.X7.2] as a function of the target leg `kk`, the cut quark `c` and the gluon `l`.
The uncut lines carry `r = kk - l` and `K' = c + l`. -/
noncomputable def realPre (K : Kin nf) (f : Fin nf) (ε : ℂ) (η ρ : ℝ) (kk c l : LC) : ℂ :=
  let r : LC := ⟨kk.plus - l.plus, kk.minus - l.minus, kk.perp - l.perp⟩
  let K' : LC := ⟨c.plus + l.plus, c.minus + l.minus, c.perp + l.perp⟩
  virtC (K.charge f) / realDen (LC.dot r r - ρ ^ 2) (LC.dot K' K') η * virtNum K ε (LC.dot r c - ρ ^ 2) K' r c *
    K.T.treeQuarkDensity f kk

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X7.3a] The exact real vertex cut has the form [P5.V.1.L5.d1]**: representative labelling, UV entries free. -/
theorem cutForm_real {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (outerLeftG f))) :
    CutForm (exactT K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff (8 : Fin 12) j)
      K.q.plus K.q.minus (realPre K f) := by
  obtain ⟨⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩, ⟨w1, w2, w3⟩⟩ := lines_outerLeft h
  have hc : cutReps (Γ := outerLeftG f) = [(2 : Fin 12), (8 : Fin 12)] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  have b2 : R.loopCoeff (2 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := by rw [v2, one_mul]
  have b3 : R.qCoeff (2 : Fin 12) = 1 - R.qCoeff (8 : Fin 12) := by rw [v3, one_mul]
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (exactT K R l) h.ne h.all (.inl hc) h.gk h.gj
    (by rw [show (exactT K R l).route.loopCoeff (2 : Fin 12) k = _ from v1]; exact h.pk)
    (HardKernelReal.eikCoord_false R LoopRoute.field_ne) h.cg h.cq
  have hq2 : (exactT K R l).kin.q = ⟨K.q.plus, K.q.minus, 0⟩ := by
    change K.q = _
    rw [LC.mk.injEq]
    exact ⟨rfl, rfl, Kin.q_perp K⟩
  refine
    { ne := h.ne, all := h.all, loops := by simp [FGraph.loops], nqg := (by decide : (2 : Fin 12) ≠ 8), reps := ?_, solve := s2, len := s1
      det := s3, ha := h.pk, hs := h.gj, qk := v1, qj := b2, qq := b3, gk := h.gk, gj := rfl, hard := rfl
      exact := factorTerm_exactT K R l, pdf := hpdf, pct := rfl, ons := (insertions_outerLeft f R _ rfl).2, shape := h.shape
      q := hq2, lsub := fun _ => rfl, lines := ?_, pre := ?_ }
  · intro e; rw [hc]; simp
  · have Fj := flow_loop f R j
    have Fk := flow_loop f R k
    have Fq := flow_q f R
    have z0 := h.pj
    have gk := h.gk
    have j0 := Fj.pair 0
    have j2 := Fj.pair 2
    have k2 := Fk.pair 2
    have q2 := Fq.pair 2
    have j4 := Fj.pair 4
    have j5 := Fj.pair 5
    have j6 := Fj.pair 6
    have k6 := Fk.pair 6
    have q6 := Fq.pair 6
    have j8 := Fj.pair 8
    have k8 := Fk.pair 8
    have q8 := Fq.pair 8
    have z1 := h.one j
    simp at j0 j2 k2 q2 j4 j5 j6 k6 q6 j8 k8 q8
    intro e he
    change Fin 12 at e
    change R.loopCoeff e j ≠ 0 at he
    change ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff e k = 0 ∧ R.loopCoeff e j = u * R.loopCoeff (8 : Fin 12) j ∧
      R.qCoeff e = u * R.qCoeff (8 : Fin 12)) ∨ (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧
        R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧ R.qCoeff e = u * (1 - R.qCoeff (8 : Fin 12))) ∨
          (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧ R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧
            R.qCoeff e = -(u * R.qCoeff (8 : Fin 12))))
    have hcase : e = 2 ∨ e = 10 ∨ e = 8 ∨ e = 11 ∨ e = 6 ∨ e = 3 := by
      fin_cases e <;> first | decide | (exfalso; apply he; simp; omega)
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, .inl rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨1, .inl rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨-1, .inr rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨1, .inl rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨-1, .inr rfl, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
  · intro L ρ η ε hε _
    have hr : lineMomentum R K.q (6 : Fin 12) L =
        ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus - (lineMomentum R K.q (8 : Fin 12) L).plus,
          R.loopCoeff (0 : Fin 12) k * (L k).minus - (lineMomentum R K.q (8 : Fin 12) L).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp - (lineMomentum R K.q (8 : Fin 12) L).perp⟩ := by
      rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, u1, u2, u3, h.gk, LC.mk.injEq]
      refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
      push_cast
      simp only [one_mul, neg_smul, zero_smul, zero_sub, zero_add]; abel
    have hK' : lineMomentum R K.q (9 : Fin 12) L =
        ⟨(lineMomentum R K.q (2 : Fin 12) L).plus + (lineMomentum R K.q (8 : Fin 12) L).plus,
          (lineMomentum R K.q (2 : Fin 12) L).minus + (lineMomentum R K.q (8 : Fin 12) L).minus,
          (lineMomentum R K.q (2 : Fin 12) L).perp + (lineMomentum R K.q (8 : Fin 12) L).perp⟩ := by
      rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all,
        v1, v2, v3, w1, w2, w3, h.gk, LC.mk.injEq]
      refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
      push_cast
      simp only [one_mul, zero_mul, neg_smul, zero_smul, neg_zero, sub_zero, one_smul, zero_add, add_zero, sub_smul]; abel
    exact real_pre h K hpdf hT l L ρ η hε hr rfl hK'

variable {th : QCDTheory}

/-- **[P5.V.1.X7.3] The exact real vertex cut on every labelling:** its expression [GE.19] is one term `t` with coefficient `1`, and
`t` has the form [P5.V.1.L5.d1]. The last three facts give the coefficients of an uncut line that carries `k - l`. -/
theorem exists_cutForm_real {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV))
    (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    ∃ (t : Term ((outerLeftG f).relabel σV σH)) (k j : Fin (outerLeftG f).g.loops) (a s : ℤ),
      disExpr th ct T ((outerLeftG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      CutForm (Γ := (outerLeftG f).relabel σV σH) t k j (σH (2 : Fin 12)) (σH (8 : Fin 12)) a s
        (disKin th ct T i x Q μ).q.plus (disKin th ct T i x Q μ).q.minus (realPre (disKin th ct T i x Q μ) f) ∧
      t.route.loopCoeff (σH (6 : Fin 12)) k = a ∧ t.route.loopCoeff (σH (6 : Fin 12)) j = -s ∧
      t.route.qCoeff (σH (6 : Fin 12)) = -t.route.qCoeff (σH (8 : Fin 12)) := by
  have hsum : ∑ v, qSource (outerLeftG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (outerLeftG f)) rfl
  have hD : (outerLeftG f).IsDIS := (isDIS_real f).2.1
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_outerLeft σV σH hR'
  set K := disKin th ct T i x Q μ with hK
  let t : Term ((outerLeftG f).relabel σV σH) := { Term.base K R' with uvSub := uvSubsOf R' }
  have F := cutForm_real hL K rfl hT (t.uvSub.map UVSub.unrelabel)
  have hc : PairListClass (Γ := outerLeftG f) (0 : Fin 5) (8 : Fin 12) t.unrelabel :=
    PairListClass.base (Γ := outerLeftG f) (0 : Fin 5) (8 : Fin 12) K R'.unrelabel (t.uvSub.map UVSub.unrelabel)
  have G := CutForm.of_unrelabel (t := t) F (HardKernelReal.eikCoord_false _ LoopRoute.field_ne) hL.cg hL.cq
    (by simp [t, Term.factorTerm, Term.base]) rfl (fun _ => rfl) fun L lsq η d =>
      hc.preIntegrandD (outerLeftG_oneGluonChain f) rfl ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨⟨a6, a5, a7⟩, -, -⟩ := lines_outerLeft hL
  refine ⟨t, k, j, _, _, disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, G, ?_, ?_, ?_⟩
  · rw [ctCoeff_relabel (outerLeftG f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · exact a6
  · exact a5.trans (by rw [one_mul])
  · exact a7.trans (by rw [one_mul, zero_sub]; rfl)

end DISFact.NonVac
