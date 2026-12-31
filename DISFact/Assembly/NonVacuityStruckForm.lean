import DISFact.Assembly.NonVacuityStruckTrace
import DISFact.Assembly.NonVacuityStruckKin

/-!
# [P5.V.1.S1] The exact real cut of the struck line has the self-energy form, on every labelling

`exists_exactForm_struck`: for a target of the form [P5.V.1.S1.d8] the expression [GE.19] of the real cut is one term
with the data [P5.V.1.S1.d11]. The coefficients `α` (metric photon mode) and `β` (momenta mode, `∝ (P⁻)²`) contain the
exact kinematics with target mass.
-/

namespace DISFact.NonVac

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.S1.d13]** The constant of the pre-integrand: labelling, `1/(4π)`, couplings, `C_F`. -/
noncomputable def struckC (e : ℝ) (ε : ℂ) : ℂ :=
  1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) * ((4 * Real.pi) ^ 2 * (e : ℂ) ^ 2) *
    (8 * (1 - ε)) * (4 / 3)

/-- **[P5.V.1.S1.d14]** The coefficient of `l⁻`: the metric photon mode. -/
noncomputable def struckA (K : Kin nf) (ε : ℂ) : ℂ := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε)

/-- **[P5.V.1.S1.d15]** The coefficient of `l⁺`: the momenta photon mode. -/
noncomputable def struckB (K : Kin nf) (ε : ℂ) : ℂ :=
  (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 * (K.projectorP.minus : ℂ) ^ 2

/-- **[P5.V.1.S1.f1]** The factor of the two propagators, times `K²`. -/
theorem struckFac_mul (e η KK : ℝ) : struckFac e η KK * (KK : ℂ) = (4 * Real.pi) ^ 2 * (e : ℂ) ^ 2 * virtKer η KK := by
  have h : Model.SM.feynmanDenom true (KK : ℝ) η * Model.SM.feynmanDenom false (KK : ℝ) η = ((KK ^ 2 + η ^ 2 : ℝ) : ℂ) := by
    simp only [Model.SM.feynmanDenom, Chain.i0Sign]
    push_cast
    simp
    linear_combination -(η : ℂ) ^ 2 * I_sq
  unfold struckFac virtKer
  rw [h]
  push_cast
  ring

/-- **[P5.V.1.S1.f1a]** The target legs of the exact term. -/
theorem leg_exactT {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (struckG f))) (L : FullLoop (struckG f)) :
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
/-- **[P5.V.1.S1.f1b] The pre-integrand of the exact struck line**, real cut. -/
theorem preIntegrandD_exact_struck {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (struckG f))) (H : HardSplit (struckG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • hardMat (exactT K R l) H η d [0, 2, 6, 9, 4] .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • hardMat (exactT K R l) H η d [0, 2, 6, 9, 4] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  refine preIntegrandD_exact (p := ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8]) (sx := true) (sy := false) (by rfl) (by rfl)
    (exactT K R l) (factorTerm_exactT K R l) hT hpdf rfl (fun _ => rfl) H η d
    (h1 := 2) (h2 := 6) (h3 := 9) ?_ ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl (fun _ => rfl))
    (colourSum_real (p := ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8]) (sx := true) (sy := false) f _
      ![0, 2, 0, 0, 2, 2, 1, 0, 0, 2, 1, 0] 6 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
    (leg_exactT h K l H.loops).1 (leg_exactT h K l H.loops).2
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

/-- **[P5.V.1.S1.f1c]** The algebra of the two photon modes. -/
theorem pre_algebra (M₁ M₂ N : Matrix (Fin 4) (Fin 4) ℂ) {c₀ c₁ A B F G v ε dn : ℂ} {KK lm lp M : ℝ}
    (T1 : Matrix.trace (M₁ * N) = -F * (8 * (1 - ε) ^ 2 * ((KK * lm : ℝ) : ℂ)))
    (T2 : Matrix.trace (M₂ * N) = -F * (-8 * (1 - ε) * ((KK * M ^ 2 * lp : ℝ) : ℂ))) (hF : F * (KK : ℂ) = G * v) :
    c₀ * c₁ * (Matrix.trace ((-A • M₁ + B • M₂) * N) * (4 / 3 * dn)) =
      c₀ * c₁ * G * (8 * (1 - ε)) * (4 / 3) * v * (A * (1 - ε) * (lm : ℂ) + B * (M : ℂ) ^ 2 * (lp : ℂ)) * dn := by
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, T1, T2]
  simp only [smul_eq_mul]
  push_cast
  linear_combination c₀ * c₁ * (8 * (1 - ε)) * (4 / 3) * (A * (1 - ε) * (lm : ℂ) + B * (M : ℂ) ^ 2 * (lp : ℂ)) * dn * hF

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S1.f2] The exact struck line, real cut, has the form [P5.V.1.S1.d11]**: representative labelling, any
routing of the class, UV entries free. -/
theorem exactForm_struck {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (hP0 : K.projectorP.perp = 0) (l : List (UVSub (struckG f))) :
    ExactForm (exactT K R l) k j (6 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff (8 : Fin 12) j)
      K.q.plus K.q.minus (struckC (K.charge f)) (struckA K) (struckB K) (K.T.treeQuarkDensity f) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := lines_struck h
  have hc : cutReps (Γ := struckG f) = [(6 : Fin 12), (8 : Fin 12)] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  have hprop : ∀ e L, (exactT K R l).propMom e L = lineMomentum R K.q e L := fun e L => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply])
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (exactT K R l) h.ne h.all (.inl hc) h.gk h.gj
    (by rw [show (exactT K R l).route.loopCoeff (6 : Fin 12) k = _ from b1]; exact h.pk)
    (HardKernelReal.eikCoord_false R LoopRoute.field_ne) h.cg h.cq
  have hq2 : (exactT K R l).kin.q = ⟨K.q.plus, K.q.minus, 0⟩ := by
    change K.q = _
    rw [LC.mk.injEq]
    exact ⟨rfl, rfl, Kin.q_perp K⟩
  refine
    { ne := h.ne, all := h.all, loops := by simp [FGraph.loops], nqg := (by decide : (6 : Fin 12) ≠ 8), reps := ?_, solve := s2, len := s1
      det := s3, ha := h.pk, hs := h.gj, qk := b1, qj := by rw [show (exactT K R l).route.loopCoeff (6 : Fin 12) j = _ from b2, one_mul]
      qq := by rw [show (exactT K R l).route.qCoeff (6 : Fin 12) = _ from b3, one_mul]; rfl, gk := h.gk, gj := rfl, hard := rfl
      exact := factorTerm_exactT K R l, pdf := hpdf, pct := rfl, ons := (insertions_struck f R _ rfl).2, shape := h.shape
      q := hq2, lsub := fun _ => rfl, lines := ?_, pre := ?_ }
  · intro e; rw [hc]; simp
  · have Fj := flow_loop f R j
    have Fk := flow_loop f R k
    have Fq := flow_q f R
    have z0 := h.pj
    have z1 := h.one j
    have z3 := Fj.pair 0
    have z4 := Fj.pair 1
    have z7 := Fj.pair 2
    have z5 := Fj.pair 9
    have j10 := Fj.pair 6
    have k10 := Fk.pair 6
    have q10 := Fq.pair 6
    have j11 := Fj.pair 8
    have k11 := Fk.pair 8
    have q11 := Fq.pair 8
    have gk := h.gk
    simp at z3 z4 z5 z7 j10 k10 q10 j11 k11 q11
    intro e he
    change Fin 12 at e
    change R.loopCoeff e j ≠ 0 at he
    change ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff e k = 0 ∧ R.loopCoeff e j = u * R.loopCoeff (8 : Fin 12) j ∧
      R.qCoeff e = u * R.qCoeff (8 : Fin 12)) ∨ (R.loopCoeff e k = u * R.loopCoeff (0 : Fin 12) k ∧
        R.loopCoeff e j = -(u * R.loopCoeff (8 : Fin 12) j) ∧ R.qCoeff e = u * (1 - R.qCoeff (8 : Fin 12))))
    have case6 : e = 6 ∨ e = 8 ∨ e = 10 ∨ e = 11 := by
      fin_cases e <;> first | decide | (exfalso; apply he; simp; omega)
    rcases case6 with rfl | rfl | rfl | rfl
    · exact ⟨1, .inl rfl, .inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨1, .inl rfl, .inl ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨-1, .inr rfl, .inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨-1, .inr rfl, .inl ⟨by omega, by omega, by omega⟩⟩
  · intro L ρ η ε Km hε hη hK hKQ
    set H : HardSplit (struckG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
    have hlc : ∀ e, ltCoeff (exactT K R l) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
      rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
      simp [h.ne, Term.base]
    have hline : ∀ e : Fin 12, R.loopCoeff e k = R.loopCoeff (0 : Fin 12) k → R.loopCoeff e j = 0 → R.qCoeff e = 1 →
        (exactT K R l).propMom e H.loops = Km := fun e e1 e2 e3 => by
      rw [hprop, lineMomentum_two _ _ _ h.ne h.all, e1, e2, e3, hK, Kin.q_perp]
      simp [hH]
    have hp := preIntegrandD_exact_struck h K hpdf hT l H η (4 - 2 * ε)
    obtain ⟨T1, T2⟩ := trace_struck_exact (exactT K R l) (fun _ => rfl) (fun _ => rfl) H rfl η ε hε
      (hline 2 a1 (by rw [a2]; simp) (by rw [a3]; simp)) ((hlc _).trans (by rw [a2]; simp)) (hprop 6 L) rfl
      (hline 9 c1 (by rw [c2]; simp) (by rw [c3]; simp)) ((hlc _).trans (by rw [c2]; simp))
      (P := K.projectorP) rfl hP0 hKQ
    have d1 : Km.minus - (lineMomentum R K.q (6 : Fin 12) L).minus = (lineMomentum R K.q (8 : Fin 12) L).minus ∧
        Km.plus - (lineMomentum R K.q (6 : Fin 12) L).plus = (lineMomentum R K.q (8 : Fin 12) L).plus := by
      rw [lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, b1, b2, b3, h.gk, hK]
      constructor <;> push_cast <;> ring
    rw [d1.1] at T1
    rw [d1.2] at T2
    exact hp.trans (pre_algebra _ _ _ T1 T2 (struckFac_mul (K.charge f) η (LC.dot Km Km)))

section Relabel

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P5.V.1.S1.f3]** The form [P5.V.1.S1.d11] of a term of a labelling, from that of its pull-back and the transport of
the pre-integrand. -/
theorem ExactForm.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ}
    {qp qm : ℝ} {C α β : ℂ → ℂ} {dens : LC → ℂ} (F : ExactForm t.unrelabel k j hq hg a s qp qm C α β dens)
    (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hex : t.factorTerm = t) (hct : t.pdfCt = none) (hls : ∀ h, t.lsub h = MomSub.id _)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d) :
    ExactForm (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s qp qm C α β dens := by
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
      pre := fun L ρ η ε K h1 h2 h3 h4 => (hpre _ _ _ _).trans (F.pre L ρ η ε K h1 h2 h3 h4) }
  · exact F.hard
  · obtain ⟨e', rfl⟩ := σH.surjective e
    exact F.lines e'

end Relabel

variable {th : QCDTheory}

/-- **[P5.V.1.S1.f] The exact real cut of the struck line on every labelling:** its expression [GE.19] is one term `t`
with coefficient `1`, and `t` has the form [P5.V.1.S1.d11] with the constants of [P5.V.1.S1.d13]–[P5.V.1.S1.d15]. -/
theorem exists_exactForm_struck {f : Fin th.nf} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : GammaTarget T f) (i : StructFn) (x Q μ : ℝ) (σV : Equiv.Perm (Fin (struckG f).g.nV))
    (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    ∃ (t : Term ((struckG f).relabel σV σH)) (k j : Fin (struckG f).g.loops) (a s : ℤ),
      disExpr th ct T ((struckG f).relabel σV σH) i x Q μ = Finsupp.single t 1 ∧
      t.kin = disKin th ct T i x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      ExactForm (Γ := (struckG f).relabel σV σH) t k j (σH (6 : Fin 12)) (σH (8 : Fin 12)) a s
        (disKin th ct T i x Q μ).q.plus (disKin th ct T i x Q μ).q.minus (struckC (th.charge f))
        (struckA (disKin th ct T i x Q μ)) (struckB (disKin th ct T i x Q μ)) (T.treeQuarkDensity f) := by
  have hsum : ∑ v, qSource (struckG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (struckG f)) rfl
  have hD : (struckG f).IsDIS := (isDIS_real f).2.2.2
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_struck σV σH hR'
  set K := disKin th ct T i x Q μ with hK
  let t : Term ((struckG f).relabel σV σH) := { Term.base K R' with uvSub := uvSubsOf R' }
  have F := exactForm_struck hL K rfl hT rfl (t.uvSub.map UVSub.unrelabel)
  have hc : PairClass (Γ := struckG f) (fun a b => (pairOnTargets (Γ := struckG f) [(0 : Fin 12), 2, 6, 9, 4] [.quark a b] ||
      (pairCuts (Γ := struckG f) [(0 : Fin 12), 2, 6, 9, 4] [.quark a b]).isSome) = true) (0 : Fin 5) (8 : Fin 12) t.unrelabel :=
    PairClass.base (Γ := struckG f) _ (0 : Fin 5) (8 : Fin 12) K R'.unrelabel (t.uvSub.map UVSub.unrelabel)
  have G := ExactForm.of_unrelabel (t := t) F (HardKernelReal.eikCoord_false _ LoopRoute.field_ne) hL.cg hL.cq
    (by simp [t, Term.factorTerm, Term.base]) rfl (fun _ => rfl) fun L lsq η d =>
      hc.preIntegrandD (struckG_oneGluonChain f) (fun _ _ h => h) rfl ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  refine ⟨t, k, j, _, _, disExpr_eq_single_of_routing ct T i x Q μ hR', rfl, fun ε => ?_, G⟩
  rw [ctCoeff_relabel (struckG f) σV σH t t.unrelabel rfl]
  unfold ctCoeff
  refine Finset.prod_eq_one fun v _ => ?_
  change Fin 5 at v
  fin_cases v <;> rfl

end DISFact.NonVac
