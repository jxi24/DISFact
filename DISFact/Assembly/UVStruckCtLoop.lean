import DISFact.Assembly.UVStruckCtGraph

/-!
# [R.15a.3.p3.s98]–[R.15a.3.p3.s107] Loop integrals of the cut-line `ctQuark` graphs

The residue term [GE.E27r] exists on every labelling, and its loop integral at fixed `η` is `−3! 6!/(4! 8!)` times that of the
Born handbag of the same flow, without and with the projection on the target lines.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {left anti : Bool} {h0 x1 x2 h3 cl : Fin Γ.g.nH}

/-- **[R.15a.3.p3.s98a]** Which inner line is cut. -/
theorem CtLine.isCut (S : CtLine Γ f left anti h0 x1 x2 h3 cl) :
    Canon.isCut Γ x1 = decide (left = anti) ∧ Canon.isCut Γ x2 = decide (left ≠ anti) := by
  constructor <;> cases left <;> cases anti <;>
    simp [Canon.isCut, S.k1, S.p1, S.k2, S.p2, S.k3, S.s1, S.s2, S.s3]

/-- **[R.15a.3.p3.s98] The residue term [GE.E27r]** of every term of a cut-line `ctQuark` graph. -/
theorem struckCt_ctLine (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ)
    (hl : t.route.loopCoeff x1 = t.route.loopCoeff x2) (hq : t.route.qCoeff x1 = t.route.qCoeff x2) :
    struckCt t = some (t.withRes (ctRes left anti x1 x2)) := by
  obtain ⟨c1, c2⟩ := S.isCut
  have hn := S.ne
  have k1' : Γ.g.kind (Γ.g.vtx (Γ.g.pair x1)) = .ctQuark f 1 := by rw [S.p1, S.k2]
  have k2' : Γ.g.kind (Γ.g.vtx (Γ.g.pair x2)) = .current f := by rw [S.p2, S.k3]
  set c := if left = anti then x1 else x2 with hc
  set u := if left = anti then x2 else x1 with hu
  set P : Fin Γ.g.nH → Bool := fun h => (match Γ.g.field h with | .quark _ => true | _ => false) &&
    !(Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) with hP
  have hP1 : P x1 = true := by simp [hP, S.q1, S.k1, k1']
  have hP2 : P x2 = true := by simp [hP, S.q2, S.k2, k2']
  have hPo : ∀ w, P w = true → w = x1 ∨ w = x2 := by
    intro w hw
    simp only [hP, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hw
    rcases S.only w hw.1 with e | e | e | e
    · rw [e] at hw; exact absurd S.k0 hw.2.1
    · exact .inl e
    · exact .inr e
    · rw [e] at hw; exact absurd S.k4 hw.2.2
  have hcc : Canon.isCut Γ c = true ∧ Canon.isCut Γ u = false ∧ P c = true ∧ P u = true ∧
      (∀ w, P w = true → w = c ∨ w = u) ∧ t.route.loopCoeff u = t.route.loopCoeff c ∧ t.route.qCoeff u = t.route.qCoeff c := by
    by_cases h : left = anti
    · simp only [hc, hu, ite_eq_left h]
      exact ⟨by simp [c1, h], by simp [c2, h], hP1, hP2, hPo, hl.symm, hq.symm⟩
    · simp only [hc, hu, ite_eq_right h]
      exact ⟨by simp [c2, h], by simp [c1, h], hP2, hP1, fun w hw => (hPo w hw).symm, hl, hq⟩
  obtain ⟨cc, cu, Pc, Pu, Po, hlu, hqu⟩ := hcc
  have f1 : ((List.finRange Γ.g.nH).filter P).filter (Canon.isCut Γ) = [c] := by
    rw [List.filter_filter]
    refine filter_finRange_eq_singleton _ c (by simp [cc, Pc]) fun w hw => ?_
    simp only [Bool.and_eq_true] at hw
    rcases Po w hw.2 with e | e
    · exact e
    · rw [e, cu] at hw; exact absurd hw.1 (by simp)
  have f2 : ((List.finRange Γ.g.nH).filter P).filter (fun w => !Canon.isCut Γ w && t.route.qCoeff w == t.route.qCoeff c &&
      (List.finRange Γ.g.loops).all fun j => t.route.loopCoeff w j == t.route.loopCoeff c j) = [u] := by
    rw [List.filter_filter]
    refine filter_finRange_eq_singleton _ u (by simp [cu, Pu, hlu, hqu]) fun w hw => ?_
    simp only [Bool.and_eq_true] at hw
    rcases Po w hw.2 with e | e
    · rw [e, cc] at hw; exact absurd hw.1.1.1 (by simp)
    · exact e
  have hs : struckLines t = [(c, u)] := by
    unfold struckLines
    rw [ite_eq_left S.gPower]
    change (((List.finRange Γ.g.nH).filter P).filter (Canon.isCut Γ)).flatMap (fun c =>
      (((List.finRange Γ.g.nH).filter P).filter (fun w => !Canon.isCut Γ w && t.route.qCoeff w == t.route.qCoeff c &&
        (List.finRange Γ.g.loops).all fun j => t.route.loopCoeff w j == t.route.loopCoeff c j)).map fun u => (c, u)) = _
    rw [f1, List.flatMap_cons, f2]
    rfl
  unfold struckCt
  rw [hs]
  dsimp only
  rw [ite_eq_left]
  · rfl
  · by_cases h : left = anti
    · simp [hc, hu, h, S.p1, S.k2]
    · simp [hc, hu, h, S.p1, S.k2]

/-- **[R.15a.3.p3.s99]** Every term of a cut-line `ctQuark` graph is an on-shell insertion [GE.E27b]. -/
theorem onShellInsertion_ctLine (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ)
    (hl : t.route.loopCoeff x1 = t.route.loopCoeff x2) (hq : t.route.qCoeff x1 = t.route.qCoeff x2) :
    onShellInsertion t = true := by
  obtain ⟨c1, c2⟩ := S.isCut
  have k1' : Γ.g.kind (Γ.g.vtx (Γ.g.pair x1)) = .ctQuark f 1 := by rw [S.p1, S.k2]
  have k2' : Γ.g.kind (Γ.g.vtx (Γ.g.pair x2)) = .current f := by rw [S.p2, S.k3]
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and]
  by_cases h : left = anti
  · refine ⟨x2, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨⟨⟨⟨by simp [c2, h], by simp [S.k2]⟩, by simp [k2']⟩, by simp [S.q2]⟩, x1, ⟨by simp [c1, h], by simp [S.q1]⟩, by simp [hl, hq]⟩
  · refine ⟨x1, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨⟨⟨⟨by simp [c1, h], by simp [S.k1]⟩, by simp [k1']⟩, by simp [S.q1]⟩, x2, ⟨by simp [c2, h], by simp [S.q2]⟩, by simp [hl, hq]⟩

/-- **[R.15a.3.p3.s100] What the loop integral reads of the routing**: `a0`, `a1` are the target ends of the two legs. -/
structure CtRoute (Γ : CutGraph nf) (f : Fin nf) (anti : Bool) (R : MomentumRouting Γ) (vT : Fin Γ.g.nV)
    (h0 x1 x2 h3 cl a0 a1 : Fin Γ.g.nH) : Prop where
  tgt : ∀ v, Γ.g.kind v = .target ↔ v = vT
  v0 : Γ.g.vtx a0 = vT
  v1 : Γ.g.vtx a1 = vT
  pv0 : Γ.g.vtx (Γ.g.pair a0) ≠ vT
  nc : Γ.g.vtx cl ≠ vT
  npc : Γ.g.vtx (Γ.g.pair cl) ≠ vT
  n2 : Γ.g.vtx x2 ≠ vT
  l1 : ∀ j, R.loopCoeff a1 j = -R.loopCoeff a0 j
  q1 : R.qCoeff a1 = -R.qCoeff a0
  l0 : ∀ j, R.loopCoeff a0 j = R.loopCoeff cl j
  q0 : R.qCoeff a0 = R.qCoeff cl + -1
  l2 : ∀ j, R.loopCoeff x2 j = (if anti then -1 else 1) * R.loopCoeff cl j
  q2 : R.qCoeff x2 = (if anti then -1 else 1) * R.qCoeff cl
  l3 : R.loopCoeff x1 = R.loopCoeff x2
  q3 : R.qCoeff x1 = R.qCoeff x2
  pm : ∀ j, R.loopCoeff cl j = 1 ∨ R.loopCoeff cl j = -1
  eik : ∀ j, eikCoord R j = false
  sum : ∀ (t t' : Term Γ) (L : FullLoop Γ) (N : Matrix (Fin 4) (Fin 4) ℂ), t.blobMap = none → t.vsub vT = MomSub.id _ →
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t' σ * targetFactor t σ L vT *
        N (spin4 (Γ.g.field (Γ.g.pair h3)) (σ (Γ.g.pair h3)).1) (spin4 (Γ.g.field h0) (σ h0).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti t.kin f (t.vertexMom a0 L) (lcNeg (t.vertexMom a1 L)) x * flowEntry anti N x

/-- **[R.15a.3.p3.s101a]** Momentum of the `ctQuark` vertex along the flow: `±` that of the cut line. -/
theorem cvec_lineMomentum_x2 (R : MomentumRouting Γ) (q : LC) (L : FullLoop Γ)
    (hl : ∀ j, R.loopCoeff x2 j = (if anti then -1 else 1) * R.loopCoeff cl j)
    (hq : R.qCoeff x2 = (if anti then -1 else 1) * R.qCoeff cl) :
    cvec (lineMomentum R q x2 L) = (if anti then (-1 : ℂ) else 1) • cvec (lineMomentum R q cl L) := by
  cases anti
  · have h1 : lineMomentum R q x2 L = lineMomentum R q cl L := by
      simp only [lineMomentum, zlin, hl, hq]
      simp
    simp [h1]
  · have h1 : lineMomentum R q x2 L = lcNeg (lineMomentum R q cl L) := by
      simp only [lineMomentum, zlin, hl, hq]
      simp [lcNeg, lcAdd, lcZsmul, Finset.sum_neg_distrib, add_comm]
    rw [h1]
    ext i
    fin_cases i <;> simp [cvec, lcNeg, LC.toMink] <;> ring

/-- **[R.15a.3.p3.s101] Value at fixed light-front variables of a one-cut base term with residue rules** (as
[R.15a.3.p2j.h63]). -/
theorem termEvalDAt_withRes_of_oneCut (k : Kin nf) (R : MomentumRouting Γ)
    (r : Fin Γ.g.nH → Option (LineRes Γ)) (c : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j0 = 1 ∨ R.loopCoeff c j0 = -1) (heik : eikCoord R j0 = false)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt ((Term.base k R).withRes r) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (LF.cutFactor (lineMomentum R k.q c (fullOf ℓ 0)).plus : ℂ) *
        preIntegrandD ((Term.base k R).withRes r) ⟨0, assembleD ((Term.base k R).withRes r) 0 0 ℓ 0, 0, true⟩ η
          (4 - 2 * ε) := by
  have hne : ((Term.base k R).withRes r).route.loopCoeff c j0 ≠ 0 := by
    rcases ha with h | h <;> simp [Term.withRes, Term.base, h]
  have hs := solveLoops_eq_of_oneCut ((Term.base k R).withRes r) c j0 hj hc hne heik
  have hcl : cutLoop ((Term.base k R).withRes r) j0 = true := by simp [cutLoop, hs]
  have : IsEmpty (FreeLoop ((Term.base k R).withRes r)) :=
    ⟨fun x => by have := x.2; rw [hj x.1, hcl] at this; exact absurd this (by simp)⟩
  letI : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := ⟨0, by simp [hc]⟩
      uniq := fun i => Fin.ext (cutIdx_val_eq_zero c hc i) }
  have hmat : ∀ i i', cutMat ((Term.base k R).withRes r) i i' = (R.loopCoeff c j0 : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero c hc i'
    simp only [cutMat, hs, h0, cutReps_get_of_oneCut c hc i]
    rfl
  have hJ : cutJac ((Term.base k R).withRes r) ℓ = LF.cutFactor (lineMomentum R k.q c (fullOf ℓ 0)).plus := by
    have hh : hardCutOf ((Term.base k R).withRes r) = none := rfl
    rw [cutJac, hh, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ default]
    simp only [reduceCtorEq, if_false, cutReps_get_of_oneCut c hc, cutTerm_of_none _ hh]
    rcases ha with h | h <;> simp [h, Term.withRes, Term.base]
  rw [termEvalDAt, hJ]
  simp only [hardMap_of_none ((Term.base k R).withRes r) rfl, Bool.false_eq_true, if_false, mul_one,
    Complex.ofReal_one, one_mul]
  rw [LF.minusValue_of_isEmpty]

/-- **[R.15a.3.p3.s102]** The two labelling factors: `3! 6!/(4! 8!)`. -/
noncomputable def ctRatio : ℂ := ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ))

/-- **[R.15a.3.p3.s102a]** The labelling factor of [P4.h10.a.d11] from that of the handbag. -/
theorem ctRatio_mul : 1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) =
    ctRatio * (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))) := by
  norm_num [ctRatio, Nat.factorial]

/-- **[R.15a.3.p3.s102b]** The bare Born cut contraction of either flow ([R.15a.3.p2j.h110], [R.15a.3.p2m.h96]). -/
noncomputable def flowVal (anti : Bool) (k : Kin nf) (f : Fin nf) (d : ℂ) (p : LF.Momentum) : ℂ :=
  (LF.cutFactor p.1 : ℂ) * ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti k f (legMom k.q p) (legMom k.q p) x *
    flowEntry anti (((k.charge f : ℂ) ^ 2) • handbagMat k d (LF.onShell p)) x

/-- **[R.15a.3.p3.s102c]** A sign in the matrix comes out of the contraction. -/
theorem sum_flowEntry_neg (A : Fin 3 × Fin 4 × Fin 4 → ℂ) (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ x, A x * flowEntry anti ((-c) • M) x = -∑ x, A x * flowEntry anti (c • M) x := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases anti <;> simp [flowEntry]

/-- **[R.15a.3.p3.s103a]** Pre-integrand of the residue term, summed over the indices. -/
theorem preIntegrandD_ctRes_flow (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (t : Term Γ) (H : HardSplit Γ) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) (hins : ∀ h, t.ins h = 1) (hres : t.res = ctRes left anti x1 x2) (p : LC)
    (hp : cvec (t.factorTerm.vertexMom x2 H.loops) = (if anti then (-1 : ℂ) else 1) • cvec p)
    (hpp : t.pairProj = []) (hpdf : t.kin.pdf = none) (hb : t.blobMap = none) (hs : t.vsub vT = MomSub.id _) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti t.kin f (t.vertexMom a0 H.loops) (lcNeg (t.vertexMom a1 H.loops)) x *
        flowEntry anti ((-((t.kin.charge f : ℂ) ^ 2)) • handbagMat t.factorTerm.kin d p) x :=
  (preIntegrandD_ctRes S t H hH η d hins hres p hp hpp hpdf M.tgt).trans
    (congrArg _ (M.sum t t.factorTerm H.loops _ hb hs))

/-- **[R.15a.3.p3.s103b]** Pre-integrand of the projected residue term, summed over the indices. -/
theorem preIntegrandD_ctRes_target_flow (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ}
    {vT : Fin Γ.g.nV} {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (t : Term Γ)
    (H : HardSplit Γ) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) (hins : ∀ h, t.ins h = 1) (hres : t.res = ctRes left anti x1 x2) (p : LC)
    (hp : cvec (t.factorTerm.vertexMom x2 H.loops) = (if anti then (-1 : ℂ) else 1) • cvec p)
    {P : PairProj Γ} (hpp : t.pairProj = [P]) (hfl : pairFlow P = .quark h0 (Γ.g.pair h3))
    (hon : pairOnTargets [h0, x1, x2, h3] [P] = true)
    (hpdf : t.kin.pdf = none) (hb : t.blobMap = none) (hs : t.vsub vT = MomSub.id _) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti t.kin f (t.vertexMom a0 H.loops) (lcNeg (t.vertexMom a1 H.loops)) x *
        flowEntry anti (projTr ((-((t.kin.charge f : ℂ) ^ 2)) • handbagMat t.factorTerm.kin d p) •
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x :=
  (preIntegrandD_ctRes_target S t H hH η d hins hres p hp hpp hfl hon hpdf M.tgt).trans
    (congrArg _ (M.sum t t.factorTerm H.loops _ hb hs))

/-- **[R.15a.3.p3.s103] Loop integral of the residue term**: `−3! 6!/(4! 8!)` times that of the Born handbag. -/
theorem integral_ctRes (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (k : Kin nf) (hk : k.pdf = none) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt ((Term.base k R).withRes (ctRes left anti x1 x2)) false 0 0 ℓ η ε =
      -ctRatio * (handbagConst * ∫ p, flowVal anti k f (4 - 2 * ε) p) := by
  let j0 : Fin Γ.g.loops := ⟨0, by rw [S.loops]; exact one_pos⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one S.loops j j0
  rw [← integral_const_mul, ← integral_const_mul, ← integral_of_lfMom R k.q cl j0 hj (M.pm j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  obtain ⟨m1, m2, m3⟩ := handbag_moms k R cl a0 a1 j0 hj S.cut (M.pm j0) (M.eik j0) M.l1 M.q1 M.l0 M.q0 ℓ
  dsimp only
  have hp : cvec (((Term.base k R).withRes (ctRes left anti x1 x2)).factorTerm.vertexMom x2
      (assembleD ((Term.base k R).withRes (ctRes left anti x1 x2)) 0 0 ℓ 0)) =
      (if anti then (-1 : ℂ) else 1) • cvec (LF.onShell (lfMom R k.q cl ℓ)) := by
    have h1 := cvec_lineMomentum_x2 (x2 := x2) (cl := cl) R k.q (assembleD (Term.base k R) 0 0 ℓ 0) M.l2 M.q2
    have e1 : lineMomentum R k.q cl (assembleD (Term.base k R) 0 0 ℓ 0) = LF.onShell (lfMom R k.q cl ℓ) := by
      simpa [Term.propMom, Term.base, MomSub.id_apply] using m1
    rw [e1] at h1
    rw [← h1]
    refine congrArg cvec ?_
    have e2 : (Term.base k R).factorTerm.vertexMom x2 (assembleD (Term.base k R) 0 0 ℓ 0) =
        lineMomentum R k.q x2 (assembleD (Term.base k R) 0 0 ℓ 0) := by
      rw [Term.factorTerm_base]
      simp [Term.vertexMom, Term.base, MomSub.id_apply]
    exact e2
  have hfk : ((Term.base k R).withRes (ctRes left anti x1 x2)).factorTerm.kin = k :=
    congrArg Term.kin (Term.factorTerm_base k R)
  have hpre := preIntegrandD_ctRes_flow S M ((Term.base k R).withRes (ctRes left anti x1 x2))
    ⟨0, assembleD ((Term.base k R).withRes (ctRes left anti x1 x2)) 0 0 ℓ 0, 0, true⟩ rfl η (4 - 2 * ε) (fun _ => rfl) rfl _
    hp rfl hk rfl rfl
  rw [hfk] at hpre
  have hpre' : preIntegrandD ((Term.base k R).withRes (ctRes left anti x1 x2))
      ⟨0, assembleD ((Term.base k R).withRes (ctRes left anti x1 x2)) 0 0 ℓ 0, 0, true⟩ η (4 - 2 * ε) =
      1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, flowAmp anti k f (legMom k.q (lfMom R k.q cl ℓ)) (legMom k.q (lfMom R k.q cl ℓ)) x *
        flowEntry anti ((-((k.charge f : ℂ) ^ 2)) • handbagMat k (4 - 2 * ε) (LF.onShell (lfMom R k.q cl ℓ))) x := by
    refine hpre.trans (congrArg _ (Finset.sum_congr rfl fun x _ => congrArg₂ _ ?_ rfl))
    exact congrArg₂ (fun u v => flowAmp anti k f u v x) m2 ((congrArg lcNeg m3).trans (lcNeg_lcNeg_eq _))
  refine (termEvalDAt_withRes_of_oneCut k R _ cl j0 hj S.cut (M.pm j0) (M.eik j0) ℓ η ε).trans ?_
  have h4 : 4 * Γ.g.loops = 4 := by rw [S.loops]
  rw [hpre', sum_flowEntry_neg, ctRatio_mul, h4, flowVal, handbagConst]
  have hcf : LF.cutFactor (lineMomentum R k.q cl (fullOf ℓ 0)).plus = LF.cutFactor (lfMom R k.q cl ℓ).1 := rfl
  rw [hcf]
  generalize (LF.cutFactor (lfMom R k.q cl ℓ).1 : ℂ) = c1
  generalize (∑ x : Fin 3 × Fin 4 × Fin 4, _ : ℂ) = c2
  ring

end DISFact.CtStruck
