import DISFact.Assembly.UVVertexRightLimit

/-!
# [R.15a.3.p2] The pointwise UV inputs of the Right vertex graphs (B62 V9.5, step r4)

For a bare term `b` on `vertexRightQ a f` and its three region terms, `uvBarPoint` at `ε = 0`, `l_reg² = 0` is the conjugate of that of the
same term of the mirror at `−ℓ`, `−v`; with the limits of [R.15a.3.p2.v242]–[R.15a.3.p2.v247a], `A₀` is conjugated. For `a = true` the mirror
is passed on to `vertexLeft f` by [R.15a.3.p2.v150].
-/

namespace DISFact

open Chain DISFact.GE CtGraphs MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {th : QCDTheory}

/-! ### From `vertexLeftQ a f` to `vertexLeft f` -/

/-- **[R.15a.3.p2.v250]** Same pointwise inputs, and the limit [R.15a.3.p2.v232b] passes from `m` to `t`. -/
structure LeftSame {a : Bool} {f : Fin th.nf} (t : Term (vertexLeftQ a f)) (m : Term (vertexLeft f)) (u : Fin (12 / 2 + 1 - 5)) : Prop where
  point : ∀ (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) v η, uvBarPoint t u ℓ 0 0 v η = uvBarPoint m u ℓ 0 0 v η
  lim : ∀ (o : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) v η P,
    FrameLimit (a := false) (f := f) m o u ℓ v η P → FrameLimit t o u ℓ v η P

/-- **[R.15a.3.p2.v250]** The identity of the pre-integrands of a term on `vertexLeftQ true f` and of its mirror, at the splits of the frame. -/
def AntiPre {f : Fin th.nf} (t : Term (vertexLeftQ true f)) (m : Term (vertexLeft f)) (u : Fin (vertexLeftQ true f).g.loops) : Prop :=
  ∀ L η, preIntegrandD t ⟨Pi.single u 1, L, 0, true⟩ η (4 - 2 * 0) =
    preIntegrandD m (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η (4 - 2 * 0)

/-- **[R.15a.3.p2.v250a]** The limit passes along [R.15a.3.p2.v250]. -/
theorem AntiPre.lim {f : Fin th.nf} {t : Term (vertexLeftQ true f)} {m : Term (vertexLeft f)} {u : Fin (12 / 2 + 1 - 5)} (h : AntiPre t m u)
    (o : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η P : ℝ)
    (hl : FrameLimit (a := false) (f := f) m o u ℓ v η P) : FrameLimit t o u ℓ v η P := by
  obtain ⟨c, hc⟩ := hl
  refine ⟨c, hc.congr fun δ => integral_congr_ae (ae_of_all _ fun y => ?_)⟩
  exact congrArg (_ * ·) (h (frameFun o u ℓ v P y) η).symm

/-- **[R.15a.3.p2.v250b]** [R.15a.3.p2.v250] for a term with the target projection. -/
theorem antiPre_target (f : Fin th.nf) (t : Term (vertexLeftQ true f)) (m : Term (vertexLeft f)) (hm : antiMirror f t = m)
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h4 : m.gnum 4 = .feynman) (h9 : m.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (u : Fin (vertexLeftQ true f).g.loops) (h7 : ltCoeff t.factorTerm (Pi.single u 1) 7 = 0) : AntiPre t m u := by
  subst hm
  intro L η
  obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f (antiMirror f t).factorTerm (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η h4 h9 hξ
  exact antiVertexLeft_preIntegrandD_target f t hp hpdf _ rfl η _ _ (Or.inr rfl) e e hins hres h8 h6 h7 he

/-- **[R.15a.3.p2.v250c]** [R.15a.3.p2.v250] for a term with the inner projection. -/
theorem antiPre_pair (f : Fin th.nf) (t : Term (vertexLeftQ true f)) (m : Term (vertexLeft f)) (hm : antiMirror f t = m)
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h4 : m.gnum 4 = .feynman) (h9 : m.gnum 9 = .kGluon) (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (u : Fin (vertexLeftQ true f).g.loops) (h5 : ∀ L j, ((t.lsub 5).apply L j).perp = 0) (h7 : ∀ L j, ((t.lsub 7).apply L j).perp = 0) :
    AntiPre t m u := by
  subst hm
  intro L η
  obtain ⟨e, k, x, he⟩ := vertexLeft_gluonTermsD_kGluon_vtx f (antiMirror f t).factorTerm (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η h4 h9
  exact antiVertexLeft_preIntegrandD_pair_lin f t hp hpdf _ η _ _ _ _ hins hres h8 h6
    (ltCoeff_zero_of_apply t.factorTerm _ 5 h5) (ltCoeff_zero_of_apply t.factorTerm _ 7 h7) he

/-- **[R.15a.3.p2.v250d]** From the pre-integrands and the hard one-cut values to [R.15a.3.p2.v250]. -/
theorem LeftSame.of_hard {f : Fin th.nf} {t : Term (vertexLeftQ true f)} {m : Term (vertexLeft f)} (hm : antiMirror f t = m)
    {o u : Fin (vertexLeftQ true f).g.loops} (h : AntiPre t m u)
    (hU : ∀ (ℓ : LoopMomenta (vertexLeftQ true f)) v η, uvBarPoint t u ℓ 0 0 v η = hardFrameValue t (7 : Fin 12) o u ℓ 0 0 v η)
    (hU' : ∀ (ℓ : LoopMomenta (vertexLeft f)) v η, uvBarPoint m u ℓ 0 0 v η = hardFrameValue m (7 : Fin 12) o u ℓ 0 0 v η) :
    LeftSame t m u where
  point ℓ v η := by
    subst hm
    exact (hU ℓ v η).trans ((antiVertexLeft_hardFrameValue f t o u ℓ v η fun L => h L η).trans (hU' ℓ v η).symm)
  lim := h.lim

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v251]** [R.15a.3.p2.v250] for the four terms on `vertexLeftQ true f` and their mirrors on `vertexLeft f`. -/
theorem antiVertexLeft_same (f : Fin th.nf) (b : Term (vertexLeftQ true f)) (H : LeftBare b) {o u : Fin (vertexLeftQ true f).g.loops}
    (hC : Centre (vertexLeftQFrame true f) b.route 1 o u) :
    LeftSame b (antiMirror f b) u ∧ LeftSame (pairRegionTerm (.quark 0 1) {0} b) (vertexLeftT0 f (antiMirror f b)) u ∧
      LeftSame (pairRegionTerm (.quark 2 1) {0, 3} b) (vertexLeftT1 f (antiMirror f b)) u ∧
      LeftSame (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b)) (vertexLeftT01 f (antiMirror f b)) u := by
  obtain ⟨hp, hpdf, hins, hres, h4, h9, hξ, -, -, hl, hh⟩ := H
  have hC' := centre_antiMirror hC
  have c := vertexLeftQ_oneCut true f b hC
  have c' := vertexLeftQ_oneCut false f (antiMirror f b) hC'
  have c1 := c.region (.quark 2 1) {0, 3}
  have m0 : antiMirror f (pairRegionTerm (.quark 0 1) {0} b) = vertexLeftT0 f (antiMirror f b) := antiMirror_region f b 0 1 {0} c c'
  have m1 : antiMirror f (pairRegionTerm (.quark 2 1) {0, 3} b) = vertexLeftT1 f (antiMirror f b) := antiMirror_region f b 2 1 {0, 3} c c'
  have m2 : antiMirror f (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b)) = vertexLeftT01 f (antiMirror f b) :=
    (antiMirror_region f _ 0 1 {0} c1 (by rw [m1]; exact c'.region (.quark 2 1) {0, 3})).trans (by rw [m1]; rfl)
  have hU := fun ℓ v η => vertexLeftQ_uvBarPoint_regions true f (hl _) hC ℓ 0 0 v η
  have hU' := fun ℓ v η => vertexLeftQ_uvBarPoint_regions false f (b := antiMirror f b) (hl _) hC' ℓ 0 0 v η
  have s8 : b.lsub 8 = b.lsub 5 := by rw [hl, hl]
  have s6 : b.lsub 6 = b.lsub 2 := by rw [hl, hl]
  have s8' := region_lsub_pair (.quark 2 1) {0, 3} b (5 : Fin 12) s8
  have s6' := region_lsub_pair (.quark 2 1) {0, 3} b (2 : Fin 12) s6
  obtain ⟨g0, -, -, -, -⟩ := vertexLeft_region_marks f (.quark 0 1) (antiMirror f b)
  obtain ⟨-, g4, g9, -, -⟩ := vertexLeft_region_marks f (.quark 2 1) (antiMirror f b)
  obtain ⟨g0', -, -, -, -⟩ := vertexLeft_region_marks f (.quark 0 1) (vertexLeftT1 f (antiMirror f b))
  have p0 : (pairRegionTerm (.quark 0 1) {0} b).pairProj = [.quark 0 1] := by
    simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, hp]
  have p1 : (pairRegionTerm (.quark 2 1) {0, 3} b).pairProj = [.quark 2 1] := by
    simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, hp]
  have p2 : (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b)).pairProj = [.quark 2 1] :=
    (addPair_of_not_disjoint _ ((overlapsPair_of_single _ p1).trans rfl)).trans p1
  have hid : ∀ h L, (b.lsub h).apply L = L := fun h L => by rw [hl, MomSub.id_apply]
  have a1 : ∀ h : Fin 12, h = 5 ∨ h = 7 → ∀ L j, (((pairRegionTerm (.quark 2 1) {0, 3} b).lsub h).apply L j).perp = 0 := by
    intro h hh L j
    rw [pairRegionTerm_lsub_apply, ite_eq_left]
    · rfl
    · refine ⟨?_, by rw [inflowLoops_vertexLeftQ_targetVertex]; exact Finset.mem_univ _⟩
      rcases hh with rfl | rfl <;> simp
  have a2 : ∀ h : Fin 12, h = 5 ∨ h = 7 → ∀ L j,
      (((pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b)).lsub h).apply L j).perp = 0 := by
    intro h hh L j
    rw [pairRegionTerm_lsub_apply]
    split_ifs
    · rfl
    · exact a1 h hh L j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h7 : ltCoeff b.factorTerm (Pi.single u 1) 7 = 0 := by
      rw [ltCoeff_eq_sum b.factorTerm _ 7 (hl 7), Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp),
        show b.factorTerm.route.loopCoeff 7 u = 0 from hC.cu]
      simp
    have hpre : AntiPre b (antiMirror f b) u := fun L η => by
      obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f (antiMirror f b).factorTerm (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η h4 h9 hξ
      exact antiVertexLeft_preIntegrandD_none f b hp hpdf _ rfl η _ _ (Or.inr rfl) e e hins hres s8 s6 h7 he
    refine ⟨fun ℓ v η => ?_, hpre.lim⟩
    refine (uvBarPoint_exact c hh (hl _) ℓ 0 0 v η).trans (Eq.trans ?_ (uvBarPoint_exact c' hh (hl _) ℓ 0 0 v η).symm)
    have hpre' := fun L => hpre L η
    simp only [hpre']
    rfl
  · have h7 := (OneCut.slope_hard (c.region (.quark 0 1) {0}) (region_lsub (.quark 0 1) (vertexLeftQ_cut_outside true f {0} (Or.inl rfl)).1
      (c.mem_inflow (vertexLeftQFrame true f) (10 : Fin 12) (vertexLeftQ_cut_outside true f {0} (Or.inl rfl)).2 rfl
        (by simp [vertexLeftQFrame])) (fun L => by rw [hid]))).2
    exact LeftSame.of_hard m0 (antiPre_target f _ _ m0 p0 hpdf hins hres ((congrFun g0 4).trans h4) ((congrFun g0 9).trans h9) hξ
      (region_lsub_pair _ _ b (5 : Fin 12) s8) (region_lsub_pair _ _ b (2 : Fin 12) s6) u h7)
      (fun ℓ v η => (hU ℓ v η).1) fun ℓ v η => (hU' ℓ v η).1
  · exact LeftSame.of_hard m1 (antiPre_pair f _ _ m1 p1 hpdf hins hres (g4.trans h4) g9 s8' s6' u (a1 5 (Or.inl rfl)) (a1 7 (Or.inr rfl)))
      (fun ℓ v η => (hU ℓ v η).2.1) fun ℓ v η => (hU' ℓ v η).2.1
  · exact LeftSame.of_hard m2 (antiPre_pair f _ _ m2 p2 hpdf hins hres ((congrFun g0' 4).trans (g4.trans h4)) ((congrFun g0' 9).trans g9)
      (region_lsub_pair (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b) (5 : Fin 12) s8')
      (region_lsub_pair (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b) (2 : Fin 12) s6') u (a2 5 (Or.inl rfl)) (a2 7 (Or.inr rfl)))
      (fun ℓ v η => (hU ℓ v η).2.2) fun ℓ v η => (hU' ℓ v η).2.2

/-! ### The pointwise identity on the Right graphs -/

/-- **[R.15a.3.p2.v252]** A bare term on a Right vertex graph. -/
structure RightBare {a : Bool} {f : Fin th.nf} (b : Term (vertexRightQ a f)) : Prop where
  data : RightData b
  proj : b.pairProj = []
  g9 : b.gnum (9 : Fin 12) = .feynman
  xi : b.kin.gaugeParam = 1
  lsub : ∀ h, b.lsub h = MomSub.id _
  hard : b.hardPlus = none

/-- **[R.15a.3.p2.v252a]** [R.15a.3.p2.v236d] with the limit read off the mirror. -/
theorem uvBarPoint_conj_of_hard' (a : Bool) (f : Fin th.nf) (T : Term (vertexRightQ a f)) (M : Term (vertexLeftQ a f))
    (hm : rightMirror a f T = M) (o u : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (U : uvBarPoint T u ℓ 0 0 v η = hardFrameValue T (5 : Fin 12) o u ℓ 0 0 v η)
    (V : uvBarPoint M u (negLF ℓ) 0 0 (-v) η = hardFrameValue M (7 : Fin 12) o u (negLF ℓ) 0 0 (-v) η) (h : PreConj T u η)
    (hl : FrameLimit M o u (negLF ℓ) (-v) η (hardP M o)) :
    uvBarPoint T u ℓ 0 0 v η = conj (uvBarPoint M u (negLF ℓ) 0 0 (-v) η) := by
  subst hm
  refine uvBarPoint_conj_of_hard a f T _ rfl o u ℓ v η U V h ?_
  obtain ⟨c1, c2, -, c4⟩ := rightMirror_cut a f T o
  have e : hardP (rightMirror a f T) o = coefR T 5 o * (T.route.qCoeff (5 : Fin 12) * T.factorTerm.kin.q.plus) := by
    rw [hardP, c1, c2, c4, Int.cast_neg, neg_mul, neg_neg]
  rwa [e] at hl

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v253]** The mirrors of the three region terms. -/
theorem rightMirror_regions (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) :
    rightMirror a f (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} b) =
        pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (rightMirror a f b) ∧
      rightMirror a f (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b) =
        pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b) ∧
      rightMirror a f (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)) =
        pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b)) := by
  have hC' : Centre (vertexLeftQFrame a f) (rightMirror a f b).route 1 o u := centre_rightMirror a f hC
  have c := vertexRightQ_oneCut a f b hC
  have c' := vertexLeftQ_oneCut a f (rightMirror a f b) hC'
  have m0 := rightMirror_region a f b (.quark (0 : Fin 12) (1 : Fin 12)) {0} (Or.inl rfl) c c'
  have m1 := rightMirror_region a f b (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} (Or.inr rfl) c c'
  have q0 : mirrorPair a f (.quark (0 : Fin 12) (1 : Fin 12)) = .quark (0 : Fin 12) (1 : Fin 12) := rfl
  have q1 : mirrorPair a f (.quark (0 : Fin 12) (3 : Fin 12)) = .quark (2 : Fin 12) (1 : Fin 12) := rfl
  rw [q0] at m0
  rw [q1] at m1
  have m2 := rightMirror_region a f (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b) (.quark (0 : Fin 12) (1 : Fin 12)) {0} (Or.inl rfl)
    (c.region _ _) (by rw [m1]; exact c'.region _ _)
  rw [q0, m1] at m2
  exact ⟨m0, m1, m2⟩

/-- **[R.15a.3.p2.v253a]** The regulated coefficient of the loop `u` vanishes on a line without it. -/
theorem ltCoeff_single_zero {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops) (c : Fin Γ.g.nH) (hl : t.lsub c = MomSub.id Γ)
    (h : t.route.loopCoeff c u = 0) : ltCoeff t (Pi.single u 1) c = 0 := by
  rw [ltCoeff_eq_sum t _ c hl, Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp), h]
  simp

/-- **[R.15a.3.p2.v253b]** No on-shell loop on the mirror of a term without one. -/
theorem rightMirror_hard_none (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (h : t.hardPlus = none) :
    (rightMirror a f t).hardPlus = none := by
  have e : hplusL (rightMirror a f t) = none := (mirror_hplus a f t).trans h
  exact e

/-- **[R.15a.3.p2.v253c]** The trivial substitution, plain index type. -/
def idSub (n : ℕ) : Fin n → Fin n → CompScale := fun j k => if j = k then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩

/-- **[R.15a.3.p2.v253c]** The trivial substitution of a graph. -/
theorem momSub_id_eq {nf : ℕ} (Γ : CutGraph nf) : MomSub.id Γ = idSub Γ.g.loops := rfl

/-- **[R.15a.3.p2.v253d]** No substitution on the mirror of a term without substitutions. -/
theorem rightMirror_lsub_id (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (h : ∀ h, t.lsub h = MomSub.id _) (x : Fin 12) :
    (rightMirror a f t).lsub x = MomSub.id _ := by
  have e : lsubL (rightMirror a f t) x = lsubR t (rightChi x) := (rightMirror_coeffs a f t x).2.1
  have r : lsubR t (rightChi x) = idSub (12 / 2 + 1 - 5) := (h (rightChi x)).trans (momSub_id_eq (vertexRightQ a f))
  have l : idSub (12 / 2 + 1 - 5) = MomSub.id (vertexLeftQ a f) := (momSub_id_eq (vertexLeftQ a f)).symm
  exact (e.trans r).trans l

/-- **[R.15a.3.p2.v254] Step r4 for `T_{0} b`.** -/
theorem vertexRight_point_T0 (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hl : FrameLimit (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (rightMirror a f b)) o u (negLF ℓ) (-v) η
      (hardP (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (rightMirror a f b)) o)) :
    uvBarPoint (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} b) u ℓ 0 0 v η =
      conj (uvBarPoint (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (rightMirror a f b)) u (negLF ℓ) 0 0 (-v) η) :=
  uvBarPoint_conj_of_hard' a f _ _ (rightMirror_regions a f b hC).1 o u ℓ v η
    (vertexRightQ_uvBarPoint_regions a f (H.lsub _) hC ℓ 0 0 v η).1 (vertexLeftQ_uvBarPoint_regions a f (b := rightMirror a f b) (rightMirror_lsub_id a f b H.lsub _) (centre_rightMirror a f hC) (negLF ℓ) 0 0 (-v) η).1
    (preConj_T0 a f b H.data H.proj H.g9 H.xi H.lsub hC η) hl

/-- **[R.15a.3.p2.v254a] Step r4 for `T_{0,3} b`.** -/
theorem vertexRight_point_T1 (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hl : FrameLimit (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b)) o u (negLF ℓ) (-v) η
      (hardP (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b)) o)) :
    uvBarPoint (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b) u ℓ 0 0 v η =
      conj (uvBarPoint (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b)) u (negLF ℓ) 0 0 (-v) η) :=
  uvBarPoint_conj_of_hard' a f _ _ (rightMirror_regions a f b hC).2.1 o u ℓ v η
    (vertexRightQ_uvBarPoint_regions a f (H.lsub _) hC ℓ 0 0 v η).2.1 (vertexLeftQ_uvBarPoint_regions a f (b := rightMirror a f b) (rightMirror_lsub_id a f b H.lsub _) (centre_rightMirror a f hC) (negLF ℓ) 0 0 (-v) η).2.1
    (preConj_T1 a f b H.data H.proj u η).1 hl

/-- **[R.15a.3.p2.v254b] Step r4 for `T_{0} T_{0,3} b`.** -/
theorem vertexRight_point_T01 (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hl : FrameLimit (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b)))
      o u (negLF ℓ) (-v) η
      (hardP (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b))) o)) :
    uvBarPoint (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)) u ℓ 0 0 v η =
      conj (uvBarPoint (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} (rightMirror a f b)))
        u (negLF ℓ) 0 0 (-v) η) :=
  uvBarPoint_conj_of_hard' a f _ _ (rightMirror_regions a f b hC).2.2 o u ℓ v η
    (vertexRightQ_uvBarPoint_regions a f (H.lsub _) hC ℓ 0 0 v η).2.2 (vertexLeftQ_uvBarPoint_regions a f (b := rightMirror a f b) (rightMirror_lsub_id a f b H.lsub _) (centre_rightMirror a f hC) (negLF ℓ) 0 0 (-v) η).2.2
    (preConj_T1 a f b H.data H.proj u η).2 hl

/-! ### The exact term -/

/-- **[R.15a.3.p2.v255]** The plus momentum fixed by the exact cut line [R.15a.3.p2.v98d], in plain data. -/
noncomputable def exactFun (s r : ℤ) (q : LC) (k : LF.Momentum) : ℝ :=
  s * (LF.onShellMinus (s * k.1 + r * q.minus) ((s : ℝ) • k.2) - r * q.plus)

/-- **[R.15a.3.p2.v255]** Opposite coefficient and opposite outer momentum: opposite plus momentum, same cut factor. -/
theorem exactFun_neg (s r : ℤ) (q : LC) (k : LF.Momentum) :
    exactFun (-s) r q (-k) = -exactFun s r q k ∧
      LF.cutFactor (((-s : ℤ) : ℝ) * (-k).1 + r * q.minus) = LF.cutFactor (s * k.1 + r * q.minus) := by
  have e1 : ((-s : ℤ) : ℝ) * (-k).1 = s * k.1 := by rw [Prod.fst_neg]; push_cast; ring
  have e2 : (((-s : ℤ) : ℝ)) • (-k).2 = (s : ℝ) • k.2 := by rw [Prod.snd_neg]; push_cast; rw [smul_neg, neg_smul, neg_neg]
  refine ⟨?_, by rw [e1]⟩
  rw [exactFun, exactFun, e1, e2]
  push_cast
  ring

/-- **[R.15a.3.p2.v255a]** [R.15a.3.p2.v91] on a Left vertex graph, plain index types. -/
theorem uvBarPoint_exactL {a : Bool} {f : Fin th.nf} (t : Term (vertexLeftQ a f)) {o u : Fin (12 / 2 + 1 - 5)}
    (h : OneCut t (7 : Fin 12) o u) (hp : t.hardPlus = none) (hl : t.lsub (7 : Fin 12) = MomSub.id _)
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint t u ℓ 0 0 v η = ((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹ *
      (LF.cutFactor (coefL t 7 o * (ℓ o).1 + t.route.qCoeff (7 : Fin 12) * t.kin.q.minus) : ℂ) *
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
        framePre t o u ℓ v η (exactFun (coefL t 7 o) (t.route.qCoeff (7 : Fin 12)) t.kin.q (ℓ o)) y :=
  uvBarPoint_exact h hp hl ℓ 0 0 v η

/-- **[R.15a.3.p2.v255b]** [R.15a.3.p2.v91] on a Right vertex graph, plain index types. -/
theorem uvBarPoint_exactR {a : Bool} {f : Fin th.nf} (t : Term (vertexRightQ a f)) {o u : Fin (12 / 2 + 1 - 5)}
    (h : OneCut t (5 : Fin 12) o u) (hp : t.hardPlus = none) (hl : t.lsub (5 : Fin 12) = MomSub.id _)
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint t u ℓ 0 0 v η = ((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹ *
      (LF.cutFactor (coefR t 5 o * (ℓ o).1 + t.route.qCoeff (5 : Fin 12) * t.kin.q.minus) : ℂ) *
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
        (let D : Fin (12 / 2 + 1 - 5) → ℤ := Pi.single u 1
          let H : HardSplit (vertexRightQ a f) :=
            ⟨D, frameFun o u ℓ v (exactFun (coefR t 5 o) (t.route.qCoeff (5 : Fin 12)) t.kin.q (ℓ o)) y, 0, true⟩
          preIntegrandD t H η (4 - 2 * 0)) :=
  uvBarPoint_exact h hp hl ℓ 0 0 v η

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v255c]** [R.15a.3.p2.v232c] for the bare term. -/
theorem preConj_none (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) (η : ℝ) : PreConj b u η := by
  have h5 : ltCoeff b.factorTerm (Pi.single u 1) (5 : Fin 12) = 0 :=
    ltCoeff_single_zero b.factorTerm u (5 : Fin 12) (H.lsub (5 : Fin 12)) hC.cu
  have D := H.data
  cases a <;> intro L D' H'
  · have e := vertexRight_preIntegrandD_none f b H.proj D.pdf H' rfl η (4 - 2 * 0) (Or.inr rfl) D.ins D.res D.l9 h5 D.g4 H.g9 H.xi
    rw [conj_dim_zero] at e
    exact e
  · have e := antiVertexRight_preIntegrandD_none f b H.proj D.pdf H' rfl η (4 - 2 * 0) (Or.inr rfl) D.ins D.res D.l9 D.l11 D.l3 h5 D.g4 H.g9 H.xi
    rw [conj_dim_zero] at e
    exact e

/-- **[R.15a.3.p2.v256] Step r4 for the term `b`.** -/
theorem vertexRight_point_exact (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hl : FrameLimit (rightMirror a f b) o u (negLF ℓ) (-v) η (exactFun (coefL (rightMirror a f b) 7 o)
      ((rightMirror a f b).route.qCoeff (7 : Fin 12)) (rightMirror a f b).kin.q (negLF ℓ o))) :
    uvBarPoint b u ℓ 0 0 v η = conj (uvBarPoint (rightMirror a f b) u (negLF ℓ) 0 0 (-v) η) := by
  have V := uvBarPoint_exactL (rightMirror a f b) (vertexLeftQ_oneCut a f _ (centre_rightMirror a f hC)) 
    (rightMirror_hard_none a f b H.hard) (rightMirror_lsub_id a f b H.lsub _) (negLF ℓ) (-v) η
  obtain ⟨c1, c2, c3, -⟩ := rightMirror_cut a f b o
  have hp : conj (((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹) = ((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹ := by
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_ofReal, map_ofNat]
  have n := exactFun_neg (coefR b 5 o) (b.route.qCoeff (5 : Fin 12)) b.kin.q (ℓ o)
  have hn : negLF ℓ o = -ℓ o := rfl
  rw [c1, c2, c3, hn, n.1] at hl
  rw [c1, c2, c3, hn, n.1, n.2] at V
  refine (uvBarPoint_exactR b (vertexRightQ_oneCut a f b hC) H.hard (H.lsub _) ℓ v η).trans (Eq.trans ?_ (congrArg conj V).symm)
  rw [map_mul, map_mul, hp, Complex.conj_ofReal]
  refine congrArg₂ _ rfl ?_
  have key := limUnder_damped_conj 1 (fun y => framePre_conj b o u ℓ v η
    (exactFun (coefR b 5 o) (b.route.qCoeff (5 : Fin 12)) b.kin.q (ℓ o)) (preConj_none a f b H hC η) y) hl
  simp only [Complex.ofReal_one, one_mul] at key
  exact key

/-- **[R.15a.3.p2.v257] `A₀` on the Right from the pointwise identity**, a term `M` on `vertexLeftQ a f` and its partner `m` on `vertexLeft f`. -/
theorem rightCoeff_of_point {a : Bool} {f : Fin th.nf} {t : Term (vertexRightQ a f)} {M : Term (vertexLeftQ a f)} {m : Term (vertexLeft f)}
    {o u : Fin (12 / 2 + 1 - 5)} {ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum} {P : ℝ} (S : LeftSame M m u)
    (g : InputLimits (Γ := vertexLeft f) m u (negLF ℓ))
    (hlim : ∀ᶠ tt : ℝ in atTop, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = tt → ∀ η : ℝ, 0 < η →
      FrameLimit (a := false) (f := f) m o u (negLF ℓ) v η P)
    (hpt : ∀ v η, FrameLimit M o u (negLF ℓ) (-v) η P →
      uvBarPoint t u ℓ 0 0 v η = conj (uvBarPoint M u (negLF ℓ) 0 0 (-v) η)) :
    uvLogCoeff (uvBarInput t u ℓ 0) = conj (uvLogCoeff (uvBarInput (Γ := vertexLeft f) m u (negLF ℓ) 0)) := by
  refine uvLogCoeff_conj_of_point g ?_
  filter_upwards [hlim] with tt h v hv η hη
  exact (hpt v η (S.lim o _ _ _ _ (h (-v) (by rw [norm_neg]; exact hv) η hη))).trans (congrArg conj (S.point (negLF ℓ) (-v) η))

end DISFact
