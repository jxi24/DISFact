import DISFact.Assembly.UVCancelAntiLeftPre

/-!
# [R.15a.3.p2] The UV inputs of the four terms on `antiVertexLeft` (B62 V9.5, step a5)

At `ε = 0` the input [GE.E30a] of `b`, `T_{0} b`, `T_{0,3} b`, `T_{0} T_{0,3} b` on `vertexLeftQ true f` is that of the
same term of the mirror [R.15a.3.p2.v142c] on `vertexLeft f`; so [R.15a.3.p2.v113g]–[R.15a.3.p2.v113i] apply.
-/

namespace DISFact

open Chain MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v150a]** A region term keeps equal substitutions at the two ends of a line. -/
theorem GE.region_lsub_pair {nf : ℕ} {Γ : CutGraph nf} (p : GE.PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (h : Fin Γ.g.nH) (hs : t.lsub (Γ.g.pair h) = t.lsub h) :
    (GE.pairRegionTerm p A t).lsub (Γ.g.pair h) = (GE.pairRegionTerm p A t).lsub h := by
  change (if Γ.g.vtx (Γ.g.pair h) ∉ A ∧ Γ.g.vtx (Γ.g.pair (Γ.g.pair h)) ∉ A then
      (hardSub t.route A).comp (t.lsub (Γ.g.pair h)) else t.lsub (Γ.g.pair h)) =
    if Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A then (hardSub t.route A).comp (t.lsub h) else t.lsub h
  rw [Γ.g.pair_invol, hs]
  exact if_congr and_comm rfl rfl

/-- **[R.15a.3.p2.v150b]** The regulated coefficient vanishes on a line that sees no transverse momentum. -/
theorem GE.ltCoeff_zero_of_apply {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH)
    (hz : ∀ L j, ((t.lsub h).apply L j).perp = 0) : GE.ltCoeff t dir h = 0 := by
  simp [GE.ltCoeff, GE.Term.propMom, GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, hz]

/-- **[R.15a.3.p2.v150c]** The gluon `3`–`4` with the K-mark at the end `9`, after B133 (A). -/
theorem vertexLeft_gluonTermsD_kGluon_vtx (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .kGluon) :
    ∃ (c : ℂ) (k : LC) (x : ℂ), GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
      .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])]))] :=
  ⟨_, _, _, GE.gluonTermsD_kGluon_pair_vtx t H η 4 rfl (by rw [h4]; simp) h9
    (GE.lcNeg (t.vertexMom 9 H.loops)) (by simp [GE.lcNeg])⟩

/-- **[R.15a.3.p2.v150d]** The hard one-cut value [R.15a.3.p2.v92g] of a term and of its mirror. -/
theorem antiVertexLeft_hardFrameValue (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (o u : Fin (CtGraphs.vertexLeftQ true f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f))
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hpre : ∀ L, GE.preIntegrandD t ⟨Pi.single u 1, L, 0, true⟩ η (4 - 2 * 0) =
      GE.preIntegrandD (antiMirror f t) (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η (4 - 2 * 0)) :
    GE.hardFrameValue t (7 : Fin 12) o u ℓ 0 0 v η = GE.hardFrameValue (antiMirror f t) (7 : Fin 12) o u ℓ 0 0 v η := by
  unfold GE.hardFrameValue
  simp only [hpre]
  rfl

/-- **[R.15a.3.p2.v150e]** The fields that a region term keeps. -/
theorem GE.region_fields {nf : ℕ} {Γ : CutGraph nf} (p : GE.PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    (GE.pairRegionTerm p A t).kin = t.kin ∧ (GE.pairRegionTerm p A t).ins = t.ins ∧
      (GE.pairRegionTerm p A t).res = t.res := ⟨rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v150f]** The hard value of a term with the target projection is that of its mirror. -/
theorem antiVertexLeft_hardFrameValue_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (m : GE.Term (CtGraphs.vertexLeft f)) (hm : antiMirror f t = m) (hp : t.pairProj = [.quark 0 1])
    (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h4 : m.gnum 4 = .feynman)
    (h9 : m.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (o u : Fin (CtGraphs.vertexLeftQ true f).g.loops) (h7 : GE.ltCoeff t.factorTerm (Pi.single u 1) 7 = 0)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    GE.hardFrameValue t (7 : Fin 12) o u ℓ 0 0 v η = GE.hardFrameValue m (7 : Fin 12) o u ℓ 0 0 v η := by
  subst hm
  refine antiVertexLeft_hardFrameValue f t o u ℓ v η fun L => ?_
  obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f (antiMirror f t).factorTerm
    (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η h4 h9 hξ
  exact antiVertexLeft_preIntegrandD_target f t hp hpdf _ rfl η _ _ (Or.inr rfl) e e hins hres h8 h6 h7 he

/-- **[R.15a.3.p2.v150g]** The hard value of a term with the inner projection is that of its mirror. -/
theorem antiVertexLeft_hardFrameValue_pair (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (m : GE.Term (CtGraphs.vertexLeft f)) (hm : antiMirror f t = m) (hp : t.pairProj = [.quark 2 1])
    (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h4 : m.gnum 4 = .feynman)
    (h9 : m.gnum 9 = .kGluon) (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (o u : Fin (CtGraphs.vertexLeftQ true f).g.loops) (h5 : ∀ L j, ((t.lsub 5).apply L j).perp = 0)
    (h7 : ∀ L j, ((t.lsub 7).apply L j).perp = 0)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    GE.hardFrameValue t (7 : Fin 12) o u ℓ 0 0 v η = GE.hardFrameValue m (7 : Fin 12) o u ℓ 0 0 v η := by
  subst hm
  refine antiVertexLeft_hardFrameValue f t o u ℓ v η fun L => ?_
  obtain ⟨e, k, x, he⟩ := vertexLeft_gluonTermsD_kGluon_vtx f (antiMirror f t).factorTerm
    (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η h4 h9
  exact antiVertexLeft_preIntegrandD_pair_lin f t hp hpdf _ η _ _ _ _ hins hres h8 h6
    (GE.ltCoeff_zero_of_apply t.factorTerm _ 5 h5) (GE.ltCoeff_zero_of_apply t.factorTerm _ 7 h7) he

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v150]** The inputs at `ε = 0` of the four terms on `antiVertexLeft` are those of the mirror. -/
theorem antiVertexLeft_uvBarInput (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hh : b.hardPlus = none)
    {o u : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame true f) b.route 1 o u) (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) :
    GE.uvBarInput b u ℓ 0 = GE.uvBarInput (antiMirror f b) u ℓ 0 ∧
      GE.uvBarInput (GE.pairRegionTerm (.quark 0 1) {0} b) u ℓ 0 = GE.uvBarInput (vertexLeftT0 f (antiMirror f b)) u ℓ 0 ∧
      GE.uvBarInput (GE.pairRegionTerm (.quark 2 1) {0, 3} b) u ℓ 0 = GE.uvBarInput (vertexLeftT1 f (antiMirror f b)) u ℓ 0 ∧
      GE.uvBarInput (GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)) u ℓ 0 =
        GE.uvBarInput (vertexLeftT01 f (antiMirror f b)) u ℓ 0 := by
  have hC' := centre_antiMirror hC
  have c := vertexLeftQ_oneCut true f b hC
  have c' := vertexLeftQ_oneCut false f (antiMirror f b) hC'
  have c1 := c.region (.quark 2 1) {0, 3}
  have m0 : antiMirror f (GE.pairRegionTerm (.quark 0 1) {0} b) = vertexLeftT0 f (antiMirror f b) :=
    antiMirror_region f b 0 1 {0} c c'
  have m1 : antiMirror f (GE.pairRegionTerm (.quark 2 1) {0, 3} b) = vertexLeftT1 f (antiMirror f b) :=
    antiMirror_region f b 2 1 {0, 3} c c'
  have m2 : antiMirror f (GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)) =
      vertexLeftT01 f (antiMirror f b) :=
    (antiMirror_region f _ 0 1 {0} c1 (by rw [m1]; exact c'.region (.quark 2 1) {0, 3})).trans (by rw [m1]; rfl)
  have hU := fun v η => vertexLeftQ_uvBarPoint_regions true f (hl _) hC ℓ 0 0 v η
  have hU' := fun v η => vertexLeftQ_uvBarPoint_regions false f (b := antiMirror f b) (hl _) hC' ℓ 0 0 v η
  have s8 : b.lsub 8 = b.lsub 5 := by rw [hl, hl]
  have s6 : b.lsub 6 = b.lsub 2 := by rw [hl, hl]
  have s8' := GE.region_lsub_pair (.quark 2 1) {0, 3} b (5 : Fin 12) s8
  have s6' := GE.region_lsub_pair (.quark 2 1) {0, 3} b (2 : Fin 12) s6
  obtain ⟨g0, -, -, -, -⟩ := vertexLeft_region_marks f (.quark 0 1) (antiMirror f b)
  obtain ⟨-, g4, g9, -, -⟩ := vertexLeft_region_marks f (.quark 2 1) (antiMirror f b)
  obtain ⟨g0', -, -, -, -⟩ := vertexLeft_region_marks f (.quark 0 1) (vertexLeftT1 f (antiMirror f b))
  have p0 : (GE.pairRegionTerm (.quark 0 1) {0} b).pairProj = [.quark 0 1] := by
    simp [GE.pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, hp]
  have p1 : (GE.pairRegionTerm (.quark 2 1) {0, 3} b).pairProj = [.quark 2 1] := by
    simp [GE.pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, hp]
  have p2 : (GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)).pairProj = [.quark 2 1] :=
    (addPair_of_not_disjoint _ ((overlapsPair_of_single _ p1).trans rfl)).trans p1
  have hid : ∀ h L, (b.lsub h).apply L = L := fun h L => by rw [hl, GE.MomSub.id_apply]
  have a1 : ∀ h : Fin 12, h = 5 ∨ h = 7 → ∀ L j,
      (((GE.pairRegionTerm (.quark 2 1) {0, 3} b).lsub h).apply L j).perp = 0 := by
    intro h hh L j
    rw [GE.pairRegionTerm_lsub_apply, ite_eq_left]
    · rfl
    · refine ⟨?_, by rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex]; exact Finset.mem_univ _⟩
      rcases hh with rfl | rfl <;> simp
  have a2 : ∀ h : Fin 12, h = 5 ∨ h = 7 → ∀ L j,
      (((GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)).lsub h).apply L j).perp = 0 := by
    intro h hh L j
    rw [GE.pairRegionTerm_lsub_apply]
    split_ifs
    · rfl
    · exact a1 h hh L j
  refine ⟨antiVertexLeft_uvBarInput_zero f _ _ u ℓ fun v η => ?_, antiVertexLeft_uvBarInput_zero f _ _ u ℓ fun v η => ?_,
    antiVertexLeft_uvBarInput_zero f _ _ u ℓ fun v η => ?_, antiVertexLeft_uvBarInput_zero f _ _ u ℓ fun v η => ?_⟩
  · have h7 : GE.ltCoeff b.factorTerm (Pi.single u 1) 7 = 0 := by
      rw [GE.ltCoeff_eq_sum b.factorTerm _ 7 (hl 7), Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp),
        show b.factorTerm.route.loopCoeff 7 u = 0 from hC.cu]
      simp
    refine (GE.uvBarPoint_exact c hh (hl _) ℓ 0 0 v η).trans
      (Eq.trans ?_ (GE.uvBarPoint_exact c' hh (hl _) ℓ 0 0 v η).symm)
    have hpre : ∀ L, GE.preIntegrandD b ⟨Pi.single u 1, L, 0, true⟩ η (4 - 2 * 0) =
        GE.preIntegrandD (antiMirror f b) (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η (4 - 2 * 0) := fun L => by
      obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f (antiMirror f b).factorTerm
        (mirrorSplit ⟨Pi.single u 1, L, 0, true⟩) η h4 h9 hξ
      exact antiVertexLeft_preIntegrandD_none f b hp hpdf _ rfl η _ _ (Or.inr rfl) e e hins hres s8 s6 h7 he
    simp only [hpre]
    rfl
  · refine (hU v η).1.trans (Eq.trans ?_ (hU' v η).1.symm)
    have h7 := (GE.OneCut.slope_hard (c.region (.quark 0 1) {0}) (GE.region_lsub (.quark 0 1)
      (vertexLeftQ_cut_outside true f {0} (Or.inl rfl)).1
      (c.mem_inflow (CtGraphs.vertexLeftQFrame true f) (10 : Fin 12) (vertexLeftQ_cut_outside true f {0} (Or.inl rfl)).2 rfl
        (by simp [CtGraphs.vertexLeftQFrame])) (fun L => by rw [hid]))).2
    exact antiVertexLeft_hardFrameValue_target f _ _ m0 p0 hpdf hins hres ((congrFun g0 4).trans h4)
      ((congrFun g0 9).trans h9) hξ (GE.region_lsub_pair _ _ b (5 : Fin 12) s8)
      (GE.region_lsub_pair _ _ b (2 : Fin 12) s6) o u h7 ℓ v η
  · refine (hU v η).2.1.trans (Eq.trans ?_ (hU' v η).2.1.symm)
    exact antiVertexLeft_hardFrameValue_pair f _ _ m1 p1 hpdf hins hres (g4.trans h4) g9 s8' s6' o u
      (a1 5 (Or.inl rfl)) (a1 7 (Or.inr rfl)) ℓ v η
  · refine (hU v η).2.2.trans (Eq.trans ?_ (hU' v η).2.2.symm)
    have s8'' := GE.region_lsub_pair (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b) (5 : Fin 12) s8'
    have s6'' := GE.region_lsub_pair (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b) (2 : Fin 12) s6'
    exact antiVertexLeft_hardFrameValue_pair f _ _ m2 p2 hpdf hins hres ((congrFun g0' 4).trans (g4.trans h4))
      ((congrFun g0' 9).trans g9) s8'' s6''
      o u (a2 5 (Or.inl rfl)) (a2 7 (Or.inr rfl)) ℓ v η

/-- **[R.15a.3.p2.v151] The `l⁻` integrals on `antiVertexLeft`, term by term** ([R.15a.3.p2.v113g]–[R.15a.3.p2.v113i]):
`cB`, `−cB₀`, `2cB₀`, `0`, with `c`, `B`, `B₀` those of the mirror (target `C T C`). -/
theorem antiVertexLeft_integral_uvLogCoeff (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hv4 : b.vsub 4 = GE.MomSub.id _) (hh : b.hardPlus = none) {o u : Fin (CtGraphs.vertexLeftQ true f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame true f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0) (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (x : EuclideanSpace ℝ (Fin 2)) :
    (VertexLeftOuter f (antiMirror f b) o u (ℓ o).1 →
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput b u (Function.update ℓ u (l, x)) 0) =
        vertexLeftC f (antiMirror f b) * vertexLeftTree f (antiMirror f b) o u ℓ) ∧
    (VertexLeftOuter f (vertexLeftT1 f (antiMirror f b)) o u (ℓ o).1 →
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput (GE.pairRegionTerm (.quark 0 1) {0} b) u (Function.update ℓ u (l, x)) 0) =
        -(vertexLeftC f (antiMirror f b) * vertexLeftTreeHard f (vertexLeftT0 f (antiMirror f b)) o u ℓ) ∧
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput (GE.pairRegionTerm (.quark 2 1) {0, 3} b) u (Function.update ℓ u (l, x)) 0) =
        2 * (vertexLeftC f (antiMirror f b) * vertexLeftTreeHard f (vertexLeftT0 f (antiMirror f b)) o u ℓ) ∧
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput (GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)) u
        (Function.update ℓ u (l, x)) 0) = 0) := by
  have E := fun ℓ => antiVertexLeft_uvBarInput f b hp hpdf hins hres h4 h9 hξ hl hh hC ℓ
  have hC' := centre_antiMirror hC
  have hp' : (antiMirror f b).pairProj = [] := by change List.map _ _ = _; rw [hp]; rfl
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg uvLogCoeff (E _).1)).trans ?_
    exact (vertexLeft_integral_uvLogCoeff_exact f (antiMirror f b) hp' hpdf hins (fun _ => rfl) h4 h9 hξ hv hl hh hC'
      hq2 hq4 hq5 ℓ x ho).2
  · have r := vertexLeft_integral_uvLogCoeff_regions f (antiMirror f b) hp' hpdf hins (fun _ => rfl) h4 h9 hξ hv hl hv4 hC'
      hq2 hq4 hq5 ℓ x ho
    refine ⟨(integral_congr_ae (ae_of_all _ fun l => congrArg uvLogCoeff (E _).2.1)).trans ?_,
      (integral_congr_ae (ae_of_all _ fun l => congrArg uvLogCoeff (E _).2.2.1)).trans r.1.2,
      (integral_congr_ae (ae_of_all _ fun l => congrArg uvLogCoeff (E _).2.2.2)).trans
        ((integral_congr_ae r.2).trans (integral_zero _ _))⟩
    exact (vertexLeft_integral_uvLogCoeff_target f (antiMirror f b) hp' hpdf hins (fun _ => rfl) h4 h9 hξ hv hl hv4 hC'
      hq2 hq4 hq5 ℓ x ho).2

end DISFact
