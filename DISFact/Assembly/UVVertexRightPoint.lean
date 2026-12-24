import DISFact.Assembly.UVVertexRightRegion
import DISFact.Assembly.UVCancelAntiLeftInput

/-!
# [R.15a.3.p2] The pointwise UV inputs of the Right vertex graphs are conjugates of the mirror's (B62 V9.5, step r4)

The conjugation identity [R.15a.3.p2.v232c] for the three region terms of a term `b` without substitutions, and the step from the hard
one-cut values to `uvBarPoint` [GE.E30b] at `ε = 0`, `l_reg² = 0`. The assembly for the three terms is open.
-/

namespace DISFact

open Chain DISFact.GE CtGraphs MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v235]** The dimension at `ε = 0` is real. -/
theorem conj_dim_zero : conj ((4 : ℂ) - 2 * 0) = 4 - 2 * 0 := by simp [map_ofNat]

/-- **[R.15a.3.p2.v235]** The data of a term that the conjugation lemmas use. -/
structure RightData {a : Bool} {f : Fin th.nf} (t : Term (vertexRightQ a f)) : Prop where
  pdf : t.kin.pdf = none
  ins : ∀ h, t.ins h = 1
  res : ∀ e, t.res e = none
  l9 : t.lsub (9 : Fin 12) = t.lsub (4 : Fin 12)
  l11 : t.lsub (11 : Fin 12) = t.lsub (7 : Fin 12)
  l3 : t.lsub (3 : Fin 12) = t.lsub (10 : Fin 12)
  g4 : t.gnum (4 : Fin 12) = .feynman

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v235a]** [R.15a.3.p2.v232c] for a term with the target projection. -/
theorem preConj_target (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (D : RightData t) (hp : t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12)])
    (u : Fin (12 / 2 + 1 - 5)) (η : ℝ) (h5 : ltCoeff t.factorTerm (Pi.single u 1) (5 : Fin 12) = 0) (h9 : t.gnum (9 : Fin 12) = .feynman)
    (hξ : t.kin.gaugeParam = 1) : PreConj t u η := by
  cases a <;> intro L D' H
  · have e := vertexRight_preIntegrandD_target f t hp D.pdf H rfl η (4 - 2 * 0) (Or.inr rfl) D.ins D.res D.l9 h5 D.g4 h9 hξ
    rw [conj_dim_zero] at e
    exact e
  · have e := antiVertexRight_preIntegrandD_target f t hp D.pdf H rfl η (4 - 2 * 0) (Or.inr rfl) D.ins D.res D.l9 D.l11 D.l3 h5 D.g4 h9 hξ
    rw [conj_dim_zero] at e
    exact e

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v235b]** [R.15a.3.p2.v232c] for a term with the inner projection. -/
theorem preConj_pair (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (D : RightData t) (hp : t.pairProj = [.quark (0 : Fin 12) (3 : Fin 12)])
    (u : Fin (12 / 2 + 1 - 5)) (η : ℝ) (h5 : ltCoeff t.factorTerm (Pi.single u 1) (5 : Fin 12) = 0)
    (h7 : ltCoeff t.factorTerm (Pi.single u 1) (7 : Fin 12) = 0) (h9 : t.gnum (9 : Fin 12) = .kGluon) : PreConj t u η := by
  cases a <;> intro L D' H
  · have e := vertexRight_preIntegrandD_pair f t hp D.pdf H η (4 - 2 * 0) D.ins D.res D.l9 h5 h7 D.g4 h9
    rw [conj_dim_zero] at e
    exact e
  · have e := antiVertexRight_preIntegrandD_pair f t hp D.pdf H η (4 - 2 * 0) D.ins D.res D.l9 D.l11 D.l3 h5 h7 D.g4 h9
    rw [conj_dim_zero] at e
    exact e

/-- **[R.15a.3.p2.v236]** The marks of the region terms at the gluon ends `4`, `9`. -/
theorem rightRegion_marks (a : Bool) (f : Fin th.nf) (p : PairProj (vertexRightQ a f)) (t : Term (vertexRightQ a f)) :
    (pairRegionTerm p {0} t).gnum (4 : Fin 12) = t.gnum (4 : Fin 12) ∧ (pairRegionTerm p {0} t).gnum (9 : Fin 12) = t.gnum (9 : Fin 12) ∧
      (pairRegionTerm p {0, 3} t).gnum (4 : Fin 12) = t.gnum (4 : Fin 12) ∧ (pairRegionTerm p {0, 3} t).gnum (9 : Fin 12) = .kGluon := by
  refine ⟨(region_gnum_eq p _ t (4 : Fin 12) False _ ?_ rfl).trans (ite_eq_right id), (region_gnum_eq p _ t (9 : Fin 12) False _ ?_ rfl).trans (ite_eq_right id),
    (region_gnum_eq p _ t (4 : Fin 12) False _ ?_ rfl).trans (ite_eq_right id), (region_gnum_eq p _ t (9 : Fin 12) True _ ?_ rfl).trans (ite_eq_left trivial)⟩ <;>
  cases a <;> simp [hardAttach, FieldKind.dual]

/-- **[R.15a.3.p2.v236a]** A region term keeps the data, if its mark at `4` is kept. -/
theorem RightData.region {a : Bool} {f : Fin th.nf} {t : Term (vertexRightQ a f)} (D : RightData t) (p : PairProj (vertexRightQ a f))
    (A : Finset (Fin 5)) (h : (pairRegionTerm p A t).gnum (4 : Fin 12) = t.gnum (4 : Fin 12)) : RightData (pairRegionTerm p A t) where
  pdf := D.pdf
  ins := D.ins
  res := D.res
  l9 := region_lsub_pair p A t (4 : Fin 12) D.l9
  l11 := region_lsub_pair p A t (7 : Fin 12) D.l11
  l3 := region_lsub_pair p A t (10 : Fin 12) D.l3
  g4 := h.trans D.g4

/-- **[R.15a.3.p2.v236b]** Behind the vertex, the lines `5`, `7` of the region term of `{0, 3}` see no transverse momentum. -/
theorem rightRegion_perp (a : Bool) (f : Fin th.nf) (p : PairProj (vertexRightQ a f)) (t : Term (vertexRightQ a f)) (h : Fin 12)
    (hh : h = 5 ∨ h = 7) (L : FullLoop (vertexRightQ a f)) (j) : (((pairRegionTerm p {0, 3} t).lsub h).apply L j).perp = 0 := by
  rw [pairRegionTerm_lsub_apply, ite_eq_left]
  · rfl
  · refine ⟨?_, by rw [inflowLoops_vertexRightQ_targetVertex]; exact Finset.mem_univ _⟩
    rcases hh with rfl | rfl <;> simp

/-- **[R.15a.3.p2.v236c]** The same after a further region term. -/
theorem rightRegion_perp' (a : Bool) (f : Fin th.nf) (p p' : PairProj (vertexRightQ a f)) (t : Term (vertexRightQ a f)) (h : Fin 12)
    (hh : h = 5 ∨ h = 7) (L : FullLoop (vertexRightQ a f)) (j) :
    (((pairRegionTerm p {0} (pairRegionTerm p' {0, 3} t)).lsub h).apply L j).perp = 0 := by
  rw [pairRegionTerm_lsub_apply]
  split_ifs
  · rfl
  · exact rightRegion_perp a f p' t h hh L j

/-- **[R.15a.3.p2.v236d]** From the hard one-cut values to the pointwise UV inputs. -/
theorem uvBarPoint_conj_of_hard (a : Bool) (f : Fin th.nf) (T : Term (vertexRightQ a f)) (M : Term (vertexLeftQ a f))
    (hm : rightMirror a f T = M) (o u : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (U : uvBarPoint T u ℓ 0 0 v η = hardFrameValue T (5 : Fin 12) o u ℓ 0 0 v η)
    (V : uvBarPoint M u (negLF ℓ) 0 0 (-v) η = hardFrameValue M (7 : Fin 12) o u (negLF ℓ) 0 0 (-v) η) (h : PreConj T u η)
    (hl : FrameLimit (rightMirror a f T) o u (negLF ℓ) (-v) η (coefR T 5 o * (T.route.qCoeff (5 : Fin 12) * T.factorTerm.kin.q.plus))) :
    uvBarPoint T u ℓ 0 0 v η = conj (uvBarPoint M u (negLF ℓ) 0 0 (-v) η) := by
  subst hm
  exact U.trans ((hardFrameValue_conj a f T o u ℓ v η h hl).trans (congrArg conj V.symm))

/-- **[R.15a.3.p2.v236e]** [R.15a.3.p2.v235b] from the lines `5`, `7` without transverse momentum. -/
theorem preConj_pair_perp (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (D : RightData t)
    (hp : t.pairProj = [.quark (0 : Fin 12) (3 : Fin 12)]) (u : Fin (12 / 2 + 1 - 5)) (η : ℝ)
    (h : ∀ h : Fin 12, h = 5 ∨ h = 7 → ∀ L j, ((t.lsub h).apply L j).perp = 0) (h9 : t.gnum (9 : Fin 12) = .kGluon) : PreConj t u η :=
  preConj_pair a f t D hp u η (ltCoeff_zero_of_apply t.factorTerm _ (5 : Fin 12) (h 5 (Or.inl rfl)))
    (ltCoeff_zero_of_apply t.factorTerm _ (7 : Fin 12) (h 7 (Or.inr rfl))) h9

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v236f]** [R.15a.3.p2.v232c] for `T_{0} b`. -/
theorem preConj_T0 (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (D : RightData b) (hp : b.pairProj = [])
    (h9 : b.gnum (9 : Fin 12) = .feynman) (hξ : b.kin.gaugeParam = 1) (hl : ∀ h, b.lsub h = MomSub.id _) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) (η : ℝ) : PreConj (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} b) u η := by
  obtain ⟨g4, g9, -, -⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (1 : Fin 12)) b
  have c := vertexRightQ_oneCut a f b hC
  have p0 : (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} b).pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] := by
    rw [(region_same _ _ b).2.2.2.2.2.2.2.2, hp]; rfl
  have x := vertexRightQ_cut_outside a f {0} (Or.inl rfl)
  have s0 := (OneCut.slope_hard (c.region (.quark (0 : Fin 12) (1 : Fin 12)) {0}) (region_lsub (.quark (0 : Fin 12) (1 : Fin 12)) x.1
    (c.mem_inflow (vertexRightQFrame a f) (6 : Fin 12) x.2 rfl (by simp [vertexRightQFrame]))
    (fun L => by rw [hl, MomSub.id_apply]))).2
  exact preConj_target a f _ (D.region _ _ g4) p0 u η s0 (g9.trans h9) hξ

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v236g]** [R.15a.3.p2.v232c] for `T_{0,3} b` and `T_{0} T_{0,3} b`. -/
theorem preConj_T1 (a : Bool) (f : Fin th.nf) (b : Term (vertexRightQ a f)) (D : RightData b) (hp : b.pairProj = [])
    (u : Fin (12 / 2 + 1 - 5)) (η : ℝ) : PreConj (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b) u η ∧ PreConj (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)) u η := by
  obtain ⟨-, -, k4, k9⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (3 : Fin 12)) b
  obtain ⟨n4, n9, -, -⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (1 : Fin 12)) (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)
  have D1 := D.region (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} k4
  have p1 : (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b).pairProj = [.quark (0 : Fin 12) (3 : Fin 12)] := by
    rw [(region_same _ _ b).2.2.2.2.2.2.2.2, hp]; rfl
  have p2 : (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)).pairProj = [.quark (0 : Fin 12) (3 : Fin 12)] := by
    rw [(region_same _ _ (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)).2.2.2.2.2.2.2.2, p1]; rfl
  exact ⟨preConj_pair_perp a f (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b) D1 p1 u η (rightRegion_perp a f (.quark (0 : Fin 12) (3 : Fin 12)) b) k9,
    preConj_pair_perp a f (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)) (D1.region (.quark (0 : Fin 12) (1 : Fin 12)) {0} n4) p2 u η
      (rightRegion_perp' a f (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12)) b) (n9.trans k9)⟩

end DISFact
