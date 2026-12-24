import DISFact.Assembly.UVCancelVertexFrame
import DISFact.Assembly.UVCancelVertexLeftRemQ
import DISFact.Assembly.UVCancelVertexRight

/-!
# [R.15a.3.p2.v92] The pointwise UV input of the four region terms on the vertex skeletons

[R.15a.3.p2.v91], [R.15a.3.p2.v91i] for `b`, `T_{0} b`, `T_{0,3} b`, `T_{0} (T_{0,3} b)` of
[R.15a.3.p2.v89] on `vertexLeftQ a f`, and for the same four terms on `vertexRightQ a f`: `b` has the
exact cut line, the three region terms share one frame (cut quark at `r q̂`, blob at `∓ r q̂⁺`).
-/

namespace DISFact

open MeasureTheory Filter Topology CtGraphs DISFact.GE

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v92a] The region term** [RG.11.d8] of one quark pair: the shape of the summands of
[R.15a.3.p2.v89]. -/
noncomputable abbrev pairRegionTerm (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ) : Term Γ :=
  addPair p (kGluonsExcept A ∅ (onShellHard (momProj A t)))

/-- **[R.15a.3.p2.v92b]** The one-cut frame passes to a region term. -/
theorem OneCut.region {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops} (h : OneCut t c o u)
    (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) : OneCut (pairRegionTerm p A t) c o u :=
  ⟨h.reps, h.ne, h.all, h.co, h.cu, h.eik, h.tgt⟩

/-- **[R.15a.3.p2.v92b]** A region term is on shell at the outer loop. -/
theorem OneCut.region_hardPlus {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops}
    (h : OneCut t c o u) (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) :
    (pairRegionTerm p A t).hardPlus = some o :=
  targetLoop_eq_of_oneCut (t := momProj A t) h.reps h.ne_zero
    (fun j hj => by
      have : j = u := (h.all j).resolve_left hj
      rw [this]; exact h.cu) h.eik

/-- **[R.15a.3.p2.v92c]** On a cut line outside `A`, a region term sees only the plus component of an
inflow loop, if the term before saw this loop or its plus component. -/
theorem region_lsub {t : Term Γ} {c : Fin Γ.g.nH} {o : Fin Γ.g.loops} (p : PairProj Γ)
    {A : Finset (Fin Γ.g.nV)} (hc : Γ.g.vtx c ∉ A ∧ Γ.g.vtx (Γ.g.pair c) ∉ A)
    (ho : o ∈ inflowLoops t.route A) (hprev : ∀ L, ((t.lsub c).apply L o).plus = (L o).plus)
    (L : FullLoop Γ) : ((pairRegionTerm p A t).lsub c).apply L o = ⟨(L o).plus, 0, 0⟩ := by
  change ((if Γ.g.vtx c ∉ A ∧ Γ.g.vtx (Γ.g.pair c) ∉ A then
    (hardSub t.route A).comp (t.lsub c) else t.lsub c) : MomSub Γ).apply L o = _
  rw [if_pos hc, MomSub.apply_comp, hardSub_apply, if_pos ho]
  simp only [LC.collinearProj, hprev]

/-- **[R.15a.3.p2.v92d]** A loop of a hard attachment is an inflow loop [RG.11.d3], in a frame: the
attachment has `β = 0`, `α ≠ 0`. -/
theorem OneCut.mem_inflow {t : Term Γ} (F : TwoLoopFrame Γ) {o u : Fin Γ.g.loops}
    (h : OneCut t F.c o u) {A : Finset (Fin Γ.g.nV)} (e : Fin Γ.g.nH) (he : e ∈ hardAttach Γ A)
    (hb : F.β e = 0) (ha : F.α e ≠ 0) : o ∈ inflowLoops t.route A := by
  simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨e, he, ?_⟩
  have := F.eq _ (t.route.conserved o) e
  rw [this, hb, zero_mul, add_zero]
  exact mul_ne_zero ha h.ne_zero

/-- **[R.15a.3.p2.v92g] The hard one-cut value:** the right side of [R.15a.3.p2.v91i] for the term
`t`, cut line `c`, outer loop `o`, UV loop `u`. -/
noncomputable def hardFrameValue (t : Term Γ) (c : Fin Γ.g.nH) (o u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
      ((LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) *
        preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v
          (-(t.route.loopCoeff c o * (t.route.qCoeff c * t.factorTerm.kin.q.plus))) y, lsq, true⟩
          η (4 - 2 * ε))

/-- **[R.15a.3.p2.v92g]** [R.15a.3.p2.v91i] for a region term in a frame, from a hard attachment `e` of
`A` with `β = 0`, `α ≠ 0`. -/
theorem uvBarPoint_pairRegionTerm (F : TwoLoopFrame Γ) {t : Term Γ} {o u : Fin Γ.g.loops}
    (h : OneCut t F.c o u) (p : PairProj Γ) {A : Finset (Fin Γ.g.nV)}
    (hc : Γ.g.vtx F.c ∉ A ∧ Γ.g.vtx (Γ.g.pair F.c) ∉ A) {e : Fin Γ.g.nH}
    (he : e ∈ hardAttach Γ A) (hb : F.β e = 0) (ha : F.α e ≠ 0)
    (hprev : ∀ L, ((t.lsub F.c).apply L o).plus = (L o).plus) (ℓ : LoopMomenta Γ) (ε : ℂ)
    (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint (pairRegionTerm p A t) u ℓ ε lsq v η =
      hardFrameValue (pairRegionTerm p A t) F.c o u ℓ ε lsq v η :=
  uvBarPoint_hard (h.region p A) (h.region_hardPlus p A)
    (region_lsub p hc (h.mem_inflow F e he hb ha) hprev) ℓ ε lsq v η

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v92e]** The one-cut frame of a term on `vertexLeftQ a f` at a shell centre: the cut
line is `7`. -/
theorem vertexLeftQ_oneCut (a : Bool) (f : Fin th.nf) (t : GE.Term (vertexLeftQ a f)) {κ : ℤ}
    {o u : Fin (vertexLeftQ a f).g.loops} (hC : Centre (vertexLeftQFrame a f) t.route κ o u) :
    OneCut t (vertexLeftQFrame a f).c o u :=
  OneCut.of_centre (vertexLeftQFrame a f) (vertexLeftQ_cutReps a f)
    (Canon.hasCutWilson_eq_false_of_isDIS (vertexLeftQ_isDIS a f).1.toIsDISBase) hC (by
      intro h hh
      fin_cases h <;> first | rfl | exact absurd hh (by simp))

/-- **[R.15a.3.p2.v92e]** The one-cut frame of a term on `vertexRightQ a f` at a shell centre: the
cut line is `5`. -/
theorem vertexRightQ_oneCut (a : Bool) (f : Fin th.nf) (t : GE.Term (vertexRightQ a f)) {κ : ℤ}
    {o u : Fin (vertexRightQ a f).g.loops} (hC : Centre (vertexRightQFrame a f) t.route κ o u) :
    OneCut t (vertexRightQFrame a f).c o u :=
  OneCut.of_centre (vertexRightQFrame a f) (vertexRightQ_cutReps a f)
    (Canon.hasCutWilson_eq_false_of_isDIS (vertexRightQ_isDIS a f).1.toIsDISBase) hC (by
      intro h hh
      fin_cases h <;> first | rfl | exact absurd hh (by simp))

/-- **[R.15a.3.p2.v92f]** The cut line `7` of `vertexLeftQ a f` is outside `{0}` and `{0, 3}`, and the
right target line `10` is a hard attachment of both. -/
theorem vertexLeftQ_cut_outside (a : Bool) (f : Fin th.nf) (A : Finset (Fin 5))
    (hA : A = {0} ∨ A = {0, 3}) :
    ((vertexLeftQ a f).g.vtx (7 : Fin 12) ∉ A ∧
      (vertexLeftQ a f).g.vtx ((vertexLeftQ a f).g.pair (7 : Fin 12)) ∉ A) ∧
      (10 : Fin 12) ∈ hardAttach (vertexLeftQ a f) A := by
  rcases hA with rfl | rfl <;> simp [hardAttach]

/-- **[R.15a.3.p2.v92f]** The cut line `5` of `vertexRightQ a f` is outside `{0}` and `{0, 3}`, and the
left target line `6` is a hard attachment of both. -/
theorem vertexRightQ_cut_outside (a : Bool) (f : Fin th.nf) (A : Finset (Fin 5))
    (hA : A = {0} ∨ A = {0, 3}) :
    ((vertexRightQ a f).g.vtx (5 : Fin 12) ∉ A ∧
      (vertexRightQ a f).g.vtx ((vertexRightQ a f).g.pair (5 : Fin 12)) ∉ A) ∧
      (6 : Fin 12) ∈ hardAttach (vertexRightQ a f) A := by
  rcases hA with rfl | rfl <;> simp [hardAttach]

/-- **[R.15a.3.p2.v92] The three region terms on `vertexLeftQ a f`** (`T_{0} b`, `T_{0,3} b`,
`T_{0} (T_{0,3} b)` for a term `b` without line substitution on the cut line `7`): the pointwise UV
input [GE.E30b] of each is the hard one-cut value [R.15a.3.p2.v92g]. For `b` itself see
[R.15a.3.p2.v91]. -/
theorem vertexLeftQ_uvBarPoint_regions (a : Bool) (f : Fin th.nf) {b : GE.Term (vertexLeftQ a f)}
    (hl : b.lsub (vertexLeftQFrame a f).c = MomSub.id _) {κ : ℤ}
    {o u : Fin (vertexLeftQ a f).g.loops} (hC : Centre (vertexLeftQFrame a f) b.route κ o u)
    (ℓ : LoopMomenta (vertexLeftQ a f)) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint (pairRegionTerm (.quark 0 1) {0} b) u ℓ ε lsq v η =
        hardFrameValue (pairRegionTerm (.quark 0 1) {0} b) (vertexLeftQFrame a f).c o u ℓ ε lsq v η ∧
      uvBarPoint (pairRegionTerm (.quark 2 1) {0, 3} b) u ℓ ε lsq v η =
        hardFrameValue (pairRegionTerm (.quark 2 1) {0, 3} b) (vertexLeftQFrame a f).c o u
          ℓ ε lsq v η ∧
      uvBarPoint (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b)) u ℓ ε lsq v η =
        hardFrameValue (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 2 1) {0, 3} b))
          (vertexLeftQFrame a f).c o u ℓ ε lsq v η := by
  have h := vertexLeftQ_oneCut a f b hC
  obtain ⟨c0, e0⟩ := vertexLeftQ_cut_outside a f {0} (Or.inl rfl)
  obtain ⟨c1, e1⟩ := vertexLeftQ_cut_outside a f {0, 3} (Or.inr rfl)
  have hb : (vertexLeftQFrame a f).β (10 : Fin 12) = 0 := rfl
  have ha : (vertexLeftQFrame a f).α (10 : Fin 12) ≠ 0 := by
    simp [vertexLeftQFrame]
  have hp : ∀ L, ((b.lsub (vertexLeftQFrame a f).c).apply L o).plus = (L o).plus := fun L => by
    rw [hl, MomSub.id_apply]
  refine ⟨uvBarPoint_pairRegionTerm _ h _ c0 e0 hb ha hp ℓ ε lsq v η,
    uvBarPoint_pairRegionTerm _ h _ c1 e1 hb ha hp ℓ ε lsq v η,
    uvBarPoint_pairRegionTerm _ (h.region _ _) _ c0 e0 hb ha (fun L => ?_) ℓ ε lsq v η⟩
  rw [region_lsub _ c1 (h.mem_inflow _ _ e1 hb ha) hp]

/-- **[R.15a.3.p2.v92] The three region terms on `vertexRightQ a f`** (`T_{0} b`, `T_{0,3} b`,
`T_{0} (T_{0,3} b)` for a term `b` without line substitution on the cut line `5`): the pointwise UV
input [GE.E30b] of each is the hard one-cut value [R.15a.3.p2.v92g]. For `b` itself see
[R.15a.3.p2.v91]. -/
theorem vertexRightQ_uvBarPoint_regions (a : Bool) (f : Fin th.nf) {b : GE.Term (vertexRightQ a f)}
    (hl : b.lsub (vertexRightQFrame a f).c = MomSub.id _) {κ : ℤ}
    {o u : Fin (vertexRightQ a f).g.loops} (hC : Centre (vertexRightQFrame a f) b.route κ o u)
    (ℓ : LoopMomenta (vertexRightQ a f)) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint (pairRegionTerm (.quark 0 1) {0} b) u ℓ ε lsq v η =
        hardFrameValue (pairRegionTerm (.quark 0 1) {0} b) (vertexRightQFrame a f).c o u ℓ ε lsq v η ∧
      uvBarPoint (pairRegionTerm (.quark 0 3) {0, 3} b) u ℓ ε lsq v η =
        hardFrameValue (pairRegionTerm (.quark 0 3) {0, 3} b) (vertexRightQFrame a f).c o u
          ℓ ε lsq v η ∧
      uvBarPoint (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 0 3) {0, 3} b)) u ℓ ε lsq v η =
        hardFrameValue (pairRegionTerm (.quark 0 1) {0} (pairRegionTerm (.quark 0 3) {0, 3} b))
          (vertexRightQFrame a f).c o u ℓ ε lsq v η := by
  have h := vertexRightQ_oneCut a f b hC
  obtain ⟨c0, e0⟩ := vertexRightQ_cut_outside a f {0} (Or.inl rfl)
  obtain ⟨c1, e1⟩ := vertexRightQ_cut_outside a f {0, 3} (Or.inr rfl)
  have hb : (vertexRightQFrame a f).β (6 : Fin 12) = 0 := rfl
  have ha : (vertexRightQFrame a f).α (6 : Fin 12) ≠ 0 := by
    simp [vertexRightQFrame]
  have hp : ∀ L, ((b.lsub (vertexRightQFrame a f).c).apply L o).plus = (L o).plus := fun L => by
    rw [hl, MomSub.id_apply]
  refine ⟨uvBarPoint_pairRegionTerm _ h _ c0 e0 hb ha hp ℓ ε lsq v η,
    uvBarPoint_pairRegionTerm _ h _ c1 e1 hb ha hp ℓ ε lsq v η,
    uvBarPoint_pairRegionTerm _ (h.region _ _) _ c0 e0 hb ha (fun L => ?_) ℓ ε lsq v η⟩
  rw [region_lsub _ c1 (h.mem_inflow _ _ e1 hb ha) hp]

end DISFact
