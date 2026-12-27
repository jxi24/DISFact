import DISFact.Assembly.HardKernelRegionRealChain
import DISFact.Assembly.HardKernelRealRoute
import DISFact.Assembly.HardKernelVertexRegionForms

/-!
# [P4.h13.reg.c3] The region term `T_{T} Γ` of a real-emission graph: two-cut data and pre-integrand

For any graph `realG` [P4.h13.g0] with the gluon cut. Loop `k` runs through the target, loop `j` is the gluon
(`LoopRoute`). The region term keeps `k⁺` only on the hard lines. `twoCutReal` gives the data [P4.h13.reg.a.d1];
`preIntegrandD_real` gives the pre-integrand: the target density times the projected trace of the hard line.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c3.d1]** The routings in use: loop `k` on the target legs, loop `j` on the gluon `hg` (`8` or `11`,
the end left of the cut), `q` off
the target legs (it may run through the gluon); the coordinate lines are not the cut quark line `hq`. -/
structure LoopRoute (R : MomentumRouting (realG f p hp sx sy)) (hq hg : Fin 12)
    (k j : Fin (realG f p hp sx sy).g.loops) : Prop where
  ne : k ≠ j
  all : ∀ i, i = k ∨ i = j
  pk : R.loopCoeff (0 : Fin 12) k = 1 ∨ R.loopCoeff (0 : Fin 12) k = -1
  pj : R.loopCoeff (0 : Fin 12) j = 0
  gk : R.loopCoeff hg k = 0
  gj : R.loopCoeff hg j = 1 ∨ R.loopCoeff hg j = -1
  q0 : R.qCoeff (0 : Fin 12) = 0
  cg : R.coord j = hg ∨ R.coord j = p hg
  cq : ∀ i, R.coord i ≠ hq ∧ R.coord i ≠ p hq

/-- **[P4.h13.reg.c3.d2]** The region term `T_{T} Γ`, UV entries free. -/
noncomputable abbrev realT0 (K : Kin nf) (R : MomentumRouting (realG f p hp sx sy))
    (l : List (UVSub (realG f p hp sx sy))) : Term (realG f p hp sx sy) :=
  pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {(0 : Fin 5)} { Term.base K R with uvSub := l }

/-- **[P4.h13.reg.c3.h1]** The target legs. -/
theorem kind_target (e : Fin 12) :
    (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx e) = .target ↔ e = 0 ∨ e = 1 := by
  fin_cases e <;> simp

/-- **[P4.h13.reg.c3.h2]** The vertex of a half-edge is the target only for the target legs. -/
theorem vtx_zero (e : Fin 12) : (realG f p hp sx sy).g.vtx e ∈ ({(0 : Fin 5)} : Finset (Fin 5)) ↔ e = 0 ∨ e = 1 := by
  fin_cases e <;> simp

namespace LoopRoute

variable {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12} {k j : Fin (realG f p hp sx sy).g.loops}

/-- **[P4.h13.reg.c3.h3]** The right target leg. -/
theorem one (_ : LoopRoute R hq hg k j) (i : Fin (realG f p hp sx sy).g.loops) :
    R.loopCoeff (1 : Fin 12) i = -R.loopCoeff (0 : Fin 12) i := by
  have := (flow_loop f R i).v0
  linarith

/-- **[P4.h13.reg.c3.h4]** The inflow loops [RG.11.d3] of `{T}`. -/
theorem inflow (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) :
    k ∈ inflowLoops R {(0 : Fin 5)} ∧ j ∉ inflowLoops R {(0 : Fin 5)} := by
  constructor
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, p 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact fun hh => ((vtx_zero _).1 hh).elim h0.1 h0.2
    · change (realG f p hp sx sy).g.vtx (p (p 0)) ∈ _
      rw [hp]; exact (vtx_zero _).2 (.inl rfl)
    · have := (flow_loop f R k).pair 0
      rw [this]
      rcases h.pk with e | e <;> rw [e] <;> decide
  · intro hh
    obtain ⟨-, e, he, hne⟩ := Finset.mem_filter.1 hh
    obtain ⟨-, -, he2⟩ := Finset.mem_filter.1 he
    refine hne ?_
    have h1 := (flow_loop f R j).pair (p e)
    rw [hp] at h1
    refine h1.trans ?_
    rcases (vtx_zero (f := f) (hp := hp) (sx := sx) (sy := sy) (p e)).1 he2 with e' | e' <;> rw [e']
    · rw [h.pj, neg_zero]
    · rw [h.one, h.pj, neg_zero, neg_zero]

/-- **[P4.h13.reg.c3.a]** The momentum of a hard line: `k⁺` from the target loop, the full gluon momentum. -/
theorem mom (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    {e : Fin 12} (he : (e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1) (L : FullLoop (realG f p hp sx sy)) :
    (realT0 K R l).propMom e L =
      ⟨R.loopCoeff e k * (L k).plus + R.loopCoeff e j * (L j).plus + R.qCoeff e * K.q.plus,
        R.loopCoeff e j * (L j).minus + R.qCoeff e * K.q.minus, (R.loopCoeff e j : ℝ) • (L j).perp⟩ := by
  obtain ⟨i1, i2⟩ := h.inflow h0
  have c0 : (realG f p hp sx sy).g.vtx e ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair e) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) :=
    ⟨fun hh => ((vtx_zero _).1 hh).elim he.1.1 he.1.2, fun hh => ((vtx_zero _).1 hh).elim he.2.1 he.2.2⟩
  have a : (((realT0 K R l).lsub e).apply L k) = ⟨(L k).plus, 0, 0⟩ := by
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ((ite_eq_left ⟨c0, i1⟩).trans ?_)
    simp only [Term.base, MomSub.id_apply, LC.collinearProj]
  have b : (((realT0 K R l).lsub e).apply L j) = L j := by
    refine (pairRegionTerm_lsub_apply _ _ _ _ _ _).trans ((ite_eq_right fun hh => i2 hh.2).trans ?_)
    simp only [Term.base, MomSub.id_apply]
  rw [Term.propMom]
  change lineMomentum R K.q e (((realT0 K R l).lsub e).apply L) = _
  rw [lineMomentum_two _ _ _ h.ne h.all, a, b, Kin.q_perp]
  simp

/-- **[P4.h13.reg.c3.b]** The regulated coefficient [GE.E21a] of a hard line. -/
theorem lt (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    {e : Fin 12} (he : (e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1) :
    ltCoeff (realT0 K R l) (Pi.single j 1) e = R.loopCoeff e j := by
  unfold ltCoeff
  dsimp only
  rw [h.mom h0 K l he, h.mom h0 K l he]
  simp

/-- **[P4.h13.reg.c3.c]** The target legs of the region term see the full loop momenta. -/
theorem leg (h : LoopRoute R hq hg k j) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy)))
    (L : FullLoop (realG f p hp sx sy)) :
    (realT0 K R l).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (realT0 K R l).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have hv : (realT0 K R l).vsub (0 : Fin 5) = MomSub.id _ := by
    simp (config := {decide := true}) [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have q1 : R.qCoeff (1 : Fin 12) = 0 := by
    have := (flow_q f R).v0
    rw [h.q0] at this; omega
  have e0 : (realG f p hp sx sy).g.vtx (0 : Fin 12) = (0 : Fin 5) := rfl
  have e1 : (realG f p hp sx sy).g.vtx (1 : Fin 12) = (0 : Fin 5) := rfl
  constructor
  · rw [Term.vertexMom, e0, hv, MomSub.id_apply]
    change lineMomentum R K.q (0 : Fin 12) _ = _
    rw [lineMomentum_two _ _ _ h.ne h.all, h.pj, h.q0]
    simp
  · rw [Term.vertexMom, e1, hv, MomSub.id_apply]
    change lineMomentum R K.q (1 : Fin 12) _ = _
    rw [lineMomentum_two _ _ _ h.ne h.all, h.one, h.one, h.pj, q1]
    simp [lcNeg]

/-- **[P4.h13.reg.c3.h5]** No eikonal line. -/
theorem field_ne (e : Fin 12) : (realG f p hp sx sy).g.field e ≠ .eikonal := by
  fin_cases e <;> simp

/-- **[P4.h13.reg.c3.h6]** The hard loop [GE.E27g] is the gluon loop. -/
theorem shape (h : LoopRoute R hq hg k j) : hardShape R = .one j (Pi.single j 1) := by
  refine hardShape_of_target R (by simp [FGraph.loops]) h.ne h.all (e₀ := (0 : Fin 12)) rfl ?_ ?_ field_ne
  · rcases h.pk with e | e <;> rw [e] <;> decide
  · intro e he
    rcases (kind_target e).1 he with rfl | rfl
    · exact h.pj
    · rw [h.one, h.pj, neg_zero]

/-- **[P4.h13.reg.c3.d] The two-cut data [P4.h13.reg.a.d1]** of the region term, for a cut quark line `hq` that
carries `k̂ + q̂ − l`. -/
theorem twoCutReal (h : LoopRoute R hq hg k j) (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf)
    (l : List (UVSub (realG f p hp sx sy))) (hc : cutReps (Γ := realG f p hp sx sy) = [hq, hg] ∨
      cutReps (Γ := realG f p hp sx sy) = [hg, hq]) (hq8 : hq ≠ hg)
    (he : (hq ≠ 0 ∧ hq ≠ 1) ∧ p hq ≠ 0 ∧ p hq ≠ 1) (h8 : (hg ≠ 0 ∧ hg ≠ 1) ∧ p hg ≠ 0 ∧ p hg ≠ 1)
    (qk : R.loopCoeff hq k = R.loopCoeff (0 : Fin 12) k) (qj : R.loopCoeff hq j = -R.loopCoeff hg j)
    (qq : R.qCoeff hq = 1 - R.qCoeff hg) :
    TwoCutReal (realT0 K R l) k j hq hg (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j) := by
  have hm := fun (K : Kin nf) L => h.mom h0 K l he L
  have hm8 := fun L => h.mom h0 K l (e := hg) h8 L
  rw [qk, qj, qq] at hm
  rw [h.gk] at hm8
  have heik : ∀ i, eikCoord (realT0 K R l).route i = false := HardKernelReal.eikCoord_false R field_ne
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (realT0 K R l) h.ne h.all hc h.gk h.gj (by rw [show (realT0 K R l).route.loopCoeff hq k = _ from qk]; exact h.pk)
    heik h.cg h.cq
  refine
    { ne := h.ne, all := h.all, nqg := hq8, solve := s2, len := s1, det := s3, ha := h.pk, hs := h.gj, qk := qk
      gk := h.gk, gj := rfl, reps := ?_, hard := ?_, pq := ?_, pg := ?_, lg := ?_, lq := ?_, mom := ?_ }
  · intro e
    rcases hc with hh | hh <;> rw [hh] <;> simp [or_comm]
  · change targetLoop _ = some k
    unfold targetLoop
    have hlen : ¬ (cutReps (Γ := realG f p hp sx sy)).length = 1 := by rcases hc with hh | hh <;> rw [hh] <;> simp
    rw [ite_eq_right hlen]
    refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
    · unfold tgtLoop
      rw [List.any_eq_true]
      refine ⟨(0 : Fin 12), List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨beq_iff_eq.2 rfl, bne_iff_ne.2 ?_⟩
      change R.loopCoeff (0 : Fin 12) k ≠ 0
      rcases h.pk with e | e <;> rw [e] <;> decide
    · unfold tgtLoop at hi
      rw [List.any_eq_true] at hi
      obtain ⟨e, -, hi⟩ := hi
      rw [Bool.and_eq_true] at hi
      have h1 := (kind_target e).1 (beq_iff_eq.1 hi.1)
      have h2 : R.loopCoeff e i ≠ 0 := bne_iff_ne.1 hi.2
      by_contra hn
      have : i = j := (h.all i).resolve_left hn
      subst this
      rcases h1 with rfl | rfl
      · exact h2 h.pj
      · exact h2 (by rw [h.one, h.pj, neg_zero])
  · unfold plusCoeff
    dsimp only
    rw [hm, hm]
    simp [h.ne.symm]
  · unfold plusCoeff
    dsimp only
    rw [hm8, hm8]
    simp [h.ne.symm]
  · intro i
    exact h.lt h0 (cutTerm (realT0 K R l) i).kin l h8
  · rw [h.lt h0 K l he, qj]; push_cast; ring
  · intro L
    refine (hm (factorKin K) L).trans ?_
    rw [show (realT0 K R l).factorTerm.kin = factorKin K from rfl,
      show (realT0 K R l).route.qCoeff hg = R.qCoeff hg from rfl]
    congr 1
    · push_cast; ring
    · push_cast; ring
    · push_cast; rw [neg_smul]

end LoopRoute

/-! ### The pre-integrand -/

/-- **[P4.h13.reg.c3.d3]** The matrix of the hard line for a photon mode. -/
noncomputable def hardMat (t : Term (realG f p hp sx sy)) (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (d : ℂ)
    (hs : List (Fin 12)) (pm : PhotonMode) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (pairHardLineD t H η pm hs [((8 : Fin 12), (-1, .label, .label))])

set_option maxRecDepth 4000 in
/-- **[P4.h13.reg.c3.e] The target sum:** the colour factor `C_F` and the tree density at the target leg. -/
theorem sum_target (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t t' : Term (realG f p hp sx sy)) (hb : t.blobMap = none) (L : FullLoop (realG f p hp sx sy))
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m) (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t' σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) =
        4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i) (c : ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (spin4 (.quark f) (σ (0 : Fin 12)).1)) = c * (4 / 3 * t.kin.T.treeQuarkDensity f m) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    have hl : hList (realG f p hp sx sy) (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
      simp (config := {decide := true}) [hList, List.finRange_succ]
    have a0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair (0 : Fin 12))) =
        true := hs0
    have a1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair (1 : Fin 12))) =
        false := hs1
    unfold targetFactorEdges
    rw [hl]
    simp at a0 a1
    simp [a0, a1]
  have h1 := hcol fun s r i i' => t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) *
      (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) r s)
  have h2 := (sum_handbagAmp_gammaPlus t.kin f m).1
  have h3 : flowDensity true t.kin.T f m = t.kin.T.treeQuarkDensity f m := rfl
  rw [h3] at h2
  have htf : ∀ σ : Assign (realG f p hp sx sy), targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    have aux : ∀ b0 b1 : Bool, b0 = true → b1 = false → t.kin.T.amp [(.quark f, b0), (.antiquark f, b1)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
      rintro _ _ rfl rfl
      rfl
    rw [targetFactor_eq_on_of_edges he (by simp), ← aux _ _ hs0 hs1]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact (ite_eq_left (show (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true
          from hs0)).trans m0
      | ⟨1, _⟩ => exact (ite_eq_right (show ¬ (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = true by
          rw [hs1]; exact Bool.false_ne_true)).trans e1
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h1.trans ?_)
  · rw [htf σ, mul_assoc]
  · have h4 : ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp t.kin f m m x *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.2 x.2.1 = ∑ s, ∑ r, ∑ i, handbagAmp t.kin f m m (i, s, r) *
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) r s := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [← h2, h4, mul_left_comm]
    refine congrArg _ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

/-- **[P4.h13.reg.c3.h7]** The spin sum of the quark projector over the ends of the hard line. -/
theorem sum_outer (t : Term (realG f p hp sx sy)) (hins : ∀ h, t.ins h = 1) (L : FullLoop (realG f p hp sx sy)) (η : ℝ)
    (hne : p 1 ≠ p 0 ∧ 1 ≠ p 1 ∧ 1 ≠ p 0 ∧ 0 ≠ p 1 ∧ 0 ≠ p 0) (μT : Fin 12 → Fin 4)
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t L η
        (Function.update (Function.update μT (p 1) u) (p 0) v) (.quark (0 : Fin 12) (1 : Fin 12)) =
      Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (μT 1) (μT 0) := by
  have q0 : quarkLineMat t L η (0 : Fin 12) = 1 := by simp [quarkLineMat, hins]
  have q1 : quarkLineMat t L η ((realG f p hp sx sy).g.pair (1 : Fin 12)) = 1 := by simp [quarkLineMat, hins, hp]
  have h := sum_pairSpinFactor_update t L η μT M (0 : Fin 12) (1 : Fin 12) hne.1 hne.2.1 hne.2.2.1
    hne.2.2.2.1 hne.2.2.2.2
  rw [q0, q1, one_mul, mul_one] at h
  exact h

/-- **[P4.h13.reg.c3.f] The pre-integrand of the region term** `T_{T} Γ`: labelling, `1/(4π)`, `C_F`, the target
density, and the trace of the hard line with `γ⁻/2`. -/
theorem preIntegrandD_real (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t : Term (realG f p hp sx sy)) (hpp : t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12)])
    (hpdf : t.kin.pdf = none) (hb : t.blobMap = none) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (d : ℂ) {h1 h2 h3 : Fin 12}
    (hoc : openChain { t with pairProj := [] } = some [(0 : Fin 12), h1, h2, h3, p 1])
    (hne : p 1 ≠ p 0 ∧ 1 ≠ p 1 ∧ 1 ≠ p 0 ∧ 0 ≠ p 1 ∧ 0 ≠ p 0)
    (hin : innerGluonReps (Γ := realG f p hp sx sy) = [(8 : Fin 12)])
    (htg : tgtGluonReps (Γ := realG f p hp sx sy) = [])
    (hcl : closedFermionLoops (Γ := realG f p hp sx sy) = 0)
    (hgt : gluonTermsD t.factorTerm H η (8 : Fin 12) = [(-1, .label, .label)])
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1)
          (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (col3 (.quark f) (σ (0 : Fin 12)).2)
            (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
        t.factorTerm.kin.i).1) •
          hardMat t.factorTerm H η d [0, h1, h2, h3, p 1] .metric +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
        t.factorTerm.kin.i).2 •
          hardMat t.factorTerm H η d [0, h1, h2, h3, p 1] .momenta) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * t.kin.T.treeQuarkDensity f m)) := by
  have hM : ∀ pm μT, pairHardMatD t.factorTerm H η d pm [(0 : Fin 12), h1, h2, h3, p 1] μT =
      hardMat t.factorTerm H η d [0, h1, h2, h3, p 1] pm := by
    intro pm μT
    unfold pairHardMatD
    rw [hin, htg]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rfl
  have hT : (List.finRange (realG f p hp sx sy).g.nV).find? (fun v => (realG f p hp sx sy).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hon : pairOnTargets (Γ := realG f p hp sx sy) [(0 : Fin 12), h1, h2, h3, p 1]
      [.quark (0 : Fin 12) (1 : Fin 12)] = true := by
    simp [pairOnTargets, hp]
  have hpc : pairChain t = some [(0 : Fin 12), h1, h2, h3, p 1] := by
    simp only [pairChain, hpp, hoc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  rw [preIntegrandD_eq_PPD t hpdf (by simp [hpp]),
    preIntegrandPPD_of_pairOnTargets _ _ _ hpc hT (hpp ▸ hon) H η d,
    preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ (0 : Fin 12) (1 : Fin 12) hpp (fun _ h => by cases h)]
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton]
  rw [hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_target hs0 hs1 t t.factorTerm hb H.loops m0 m1 hcol _)
  rw [hM, hM]
  exact congrArg _ (sum_outer t hins H.loops η hne _ _)

end DISFact.RegionReal
