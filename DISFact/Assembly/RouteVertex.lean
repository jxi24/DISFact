import DISFact.Assembly.RouteUVValue

/-!
# [R.15a.3.p2.v80] Exact routing change within a shell centre on the vertex skeletons

[R.15a.3.p2.v79b] on `vertexLeftQ a f` and `vertexRightQ a f`: two routings with the same shell centre
`κ`, the same orientation of the UV loop and `q` off the collinear lines have the same remainder UV
value, for every `ε`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v80a]** A `filterMap` over the loops that keeps one of two loops. -/
theorem filterMap_two {n : ℕ} {β : Type*} {o u : Fin n} (hall : ∀ j, j = o ∨ j = u)
    (F : Fin n → Option β) {y : β} (ho : F o = none) (hu : F u = some y) :
    (List.finRange n).filterMap F = [y] := by
  have h : ∀ l : List (Fin n), l.Nodup → u ∈ l → l.filterMap F = [y] := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a l ih =>
      intro hn hm
      rw [List.nodup_cons] at hn
      rcases hall a with rfl | rfl
      · rw [List.filterMap_cons_none ho]
        refine ih hn.2 ((List.mem_cons.mp hm).resolve_left ?_)
        rintro rfl
        simp [ho] at hu
      · rw [List.filterMap_cons_some hu]
        refine congrArg _ (List.filterMap_eq_nil_iff.mpr fun b hb => ?_)
        rcases hall b with rfl | rfl
        · exact ho
        · exact absurd hb hn.1
  exact h _ (List.nodup_finRange n) (List.mem_finRange u)

/-- **[R.15a.3.p2.v80b]** The UV loop's coefficients vanish exactly where `β` does. -/
theorem Centre.loopCoeff_u_ne {F : TwoLoopFrame Γ} {R : MomentumRouting Γ} {κ : ℤ}
    {o u : Fin Γ.g.loops} (h : Centre F R κ o u) (x : Fin Γ.g.nH) :
    (R.loopCoeff x u != 0) = (F.β x != 0) := by
  rw [F.eq _ (R.conserved u) x, h.cu]
  rcases h.tu with h | h <;> simp [h, bne]

/-- **[R.15a.3.p2.v80c]** A half-edge with `β = 0`, `α = ±1` carries the outer loop. -/
theorem Centre.loopCoeff_o_ne {F : TwoLoopFrame Γ} {R : MomentumRouting Γ} {κ : ℤ}
    {o u : Fin Γ.g.loops} (h : Centre F R κ o u) {x : Fin Γ.g.nH} (hb : F.β x = 0)
    (ha : F.α x = 1) : R.loopCoeff x o ≠ 0 := by
  rw [F.eq _ (R.conserved o) x, hb, ha]
  rcases h.co with h | h <;> simp [h]

end GE

open CtGraphs

/-- **[R.15a.3.p2.v80d]** The UV subtractions [GE.19a] of `vertexLeftQ a f` at a shell centre: the
current vertex on the UV loop. -/
theorem vertexLeftQ_uvSubsOf {nf : ℕ} (a : Bool) (f : Fin nf)
    {R : GE.MomentumRouting (vertexLeftQ a f)} {κ : ℤ} {o u : Fin (vertexLeftQ a f).g.loops}
    (h : GE.Centre (vertexLeftQFrame a f) R κ o u) : GE.uvSubsOf R = [⟨u, .vertex⟩] := by
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := h.loopCoeff_o_ne (x := (0 : Fin 12)) rfl rfl
  refine GE.filterMap_two h.all _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · simp only [h.loopCoeff_u_ne]
    cases a <;> rfl

/-- **[R.15a.3.p2.v80d]** The UV subtractions [GE.19a] of `vertexRightQ a f` at a shell centre. -/
theorem vertexRightQ_uvSubsOf {nf : ℕ} (a : Bool) (f : Fin nf)
    {R : GE.MomentumRouting (vertexRightQ a f)} {κ : ℤ} {o u : Fin (vertexRightQ a f).g.loops}
    (h : GE.Centre (vertexRightQFrame a f) R κ o u) : GE.uvSubsOf R = [⟨u, .vertex⟩] := by
  have h0 : R.loopCoeff (0 : Fin 12) o ≠ 0 := h.loopCoeff_o_ne (x := (0 : Fin 12)) rfl rfl
  refine GE.filterMap_two h.all _ ?_ ?_
  · dsimp only
    rw [ite_eq_left]
    refine Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨(0 : Fin 12), ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩
  · simp only [h.loopCoeff_u_ne]
    cases a <;> rfl

/-- **[R.15a.3.p2.v80e]** [R.15a.3.p2.v79b] at two routings of one shell centre in a frame, with the
same orientation of the UV loop and the same `q` coefficients on the frame's lines. -/
theorem remainderUVValueDAt_eq_of_centre (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    (F : GE.TwoLoopFrame Γ) {R R' : GE.MomentumRouting Γ} {κ : ℤ} {o u o' u' : Fin Γ.g.loops}
    (h : GE.Centre F R κ o u) (h' : GE.Centre F R' κ o' u')
    (hor : R'.loopCoeff F.t u' = R.loopCoeff F.t u)
    (hqc : R'.qCoeff F.c = R.qCoeff F.c) (hqt : R'.qCoeff F.t = R.qCoeff F.t)
    (i : StructFn) (x Q μr : ℝ) (hct : GE.hasCt (Γ := Γ) = false)
    (hc : GE.cutReps (Γ := Γ) = [F.c]) (he : ∀ k, (Γ.g.field k == .eikonal) = false)
    (huv : GE.uvSubsOf R = [⟨u, .vertex⟩]) (huv' : GE.uvSubsOf R' = [⟨u', .vertex⟩])
    (hins : ∀ R : GE.MomentumRouting Γ,
      GE.onShellInsertion (GE.Term.base (GE.disKin th ct T i x Q μr) R) = false) :
    remainderUVValueDAt D th ct T Γ i x Q μr R' = remainderUVValueDAt D th ct T Γ i x Q μr R := by
  obtain ⟨L, -, hu, hs⟩ := h.exists_loopFlip h' hqc hqt
  have hs1 : L.s u = 1 := by
    rw [hs, hor]
    rcases h.tu with h | h <;> simp [h]
  refine remainderUVValueDAt_eq_of_oriented D th ct T Γ L i x Q μr hct hc (o := o) ?_ ?_
    (fun j => by simp [GE.eikCoord, he]) (fun j => by simp [GE.eikCoord, he]) ?_ ?_ ?_
    (hins R) (hins R')
  · rcases h.co with h | h <;> simp [h]
  · intro j hj
    rw [(h.all j).resolve_left hj]; exact h.cu
  · intro j hj
    rw [(h.all j).resolve_left hj]; exact hs1
  · rw [huv, huv', List.map_singleton, hu]
  · rw [huv]
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact h.ne.symm

/-- **[R.15a.3.p2.v80] Exact routing change on `vertexLeftQ a f`** within one shell centre and
orientation, for routings whose `q` is off target and vertex `3` ([GE.7u]) and agrees on the cut. -/
theorem vertexLeftQ_remainderUVValueDAt_eq (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    {R R' : GE.MomentumRouting (vertexLeftQ a f)} {κ : ℤ} {o u o' u' : Fin (vertexLeftQ a f).g.loops}
    (h : GE.Centre (vertexLeftQFrame a f) R κ o u) (h' : GE.Centre (vertexLeftQFrame a f) R' κ o' u')
    (hor : R'.loopCoeff (2 : Fin 12) u' = R.loopCoeff (2 : Fin 12) u)
    (hq : R.QAvoids {0, 3}) (hq' : R'.QAvoids {0, 3}) (i : StructFn) (x Q μr : ℝ) :
    remainderUVValueDAt D th ct T (vertexLeftQ a f) i x Q μr R' =
      remainderUVValueDAt D th ct T (vertexLeftQ a f) i x Q μr R := by
  have q2 : R'.qCoeff (2 : Fin 12) = R.qCoeff (2 : Fin 12) :=
    (hq' (2 : Fin 12) (by simp)).trans (hq (2 : Fin 12) (by simp)).symm
  have q0 : R'.qCoeff (0 : Fin 12) = R.qCoeff (0 : Fin 12) :=
    (hq' (0 : Fin 12) (by simp)).trans (hq (0 : Fin 12) (by simp)).symm
  have q7 : R'.qCoeff (7 : Fin 12) = R.qCoeff (7 : Fin 12) := by
    have e := (vertexLeftQFrame a f).eq _ (R.conserved_q R') (0 : Fin 12)
    simp [vertexLeftQFrame, q0] at e
    omega
  exact remainderUVValueDAt_eq_of_centre D th ct T _ (vertexLeftQFrame a f) h h' hor q7 q2 i x Q μr
    (vertexLeftQ_hasCt a f) (GE.vertexLeftQ_cutReps a f)
    (fun k => by cases a <;> fin_cases k <;> rfl)
    (vertexLeftQ_uvSubsOf a f h) (vertexLeftQ_uvSubsOf a f h')
    (fun R => vertexLeftQ_onShellInsertion_any a f _)

/-- **[R.15a.3.p2.v80] Exact routing change on `vertexRightQ a f`** within one shell centre and
orientation. -/
theorem vertexRightQ_remainderUVValueDAt_eq (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    {R R' : GE.MomentumRouting (vertexRightQ a f)} {κ : ℤ}
    {o u o' u' : Fin (vertexRightQ a f).g.loops}
    (h : GE.Centre (vertexRightQFrame a f) R κ o u)
    (h' : GE.Centre (vertexRightQFrame a f) R' κ o' u')
    (hor : R'.loopCoeff (3 : Fin 12) u' = R.loopCoeff (3 : Fin 12) u)
    (hq : R.QAvoids {0, 3}) (hq' : R'.QAvoids {0, 3}) (i : StructFn) (x Q μr : ℝ) :
    remainderUVValueDAt D th ct T (vertexRightQ a f) i x Q μr R' =
      remainderUVValueDAt D th ct T (vertexRightQ a f) i x Q μr R := by
  have q3 : R'.qCoeff (3 : Fin 12) = R.qCoeff (3 : Fin 12) :=
    (hq' (3 : Fin 12) (by simp)).trans (hq (3 : Fin 12) (by simp)).symm
  have q2 : R'.qCoeff (2 : Fin 12) = R.qCoeff (2 : Fin 12) :=
    (hq' (2 : Fin 12) (by simp)).trans (hq (2 : Fin 12) (by simp)).symm
  have q5 : R'.qCoeff (5 : Fin 12) = R.qCoeff (5 : Fin 12) := by
    have e := (vertexRightQFrame a f).eq _ (R.conserved_q R') (2 : Fin 12)
    simp [vertexRightQFrame, q2] at e
    omega
  exact remainderUVValueDAt_eq_of_centre D th ct T _ (vertexRightQFrame a f) h h' hor q5 q3 i x Q μr
    (by cases a <;> simp [GE.hasCt, List.finRange_succ, VertexKind.ctOrder])
    (GE.vertexRightQ_cutReps a f)
    (fun k => by cases a <;> fin_cases k <;> rfl)
    (vertexRightQ_uvSubsOf a f h) (vertexRightQ_uvSubsOf a f h')
    (fun R => vertexRightQ_onShellInsertion_any a f _)

end DISFact
