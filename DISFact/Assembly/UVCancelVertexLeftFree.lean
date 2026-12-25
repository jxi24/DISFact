import DISFact.Assembly.UVCancelVertexLeftRouting
import DISFact.Assembly.RemainderPieces

/-!
# [R.15a.3.p3] The free loop of `vertexLeft` and the hypotheses of h5zz33 (B62, step A5)

With the canonical coordinates (h5zz36: `1` for loop `0`, `4` for loop `1`) the cut solve fixes
loop `0` (h5zz37), so loop `1` (the gluon) is the only free loop; it is virtual (no target
half-edge carries it, h5zz34, and its coordinate line is a gluon, not a cut eikonal line). The cut
line `4`–`2` carries no free loop (`hfree`), and its substitution does not mix the free minus
component into loop `0` as long as the off-diagonal minus entry `(lsub 7)₀₁⁻` vanishes (`hlsub`),
which the base term and the momentum projection [RG.11.d5] keep. The approximated terms keep the
routing ([RG.11.d13c]).
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open CtGraphs

/-- **[R.15a.3.p3.h5zz38] (iii) The free loops of `vertexLeft`:** with the canonical coordinates,
loop `j` is not fixed by the cut iff it is loop `1` (the gluon). -/
theorem vertexLeftQ_cutLoop_eq_false_iff (a : Bool) (f : Fin nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) (j : Fin (vertexLeftQ a f).g.loops) :
    cutLoop t j = false ↔ j = ⟨1, by simp [FGraph.loops]⟩ := by
  obtain ⟨j, hj⟩ := j
  have h2 : j < 2 := by simpa [FGraph.loops] using hj
  unfold cutLoop
  rw [vertexLeftQ_solveLoops a f t hc0 hc1]
  interval_cases j <;> simp [Fin.ext_iff]

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_cutLoop_eq_false_iff` at `a = false`. -/
theorem vertexLeft_cutLoop_eq_false_iff (f : Fin nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) (j : Fin (vertexLeft f).g.loops) :
    cutLoop t j = false ↔ j = ⟨1, by simp [FGraph.loops]⟩ :=
  vertexLeftQ_cutLoop_eq_false_iff false f t hc0 hc1 j

/-- **[R.15a.3.p3.h5zz38] (iii) `FreeLoop t` is a singleton** on `vertexLeft` with the canonical
coordinates: its element is loop `1`. -/
@[instance_reducible]
def vertexLeftQ_freeUnique (a : Bool) (f : Fin nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) : Unique (FreeLoop t) where
  default := ⟨⟨1, by simp [FGraph.loops]⟩, (vertexLeftQ_cutLoop_eq_false_iff a f t hc0 hc1 _).2 rfl⟩
  uniq := fun j => Subtype.ext ((vertexLeftQ_cutLoop_eq_false_iff a f t hc0 hc1 j.1).1 j.2)

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_freeUnique` at `a = false`. -/
def vertexLeft_freeUnique (f : Fin nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) : Unique (FreeLoop t) :=
  vertexLeftQ_freeUnique false f t hc0 hc1

/-- **[R.15a.3.p3.h5zz38]** The free loop of [R.15a.3.p3.h5zz38] `vertexLeft_freeUnique` is loop
`1`. -/
theorem vertexLeftQ_freeUnique_default (a : Bool) (f : Fin nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ((vertexLeftQ_freeUnique a f t hc0 hc1).default : FreeLoop t).1 =
      ⟨1, by simp [FGraph.loops]⟩ := rfl

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_freeUnique_default` at `a = false`. -/
theorem vertexLeft_freeUnique_default (f : Fin nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ((vertexLeft_freeUnique f t hc0 hc1).default : FreeLoop t).1 =
      ⟨1, by simp [FGraph.loops]⟩ :=
  vertexLeftQ_freeUnique_default false f t hc0 hc1

/-- **[R.15a.3.p3.h5zz38]** Only the half-edges `0`, `1` of `vertexLeft` sit at the target. -/
theorem vertexLeftQ_target_halfEdge (a : Bool) (f : Fin nf) (h : Fin 12)
    (hh : (vertexLeftQ a f).g.kind ((vertexLeftQ a f).g.vtx h) = .target) : h = 0 ∨ h = 1 := by
  fin_cases h <;> simp at hh ⊢

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_target_halfEdge` at `a = false`. -/
theorem vertexLeft_target_halfEdge (f : Fin nf) (h : Fin 12)
    (hh : (vertexLeft f).g.kind ((vertexLeft f).g.vtx h) = .target) : h = 0 ∨ h = 1 :=
  vertexLeftQ_target_halfEdge false f h hh

/-- **[R.15a.3.p3.h5zz38]** Loop `1` (the gluon) of `vertexLeft` is no target-leg loop [GE.E8a]
when loop `0` has its coordinate on half-edge `1` (h5zz34). -/
theorem vertexLeftQ_tgtLoop_one (a : Bool) {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) :
    tgtLoop t ⟨1, by simp [FGraph.loops]⟩ = false := by
  unfold tgtLoop
  rw [List.any_eq_false]
  intro h _
  by_cases hk : (vertexLeftQ a f).g.kind ((vertexLeftQ a f).g.vtx h) = .target
  · rcases vertexLeftQ_target_halfEdge a f h hk with rfl | rfl
    · simp [vertexLeftQ_loopCoeff_one_eq_zero a f t.route hc0 0 (by decide)]
    · simp [vertexLeftQ_loopCoeff_one_eq_zero a f t.route hc0 1 (by decide)]
  · simp [hk]

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_tgtLoop_one` at `a = false`. -/
theorem vertexLeft_tgtLoop_one {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) :
    tgtLoop t ⟨1, by simp [FGraph.loops]⟩ = false :=
  vertexLeftQ_tgtLoop_one false f t hc0

/-- **[R.15a.3.p3.h5zz38] (iii) The free loop of `vertexLeft` is virtual** ([GE.E14n]
`virtFree`): it is no target-leg loop and its coordinate line `4` is a gluon, not a cut eikonal
line [GE.E8c]. -/
theorem vertexLeftQ_virtFree (a : Bool) {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    virtFree t = fun _ => true := by
  funext j
  have hj := (vertexLeftQ_cutLoop_eq_false_iff a f t hc0 hc1 j.1).1 j.2
  simp only [virtFree, hj, vertexLeftQ_tgtLoop_one a f t hc0, eikCoord, hc1]
  cases a <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_virtFree` at `a = false`. -/
theorem vertexLeft_virtFree {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    virtFree t = fun _ => true :=
  vertexLeftQ_virtFree false f t hc0 hc1

/-- **[R.15a.3.p3.h5zz38]** The cut representatives of `vertexLeft` are the half-edge `7`. -/
theorem vertexLeftQ_cutReps_get (a : Bool) (f : Fin nf) (i : Fin (cutReps (Γ := vertexLeftQ a f)).length) :
    (cutReps (Γ := vertexLeftQ a f)).get i = 7 := by
  have key : ∀ (l : List (Fin 12)) (_ : l = [7]) (i : Fin l.length), l.get i = 7 := by
    rintro _ rfl i
    fin_cases i
    rfl
  exact key _ (vertexLeftQ_cutReps a f) i

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_cutReps_get` at `a = false`. -/
theorem vertexLeft_cutReps_get (f : Fin nf) (i : Fin (cutReps (Γ := vertexLeft f)).length) :
    (cutReps (Γ := vertexLeft f)).get i = 7 :=
  vertexLeftQ_cutReps_get false f i

/-- **[R.15a.3.p3.h5zz38] `hfree` of h5zz31/h5zz33 on `vertexLeft`:** the cut line `4`–`2`
carries no free loop. -/
theorem vertexLeftQ_hfree (a : Bool) {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ∀ (i : Fin (cutReps (Γ := vertexLeftQ a f)).length) (j : Fin (vertexLeftQ a f).g.loops),
      cutLoop t j = false → t.route.loopCoeff ((cutReps (Γ := vertexLeftQ a f)).get i) j = 0 := by
  intro i j hj
  rw [vertexLeftQ_cutReps_get a f i, (vertexLeftQ_cutLoop_eq_false_iff a f t hc0 hc1 j).1 hj]
  exact vertexLeftQ_loopCoeff_one_eq_zero a f t.route hc0 7 (by decide)

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_hfree` at `a = false`. -/
theorem vertexLeft_hfree {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ∀ (i : Fin (cutReps (Γ := vertexLeft f)).length) (j : Fin (vertexLeft f).g.loops),
      cutLoop t j = false → t.route.loopCoeff ((cutReps (Γ := vertexLeft f)).get i) j = 0 :=
  vertexLeftQ_hfree false f t hc0 hc1

/-- **[R.15a.3.p3.h5zz38] (iv) `hlsub` of h5zz31/h5zz33 on `vertexLeft`:** if the substitution
of the cut line `4`–`2` has no minus entry from loop `1` into loop `0`, the free minus component
does not enter the cut line's minus momentum. -/
theorem vertexLeftQ_hlsub (a : Bool) {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hoff : (t.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0)
    (i : Fin (cutReps (Γ := vertexLeftQ a f)).length) :
    ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := vertexLeftQ a f)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := vertexLeftQ a f)).get i) j j').minus = 0 := by
  intro j' hj'
  rw [vertexLeftQ_cutReps_get a f i, (vertexLeftQ_cutLoop_eq_false_iff a f t hc0 hc1 j').1 hj']
  apply Finset.sum_eq_zero
  rintro ⟨j, hj⟩ _
  have h2 : j < 2 := by simpa [FGraph.loops] using hj
  interval_cases j
  · rw [hoff, mul_zero]
  · rw [vertexLeftQ_loopCoeff_one_eq_zero a f t.route hc0 7 (by decide)]
    simp

/-- **[R.15a.3.p3.h5zz38]** Wrapper (until the consumers use
`vertexLeftQ`): `vertexLeftQ_hlsub` at `a = false`. -/
theorem vertexLeft_hlsub {th : QCDTheory} (f : Fin th.nf) (t : Term (vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hoff : (t.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0)
    (i : Fin (cutReps (Γ := vertexLeft f)).length) :
    ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := vertexLeft f)).get i) j j').minus = 0 :=
  vertexLeftQ_hlsub false f t hc0 hc1 hoff i

end GE

/-- **[R.15a.3.p3.h5zz39]** The momentum projection [RG.11.d5] keeps a vanishing off-diagonal
minus entry of a line substitution: the hard-part substitution [RG.11.d4] is diagonal. -/
theorem momProj_lsub_minus_offdiag {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (h : Fin Γ.g.nH) {j k : Fin Γ.g.loops} (ht : (t.lsub h j k).minus = 0) :
    ((momProj A t).lsub h j k).minus = 0 := by
  simp only [momProj]
  split_ifs
  · simp only [GE.MomSub.comp, hardSub]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : j = m
    · subst hm; simp [ht]
    · simp [hm]
  · exact ht

/-- **[R.15a.3.p3.h5zz39]** Every term of [RG.11.d8] `approxTerm A t` has the line substitutions
of the momentum projection [RG.11.d5] `momProj A t`. -/
theorem approxTerm_support_lsub {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.lsub = (momProj A t).lsub := by
  have e1 : ∀ (p : GE.PairProj Γ) (u : GE.Term Γ), (addPair p u).lsub = u.lsub := fun _ _ => rfl
  have e2 : ∀ (S : Finset (Fin Γ.g.nH)) (u : GE.Term Γ), (kGluonsExcept A S u).lsub = u.lsub :=
    fun _ _ => rfl
  have e3 : ∀ u : GE.Term Γ, (onShellHard u).lsub = u.lsub := fun _ => rfl
  set P : Set (GE.Term Γ) := {u | u.lsub = (momProj A t).lsub} with hP
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ P := by
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _ (by rw [hP, Set.mem_ofPred_eq, e1, e2, e3])
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _ (by rw [hP, Set.mem_ofPred_eq, e1, e2, e3])
      · exact Finsupp.single_mem_supported ℂ _ (by rw [hP, Set.mem_ofPred_eq, e2, e3])
    · exact Finsupp.single_mem_supported ℂ _ (by rw [hP, Set.mem_ofPred_eq, e2, e3])
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15a.3.p3.h5zz39] The approximated terms of `vertexLeft` keep the canonical coordinates
and the `hlsub` hypothesis** (step 2 and (iv) of B62 A5): the routing is kept ([RG.11.d13c]) and a
vanishing `(lsub 7)₀₁⁻` survives the momentum projection. -/
theorem approxTerm_vertexLeftQ_fields (a : Bool) (f : Fin nf) (A : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nV))
    (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hoff : (t.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0) :
    ∀ u ∈ (approxTerm A t).support,
      u.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      u.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 ∧
      (u.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0 := by
  intro u hu
  obtain ⟨hr, -⟩ := approxTerm_support_fields A t u hu
  have hl := approxTerm_support_lsub A t u hu
  refine ⟨hr ▸ hc0, hr ▸ hc1, ?_⟩
  rw [hl]
  exact momProj_lsub_minus_offdiag A t 7 hoff

/-- **[R.15a.3.p3.h5zz39]** Wrapper (until the consumers use
`vertexLeftQ`): `approxTerm_vertexLeftQ_fields` at `a = false`. -/
theorem approxTerm_vertexLeft_fields (f : Fin nf) (A : Finset (Fin (CtGraphs.vertexLeft f).g.nV))
    (t : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hoff : (t.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0) :
    ∀ u ∈ (approxTerm A t).support,
      u.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      u.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 ∧
      (u.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0 :=
  approxTerm_vertexLeftQ_fields false f A t hc0 hc1 hoff

/-- **[R.15a.3.p3.h5zz39]** A line substitution equal to the identity [GE.10a] has vanishing
off-diagonal entries. -/
theorem MomSub.id_minus_offdiag {Γ : CutGraph nf} {j k : Fin Γ.g.loops} (hjk : j ≠ k) :
    (GE.MomSub.id Γ j k).minus = 0 := by
  simp [GE.MomSub.id, hjk]

end DISFact
