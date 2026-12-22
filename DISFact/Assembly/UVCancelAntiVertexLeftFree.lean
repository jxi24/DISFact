import DISFact.Assembly.UVCancelAntiVertexLeftRouting
import DISFact.Assembly.RemainderPieces
import DISFact.Assembly.UVCancelVertexLeftFree
import DISFact.Assembly.PartnerIdentityAnti

/-!
# [R.15a.3.p3] The free loop of `antiVertexLeft` and the hypotheses of h5zz33 (B62, step A5)

With the canonical coordinates (h5zz36: `1` for loop `0`, `4` for loop `1`) the cut solve fixes
loop `0` (h5zz37), so loop `1` (the gluon) is the only free loop; it is virtual (no target
half-edge carries it, h5zz34, and its coordinate line is a gluon, not a cut eikonal line). The cut
line `4`–`2` carries no free loop (`hfree`), and its substitution does not mix the free minus
component into loop `0` as long as the off-diagonal minus entry `(lsub 7)₀₁⁻` vanishes (`hlsub`),
which the base term and the momentum projection [RG.11.d5] keep. The approximated terms keep the
routing ([RG.11.d13c]).

antiVertexLeft copy (field duality, B62 "Other vertex skeletons").
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open CtGraphs

/-- **[R.15a.3.p3.h5zz34.anti]** [R.15a.3.p3.h5zz34] on `antiVertexLeft`, transported along
[R.15a.3.p2m.h8] `routingOfDualFields` (the routing reads only `vtx`, `pair`, `side`). -/
theorem antiVertexLeft_loopCoeff_one_eq_zero {th : QCDTheory} (f : Fin th.nf)
    (R : GE.MomentumRouting (CtGraphs.antiVertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (h : Fin 12) (hh : h ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12))) :
    R.loopCoeff h ⟨1, by simp [FGraph.loops]⟩ = 0 :=
  vertexLeft_loopCoeff_one_eq_zero f (CtGraphs.routingOfDualFields (CtGraphs.vertexLeft f) R) hc0 h hh

/-- **[R.15a.3.p3.h5zz38.anti] (iii) The free loops of `antiVertexLeft`:** with the canonical coordinates,
loop `j` is not fixed by the cut iff it is loop `1` (the gluon). -/
theorem antiVertexLeft_cutLoop_eq_false_iff (f : Fin nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) (j : Fin (antiVertexLeft f).g.loops) :
    cutLoop t j = false ↔ j = ⟨1, by simp [FGraph.loops]⟩ := by
  obtain ⟨j, hj⟩ := j
  have h2 : j < 2 := by simpa [FGraph.loops] using hj
  unfold cutLoop
  rw [antiVertexLeft_solveLoops f t hc0 hc1]
  interval_cases j <;> simp [Fin.ext_iff]

/-- **[R.15a.3.p3.h5zz38.anti] (iii) `FreeLoop t` is a singleton** on `antiVertexLeft` with the canonical
coordinates: its element is loop `1`. -/
@[instance_reducible]
def antiVertexLeft_freeUnique (f : Fin nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) : Unique (FreeLoop t) where
  default := ⟨⟨1, by simp [FGraph.loops]⟩, (antiVertexLeft_cutLoop_eq_false_iff f t hc0 hc1 _).2 rfl⟩
  uniq := fun j => Subtype.ext ((antiVertexLeft_cutLoop_eq_false_iff f t hc0 hc1 j.1).1 j.2)

/-- **[R.15a.3.p3.h5zz38.anti]** The free loop of [R.15a.3.p3.h5zz38] `antiVertexLeft_freeUnique` is loop
`1`. -/
theorem antiVertexLeft_freeUnique_default (f : Fin nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ((antiVertexLeft_freeUnique f t hc0 hc1).default : FreeLoop t).1 =
      ⟨1, by simp [FGraph.loops]⟩ := rfl

/-- **[R.15a.3.p3.h5zz38.anti]** Only the half-edges `0`, `1` of `antiVertexLeft` sit at the target. -/
theorem antiVertexLeft_target_halfEdge (f : Fin nf) (h : Fin 12)
    (hh : (antiVertexLeft f).g.kind ((antiVertexLeft f).g.vtx h) = .target) : h = 0 ∨ h = 1 := by
  fin_cases h <;> simp at hh ⊢

/-- **[R.15a.3.p3.h5zz38.anti]** Loop `1` (the gluon) of `antiVertexLeft` is no target-leg loop [GE.E8a]
when loop `0` has its coordinate on half-edge `1` (h5zz34). -/
theorem antiVertexLeft_tgtLoop_one {th : QCDTheory} (f : Fin th.nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) :
    tgtLoop t ⟨1, by simp [FGraph.loops]⟩ = false := by
  unfold tgtLoop
  rw [List.any_eq_false]
  intro h _
  by_cases hk : (antiVertexLeft f).g.kind ((antiVertexLeft f).g.vtx h) = .target
  · rcases antiVertexLeft_target_halfEdge f h hk with rfl | rfl
    · simp [antiVertexLeft_loopCoeff_one_eq_zero f t.route hc0 0 (by decide)]
    · simp [antiVertexLeft_loopCoeff_one_eq_zero f t.route hc0 1 (by decide)]
  · simp [hk]

/-- **[R.15a.3.p3.h5zz38.anti] (iii) The free loop of `antiVertexLeft` is virtual** ([GE.E14n]
`virtFree`): it is no target-leg loop and its coordinate line `4` is a gluon, not a cut eikonal
line [GE.E8c]. -/
theorem antiVertexLeft_virtFree {th : QCDTheory} (f : Fin th.nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    virtFree t = fun _ => true := by
  funext j
  have hj := (antiVertexLeft_cutLoop_eq_false_iff f t hc0 hc1 j.1).1 j.2
  simp only [virtFree, hj, antiVertexLeft_tgtLoop_one f t hc0, eikCoord, hc1]
  simp [FieldKind.dual]

/-- **[R.15a.3.p3.h5zz38.anti]** The cut representatives of `antiVertexLeft` are the half-edge `7`. -/
theorem antiVertexLeft_cutReps_get (f : Fin nf) (i : Fin (cutReps (Γ := antiVertexLeft f)).length) :
    (cutReps (Γ := antiVertexLeft f)).get i = 7 := by
  have key : ∀ (l : List (Fin 12)) (_ : l = [7]) (i : Fin l.length), l.get i = 7 := by
    rintro _ rfl i
    fin_cases i
    rfl
  exact key _ (antiVertexLeft_cutReps f) i

/-- **[R.15a.3.p3.h5zz38.anti] `hfree` of h5zz31/h5zz33 on `antiVertexLeft`:** the cut line `4`–`2`
carries no free loop. -/
theorem antiVertexLeft_hfree {th : QCDTheory} (f : Fin th.nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    ∀ (i : Fin (cutReps (Γ := antiVertexLeft f)).length) (j : Fin (antiVertexLeft f).g.loops),
      cutLoop t j = false → t.route.loopCoeff ((cutReps (Γ := antiVertexLeft f)).get i) j = 0 := by
  intro i j hj
  rw [antiVertexLeft_cutReps_get f i, (antiVertexLeft_cutLoop_eq_false_iff f t hc0 hc1 j).1 hj]
  exact antiVertexLeft_loopCoeff_one_eq_zero f t.route hc0 7 (by decide)

/-- **[R.15a.3.p3.h5zz38.anti] (iv) `hlsub` of h5zz31/h5zz33 on `antiVertexLeft`:** if the substitution
of the cut line `4`–`2` has no minus entry from loop `1` into loop `0`, the free minus component
does not enter the cut line's minus momentum. -/
theorem antiVertexLeft_hlsub {th : QCDTheory} (f : Fin th.nf) (t : Term (antiVertexLeft f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hoff : (t.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0)
    (i : Fin (cutReps (Γ := antiVertexLeft f)).length) :
    ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := antiVertexLeft f)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := antiVertexLeft f)).get i) j j').minus = 0 := by
  intro j' hj'
  rw [antiVertexLeft_cutReps_get f i, (antiVertexLeft_cutLoop_eq_false_iff f t hc0 hc1 j').1 hj']
  apply Finset.sum_eq_zero
  rintro ⟨j, hj⟩ _
  have h2 : j < 2 := by simpa [FGraph.loops] using hj
  interval_cases j
  · rw [hoff, mul_zero]
  · rw [antiVertexLeft_loopCoeff_one_eq_zero f t.route hc0 7 (by decide)]
    simp

end GE

/-- **[R.15a.3.p3.h5zz39.anti] The approximated terms of `antiVertexLeft` keep the canonical coordinates
and the `hlsub` hypothesis** (step 2 and (iv) of B62 A5): the routing is kept ([RG.11.d13c]) and a
vanishing `(lsub 7)₀₁⁻` survives the momentum projection. -/
theorem approxTerm_antiVertexLeft_fields (f : Fin nf) (A : Finset (Fin (CtGraphs.antiVertexLeft f).g.nV))
    (t : GE.Term (CtGraphs.antiVertexLeft f))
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

end DISFact
