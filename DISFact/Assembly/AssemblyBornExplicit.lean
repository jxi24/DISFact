import DISFact.Assembly.AssemblyBornEval

/-!
# Born handbag region terms in explicit form ([P4.h7.h60]–)

Kinematic inputs for evaluating the Born trace of the closed Collins forms [P4.h7.h56], [P4.h7.h59]
on `disKin` by [P4.h7.h13]: the cut momentum `(0, q⁻, 0)` and the leading-power photon and projector.
-/

namespace DISFact

variable {nf : ℕ}

open GE CtGraphs MeasureTheory Filter Topology

/-- **[P4.h7.h60]** In a one-loop routing, a line carrying `q` once and the loop with
coefficient `±1`, evaluated at the loop momentum `(−q⁺ c, 0, 0)`, carries `(0, q⁻, 0)` when
`q_T = 0`. -/
theorem lineMomentum_bornCut {Γ : CutGraph nf} (R : MomentumRouting Γ) (hL : Γ.g.loops = 1)
    (h : Fin Γ.g.nH) (hq : R.qCoeff h = 1)
    (hc : ∀ j, R.loopCoeff h j = 1 ∨ R.loopCoeff h j = -1) (q : LC) (hq0 : q.perp = 0) :
    lineMomentum R q h (fun j => ⟨-q.plus * R.loopCoeff h j, 0, 0⟩) = ⟨0, q.minus, 0⟩ := by
  have hj := loop_eq_of_loops_one hL
  set j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  rcases hc j0 with h1 | h1 <;>
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq, h1, hq0]

/-- **[P4.h7.h61]** On `disKin`, the leading-power photon is `(−xP⁺, Q²/(2xP⁺), 0)` and the
projector vector is `(P⁺, 0, 0)` ([GE.11b], [GE.11b.h1], B68 (A)). -/
theorem factorKin_disKin_q_projectorP {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    (factorKin (disKin th ct T i x Q μr)).q = ⟨-(x * T.Pplus), Q ^ 2 / (2 * x * T.Pplus), 0⟩ ∧
      (factorKin (disKin th ct T i x Q μr)).projectorP = ⟨T.Pplus, 0, 0⟩ := by
  have hzero : xNachtmann 0 x Q = x := by norm_num [xNachtmann]
  exact ⟨by simp [disKin, Kin.q, photonMom, hzero], by simp [disKin, Kin.projectorP]⟩

end DISFact
