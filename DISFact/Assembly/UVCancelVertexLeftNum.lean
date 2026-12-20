import DISFact.Assembly.UVCancelVertexLeftLF
import DISFact.Assembly.UVCancelVertexLeftPoly

/-!
# [R.15a.3.p3] Hard-cut line momenta as minus shifts (B62, step A5, numerator `P`)

With one free loop and the routing hypotheses (b) of B62, the line momenta at the hard-cut
kinematics [GE.E14m] are those at `m = 0` minus-shifted by `m · freeSlope` (h5zz31 with h5zz28), so
the trace polynomials of [R.15a.3.p3.h5zz40]–[R.15a.3.p3.h5zz42] evaluate the numerator.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz43]** With a single free loop, the minus shift a line receives from
[R.15a.3.p3.h5zz31] `freeShift` is `m · freeSlope`. -/
theorem sum_lsub_freeShift (t : Term Γ) [Unique (FreeLoop t)] (h : Fin Γ.g.nH)
    (m : FreeLoop t → ℝ) :
    ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ k, (t.lsub h j k).minus * freeShift t m k =
      m default * freeSlope t h (default : FreeLoop t).1 := by
  have hsum : ∀ j, ∑ k, (t.lsub h j k).minus * freeShift t m k =
      (t.lsub h j (default : FreeLoop t).1).minus * m default := by
    intro j
    rw [Finset.sum_eq_single (default : FreeLoop t).1]
    · simp [freeShift, (default : FreeLoop t).2]
    · intro k _ hk
      by_cases hc : cutLoop t k = true
      · simp [freeShift, hc]
      · exact absurd (congrArg Subtype.val (Unique.eq_default (⟨k, by simpa using hc⟩ :
          FreeLoop t))) hk
    · simp
  simp only [hsum, freeSlope, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **[R.15a.3.p3.h5zz43] Hard-cut line momenta as minus shifts:** under the hypotheses of
[R.15a.3.p3.h5zz31] `hardMap_eq_freeShift` and one free loop, every line momentum at `m` is its
value at `m = 0` minus-shifted by `m · freeSlope` [R.15a.3.p3.h5zz40]. -/
theorem propMom_hardMap_minusShift (t : Term Γ) [Unique (FreeLoop t)] (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    (m : FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    t.propMom h (hardMap t dir lsq ℓ m).1 =
      (t.propMom h (hardMap t dir lsq ℓ 0).1).minusShift
        (m default * freeSlope t h (default : FreeLoop t).1) := by
  rw [hardMap_eq_freeShift t dir lsq ℓ hk hi hfree hlsub m, Term.propMom_shift_minus,
    sum_lsub_freeShift]
  rfl

/-- **[R.15a.3.p3.h5zz43]** The free slope of a line carrying no free loop vanishes (hypothesis
`hlsub`-type: no loop of the line feeds the free loop's minus component in). -/
theorem freeSlope_eq_zero_of (t : Term Γ) (h : Fin Γ.g.nH) (u : Fin Γ.g.loops)
    (h0 : ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).minus = 0) :
    freeSlope t h u = 0 := h0

end GE

end DISFact
