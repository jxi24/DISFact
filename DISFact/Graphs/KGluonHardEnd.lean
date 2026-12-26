import DISFact.Graphs.GraphExpr

/-!
# The hard end of a K gluon with a collinear-projected momentum

After B133 (A) a K-marked half-edge takes its slash from the momentum that the hard vertex sees
[GE.12b]. If that momentum is collinear-projected (`k⁻ = 0`, `k_T = 0`), the slash is `k⁺` times the
slash of the plus direction, and its product with the slash of another projected momentum is `0`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h12.a0.1]** Covariant components of a momentum with only a plus component. -/
theorem cvec_of_collinear {k : LC} (hm : k.minus = 0) (hp : k.perp = 0) :
    cvec k = (k.plus : ℂ) • cvec ⟨1, 0, 0⟩ := by
  obtain ⟨p, m, v⟩ := k
  obtain rfl : m = 0 := hm
  obtain rfl : v = 0 := hp
  funext μ
  fin_cases μ <;> simp [cvec, LC.toMink, div_eq_mul_inv] <;> ring

/-- **[P4.h12.a0.1]** The plus direction is lightlike: `γ(n̄) γ(n̄) = 0`. -/
theorem slash_plus_sq : DiracModel4.γ (cvec ⟨1, 0, 0⟩) * DiracModel4.γ (cvec ⟨1, 0, 0⟩) = 0 := by
  have h := DiracModel4.anticomm (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩)
  have hg : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by
    simp [DiracModel4.g, cvec, LC.toMink, DiracModel4.η]
  rw [hg, mul_zero, map_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- **[P4.h12.a0.1]** The slashes of two collinear-projected momenta multiply to `0`. -/
theorem slash_mul_slash_of_collinear {k l : LC} (hk : k.minus = 0) (hk' : k.perp = 0)
    (hl : l.minus = 0) (hl' : l.perp = 0) :
    DiracModel4.γ (cvec k) * DiracModel4.γ (cvec l) = 0 := by
  rw [cvec_of_collinear hk hk', cvec_of_collinear hl hl', map_smul, map_smul, smul_mul_smul_comm,
    slash_plus_sq, smul_zero]

/-- **[P4.h12.a0.1]** A vertex that sees no transverse momentum has no regulated part [GE.E21e]. -/
theorem vtxLtCoeff_of_perp (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH)
    (hp : ∀ L, (t.vertexMom h L).perp = 0) : vtxLtCoeff t dir h = 0 := by
  simp [vtxLtCoeff, hp]

/-- **[P4.h12.a0.1]** The slash [GE.E21f] of a K gluon at a hard end with a collinear-projected
momentum is `k⁺` times the slash of the plus direction, without `l̸_T` part. -/
theorem vtxLine_of_collinear (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH)
    (hc : ∀ L, (t.vertexMom h L).minus = 0 ∧ (t.vertexMom h L).perp = 0) :
    vtxLine t H h = [(1, [Chain.Atom.vec (((t.vertexMom h H.loops).plus : ℂ) • cvec ⟨1, 0, 0⟩)]),
      (0, [Chain.Atom.lT])] := by
  rw [vtxLine, vtxLtCoeff_of_perp t H.dir h fun L => (hc L).2,
    cvec_of_collinear (hc _).1 (hc _).2]

/-- **[P4.h12.a0.1]** [P4.h12.a0.1] for the reversed form [GE.E21f], used at the end `pair h`. -/
theorem vtxLineRev_of_collinear (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH)
    (hc : ∀ L, (t.vertexMom h L).minus = 0 ∧ (t.vertexMom h L).perp = 0) :
    vtxLineRev t H h = fsmul (-1)
      [(1, [Chain.Atom.vec (((-(t.vertexMom h H.loops).plus : ℝ) : ℂ) • cvec ⟨1, 0, 0⟩)]),
        (0, [Chain.Atom.lT])] := by
  have e : cvec (lcNeg (t.vertexMom h H.loops)) =
      ((-(t.vertexMom h H.loops).plus : ℝ) : ℂ) • cvec ⟨1, 0, 0⟩ :=
    cvec_of_collinear (k := lcNeg (t.vertexMom h H.loops)) (by simp [lcNeg, (hc _).1])
      (by simp [lcNeg, (hc _).2])
  rw [vtxLineRev, vtxLtCoeff_of_perp t H.dir h fun L => (hc L).2, e, neg_zero]

end GE

end DISFact
