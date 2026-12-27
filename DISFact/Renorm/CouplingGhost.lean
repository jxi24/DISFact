import DISFact.Renorm.CouplingSeries

/-!
The ghost–gluon vertex provides a coupling expression even in the absence
of quarks. See Chetyrkin, hep-ph/0405193, equations (11) and (12).
All factors are formal Z-series. No Slavnov–Taylor identity is assumed
of MSbarScheme.Valid, and no signs for counterterm insertions are chosen.
-/

namespace DISFact.CouplingExpansion

open PowerSeries

/-- **[H2.d5]** Squared ghost–gluon quotient from the ghost vertex W, ghost
field H and gluon field D. This expression requires no flavor index. -/
noncomputable def ghostZa (W H D : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  W ^ 2 * (H ^ 2 * D)⁻¹

/-- **[H2.d5]** Normalized fields give a unique solution of the squared
ghost–gluon vertex equation, including in the zero-flavor case. -/
theorem eq_ghostZa_iff (W H D Z : ℂ⟦X⟧) (hH : constantCoeff H = 1)
    (hD : constantCoeff D = 1) :
    Z = ghostZa W H D ↔ Z * (H ^ 2 * D) = W ^ 2 :=
  eq_qqgZa_iff W H D Z hH hD

/-- **[H2.d5]** First-order coefficient in the ghost–gluon expression. -/
theorem ghostZa_linear (W H D : ℂ⟦X⟧) (hW : constantCoeff W = 1)
    (hH : constantCoeff H = 1) (hD : constantCoeff D = 1) :
    coeff 1 (ghostZa W H D) = 2 * coeff 1 W - 2 * coeff 1 H - coeff 1 D :=
  qqgZa_linear W H D hW hH hD

/-- **[H2.d5]** The ghost and QQG expressions agree exactly when the
squared cross products of vertex and field factors agree. -/
theorem ghostZa_eq_qqgZa_iff (W H V Q D : ℂ⟦X⟧) (hH : constantCoeff H = 1)
    (hQ : constantCoeff Q = 1) (hD : constantCoeff D = 1) :
    ghostZa W H D = qqgZa V Q D ↔ (W * Q) ^ 2 = (V * H) ^ 2 := by
  have hW := (eq_ghostZa_iff W H D _ hH hD).mp (Eq.refl (ghostZa W H D))
  have key : ghostZa W H D * (Q ^ 2 * D) * H ^ 2 = (W * Q) ^ 2 := by
    rw [mul_pow, ← hW]
    ring
  rw [eq_qqgZa_iff V Q D _ hQ hD, ← key, mul_pow V H]
  constructor
  · intro h
    rw [h]
  · intro h
    have hne : H ^ 2 ≠ 0 := by
      intro hz
      have he := congrArg constantCoeff hz
      simp [hH] at he
    exact mul_right_cancel₀ hne h

/-- **[H2.d5]** The cross-multiplied Slavnov–Taylor identity suffices for
agreement to all orders for each quark flavor for which it holds. -/
theorem ghostZa_eq_qqgZa_of_vertex_identity (W H V Q D : ℂ⟦X⟧)
    (hH : constantCoeff H = 1) (hQ : constantCoeff Q = 1) (hD : constantCoeff D = 1)
    (h : W * Q = V * H) : ghostZa W H D = qqgZa V Q D := by
  apply (ghostZa_eq_qqgZa_iff W H V Q D hH hQ hD).2
  rw [h]

end DISFact.CouplingExpansion
