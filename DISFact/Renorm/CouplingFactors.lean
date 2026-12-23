import DISFact.Renorm.CouplingGhost

namespace DISFact.CouplingExpansion

open PowerSeries

/-- **[H2.d5]** A renormalization factor at fixed regulator. At positive orders
the input counterterms are the coefficients of Z − 1. -/
noncomputable def factorSeries (a : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => if j = 0 then 1 else a j

/-- **[H2.d5]** The zeroth input is ignored in the normalized factor. -/
@[simp] theorem factorSeries_constant (a : ℕ → ℂ) :
    constantCoeff (factorSeries a) = 1 := by
  simp [factorSeries, constantCoeff_mk]

/-- **[H2.d5]** Positive orders recover the counterterm coefficients. -/
theorem factorSeries_coeff (a : ℕ → ℂ) {j : ℕ} (hj : 0 < j) :
    coeff j (factorSeries a) = a j := by
  simp [factorSeries, coeff_mk, Nat.ne_of_gt hj]

variable {nf : ℕ} (v q : Fin nf → ℕ → ℂ) (g w h : ℕ → ℂ)

/-- **[H2.d5]** Coupling factor from the QQG vertex and quark field at flavor
zero when available, otherwise from the ghost vertex and ghost field. Both
expressions use the same gluon field factor. -/
noncomputable def schemeZa : ℂ⟦X⟧ :=
  if hn : 0 < nf then
    qqgZa (factorSeries (v ⟨0, hn⟩)) (factorSeries (q ⟨0, hn⟩)) (factorSeries g)
  else ghostZa (factorSeries w) (factorSeries h) (factorSeries g)

/-- **[H2.d5]** Both branches define normalized coupling factors. -/
@[simp] theorem schemeZa_constant : constantCoeff (schemeZa v q g w h) = 1 := by
  unfold schemeZa
  split
  · exact qqgZa_constant _ _ _ (factorSeries_constant _) (factorSeries_constant _)
      (factorSeries_constant _)
  · exact qqgZa_constant (factorSeries w) (factorSeries h) (factorSeries g)
      (factorSeries_constant _) (factorSeries_constant _) (factorSeries_constant _)

/-- **[H2.d5]** Linear coupling coefficient with at least one quark flavor. -/
theorem schemeZa_linear_pos (hn : 0 < nf) :
    coeff 1 (schemeZa v q g w h) = 2 * v ⟨0, hn⟩ 1 - 2 * q ⟨0, hn⟩ 1 - g 1 := by
  unfold schemeZa
  rw [dite_eq_left hn, qqgZa_linear _ _ _ (factorSeries_constant _)
    (factorSeries_constant _) (factorSeries_constant _)]
  simp only [factorSeries_coeff _ (show 0 < 1 by decide)]

/-- **[H2.d5]** Linear coupling coefficient in the pure gauge case. -/
theorem schemeZa_linear_zero (hn : nf = 0) :
    coeff 1 (schemeZa v q g w h) = 2 * w 1 - 2 * h 1 - g 1 := by
  unfold schemeZa
  rw [dite_eq_right (show ¬ 0 < nf by omega), ghostZa_linear _ _ _ (factorSeries_constant _)
    (factorSeries_constant _) (factorSeries_constant _)]
  simp only [factorSeries_coeff _ (show 0 < 1 by decide)]

/-- **[H2.d5]** If each flavor satisfies the cross-multiplied vertex identity,
the selected coupling factor equals the ghost expression at every order. -/
theorem schemeZa_eq_ghostZa
    (hst : ∀ f, factorSeries w * factorSeries (q f) = factorSeries (v f) * factorSeries h) :
    schemeZa v q g w h = ghostZa (factorSeries w) (factorSeries h) (factorSeries g) := by
  unfold schemeZa
  split
  · exact (ghostZa_eq_qqgZa_of_vertex_identity _ _ _ _ _ (factorSeries_constant _)
      (factorSeries_constant _) (factorSeries_constant _) (hst _)).symm
  · rfl

/-- **[H2.d5]** The same conditional identity permits any QQG flavor. -/
theorem schemeZa_eq_qqgZa
    (hst : ∀ f, factorSeries w * factorSeries (q f) = factorSeries (v f) * factorSeries h)
    (f : Fin nf) :
    schemeZa v q g w h = qqgZa (factorSeries (v f)) (factorSeries (q f)) (factorSeries g) := by
  rw [schemeZa_eq_ghostZa v q g w h hst]
  exact ghostZa_eq_qqgZa_of_vertex_identity _ _ _ _ _ (factorSeries_constant _)
    (factorSeries_constant _) (factorSeries_constant _) (hst f)

end DISFact.CouplingExpansion
