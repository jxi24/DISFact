import DISFact.Foundations.Minkowski

/-!
# Chapter 1 — Foundations: light-cone coordinates

**Convention (pending confirmation, `NOTES/questions.md` Q1):** Collins (2011) light-cone
coordinates `v^± = (v⁰ ± v³)/√2`, `v_T = (v¹, v²)`, so that
`p·q = p⁺q⁻ + p⁻q⁺ − p_T·q_T`. The target moves in the `+z` direction (large `P⁺`).
-/

namespace DISFact

open scoped RealInnerProductSpace

/-- **[F1.7] Light-cone vector** `(v⁺, v⁻, v_T)`. -/
structure LC where
  /-- plus component `v⁺ = (v⁰ + v³)/√2` -/
  plus : ℝ
  /-- minus component `v⁻ = (v⁰ − v³)/√2` -/
  minus : ℝ
  /-- transverse components `(v¹, v²)` -/
  perp : EuclideanSpace ℝ (Fin 2)

namespace LC

/-- **[F1.8] Light-cone form of the Minkowski product** `p⁺q⁻ + p⁻q⁺ − p_T·q_T`. -/
noncomputable def dot (p q : LC) : ℝ := p.plus * q.minus + p.minus * q.plus - ⟪p.perp, q.perp⟫

/-- **[F1.9] Light-cone components of a Minkowski vector.** -/
noncomputable def ofMink (v : Mink) : LC :=
  ⟨(v 0 + v 3) / √2, (v 0 - v 3) / √2, !₂[v 1, v 2]⟩

/-- **[F1.10] Minkowski components of a light-cone vector.** -/
noncomputable def toMink (k : LC) : Mink :=
  ![(k.plus + k.minus) / √2, k.perp 0, k.perp 1, (k.plus - k.minus) / √2]

/-- **[F1.11]** `toMink` inverts `ofMink`. -/
theorem toMink_ofMink (v : Mink) : toMink (ofMink v) = v := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [toMink, ofMink] <;> field_simp <;> simp only [h] <;> ring

/-- **[F1.12]** `ofMink` inverts `toMink`. -/
theorem ofMink_toMink (k : LC) : ofMink (toMink k) = k := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  obtain ⟨a, b, c⟩ := k
  simp only [ofMink, toMink, LC.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp; field_simp; simp only [h]; ring
  · simp; field_simp; simp only [h]; ring
  · ext i; fin_cases i <;> simp

/-- **[F1.13]** The light-cone product equals the Minkowski product. -/
theorem dot_ofMink (p q : Mink) : dot (ofMink p) (ofMink q) = Mink.dot p q := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [dot, ofMink, Mink.dot]
  simp [Fin.sum_univ_two, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  field_simp
  simp only [h]; ring

/-- **[F1.14] Collinear projection** `k ↦ (k⁺, 0, 0_T)`, the momentum projection used by the
approximator `T_R`. -/
def collinearProj (k : LC) : LC := ⟨k.plus, 0, 0⟩

/-- **[F1.15]** The collinear projection is idempotent. -/
theorem collinearProj_idem (k : LC) : collinearProj (collinearProj k) = collinearProj k := rfl

/-- **[F1.16]** A collinear-projected momentum is light-like. -/
theorem dot_collinearProj_self (k : LC) : dot (collinearProj k) (collinearProj k) = 0 := by
  simp [dot, collinearProj]

end LC

end DISFact
