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

/-- **[F1.11] (TODO)** `toMink` inverts `ofMink`. -/
theorem toMink_ofMink (v : Mink) : toMink (ofMink v) = v := by sorry

/-- **[F1.12] (TODO)** `ofMink` inverts `toMink`. -/
theorem ofMink_toMink (k : LC) : ofMink (toMink k) = k := by sorry

/-- **[F1.13] (TODO)** The light-cone product equals the Minkowski product. -/
theorem dot_ofMink (p q : Mink) : dot (ofMink p) (ofMink q) = Mink.dot p q := by sorry

/-- **[F1.14] Collinear projection** `k ↦ (k⁺, 0, 0_T)`, the momentum projection used by the
approximator `T_R`. -/
def collinearProj (k : LC) : LC := ⟨k.plus, 0, 0⟩

/-- **[F1.15] (TODO)** The collinear projection is idempotent. -/
theorem collinearProj_idem (k : LC) : collinearProj (collinearProj k) = collinearProj k := by
  sorry

/-- **[F1.16] (TODO)** A collinear-projected momentum is light-like. -/
theorem dot_collinearProj_self (k : LC) : dot (collinearProj k) (collinearProj k) = 0 := by
  sorry

end LC

end DISFact
