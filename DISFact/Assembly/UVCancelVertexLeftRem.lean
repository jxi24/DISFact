import DISFact.Assembly.UVCancelVertexLeftChain
import DISFact.Assembly.UVCancelNonCt

/-!
# [R.15a.3.p3] The `vertexLeft` remainder after the in-graph pairing

The UV-subtraction value [R.15a.d1] of the `vertexLeft` remainder
`b − T_{0,3} b − T_{0} b + T_{0}(T_{0,3} b)` ([R.15a.3.p3.h5zz59]) loses the pair
`−T_{0,3} b + T_{0}(T_{0,3} b)` ([R.15a.3.p3.h5zz77], `Re ε < 1`, lead decision (A) 2026-12-22):
what remains is `b − T_{0} b`, the part that cancels against the partner graphs (B62, B65 pairing).
The `p3` limit `ε → 0` only needs this on a punctured neighbourhood of `0`.
-/

namespace DISFact

open Filter Topology CtGraphs

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz79]** `vertexLeft` has no counterterm vertex. -/
theorem vertexLeft_hasCt (f : Fin th.nf) : GE.hasCt (Γ := vertexLeft f) = false := by
  simp [GE.hasCt, List.finRange_succ, VertexKind.ctOrder]

/-- **[R.15a.3.p3.h5zz79]** (after #211, [GE.E27b]) No term on the routing of `vertexLeftQ a f` is
an on-shell insertion: with the loop coordinates on half-edges `1` and `4` ([R.15a.3.p3.h5zz36]),
the cut line `4`–`2` carries `∓ℓ₀`, the uncut non-target lines carry `±ℓ₁` or `±(ℓ₀ + ℓ₁)`. -/
theorem vertexLeftQ_onShellInsertion_false (a : Bool) (f : Fin th.nf)
    (t : GE.Term (vertexLeftQ a f))
    (hR : GE.routing (vertexLeftQ a f) = some t.route) : GE.onShellInsertion t = false := by
  obtain ⟨R, hR', -, hc0, hc1⟩ := GE.vertexLeftQ_routing a f
  have hRR : t.route = R := Option.some.inj (hR.symm.trans hR')
  obtain ⟨j0, hj0⟩ : ∃ j : Fin (vertexLeftQ a f).g.loops, j = ⟨0, by simp [FGraph.loops]⟩ := ⟨_, rfl⟩
  obtain ⟨j1, hj1⟩ : ∃ j : Fin (vertexLeftQ a f).g.loops, j = ⟨1, by simp [FGraph.loops]⟩ := ⟨_, rfl⟩
  have hne : j0 ≠ j1 := by
    rw [hj0, hj1]; exact fun h => absurd (congrArg Fin.val h) (by simp)
  have c0 := R.coord_loop j0
  have c1 := R.coord_loop j1
  rw [← hj0] at hc0; rw [← hj1] at hc1
  rw [hc0] at c0; rw [hc1] at c1
  have c00 := congrFun c0 j0
  have c01 := congrFun c0 j1
  have c10 := congrFun c1 j0
  have c11 := congrFun c1 j1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm] at c00 c01 c10 c11
  have e00 := congrFun (R.cons_loop 0) j0
  have e01 := congrFun (R.cons_loop 0) j1
  have e10 := congrFun (R.cons_loop 1) j0
  have e11 := congrFun (R.cons_loop 1) j1
  have e20 := congrFun (R.cons_loop 2) j0
  have e21 := congrFun (R.cons_loop 2) j1
  have e30 := congrFun (R.cons_loop 3) j0
  have e31 := congrFun (R.cons_loop 3) j1
  have e40 := congrFun (R.cons_loop 4) j0
  have e41 := congrFun (R.cons_loop 4) j1
  have p0_0 := congrFun (R.pair_loop 0) j0
  have p0_1 := congrFun (R.pair_loop 0) j1
  have p1_0 := congrFun (R.pair_loop 1) j0
  have p1_1 := congrFun (R.pair_loop 1) j1
  have p2_0 := congrFun (R.pair_loop 2) j0
  have p2_1 := congrFun (R.pair_loop 2) j1
  have p3_0 := congrFun (R.pair_loop 3) j0
  have p3_1 := congrFun (R.pair_loop 3) j1
  have p4_0 := congrFun (R.pair_loop 4) j0
  have p4_1 := congrFun (R.pair_loop 4) j1
  have p5_0 := congrFun (R.pair_loop 5) j0
  have p5_1 := congrFun (R.pair_loop 5) j1
  have p6_0 := congrFun (R.pair_loop 6) j0
  have p6_1 := congrFun (R.pair_loop 6) j1
  have p7_0 := congrFun (R.pair_loop 7) j0
  have p7_1 := congrFun (R.pair_loop 7) j1
  have p8_0 := congrFun (R.pair_loop 8) j0
  have p8_1 := congrFun (R.pair_loop 8) j1
  have p9_0 := congrFun (R.pair_loop 9) j0
  have p9_1 := congrFun (R.pair_loop 9) j1
  have p10_0 := congrFun (R.pair_loop 10) j0
  have p10_1 := congrFun (R.pair_loop 10) j1
  have p11_0 := congrFun (R.pair_loop 11) j0
  have p11_1 := congrFun (R.pair_loop 11) j1
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e00 e01 e10 e11 e20 e21 e30 e31 e40 e41
  simp at p0_0 p0_1 p1_0 p1_1 p2_0 p2_1 p3_0 p3_1 p4_0 p4_1 p5_0 p5_1 p6_0 p6_1 p7_0 p7_1 p8_0 p8_1 p9_0 p9_1 p10_0 p10_1 p11_0 p11_1
  rw [Bool.eq_false_iff]
  intro H
  simp only [GE.onShellInsertion, hRR, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at H
  obtain ⟨h, hh, h', hh', hs⟩ := H
  have s0 : R.loopCoeff h j0 = R.loopCoeff h' j0 ∨
      R.loopCoeff h j0 = R.loopCoeff ((vertexLeftQ a f).g.pair h') j0 := by
    rcases hs with hs | hs
    · exact Or.inl (hs.1 j0 trivial)
    · exact Or.inr (hs.1 j0 trivial)
  have s1 : R.loopCoeff h j1 = R.loopCoeff h' j1 ∨
      R.loopCoeff h j1 = R.loopCoeff ((vertexLeftQ a f).g.pair h') j1 := by
    rcases hs with hs | hs
    · exact Or.inl (hs.1 j1 trivial)
    · exact Or.inr (hs.1 j1 trivial)
  clear hs
  cases a <;> fin_cases h' <;> simp (config := {decide := true}) [GE.Canon.isCut, FieldKind.dual] at hh' <;>
    fin_cases h <;> simp (config := {decide := true}) [GE.Canon.isCut, FieldKind.dual] at hh <;>
    simp at s0 s1 <;> omega

/-- **[R.15a.3.p3.h5zz79]** The term of `T_{0,3} t` keeps the kinematics of `t`. -/
theorem vertexLeft_T1_kin (f : Fin th.nf) (t : GE.Term (vertexLeft f)) :
    (addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))).kin = t.kin :=
  rfl

/-- **[R.15a.3.p3.h5zz79]** The term of `T_{0,3} t` keeps the PDF counterterm datum of `t`. -/
theorem vertexLeft_T1_pdfCt (f : Fin th.nf) (t : GE.Term (vertexLeft f)) :
    (addPair (.quark 2 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))).pdfCt =
      t.pdfCt :=
  rfl

end DISFact
