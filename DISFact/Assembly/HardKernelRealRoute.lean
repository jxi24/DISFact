import DISFact.Assembly.HardKernelRealNum

/-!
# The routing of the real-emission graphs of a quark target (P4.h13)

For every momentum routing `R` of a graph `realG` with two cut lines: with `a` the loop coefficients of the target leg
and `b` those of the cut quark, every half-edge carries `±a`, `±b` or `±(a − b)` (`RealRoute`), hence `det(a, b) = ±1`.
From this alone: one hard direction `c` with `a·c = 0`, `b·c = ±1` (`exists_hardShape`), no external or on-shell
insertion, and the momenta at the point of [G.37.E30]. No choice of routing enters.
-/

namespace DISFact.HardKernelReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} (f : Fin nf) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-! ### The two loops -/

/-- **[P4.h13.r0]** `realG` has two loops. -/
theorem loops_real : (realG f p hp sx sy).g.loops = 2 := by simp [FGraph.loops]

variable {f} in
/-- **[P4.h13.r0]** The first loop. -/
def i0 : Fin (realG f p hp sx sy).g.loops := ⟨0, by rw [loops_real]; decide⟩

variable {f} in
/-- **[P4.h13.r0]** The second loop. -/
def i1 : Fin (realG f p hp sx sy).g.loops := ⟨1, by rw [loops_real]; decide⟩

/-- **[P4.h13.r0]** Two indices. -/
theorem fin_two {n : ℕ} (hn : n = 2) (a b : Fin n) (ha : a.1 = 0) (hb : b.1 = 1) :
    a ≠ b ∧ List.finRange n = [a, b] ∧
    (∀ {M : Type} [AddCommMonoid M] (F : Fin n → M), (∑ k, F k) = F a + F b) ∧
    ((List.finRange n).map (fun j => (Pi.single j 1 : Fin n → ℤ)) ++
      (List.finRange n).flatMap fun j => ((List.finRange n).filter fun k => decide (j < k)).flatMap
        fun k => [(Pi.single j 1 - Pi.single k 1 : Fin n → ℤ), Pi.single j 1 + Pi.single k 1]) =
      [Pi.single a 1, Pi.single b 1, Pi.single a 1 - Pi.single b 1, Pi.single a 1 + Pi.single b 1] := by
  subst hn
  obtain rfl : a = 0 := Fin.ext ha
  obtain rfl : b = 1 := Fin.ext hb
  exact ⟨by decide, rfl, fun F => Fin.sum_univ_two F, rfl⟩

/-- **[P4.h13.r0]** [P4.h13.r0] for the loops of `realG`. -/
theorem two_loops : (i0 : Fin (realG f p hp sx sy).g.loops) ≠ i1 ∧
    List.finRange (realG f p hp sx sy).g.loops = [i0, i1] ∧
    (∀ {M : Type} [AddCommMonoid M] (F : Fin (realG f p hp sx sy).g.loops → M),
      (∑ k, F k) = F i0 + F i1) ∧
    ((List.finRange (realG f p hp sx sy).g.loops).map (fun j => (Pi.single j 1 : _ → ℤ)) ++
      (List.finRange (realG f p hp sx sy).g.loops).flatMap fun j =>
        ((List.finRange (realG f p hp sx sy).g.loops).filter fun k => decide (j < k)).flatMap
          fun k => [(Pi.single j 1 - Pi.single k 1 : _ → ℤ), Pi.single j 1 + Pi.single k 1]) =
      [Pi.single i0 1, Pi.single i1 1, Pi.single i0 1 - Pi.single i1 1,
        Pi.single i0 1 + Pi.single i1 1] :=
  fin_two (loops_real f (p := p) (hp := hp) (sx := sx) (sy := sy)) i0 i1 rfl rfl

/-- **[P4.h13.r0]** No eikonal coordinate without eikonal lines. -/
theorem eikCoord_false {Γ : CutGraph nf} (R : MomentumRouting Γ) (h : ∀ k, Γ.g.field k ≠ .eikonal)
    (j : Fin Γ.g.loops) : eikCoord R j = false := by
  simp [eikCoord, h]

/-- **[P4.h13.r0]** [G.37.E25] from its three searches. -/
theorem externalPoint_eq {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) {a b : Fin Γ.g.nH}
    {k : Fin Γ.g.loops}
    (hT : (List.finRange Γ.g.nH).filter (fun h => Γ.g.kind (Γ.g.vtx h) == .target) = [a, b])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hk : (List.finRange Γ.g.loops).find? (fun k => R.loopCoeff a k == 1 || R.loopCoeff a k == -1) =
      some k) :
    PartonicEval.externalPoint R q =
      some (a, b, pinExternal R q (momentum 1) a k fun _ => ⟨0, 0, 0⟩) := by
  simp only [PartonicEval.externalPoint, hT, List.find?_cons, ha, hb, Bool.not_true, Bool.not_false,
    Option.bind_eq_bind, Option.bind_some, hk]
  rfl

/-! ### Conservation -/

/-- **[P4.h13.r1]** Sums over the half-edges of the vertices of `realG`. -/
theorem sum_halfEdges {M : Type*} [AddCommMonoid M] (F : Fin 12 → M) :
    (∑ h ∈ (realG f p hp sx sy).g.halfEdgesAt (0 : Fin 5), F h) = F 0 + F 1 ∧
    (∑ h ∈ (realG f p hp sx sy).g.halfEdgesAt (1 : Fin 5), F h) = F 2 + F 3 ∧
    (∑ h ∈ (realG f p hp sx sy).g.halfEdgesAt (2 : Fin 5), F h) = F 4 + F 5 ∧
    (∑ h ∈ (realG f p hp sx sy).g.halfEdgesAt (3 : Fin 5), F h) = F 6 + (F 7 + F 8) ∧
    (∑ h ∈ (realG f p hp sx sy).g.halfEdgesAt (4 : Fin 5), F h) = F 9 + (F 10 + F 11) := by
  have e0 : (realG f p hp sx sy).g.halfEdgesAt (0 : Fin 5) = ({0, 1} : Finset (Fin 12)) := by
    ext h; fin_cases h <;> simp [FGraph.halfEdgesAt]
  have e1 : (realG f p hp sx sy).g.halfEdgesAt (1 : Fin 5) = ({2, 3} : Finset (Fin 12)) := by
    ext h; fin_cases h <;> simp [FGraph.halfEdgesAt]
  have e2 : (realG f p hp sx sy).g.halfEdgesAt (2 : Fin 5) = ({4, 5} : Finset (Fin 12)) := by
    ext h; fin_cases h <;> simp [FGraph.halfEdgesAt]
  have e3 : (realG f p hp sx sy).g.halfEdgesAt (3 : Fin 5) = ({6, 7, 8} : Finset (Fin 12)) := by
    ext h; fin_cases h <;> simp [FGraph.halfEdgesAt]
  have e4 : (realG f p hp sx sy).g.halfEdgesAt (4 : Fin 5) = ({9, 10, 11} : Finset (Fin 12)) := by
    ext h; fin_cases h <;> simp [FGraph.halfEdgesAt]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; exact Finset.sum_pair (by simp)
  · rw [e1]; exact Finset.sum_pair (by simp)
  · rw [e2]; exact Finset.sum_pair (by simp)
  · rw [e3]
    exact (Finset.sum_insert (by simp)).trans (congrArg _ (Finset.sum_pair (by simp)))
  · rw [e4]
    exact (Finset.sum_insert (by simp)).trans (congrArg _ (Finset.sum_pair (by simp)))

/-- **[P4.h13.r2]** Conservation of one linear coefficient, `s` the photon's. -/
structure Flow (p : Fin 12 → Fin 12) (x : Fin 12 → ℤ) (s : ℤ) : Prop where
  pair : ∀ h, x (p h) = -x h
  v0 : x 0 + x 1 = 0
  v1 : x 2 + x 3 = s
  v2 : x 4 + x 5 = -s
  v3 : x 6 + (x 7 + x 8) = 0
  v4 : x 9 + (x 10 + x 11) = 0

/-- **[P4.h13.r2]** Loop coefficients. -/
theorem flow_loop (R : MomentumRouting (realG f p hp sx sy)) (j : Fin (realG f p hp sx sy).g.loops) :
    Flow p (fun h => R.loopCoeff h j) 0 := by
  have hs := sum_halfEdges f (p := p) (hp := hp) (sx := sx) (sy := sy) fun h => R.loopCoeff h
  have c := fun v => congrFun (R.cons_loop v) j
  exact
    { pair := fun h => congrFun (R.pair_loop h) j
      v0 := (congrFun hs.1.symm j).trans (c (0 : Fin 5))
      v1 := (congrFun hs.2.1.symm j).trans (c (1 : Fin 5))
      v2 := (congrFun hs.2.2.1.symm j).trans (c (2 : Fin 5))
      v3 := (congrFun hs.2.2.2.1.symm j).trans (c (3 : Fin 5))
      v4 := (congrFun hs.2.2.2.2.symm j).trans (c (4 : Fin 5)) }

/-- **[P4.h13.r2]** Photon coefficients. -/
theorem flow_q (R : MomentumRouting (realG f p hp sx sy)) : Flow p (fun h => R.qCoeff h) 1 := by
  have hs := sum_halfEdges f (p := p) (hp := hp) (sx := sx) (sy := sy) fun h => R.qCoeff h
  exact
    { pair := fun h => R.pair_q h
      v0 := hs.1.symm.trans ((R.cons_q (0 : Fin 5)).trans rfl)
      v1 := hs.2.1.symm.trans ((R.cons_q (1 : Fin 5)).trans rfl)
      v2 := hs.2.2.1.symm.trans ((R.cons_q (2 : Fin 5)).trans rfl)
      v3 := hs.2.2.2.1.symm.trans ((R.cons_q (3 : Fin 5)).trans rfl)
      v4 := hs.2.2.2.2.symm.trans ((R.cons_q (4 : Fin 5)).trans rfl) }

/-! ### The table of coefficients -/

/-- **[P4.h13.r3]** The coefficient vectors `±a`, `±b`, `±(a − b)`. -/
def dirs : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]

/-- **[P4.h13.r3]** Routing data of a two-cut graph `realG`: `tab h` gives the loop coefficients of `h` in
terms of those of the target leg `0` and of the cut quark `e`. -/
structure RealRoute (R : MomentumRouting (realG f p hp sx sy)) (e : Fin 12) (tab : Fin 12 → ℤ × ℤ) :
    Prop where
  mem : ∀ h, tab h ∈ dirs
  eq : ∀ h (j : Fin (realG f p hp sx sy).g.loops), R.loopCoeff h j = (tab h).1 * R.loopCoeff (0 : Fin 12) j +
    (tab h).2 * R.loopCoeff e j

variable {f}

/-- **[P4.h13.r4]** `det(a, b) = ±1`, entries of `a` in `{−1, 0, 1}`. -/
theorem RealRoute.det {R : MomentumRouting (realG f p hp sx sy)} {e : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (h : RealRoute f R e tab) :
    (R.loopCoeff (0 : Fin 12) i0 * R.loopCoeff e i1 -
        R.loopCoeff (0 : Fin 12) i1 * R.loopCoeff e i0 = 1 ∨
      R.loopCoeff (0 : Fin 12) i0 * R.loopCoeff e i1 -
        R.loopCoeff (0 : Fin 12) i1 * R.loopCoeff e i0 = -1) ∧
    (-1 ≤ R.loopCoeff (0 : Fin 12) i0 ∧ R.loopCoeff (0 : Fin 12) i0 ≤ 1) ∧
    (-1 ≤ R.loopCoeff (0 : Fin 12) i1 ∧ R.loopCoeff (0 : Fin 12) i1 ≤ 1) := by
  have k0 := congrFun (R.coord_loop i0)
  have k1 := congrFun (R.coord_loop i1)
  have e00 : (tab (R.coord i0)).1 * R.loopCoeff (0 : Fin 12) i0 +
      (tab (R.coord i0)).2 * R.loopCoeff e i0 = 1 :=
    (h.eq _ _).symm.trans (k0 i0)
  have e01 : (tab (R.coord i0)).1 * R.loopCoeff (0 : Fin 12) i1 +
      (tab (R.coord i0)).2 * R.loopCoeff e i1 = 0 :=
    (h.eq _ _).symm.trans (k0 i1)
  have e10 : (tab (R.coord i1)).1 * R.loopCoeff (0 : Fin 12) i0 +
      (tab (R.coord i1)).2 * R.loopCoeff e i0 = 0 :=
    (h.eq _ _).symm.trans (k1 i0)
  have e11 : (tab (R.coord i1)).1 * R.loopCoeff (0 : Fin 12) i1 +
      (tab (R.coord i1)).2 * R.loopCoeff e i1 = 1 :=
    (h.eq _ _).symm.trans (k1 i1)
  have m0 := h.mem (R.coord i0)
  have m1 := h.mem (R.coord i1)
  generalize tab (R.coord i0) = s at e00 e01 m0
  generalize tab (R.coord i1) = s' at e10 e11 m1
  generalize R.loopCoeff (0 : Fin 12) i0 = a0 at *
  generalize R.loopCoeff (0 : Fin 12) i1 = a1 at *
  generalize R.loopCoeff e i0 = b0 at *
  generalize R.loopCoeff e i1 = b1 at *
  have hd : (a0 * b1 - a1 * b0) * (s.1 * s'.2 - s.2 * s'.1) = 1 := by
    linear_combination (s'.1 * a1 + s'.2 * b1) * e00 + e11 - (s.1 * a1 + s.2 * b1) * e10
  refine ⟨?_, ?_⟩
  · rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hd) with h | h
    · exact .inl h
    · exact .inr h
  · clear hd
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at m0 m1
    rcases m0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases m1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only at e00 e01 e10 e11 <;> omega

/-- **[P4.h13.r5]** Annihilation of the target legs, `a·c = 0`. -/
theorem annihTarget_iff (R : MomentumRouting (realG f p hp sx sy)) (c : Fin (realG f p hp sx sy).g.loops → ℤ) :
    annihTarget R c = decide (R.loopCoeff (0 : Fin 12) i0 * c i0 +
      R.loopCoeff (0 : Fin 12) i1 * c i1 = 0) := by
  have hs : ∀ h : Fin 12, (∑ k, R.loopCoeff h k * c k) =
      R.loopCoeff h i0 * c i0 + R.loopCoeff h i1 * c i1 := fun h =>
    (two_loops f).2.2.1 fun k => R.loopCoeff h k * c k
  have f0 := (flow_loop f R i0).v0
  have f1 := (flow_loop f R i1).v0
  rw [Bool.eq_iff_iff, decide_eq_true_iff, annihTarget, List.all_eq_true]
  constructor
  · intro H
    have := H (0 : Fin 12) (List.mem_finRange _)
    rw [hs] at this
    simpa using this
  · intro H h _
    rw [hs]
    have h1 : R.loopCoeff (1 : Fin 12) i0 * c i0 + R.loopCoeff (1 : Fin 12) i1 * c i1 = 0 := by
      have a : R.loopCoeff (1 : Fin 12) i0 = -R.loopCoeff (0 : Fin 12) i0 := by
        omega
      have b : R.loopCoeff (1 : Fin 12) i1 = -R.loopCoeff (0 : Fin 12) i1 := by
        omega
      rw [a, b]; linear_combination -H
    by_cases e0 : h = (0 : Fin 12)
    · subst e0; simp [H]
    by_cases e1 : h = (1 : Fin 12)
    · subst e1; simp [h1]
    have hk : (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) ≠ .target := by
      revert e0 e1; fin_cases h <;> simp
    simp [hk]

/-- **[P4.h13.r6] One hard direction** `c`, with `a·c = 0` and `b·c = ±1`. -/
theorem RealRoute.exists_hardShape {R : MomentumRouting (realG f p hp sx sy)} {e : Fin 12}
    {tab : Fin 12 → ℤ × ℤ} (h : RealRoute f R e tab) :
    ∃ (j : Fin (realG f p hp sx sy).g.loops) (c : Fin (realG f p hp sx sy).g.loops → ℤ), hardShape R = .one j c ∧
      (R.loopCoeff (0 : Fin 12) i0 * c i0 + R.loopCoeff (0 : Fin 12) i1 * c i1 = 0) ∧
      (R.loopCoeff e i0 * c i0 + R.loopCoeff e i1 * c i1 = 1 ∨
        R.loopCoeff e i0 * c i0 + R.loopCoeff e i1 * c i1 = -1) := by
  obtain ⟨hdet, h0, h1⟩ := h.det
  have heik : ∀ k, eikCoord R k = false := by
    refine eikCoord_false R fun k => ?_
    rcases (field_real f (p := p) (hp := hp) (sx := sx) (sy := sy) k).1 with e | e | e <;> rw [e] <;>
      simp
  obtain ⟨h01, hfr, -, hcands⟩ := two_loops f (p := p) (hp := hp) (sx := sx) (sy := sy)
  have h10 := h01.symm
  have hdirs : hardDirs R = ([Pi.single i0 1, Pi.single i1 1, Pi.single i0 1 - Pi.single i1 1,
      Pi.single i0 1 + Pi.single i1 1] : List (Fin (realG f p hp sx sy).g.loops → ℤ)).filter fun c =>
        decide (R.loopCoeff (0 : Fin 12) i0 * c i0 + R.loopCoeff (0 : Fin 12) i1 * c i1 = 0) := by
    rw [← hcands, ← funext (annihTarget_iff R)]
    rfl
  have key : ∀ (j : Fin (realG f p hp sx sy).g.loops) (c : Fin (realG f p hp sx sy).g.loops → ℤ),
      hardDirs R = [c] → [i0, i1].find? (fun k => c k != 0) = some j → hardShape R = .one j c := by
    intro j c hc hj
    refine hardShape_of_hardDirs R c j hc (fun k _ => heik k) ?_
    rw [hfr]
    simpa only [heik, Bool.not_false, Bool.and_true] using hj
  generalize R.loopCoeff (0 : Fin 12) i0 = a0 at *
  generalize R.loopCoeff (0 : Fin 12) i1 = a1 at *
  generalize R.loopCoeff e i0 = b0 at *
  generalize R.loopCoeff e i1 = b1 at *
  obtain ⟨l0, u0⟩ := h0
  obtain ⟨l1, u1⟩ := h1
  have cases8 : (a1 = 0 ∧ a0 ≠ 0) ∨ (a0 = 0 ∧ a1 ≠ 0) ∨ (a0 = a1 ∧ a1 ≠ 0) ∨ (a0 = -a1 ∧ a1 ≠ 0) := by
    by_contra hc
    have : a0 = 0 ∧ a1 = 0 := by omega
    rw [this.1, this.2] at hdet
    omega
  have unit0 : a0 ≠ 0 → a0 = 1 ∨ a0 = -1 := by omega
  have unit1 : a1 ≠ 0 → a1 = 1 ∨ a1 = -1 := by omega
  rcases cases8 with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · refine ⟨i1, _, key i1 (Pi.single i1 1) (hdirs.trans ?_) ?_, ?_, ?_⟩
    all_goals rcases unit0 hn with rfl | rfl <;>
      simp [List.filter, Pi.single_apply, h01, h10] <;> omega
  · refine ⟨i0, _, key i0 (Pi.single i0 1) (hdirs.trans ?_) ?_, ?_, ?_⟩
    all_goals rcases unit1 hn with rfl | rfl <;>
      simp [List.filter, Pi.single_apply, h01, h10] <;> omega
  · refine ⟨i0, _, key i0 (Pi.single i0 1 - Pi.single i1 1) (hdirs.trans ?_) ?_, ?_, ?_⟩
    all_goals rcases unit1 hn with rfl | rfl <;>
      simp [List.filter, Pi.single_apply, h01, h10] <;> omega
  · refine ⟨i0, _, key i0 (Pi.single i0 1 + Pi.single i1 1) (hdirs.trans ?_) ?_, ?_, ?_⟩
    all_goals rcases unit1 hn with rfl | rfl <;>
      simp [List.filter, Pi.single_apply, h01, h10] <;> omega

/-! ### The external point -/

/-- **[P4.h13.r7]** The pinned point [G.37.E25]: no transverse momentum, `p` on the target leg. -/
theorem RealRoute.externalPoint {R : MomentumRouting (realG f p hp sx sy)} {e : Fin 12}
    {tab : Fin 12 → ℤ × ℤ} (h : RealRoute f R e tab)
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (q : LC) (hq : q.perp = 0) :
    ∃ L : FullLoop (realG f p hp sx sy),
      PartonicEval.externalPoint R q = some ((0 : Fin 12), (1 : Fin 12), L) ∧
      lineMomentum R q (0 : Fin 12) L = momentum 1 ∧ ∀ j, (L j).perp = 0 := by
  obtain ⟨hdet, h0, h1⟩ := h.det
  have hk : ∃ k, (List.finRange (realG f p hp sx sy).g.loops).find? (fun k =>
      R.loopCoeff (0 : Fin 12) k == 1 || R.loopCoeff (0 : Fin 12) k == -1) = some k ∧
      R.loopCoeff (0 : Fin 12) k ≠ 0 := by
    rcases hf : (List.finRange (realG f p hp sx sy).g.loops).find? (fun k =>
      R.loopCoeff (0 : Fin 12) k == 1 || R.loopCoeff (0 : Fin 12) k == -1) with _ | k
    · exfalso
      rw [List.find?_eq_none] at hf
      have f0 := hf i0 (List.mem_finRange _)
      have f1 := hf i1 (List.mem_finRange _)
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at f0 f1
      have z0 : R.loopCoeff (0 : Fin 12) i0 = 0 := by omega
      have z1 : R.loopCoeff (0 : Fin 12) i1 = 0 := by omega
      rw [z0, z1] at hdet
      omega
    · refine ⟨k, rfl, fun hz => ?_⟩
      have := List.find?_some hf
      rw [hz] at this
      exact absurd this (by decide)
  obtain ⟨k, hk, hk0⟩ := hk
  have hT : (List.finRange (realG f p hp sx sy).g.nH).filter (fun h =>
      (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) == .target) =
      [(0 : Fin 12), (1 : Fin 12)] := by
    simp (config := {decide := true}) [List.finRange_succ]
  refine ⟨pinExternal R q (momentum 1) (0 : Fin 12) k fun _ => ⟨0, 0, 0⟩,
    externalPoint_eq R q hT hs0 hs1 hk, lineMomentum_pinExternal R q (momentum 1) (0 : Fin 12) k _ hk0, ?_⟩
  · intro j
    have hr : (lineMomentum R q (0 : Fin 12)
        (Function.update (fun _ => (⟨0, 0, 0⟩ : LC)) k ⟨0, 0, 0⟩)).perp = 0 := by
      have : Function.update (fun _ : Fin (realG f p hp sx sy).g.loops => (⟨0, 0, 0⟩ : LC)) k
          ⟨0, 0, 0⟩ = fun _ => ⟨0, 0, 0⟩ := Function.update_eq_self k _
      rw [this]
      simp [lineMomentum, lcAdd, zlin, lcZsmul, hq]
    unfold pinExternal
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self, hr]
      simp [momentum]
    · simp only [Function.update_of_ne hj]

/-! ### Insertions -/

/-- **[P4.h13.r8]** No external and no on-shell insertion: an uncut internal line carries `±b` with a photon
coefficient different from the cut quark's, or `±a` with one different from the target leg's. -/
theorem RealRoute.insertions {R : MomentumRouting (realG f p hp sx sy)} {e : Fin 12}
    {tab : Fin 12 → ℤ × ℤ} (h : RealRoute f R e tab) (t : Term (realG f p hp sx sy)) (ht : t.route = R)
    (hun : ∀ h : Fin 12, h ≠ 0 → h ≠ 1 → p h ≠ 0 → p h ≠ 1 → Canon.isCut (realG f p hp sx sy) h = false →
      (tab h = (0, 1) ∧ R.qCoeff h = R.qCoeff e - 1) ∨ (tab h = (0, -1) ∧ R.qCoeff h = -(R.qCoeff e - 1)) ∨
      (tab h = (1, 0) ∧ R.qCoeff h = R.qCoeff (0 : Fin 12) + 1) ∨
      (tab h = (-1, 0) ∧ R.qCoeff h = -(R.qCoeff (0 : Fin 12) + 1)))
    (hcut : ∀ h : Fin 12, Canon.isCut (realG f p hp sx sy) h = true →
      (tab h = (0, 1) ∧ R.qCoeff h = R.qCoeff e) ∨ (tab h = (0, -1) ∧ R.qCoeff h = -R.qCoeff e) ∨
      tab h = (1, -1) ∨ tab h = (-1, 1)) :
    externalInsertion R = false ∧ onShellInsertion t = false := by
  obtain ⟨hdet, h0, h1⟩ := h.det
  have t1 : ∀ j : Fin (realG f p hp sx sy).g.loops, R.loopCoeff (1 : Fin 12) j = -R.loopCoeff (0 : Fin 12) j := fun j => by
    have := (flow_loop f R j).v0
    omega
  have q1 : R.qCoeff (1 : Fin 12) = -R.qCoeff (0 : Fin 12) := by
    have := (flow_q f R).v0
    omega
  have tgt : ∀ h : Fin 12, (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) = .target →
      h = 0 ∨ h = 1 := by
    intro h; fin_cases h <;> simp
  have ntgt : ∀ h : Fin 12, (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) ≠ .target →
      h ≠ 0 ∧ h ≠ 1 := by
    intro h; fin_cases h <;> simp
  have pl : ∀ (h : Fin 12) (j : Fin (realG f p hp sx sy).g.loops), R.loopCoeff (p h) j = -R.loopCoeff h j := fun h j =>
    (flow_loop f R j).pair h
  have pq : ∀ h : Fin 12, R.qCoeff (p h) = -R.qCoeff h := fun h => (flow_q f R).pair h
  constructor
  · rw [Bool.eq_false_iff]
    intro H
    simp only [externalInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, beq_iff_eq, List.all_eq_true, forall_const,
      Bool.or_eq_true] at H
    obtain ⟨u, ⟨⟨⟨⟨u1, u2⟩, u3⟩, -⟩, k, ⟨kT, -⟩, hsame⟩⟩ := H
    have hu := hun u (ntgt u u1).1 (ntgt u u1).2 (ntgt _ u2).1 (ntgt _ u2).2 u3
    have E0 := h.eq u i0
    have E1 := h.eq u i1
    have hsame' : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ R.qCoeff u = s * R.qCoeff (0 : Fin 12) ∧
        ∀ j : Fin (realG f p hp sx sy).g.loops, R.loopCoeff u j = s * R.loopCoeff (0 : Fin 12) j := by
      rcases tgt k kT with rfl | rfl <;> rcases hsame with ⟨x, y⟩ | ⟨x, y⟩
      · exact ⟨1, .inl rfl, by rw [x, one_mul], fun j => by rw [y j, one_mul]⟩
      · refine ⟨-1, .inr rfl, by rw [x]; exact (pq 0).trans (by ring), fun j => ?_⟩
        rw [y j]; exact (pl 0 j).trans (by ring)
      · exact ⟨-1, .inr rfl, by rw [x, q1]; ring, fun j => by rw [y j]; exact (t1 j).trans (by ring)⟩
      · refine ⟨1, .inl rfl, by rw [x]; exact (pq 1).trans (by rw [q1]; ring), fun j => ?_⟩
        rw [y j]; exact (pl 1 j).trans (by rw [t1]; ring)
    obtain ⟨s, hs, sq, sl⟩ := hsame'
    have S0 := sl i0
    have S1 := sl i1
    rw [E0] at S0
    rw [E1] at S1
    generalize R.loopCoeff (0 : Fin 12) i0 = a0 at *
    generalize R.loopCoeff (0 : Fin 12) i1 = a1 at *
    generalize R.loopCoeff e i0 = b0 at *
    generalize R.loopCoeff e i1 = b1 at *
    rcases hu with ⟨hu, hq⟩ | ⟨hu, hq⟩ | ⟨hu, hq⟩ | ⟨hu, hq⟩ <;> rw [hu] at S0 S1 <;>
      rcases hs with rfl | rfl <;> simp only at S0 S1 <;>
      first
      | omega
      | (exfalso
         have B0 : b0 = a0 ∨ b0 = -a0 := by omega
         have r0 : b0 = 1 * a0 ∧ b1 = 1 * a1 ∨ b0 = (-1) * a0 ∧ b1 = (-1) * a1 := by omega
         rcases r0 with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;> rw [r0, r1] at hdet <;> ring_nf at hdet <;> omega)
      | (exfalso
         interval_cases a0 <;> interval_cases a1 <;> omega)
  · rw [Bool.eq_false_iff]
    intro H
    subst ht
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne, List.all_eq_true, forall_const,
      Bool.or_eq_true] at H
    obtain ⟨u, ⟨⟨⟨⟨u3, u1⟩, u2⟩, -⟩, k, ⟨kc, -⟩, hsame⟩⟩ := H
    have hu := hun u (ntgt u u1).1 (ntgt u u1).2 (ntgt _ u2).1 (ntgt _ u2).2 u3
    have hc := hcut k kc
    have E0 := h.eq u i0
    have E1 := h.eq u i1
    have F0 := h.eq k i0
    have F1 := h.eq k i1
    have hsame' : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ t.route.qCoeff u = s * t.route.qCoeff k ∧
        ∀ j : Fin (realG f p hp sx sy).g.loops, t.route.loopCoeff u j = s * t.route.loopCoeff k j := by
      rcases hsame with ⟨y, x⟩ | ⟨y, x⟩
      · exact ⟨1, .inl rfl, by rw [x, one_mul], fun j => by rw [y j, one_mul]⟩
      · refine ⟨-1, .inr rfl, by rw [x]; exact (pq k).trans (by ring), fun j => ?_⟩
        rw [y j]; exact (pl k j).trans (by ring)
    obtain ⟨s, hs, sq, sl⟩ := hsame'
    have S0 := sl i0
    have S1 := sl i1
    rw [E0, F0] at S0
    rw [E1, F1] at S1
    generalize t.route.loopCoeff (0 : Fin 12) i0 = a0 at *
    generalize t.route.loopCoeff (0 : Fin 12) i1 = a1 at *
    generalize t.route.loopCoeff e i0 = b0 at *
    generalize t.route.loopCoeff e i1 = b1 at *
    have np : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → (m * a0 + n * b0 = 0 ∧ m * a1 + n * b1 = 0) → False := by
      intro m n hmn ⟨x0, x1⟩
      have hm : m * (a0 * b1 - a1 * b0) = 0 := by linear_combination b1 * x0 - b0 * x1
      have hn : n * (a0 * b1 - a1 * b0) = 0 := by linear_combination a0 * x1 - a1 * x0
      rcases hdet with d | d <;> rw [d] at hm hn <;> omega
    rcases hu with ⟨hu, hq⟩ | ⟨hu, hq⟩ | ⟨hu, hq⟩ | ⟨hu, hq⟩ <;> rw [hu] at S0 S1 <;>
      rcases hc with ⟨hc, hqc⟩ | ⟨hc, hqc⟩ | hc | hc <;> rw [hc] at S0 S1 <;>
      rcases hs with rfl | rfl <;> simp only at S0 S1 <;>
      first
      | omega
      | exact np 1 0 (by decide) ⟨by omega, by omega⟩
      | exact np 0 1 (by decide) ⟨by omega, by omega⟩
      | exact np 1 1 (by decide) ⟨by omega, by omega⟩
      | exact np 1 (-1) (by decide) ⟨by omega, by omega⟩
      | exact np 1 2 (by decide) ⟨by omega, by omega⟩
      | exact np 1 (-2) (by decide) ⟨by omega, by omega⟩
      | exact np 2 1 (by decide) ⟨by omega, by omega⟩
      | exact np 2 (-1) (by decide) ⟨by omega, by omega⟩

/-! ### The four graphs -/

/-- **[P4.h13.r9]** The rung. -/
theorem route_ladder (R : MomentumRouting (ladderG f)) :
    RealRoute f R 2 ![(1, 0), (-1, 0), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] := by
  refine ⟨by decide, fun h j => ?_⟩
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p4 := pr 4
  have p8 := pr 8
  simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.r9]** The interference, gluon from the left target leg. -/
theorem route_outerLeft (R : MomentumRouting (outerLeftG f)) :
    RealRoute f R 2 ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] := by
  refine ⟨by decide, fun h j => ?_⟩
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.r9]** The interference, gluon from the right target leg. -/
theorem route_outerRight (R : MomentumRouting (outerRightG f)) :
    RealRoute f R 9 ![(1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (0, -1), (-1, 1), (0, 1),
      (-1, 0), (1, -1)] := by
  refine ⟨by decide, fun h j => ?_⟩
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p4 := pr 4
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p4 p5 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.r9]** The struck line. -/
theorem route_struck (R : MomentumRouting (struckG f)) :
    RealRoute f R 6 ![(1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] := by
  refine ⟨by decide, fun h j => ?_⟩
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p5 := pr 5
  have p6 := pr 6
  have p8 := pr 8
  simp at p0 p1 p2 p5 p6 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

end DISFact.HardKernelReal
