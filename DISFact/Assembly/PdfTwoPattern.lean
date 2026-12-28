import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# [P4.h10.c] Pairings of the order-two PDF graphs: the finite check

An order-two PDF graph in the scope of the quark chain [GE.E32] has the target, two operators and two order-one
vertices, each `qqg` or `eikonalG`. Its ten half-edges off the target are numbered; a *pattern* gives the partner of
each, `none` for the target. The conditions of [G.21] and [GE.E32] on the pattern leave, up to the exchange of the
two order-one vertices and of the two Wilson-line slots of an `eikonalG` vertex, five patterns (18 graphs with the
sides of the cut). The numbering: `0`, `1` parton and Wilson line of the left operator, `2`, `3` of the right one,
`4 5 6` and `7 8 9` the two order-one vertices (quark, antiquark, gluon, or Wilson line twice and gluon; quark and
antiquark exchanged for an antiquark operator).
-/

namespace DISFact

namespace PdfTwo

/-- **[P4.h10.c.d1]** Partner of each half-edge off the target; `none` = target. -/
abbrev Pat := Fin 10 → Option (Fin 10)

/-- **[P4.h10.c.d2]** Vertices of the numbered half-edges: `0` target, `1`, `2` operators, `3`, `4` order-one
vertices. -/
def nvtx : Fin 10 → Fin 5 := ![1, 1, 2, 2, 3, 3, 3, 4, 4, 4]

/-- **[P4.h10.c.d3]** Species of the numbered half-edges: `0` quark, `1` antiquark (along the flow of the operator),
`2` Wilson line, `3` gluon. `k0`, `k1`: the order-one vertices are `eikonalG`. -/
def nsp (k0 k1 : Bool) : Fin 10 → Fin 4 :=
  ![1, 2, 0, 2, bif k0 then 2 else 0, bif k0 then 2 else 1, 3, bif k1 then 2 else 0, bif k1 then 2 else 1, 3]

/-- **[P4.h10.c.d4]** The dual species. -/
def dsp : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-- **[P4.h10.c.d5]** The vertex at the other end of a half-edge. -/
def pv (P : Pat) (i : Fin 10) : Fin 5 := match P i with
  | none => 0
  | some j => nvtx j

/-- **[P4.h10.c.d6]** Sides of the vertices. -/
def sdv (s0 s1 : Bool) : Fin 5 → Bool := ![true, true, false, s0, s1]

/-- **[P4.h10.c.d7]** A cut Wilson line. -/
def CutE (k0 k1 s0 s1 : Bool) (P : Pat) (i : Fin 10) : Prop :=
  nsp k0 k1 i = 2 ∧ sdv s0 s1 (nvtx i) ≠ sdv s0 s1 (pv P i)

instance (k0 k1 s0 s1 : Bool) (P : Pat) (i : Fin 10) : Decidable (CutE k0 k1 s0 s1 P i) := by
  unfold CutE; infer_instance

/-- **[P4.h10.c.d8]** A set of order-one vertices. -/
def vset (z3 z4 : Bool) : Fin 5 → Bool := ![false, false, false, z3, z4]

/-- **[P4.h10.c.d9]** The target has a quark or antiquark leg. -/
def CLeg (k0 k1 : Bool) (P : Pat) : Prop := ∃ i, P i = none ∧ nsp k0 k1 i ≠ 2 ∧ nsp k0 k1 i ≠ 3

/-- **[P4.h10.c.d10]** No closed quark line through the `qqg` vertices. -/
def CLoop (k0 k1 : Bool) (P : Pat) : Prop :=
  ∀ z3 z4 : Bool, (z3 = true ∨ z4 = true) → (z3 = true → k0 = false) → (z4 = true → k1 = false) →
    ¬ ∀ i, nsp k0 k1 i ≠ 2 → nsp k0 k1 i ≠ 3 → vset z3 z4 (nvtx i) = vset z3 z4 (pv P i)

/-- **[P4.h10.c.d11]** A line leaving a set of order-one vertices, not to the target. -/
def Out (z3 z4 : Bool) (P : Pat) (i : Fin 10) : Prop :=
  vset z3 z4 (nvtx i) = true ∧ P i ≠ none ∧ vset z3 z4 (pv P i) = false

instance (z3 z4 : Bool) (P : Pat) (i : Fin 10) : Decidable (Out z3 z4 P i) := by
  unfold Out; infer_instance

/-- **[P4.h10.c.d12]** No correction on a single target leg [G.20c]. -/
def CCorr (k0 k1 : Bool) (P : Pat) : Prop :=
  ∀ z3 z4 : Bool, (z3 = true ∨ z4 = true) → (z3 = true → k0 = false) → (z4 = true → k1 = false) →
    (z3 = true → z4 = true → ∃ i, nvtx i = 3 ∧ pv P i = 4) → (∃ i, vset z3 z4 (nvtx i) = true ∧ P i = none) →
    ¬ ∀ i j, Out z3 z4 P i → Out z3 z4 P j → i = j

/-- **[P4.h10.c.d13]** A set of vertices without the target. -/
def uset (u1 u2 u3 u4 : Bool) : Fin 5 → Bool := ![false, u1, u2, u3, u4]

/-- **[P4.h10.c.d14]** Every vertex reaches the target without a cut Wilson line [G.21]. -/
def CReach (k0 k1 s0 s1 : Bool) (P : Pat) : Prop :=
  ∀ u1 u2 u3 u4 : Bool, (∃ k, uset u1 u2 u3 u4 k = true) →
    ¬ ∀ i, uset u1 u2 u3 u4 (nvtx i) = true → ¬ CutE k0 k1 s0 s1 P i → uset u1 u2 u3 u4 (pv P i) = true

/-- **[P4.h10.c.d15]** A set of Wilson-line half-edges with those of the operators. -/
def wset (b4 b5 b7 b8 : Bool) : Fin 10 → Bool := ![false, true, false, true, b4, b5, false, b7, b8, false]

/-- **[P4.h10.c.d16a]** The set [P4.h10.c.d15] is closed under the outward steps [G.21b] that start at `i`. -/
def WClosed (k0 k1 s0 s1 b4 b5 b7 b8 : Bool) (P : Pat) (i : Fin 10) : Prop :=
  wset b4 b5 b7 b8 i = true → nsp k0 k1 i = 2 → ¬ CutE k0 k1 s0 s1 P i → ∀ j, P i = some j →
    (nvtx j = 3 ∨ nvtx j = 4) → ∀ k, nvtx k = nvtx j → k ≠ j → nsp k0 k1 k = 2 → wset b4 b5 b7 b8 k = true

set_option synthInstance.maxHeartbeats 200000 in
instance (k0 k1 s0 s1 b4 b5 b7 b8 : Bool) (P : Pat) (i : Fin 10) :
    Decidable (WClosed k0 k1 s0 s1 b4 b5 b7 b8 P i) := by
  unfold WClosed; infer_instance

/-- **[P4.h10.c.d16]** Every Wilson line is on a path from an operator to the cut [G.21]. -/
def CPath (k0 k1 s0 s1 : Bool) (P : Pat) : Prop :=
  ∀ b4 b5 b7 b8 : Bool, (∀ i, WClosed k0 k1 s0 s1 b4 b5 b7 b8 P i) →
    ∀ i, nsp k0 k1 i = 2 → wset b4 b5 b7 b8 i = true ∨ ∃ j, P i = some j ∧ wset b4 b5 b7 b8 j = true

/-- **[P4.h10.c.d17] The five patterns:** the ladder; `mix m`: one `eikonalG` vertex joined by a gluon to a `qqg`
vertex on the quark line, on the leg of the left (`m`) or right operator; `wil J`: two `eikonalG` vertices, whose
gluons are joined (`J`) or end at the target. -/
inductive Std
  | lad
  | mix (m : Bool)
  | wil (J : Bool)
  deriving DecidableEq

/-- **[P4.h10.c.d18]** The pattern of [P4.h10.c.d17]. -/
def Std.pat : Std → Pat
  | .lad => ![some 4, some 3, some 8, some 1, some 0, none, some 9, none, some 2, some 6]
  | .mix true => ![some 7, some 4, none, some 5, some 1, some 3, some 9, some 0, none, some 6]
  | .mix false => ![none, some 4, some 8, some 5, some 1, some 3, some 9, none, some 2, some 6]
  | .wil true => ![none, some 4, none, some 8, some 1, some 7, some 9, some 5, some 3, some 6]
  | .wil false => ![none, some 4, none, some 8, some 1, some 7, none, some 5, some 3, none]

/-- **[P4.h10.c.d19]** Which order-one vertices of [P4.h10.c.d17] are `eikonalG`. -/
def Std.eik : Std → Bool × Bool
  | .lad => (false, false)
  | .mix _ => (true, false)
  | .wil _ => (true, true)

/-- **[P4.h10.c.d20]** Exchange of the two Wilson-line slots of the first (`a`) and second (`b`) vertex. -/
def slot (a b : Bool) : Fin 10 → Fin 10 :=
  ![0, 1, 2, 3, bif a then 5 else 4, bif a then 4 else 5, 6, bif b then 8 else 7, bif b then 7 else 8, 9]

/-- **[P4.h10.c.d21]** Exchange of the two order-one vertices, on half-edges. -/
def exch (c : Bool) : Fin 10 → Fin 10 := bif c then ![0, 1, 2, 3, 7, 8, 9, 4, 5, 6] else id

/-- **[P4.h10.c.d22]** Renumbering of the half-edges. -/
def rho (c a b : Bool) (i : Fin 10) : Fin 10 := exch c (slot a b i)

/-- **[P4.h10.c.d23]** The conclusion: the pattern is one of [P4.h10.c.d17] after a renumbering. The order of the
sides along a Wilson line with two emissions is left, then right. -/
def Concl (k0 k1 s0 s1 : Bool) (P : Pat) : Prop :=
  ∃ c a b : Bool, (c = true → k0 = k1) ∧ (a = true → k0 = true) ∧ (b = true → k1 = true) ∧
    ∃ S ∈ [Std.lad, .mix true, .mix false, .wil true, .wil false], S.eik = (k0, k1) ∧
      (S.eik = (true, true) → ¬ ((bif c then s1 else s0) = false ∧ (bif c then s0 else s1) = true)) ∧
      ∀ i, P (rho c a b i) = (S.pat i).map (rho c a b)

/-- **[P4.h10.c.d24]** The check at a complete pattern. -/
def Leaf (k0 k1 : Bool) (P : Pat) : Prop :=
  CLeg k0 k1 P → CLoop k0 k1 P → CCorr k0 k1 P → ∀ s0 s1 : Bool, CPath k0 k1 s0 s1 P → CReach k0 k1 s0 s1 P →
    Concl k0 k1 s0 s1 P

instance (k0 k1 : Bool) (P : Pat) : Decidable (CLeg k0 k1 P) := by unfold CLeg; infer_instance

instance (k0 k1 : Bool) (P : Pat) : Decidable (CLoop k0 k1 P) := by unfold CLoop; infer_instance

instance (k0 k1 : Bool) (P : Pat) : Decidable (CCorr k0 k1 P) := by unfold CCorr; infer_instance

instance (k0 k1 s0 s1 : Bool) (P : Pat) : Decidable (CReach k0 k1 s0 s1 P) := by unfold CReach; infer_instance

set_option synthInstance.maxHeartbeats 200000 in
instance (k0 k1 s0 s1 : Bool) (P : Pat) : Decidable (CPath k0 k1 s0 s1 P) := by unfold CPath; infer_instance

instance (k0 k1 s0 s1 : Bool) (P : Pat) : Decidable (Concl k0 k1 s0 s1 P) := by unfold Concl; infer_instance

instance (k0 k1 : Bool) (P : Pat) : Decidable (Leaf k0 k1 P) := by unfold Leaf; infer_instance

/-- **[P4.h10.c.d25]** Condition on the partner of one half-edge. -/
def st (k0 k1 : Bool) (i : Fin 10) : Option (Fin 10) → Bool
  | none => decide (nsp k0 k1 i ≠ 2)
  | some j => decide (nsp k0 k1 j = dsp (nsp k0 k1 i) ∧ j ≠ i)

/-- **[P4.h10.c.d26]** The partner values. -/
def vals : List (Option (Fin 10)) :=
  [none, some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9]

/-- **[P4.h10.c.d27]** Search over all patterns, half-edge by half-edge. -/
def search (k0 k1 : Bool) : List (Fin 10) → Pat → List (Fin 10) → Bool
  | [], P, _ => decide (Leaf k0 k1 P)
  | i :: l, P, done => vals.all fun v =>
      !(st k0 k1 i v && done.all fun k => (decide (P k = some i)) == (decide (v = some k))) ||
        search k0 k1 l (fun k => if k = i then v else P k) (i :: done)

/-- **[P4.h10.c.p1]** Every value is in the list [P4.h10.c.d26]. -/
theorem mem_vals : ∀ v, v ∈ vals := by decide

/-- **[P4.h10.c.p2]** The search [P4.h10.c.d27] covers every pattern. -/
theorem leaf_of_search {k0 k1 : Bool} {Q : Pat} (h1 : ∀ i, st k0 k1 i (Q i) = true)
    (h2 : ∀ i k, Q k = some i ↔ Q i = some k) :
    ∀ (l : List (Fin 10)) (P : Pat) (done : List (Fin 10)), (∀ k ∈ done, P k = Q k) → (∀ i, i ∈ done ∨ i ∈ l) →
      search k0 k1 l P done = true → Leaf k0 k1 Q := by
  intro l
  induction l with
  | nil =>
    intro P done hP hc hs
    have : P = Q := funext fun i => hP i ((hc i).resolve_right (by simp))
    subst this
    simpa [search] using hs
  | cons i l ih =>
    intro P done hP hc hs
    have h := List.all_eq_true.1 hs (Q i) (mem_vals _)
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ih _ (i :: done) ?_ ?_ (h.resolve_left ?_)
    · intro k hk
      split_ifs with hki
      · rw [hki]
      · exact hP k ((List.mem_cons.1 hk).resolve_left hki)
    · intro j
      rcases hc j with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · rw [Bool.not_eq_false, Bool.and_eq_true]
      refine ⟨h1 i, List.all_eq_true.2 fun k hk => ?_⟩
      rw [hP k hk, beq_iff_eq, decide_eq_decide]
      exact h2 i k

set_option maxRecDepth 100000 in
/-- **[P4.h10.c.p3]** The search succeeds. -/
theorem search_ok : ∀ k ∈ [(false, false), (true, false), (true, true)],
    search k.1 k.2 [1, 3, 4, 5, 7, 8, 6, 9, 0, 2] (fun _ => none) [] = true := by
  decide +kernel

/-- **[P4.h10.c.p4] Patterns of the order-two PDF graphs:** the conditions of [G.21] and of the scope [GE.E32] leave
the five patterns [P4.h10.c.d17]. -/
theorem concl_of_pat {k0 k1 : Bool} (hk : k1 = true → k0 = true) {Q : Pat} (h1 : ∀ i, st k0 k1 i (Q i) = true)
    (h2 : ∀ i k, Q k = some i ↔ Q i = some k) : Leaf k0 k1 Q :=
  leaf_of_search h1 h2 [1, 3, 4, 5, 7, 8, 6, 9, 0, 2] (fun _ => none) [] (by simp) (by decide)
    (search_ok (k0, k1) (by revert hk; cases k0 <;> cases k1 <;> simp))

end PdfTwo

end DISFact
