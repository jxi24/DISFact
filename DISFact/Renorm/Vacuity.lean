import DISFact.Renorm.Hypotheses
import DISFact.Renorm.Laurent

/-!
# Chapter 4 — The H2 pure-pole defect (B9) and its fix

**The defect.** H2's `ct_msbar` / `Z_msbar` used to ask that `ct ε / S_ε ^ j` be a pure pole for
**every** `ε`. In Mathlib `Γ` is `0` at its poles, so `S_ε = (4π)^ε / Γ(1 − ε)` vanishes at
`ε = 1, 2, 3, …` ([R.16]). For `j ≥ 1` the quotient is then `0` at infinitely many points, so the
pure pole (a polynomial in `1/ε`) vanishes at infinitely many points, hence identically, and the
numerator vanishes wherever `S_ε ≠ 0` ([H2.v3]). The nonzero one-loop counterterm `S_ε / ε` was
rejected ([H2.v9]).

**The fix** (project lead, 2026-12-02): pure pole near `ε = 0` ([R.1a] `IsPurePoleNear`). Any
`S_ε ^ j` times a pure pole satisfies it ([H2.v10]), in particular `S_ε / ε` ([H2.v11]).
-/

namespace DISFact

open Complex Filter Topology

/-- **[H2.v2]** `S_n = 0` for every natural number `n ≥ 1`. -/
theorem msbarFactor_natCast {n : ℕ} (hn : 1 ≤ n) : msbarFactor n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (msbarFactor_eq_zero_iff _).2 ⟨m, by push_cast; ring⟩

/-- **[H2.v3] The global pure-pole-quotient form forces the numerator to vanish** (defect B9 of
the pre-fix H2). If `ε ↦ f ε / S_ε ^ j` is a pure pole for all `ε` with `j ≥ 1`, then `f ε = 0`
wherever `S_ε ≠ 0`, i.e. for every `ε ∉ {1, 2, 3, …}`. -/
theorem eq_zero_of_isPurePole_div_msbarFactor_pow {f : ℂ → ℂ} {j : ℕ} (hj : 1 ≤ j)
    (h : IsPurePole fun ε => f ε / msbarFactor ε ^ j) {ε : ℂ} (hε : msbarFactor ε ≠ 0) :
    f ε = 0 := by
  obtain ⟨P, -, hP⟩ := h.exists_poly
  have hroot : ∀ n : ℕ, P.IsRoot ((n + 1 : ℕ) : ℂ)⁻¹ := by
    intro n
    have := hP ((n + 1 : ℕ) : ℂ)
    rw [msbarFactor_natCast (Nat.le_add_left 1 n), zero_pow (by omega), div_zero] at this
    exact this.symm
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹)
      (fun a b hab => ?_) hroot
    simpa using hab
  have := hP ε
  rw [hP0, Polynomial.eval_zero, div_eq_zero_iff] at this
  exact this.resolve_right (pow_ne_zero _ hε)

/-- **[H2.v8]** The counterterm `S_ε / ε` is not identically zero: at `ε = −1` it is
`−(4π)^{−1} ≠ 0`. -/
theorem msbarFactor_mul_inv_neg_one_ne_zero : msbarFactor (-1) * (-1 : ℂ)⁻¹ ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (by norm_num)
  obtain ⟨n, hn⟩ := (msbarFactor_eq_zero_iff _).1 h
  have := congrArg Complex.re hn
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- **[H2.v9] The pre-fix global form rejects `S_ε / ε`:** `ε ↦ (S_ε / ε) / S_ε ^ 1` is not a pure
pole for all `ε` (although it equals `1/ε` wherever `S_ε ≠ 0`). -/
theorem not_isPurePole_msbarFactor_mul_inv_div :
    ¬ IsPurePole fun ε => (msbarFactor ε * ε⁻¹) / msbarFactor ε ^ 1 := by
  intro h
  refine msbarFactor_mul_inv_neg_one_ne_zero
    (eq_zero_of_isPurePole_div_msbarFactor_pow le_rfl h ?_)
  intro h0
  exact msbarFactor_mul_inv_neg_one_ne_zero (by rw [h0, zero_mul])

/-- **[H2.v10] Non-vacuity of the H2 clauses:** if `f = S_ε ^ j · c` near `0` with `c` a pure
pole (the MS-bar shape of an order-`j` counterterm), then `f / S_ε ^ j` is a pure pole near `0`,
as `ct_msbar` and `Z_msbar` require. -/
theorem isPurePoleNear_div_msbarFactor_pow {f c : ℂ → ℂ} {j : ℕ} (hc : IsPurePole c)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), f ε = msbarFactor ε ^ j * c ε) :
    IsPurePoleNear fun ε => f ε / msbarFactor ε ^ j := by
  refine ⟨c, hc, ?_⟩
  filter_upwards [hf, nhdsWithin_le_nhds msbarFactor_ne_zero_near] with ε hε h0
  rw [hε, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]

/-- **[H2.v11]** The nonzero one-loop counterterm `S_ε / ε` ([H2.v8]) satisfies the order-1
clause of H2. -/
theorem isPurePoleNear_msbarFactor_mul_inv_div :
    IsPurePoleNear fun ε => (msbarFactor ε * ε⁻¹) / msbarFactor ε ^ 1 :=
  isPurePoleNear_div_msbarFactor_pow (c := fun ε => ε⁻¹) ⟨1, fun _ => 1, fun ε => by simp⟩
    (Eventually.of_forall fun ε => by rw [pow_one])

/-! ### An explicit valid one-loop scheme (H2 non-vacuity, lead, 2026-12-03)

`MSbarScheme.oneLoop c P` has one-loop counterterms `c_k S_ε / ε`, the one-loop PDF kernel
`P_{ab} S_ε / ε`, `Z^{(0)} = δ_{ab} δ(1 − z)`, and nothing at higher orders. It satisfies H2 for
every `c` with the Ward relation [H2.w] and every `P` whose quark and antiquark block is `−δ_{ab} P⁽⁰⁾_qq`
([H2.z1], B132 (A)); the other QCD values (`Z₂`, `Z_g`, …, the entries of `P` with a gluon,
counterterm conventions Q-H1) are fixed by finiteness [H1.fin] and uniqueness [R.4], not by H2. -/

/-- **[H2.v12]** `a · S_ε / ε`, divided by `S_ε`, is a pure pole near `0`. -/
theorem isPurePoleNear_const_mul_msbar_div (a : ℂ) :
    IsPurePoleNear fun ε => a * (msbarFactor ε / ε) / msbarFactor ε ^ 1 :=
  isPurePoleNear_div_msbarFactor_pow (c := fun ε => a * ε⁻¹) ⟨1, fun _ => a, fun ε => by simp⟩
    (Eventually.of_forall fun ε => by rw [pow_one, div_eq_mul_inv]; ring)

/-- **[H2.v13]** `0 / S_ε ^ j` is a pure pole near `0`. -/
theorem isPurePoleNear_zero_div (j : ℕ) :
    IsPurePoleNear fun ε => (0 : ℂ) / msbarFactor ε ^ j :=
  ⟨fun _ => 0, ⟨0, Fin.elim0, fun ε => by simp⟩, Eventually.of_forall fun ε => zero_div _⟩

namespace MSbarScheme

variable {th : QCDTheory} {D : DimReg}

/-- **[H2.d6] One-loop MS-bar scheme from its pole coefficients:** the counterterm of a vertex
kind of order `1` is `c_k S_ε / ε`, every other counterterm is `0`;
`Z^{(0)}_{ab} = δ_{ab} δ(1 − z)`, `Z^{(1)}_{ab} = P_{ab} S_ε / ε` (each part of the coefficient
function multiplied by `S_ε / ε`), and `Z^{(j)} = 0` for `j ≥ 2`.

**All-orders:** one-loop witness only; there is no all-order non-vacuity statement yet (#58). -/
noncomputable def oneLoop (c : VertexKind th.nf → ℂ) (P : Parton th.nf → Parton th.nf → CoeffFn) :
    MSbarScheme th D where
  ct k ε := if k.ctOrder = some 1 then c k * (msbarFactor ε / ε) else 0
  Z j a b ε :=
    if j = 0 then (if a = b then CoeffFn.deltaOne else 0)
    else if j = 1 then
      ⟨(P a b).delta * (msbarFactor ε / ε), fun z => (P a b).plus z * (msbarFactor ε / ε),
        fun z => (P a b).reg z * (msbarFactor ε / ε)⟩
    else 0

/-- **[H2.d7]** Pole coefficients of the one-loop PDF kernel with only the quark and antiquark block:
`−δ_{ab} P⁽⁰⁾_qq` ([H.P1]) for quarks and antiquarks, `0` for every entry with a gluon. -/
noncomputable def quarkBlockKernel {nf : ℕ} (a b : Parton nf) : CoeffFn :=
  if a ≠ .gluon ∧ a = b then
    ⟨-FR.P0qq.delta, fun z => -FR.P0qq.plus z, fun z => -FR.P0qq.reg z⟩
  else 0

/-- **[H2.d7a]** Between quarks and antiquarks [H2.d7] is `−δ_{ab} P⁽⁰⁾_qq`. -/
theorem quarkBlockKernel_of_ne_gluon {nf : ℕ} (a b : Parton nf) (ha : a ≠ .gluon) (_ : b ≠ .gluon) :
    quarkBlockKernel a b = if a = b then
      ⟨-FR.P0qq.delta, fun z => -FR.P0qq.plus z, fun z => -FR.P0qq.reg z⟩ else 0 := by
  simp only [quarkBlockKernel, ne_eq, ha, not_false_eq_true, true_and]

/-- **[H2.v14] H2 is not vacuous:** every one-loop MS-bar scheme `oneLoop c P` with `c` obeying
the Ward relation `c (ctCurrent f 1) = c (ctQuark f 1)` ([H2.w]; decision of the project lead,
2026-12-08, B53) and `P_{ab} = −δ_{ab} P⁽⁰⁾_qq` between quarks and antiquarks ([H2.z1]; decision of the
project lead, 2026-12-26, B132 (A)) is valid, for all such pole coefficients `c` and `P` (in particular
for nonzero ones, [H2.v11]). Old → new: every `P` → `P` with the hypothesis `hP`. -/
theorem oneLoop_valid (c : VertexKind th.nf → ℂ) (P : Parton th.nf → Parton th.nf → CoeffFn)
    (hc : ∀ f, c (.ctCurrent f 1) = c (.ctQuark f 1))
    (hP : ∀ a b, a ≠ .gluon → b ≠ .gluon → P a b = if a = b then
      ⟨-FR.P0qq.delta, fun z => -FR.P0qq.plus z, fun z => -FR.P0qq.reg z⟩ else 0) :
    (oneLoop (D := D) c P).Valid where
  ct_none k hk := by
    funext ε
    simp [oneLoop, hk]
  ct_msbar k j hk := by
    simp only [oneLoop, hk]
    by_cases hj : j = 1
    · subst hj
      simpa using isPurePoleNear_const_mul_msbar_div (c k)
    · simpa [hj] using isPurePoleNear_zero_div j
  Z_zero a b ε := by simp [oneLoop]
  Z_msbar j hj a b := by
    have hj0 : j ≠ 0 := by omega
    by_cases h1 : j = 1
    · subst h1
      simp only [oneLoop, one_ne_zero, ite_false, ite_true]
      exact ⟨isPurePoleNear_const_mul_msbar_div _, fun z => isPurePoleNear_const_mul_msbar_div _,
        fun z => isPurePoleNear_const_mul_msbar_div _⟩
    · simp only [oneLoop, hj0, h1, ite_false]
      exact ⟨isPurePoleNear_zero_div j, fun _ => isPurePoleNear_zero_div j,
        fun _ => isPurePoleNear_zero_div j⟩
  ct_ward f := Eventually.of_forall fun ε => by
    simp [oneLoop, VertexKind.ctOrder, hc f]
  Z_one a b ha hb := Eventually.of_forall fun ε => by
    simp only [oneLoop, one_ne_zero, ite_false, ite_true, hP a b ha hb]
    by_cases hab : a = b
    · simp only [hab, ite_true, FR.expectedZ1qq, CoeffFn.mk.injEq]
      exact ⟨by ring, by funext z; ring, by funext z; ring⟩
    · simp only [hab, ite_false]
      change (⟨(0 : ℂ) * (msbarFactor ε / ε), fun _ => (0 : ℂ) * (msbarFactor ε / ε),
        fun _ => (0 : ℂ) * (msbarFactor ε / ε)⟩ : CoeffFn) = ⟨0, fun _ => 0, fun _ => 0⟩
      simp only [zero_mul]

/-- **[H2.v15]** There is a valid MS-bar scheme with a nonzero one-loop counterterm. -/
theorem exists_valid_ct_ne_zero (k : VertexKind th.nf) (hk : k.ctOrder = some 1) :
    ∃ ren : MSbarScheme th D, ren.Valid ∧ ren.ct k ≠ 0 := by
  refine ⟨oneLoop (fun _ => 1) quarkBlockKernel,
    oneLoop_valid _ _ (fun _ => rfl) quarkBlockKernel_of_ne_gluon, fun h => ?_⟩
  have h1 := congrFun h (-1)
  simp only [oneLoop, hk, ite_true, one_mul, Pi.zero_apply] at h1
  exact msbarFactor_mul_inv_neg_one_ne_zero (by rw [← div_eq_mul_inv]; exact h1)

/-- **[H2.v16] H2 can be satisfied:** for every theory there is a valid MS-bar scheme (with the clause
[H2.z1] of B132 (A)): no counterterms and the PDF kernel [H2.d7]. -/
theorem exists_valid (th : QCDTheory) (D : DimReg) : ∃ ren : MSbarScheme th D, ren.Valid :=
  ⟨oneLoop (fun _ => 0) quarkBlockKernel,
    oneLoop_valid _ _ (fun _ => rfl) quarkBlockKernel_of_ne_gluon⟩

end MSbarScheme

end DISFact
