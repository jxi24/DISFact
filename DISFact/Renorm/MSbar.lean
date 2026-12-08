import Mathlib

/-!
# Chapter 4 — Renormalization: MS-bar pole parts and the convolution algebra

* Pure poles in `ε` and the MS-bar factor `S_ε`.
* Coefficient functions as distributions on `(0, 1]`: a `δ(1 − z)` part, a plus-distribution
  part `[g(z)]₊` and a regular part. This class contains every massless MS-bar DIS coefficient.
* The Mellin convolution `(C ⊗ f)(x) = ∫_x^1 dz/z C(z) f(x/z)`.

**Convention (pending, `NOTES/questions.md` Q8):** `S_ε = (4π)^ε / Γ(1 − ε)` (Collins 2011
eq. (3.?)); the alternative `(4π e^{−γ_E})^ε` differs at `O(ε²)` and does not change MS-bar
counterterms at one loop but does at higher orders.
-/

namespace DISFact

open Complex Filter Topology

/-- **[R.1] Pure pole in `ε`:** `g(ε) = ∑_{j=1}^{K} a_j ε^{−j}`. In the code the index is
0-based: `a : Fin K → ℂ` and the `j`-th term is `a j * ε^{−(j+1)}`. Consumers usually pass to
the form `g ε = P(1/ε)` with a polynomial `P`, `P(0) = 0` ([R.4.aux]). -/
def IsPurePole (g : ℂ → ℂ) : Prop :=
  ∃ K : ℕ, ∃ a : Fin K → ℂ, ∀ ε, g ε = ∑ j, a j * ε ^ (-((j : ℤ) + 1))

/-- **[R.1a] Pure pole near `ε = 0`** (decision on B9, project lead, 2026-12-02): `g` agrees with
a pure pole on a punctured neighbourhood of `0`. This is the local statement of textbook
dimensional regularization (Laurent-expand at `ε → 0`, keep the poles): it says nothing about `g`
far from `0`, in particular not at the poles of `Γ`, where Mathlib's junk value `Γ = 0` made the
global form vacuous (`NOTES/blockers.md` B9). -/
def IsPurePoleNear (g : ℂ → ℂ) : Prop :=
  ∃ c, IsPurePole c ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℂ), g ε = c ε

/-- **[R.2] MS-bar factor** `S_ε = (4π)^ε / Γ(1 − ε)` (Collins 2011; decided, Q8). Conversion to
`(4π e^{−γ_E})^ε`: `docs/paper-notes/scheme-conversion.md`. -/
noncomputable def msbarFactor (ε : ℂ) : ℂ := (4 * Real.pi : ℂ) ^ ε / Gamma (1 - ε)

/-- **[R.3.aux]** Peeling off `n` Taylor coefficients: for `g` analytic at `0`,
`z^{−n} g(z) = ∑_{j<n} a_j z^{−(j+1)} + h(z)` for `z ≠ 0`, with `h` analytic at `0`. -/
theorem exists_polePart_aux (n : ℕ) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) :
    ∃ a : Fin n → ℂ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ z, z ≠ 0 → (z ^ n)⁻¹ * g z = (∑ j, a j * z ^ (-((j : ℤ) + 1))) + h z := by
  induction n with
  | zero => exact ⟨Fin.elim0, g, hg, fun z _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, h, hh, hz⟩ := ih
    refine ⟨Fin.cons (h 0) a, dslope h 0, hh.dslope 0, fun z hz0 => ?_⟩
    have hd : h z = h 0 + z * dslope h 0 z := by
      have := sub_smul_dslope h 0 z
      rw [sub_zero, smul_eq_mul] at this
      rw [this]; ring
    rw [Fin.sum_univ_succ, pow_succ, mul_inv, mul_comm (z ^ n)⁻¹, mul_assoc, hz z hz0, hd]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    have hzp : ∀ j : ℕ, z⁻¹ * z ^ (-((j : ℤ) + 1)) = z ^ (-(((j + 1 : ℕ) : ℤ) + 1)) := by
      intro j
      rw [← zpow_neg_one, ← zpow_add₀ hz0]
      congr 1; push_cast; ring
    rw [mul_add, Finset.mul_sum]
    simp only [mul_left_comm z⁻¹, hzp]
    push_cast
    field_simp
    ring

/-- **[R.3] Existence of the pole part.** A function meromorphic at `ε = 0` is a pure pole
plus a function analytic at `0`. -/
theorem exists_polePart (f : ℂ → ℂ) (hf : MeromorphicAt f 0) :
    ∃ c, IsPurePole c ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ ∀ᶠ ε in 𝓝[≠] 0, f ε = c ε + h ε := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨a, h, hh, hz⟩ := exists_polePart_aux n _ hn
  refine ⟨fun ε => ∑ j, a j * ε ^ (-((j : ℤ) + 1)), ⟨n, a, fun _ => rfl⟩, h, hh,
    eventually_nhdsWithin_of_forall fun z (hz0 : z ≠ 0) => ?_⟩
  rw [← hz z hz0, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz0),
    one_mul]

/-- **[R.4.aux]** A pure pole is a polynomial without constant term in `1/ε`. -/
theorem IsPurePole.exists_poly {c : ℂ → ℂ} (hc : IsPurePole c) :
    ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧ ∀ ε, c ε = P.eval ε⁻¹ := by
  obtain ⟨K, a, ha⟩ := hc
  refine ⟨∑ j : Fin K, Polynomial.C (a j) * Polynomial.X ^ ((j : ℕ) + 1), ?_, fun ε => ?_⟩
  · simp [Polynomial.eval_finsetSum]
  · rw [ha, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [zpow_neg, inv_pow, ← zpow_natCast]
    push_cast; rfl

/-- **[R.4] Uniqueness of the pole part** (hence of MS-bar counterterms): two pure poles
differing by a function analytic at `0` are equal. -/
theorem IsPurePole.eq_of_sub_analyticAt {c c' : ℂ → ℂ} (hc : IsPurePole c) (hc' : IsPurePole c')
    {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (heq : ∀ᶠ ε in 𝓝[≠] 0, c ε - c' ε = h ε) : c = c' := by
  obtain ⟨P, hP0, hP⟩ := hc.exists_poly
  obtain ⟨Q, hQ0, hQ⟩ := hc'.exists_poly
  suffices hPQ : P - Q = 0 by
    funext ε
    rw [hP, hQ, sub_eq_zero.1 hPQ]
  by_contra hne
  have hdeg : 0 < (P - Q).degree := by
    by_contra hle
    refine hne ?_
    rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 hle), Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_sub, hP0, hQ0, sub_zero, map_zero]
  have hinf : Tendsto (fun ε : ℂ => ‖(P - Q).eval ε⁻¹‖) (𝓝[≠] 0) atTop :=
    (P - Q).tendsto_norm_atTop hdeg tendsto_norm_inv_nhdsNE_zero_atTop
  have hfin : Tendsto (fun ε : ℂ => ‖(P - Q).eval ε⁻¹‖) (𝓝[≠] 0) (𝓝 ‖h 0‖) := by
    refine (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.congr' ?_
    filter_upwards [heq] with ε hε
    rw [← hε, hP, hQ, Polynomial.eval_sub]
  exact not_tendsto_atTop_of_tendsto_nhds hfin hinf

/-- **[R.5] Coefficient function** on `(0, 1]` as a distribution:
`C(z) = c δ(1 − z) + [g(z)]₊ + h(z)`, where `∫₀¹ [g]₊ φ = ∫₀¹ g(z)(φ(z) − φ(1)) dz`. -/
structure CoeffFn where
  /-- coefficient of `δ(1 − z)` -/
  delta : ℂ
  /-- the function under the plus prescription -/
  plus : ℝ → ℂ
  /-- the regular part -/
  reg : ℝ → ℂ

namespace CoeffFn

/-- **[R.6]** The zero coefficient function. -/
instance : Zero CoeffFn := ⟨⟨0, 0, 0⟩⟩

/-- **[R.7]** The identity of the convolution algebra, `δ(1 − z)`. -/
def deltaOne : CoeffFn := ⟨1, 0, 0⟩

/-- **[R.5a] Regular coefficient function** (decision Q15). The function `g` under the plus
prescription is integrable on `(0, 1 − δ]` for every `δ ∈ (0, 1)`, and
`(1 − z) g(z)` is integrable on `(0, 1]` (this allows `[log^k(1−z)/(1−z)]₊`). The regular part `h`
is integrable on `[δ, 1]` for every `δ > 0` (small-`z` terms such as `1/z` belong here).
For `x ∈ (0, 1)` the fields suffice for the integrals in `conv` if `f` is bounded and measurable
on `[x, 1]` and satisfies `‖f(y) − f(x)‖ ≤ L |y − x|` for `y` just to the right of `x`. -/
structure Regular (C : CoeffFn) : Prop where
  plus_int : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, MeasureTheory.IntegrableOn C.plus (Set.Ioc 0 (1 - δ))
  plus_weighted :
    MeasureTheory.IntegrableOn (fun z : ℝ => ((1 - z : ℝ) : ℂ) * C.plus z) (Set.Ioc 0 1)
  reg_int : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, MeasureTheory.IntegrableOn C.reg (Set.Icc δ 1)

/-- **[R.5b]** The zero coefficient function is regular. -/
theorem regular_zero : (0 : CoeffFn).Regular where
  plus_int _ _ := MeasureTheory.integrableOn_zero
  plus_weighted := by simp [show (0 : CoeffFn).plus = 0 from rfl]
  reg_int _ _ := MeasureTheory.integrableOn_zero

/-- **[R.5c]** `δ(1 − z)` is regular. -/
theorem regular_deltaOne : deltaOne.Regular where
  plus_int _ _ := MeasureTheory.integrableOn_zero
  plus_weighted := by simp [deltaOne]
  reg_int _ _ := MeasureTheory.integrableOn_zero

end CoeffFn

/-- **[R.8] Mellin convolution** `(C ⊗ f)(x) = ∫_x^1 (dz/z) C(z) f(x/z)`, with the plus
prescription written out:
`c f(x) + ∫_x^1 g(z)(f(x/z)/z − f(x)) dz − f(x) ∫_0^x g(z) dz + ∫_x^1 h(z) f(x/z) dz/z`.
The interval integrals are totalized. For their distributional interpretation, establish
integrability for the given coefficient and test function. -/
noncomputable def conv (C : CoeffFn) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  C.delta * f x
    + (∫ z in x..1, C.plus z * (f (x / z) / z - f x))
    - f x * (∫ z in (0 : ℝ)..x, C.plus z)
    + ∫ z in x..1, C.reg z * f (x / z) / z

/-- **[R.9]** `δ(1 − z)` is the identity for convolution. -/
theorem conv_deltaOne (f : ℝ → ℂ) (x : ℝ) : conv CoeffFn.deltaOne f x = f x := by
  simp [conv, CoeffFn.deltaOne]

/-- **[R.10]** Convolution with the zero coefficient vanishes. -/
theorem conv_zero (f : ℝ → ℂ) (x : ℝ) : conv 0 f x = 0 := by
  simp [conv, show (0 : CoeffFn) = ⟨0, 0, 0⟩ from rfl]

end DISFact
