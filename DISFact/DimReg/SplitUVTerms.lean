import DISFact.DimReg.SplitTranslated
import DISFact.DimReg.UVSubtraction

/-!
# Chapter 2 — Dimensional regularization: the option (iii′) terms at `r ≥ 1` (P0.U)

Decision of the project lead (2026-12-04, PR #28): stable radii for the integrand families on the
one-loop R.15 path at `r = 2`, including the option (iii′) subtraction terms of
`DimReg/UVSubtraction.lean` ([G.35s.d8]). In the hard-loop scheme `D.integral (2 − 2ε) 2`, with
`t = l_T² = ‖v‖² + k_⊥²`, the subtraction `F₀ + A/(t + M²) − C · b(t)` is a sum of
* a constant, which is scaleless: its transverse continuation vanishes ([P0.U1]);
* `A` times the complex-mass tadpole with `b = 1` ([P0.U2]);
* `C` times the normalized bump `b(t) = (M²/π)(t + M²)^{−2}`, i.e. the tadpole with `b = 2`
  ([P0.U3]).

Each has a stable radius, so the sum is good and its value is `A·T₁ − C·(M²/π)·T₂` with the
`s`-dimensional tadpoles `T_b` ([P0.U5]). This is the `r ≥ 1` counterpart of [G.35s.6] and
[G.35s.7] (which are at `r = 0`). The individual terms are not Lebesgue integrable in 4 dimensions,
so P0a.4g is not claimed for them; it applies to the subtracted integrand.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.U1a]** An integrand whose transverse continuation vanishes identically has stable
radius 1, and its regulated value is `0` off a discrete set. -/
theorem splitDR_of_transverseDR_eq_zero {r : ℕ} {f : DRIntegrand r}
    (h : ∀ s v, transverseDR s r f v = 0) :
    StableRadius r f 1 ∧ splitDR r f =ᶠ[codiscrete ℂ] fun _ => 0 := by
  refine splitDR_of_pieces (f := f) one_pos (K := 0) fun R _ => ?_
  have hp : ∀ A s, IntegrableOn (transverseDR s r f) A ∧ (0 : ℂ → ℂ) s = pieceIntegral r f A s :=
    fun A s => by
      have e : transverseDR s r f = fun _ => 0 := funext (h s)
      simp [pieceIntegral, e]
  exact ⟨0, 0, ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall (hp _)⟩,
    ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall (hp _)⟩, by simp⟩

/-- **[P0.U1b]** A constant radial profile is radially admissible (scaleless power `ρ^0`). -/
theorem nonempty_radialAdmissible_const (c : ℂ) :
    Nonempty (RadialAdmissible fun _ : ℝ => c) :=
  ⟨(((scalelessAdmissible 0).addSmul (scalelessAdmissible 0) (c - 1))).congr fun ρ _ => by
    simp only [cpow_zero]; ring⟩

/-- **[P0.U1c]** The radial continuation of a constant is `0` (scaleless). -/
theorem radialDRAny_const (c s : ℂ) : radialDRAny (fun _ : ℝ => c) s = 0 := by
  have e : radialDRAny (fun _ : ℝ => c) = radialDRAny fun ρ : ℝ => c * (ρ : ℂ) ^ (0 : ℂ) :=
    radialDRAny_congr fun ρ _ => by simp
  rw [e, radialDRAny_const_mul ⟨scalelessAdmissible 0⟩, radialDRAny_eq (scalelessAdmissible 0),
    radialDR_scaleless, mul_zero]

/-- **[P0.U1] Constants are scaleless at every `r`:** stable radius 1 and value `0`. -/
theorem splitDR_const (r : ℕ) (c : ℂ) :
    StableRadius r (fun _ _ => c) 1 ∧ splitDR r (fun _ _ => c) =ᶠ[codiscrete ℂ] fun _ => 0 :=
  splitDR_of_transverseDR_eq_zero fun s v => by
    rw [transverseDR, radialDRAny_const, mul_zero]

/-- **[P0.U1e] (B37 (a2)) Integrands independent of the radial transverse variable are
scaleless:** if `f(v, ρ) = g(v)` (e.g. a virtual-loop value independent of `l_T`), the regulated
value is `0` off a discrete set. -/
theorem splitDR_radial_const (r : ℕ) (g : EuclideanSpace ℝ (Fin r) → ℂ) :
    splitDR r (fun v _ => g v) =ᶠ[codiscrete ℂ] fun _ => 0 :=
  (splitDR_of_transverseDR_eq_zero fun s v => by
    rw [transverseDR, radialDRAny_const, mul_zero]).2

/-- **[P0.U1d]** Constants are good. -/
theorem splitGood_const (r : ℕ) (c : ℂ) : SplitGood r (fun _ _ => c) :=
  ⟨⟨1, (splitDR_const r c).1⟩, fun _ => nonempty_radialAdmissible_const c⟩

/-- **[P0.U2a]** The transverse continuation commutes with constant factors. -/
theorem transverseDR_smul {r : ℕ} {f : DRIntegrand r} (hf : ∀ v, Nonempty (RadialAdmissible (f v)))
    (c s : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (c • f) v = c * transverseDR s r f v := by
  rw [transverseDR, transverseDR, show (c • f) v = fun ρ => c * f v ρ from rfl,
    radialDRAny_const_mul (hf v)]
  ring

/-- **[P0.U2] Multiples of the translated complex-mass tadpole are good**, with value
`c · π^{s/2} Γ(b − s/2)/Γ(b) μ^{s/2−b}` off a discrete set. -/
theorem splitGood_propagatorIntegrandC {r : ℕ} (hr : 1 ≤ r) (p : EuclideanSpace ℝ (Fin r))
    (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    SplitGood r (propagatorIntegrandC r p μ b) ∧
      splitDR r (propagatorIntegrandC r p μ b) =ᶠ[codiscrete ℂ] fun s => tadpoleC s b μ := by
  have hadm : ∀ v, Nonempty (RadialAdmissible (propagatorIntegrandC r p μ b v)) := fun v =>
    ⟨(propagatorAdmissibleC 0 b (ofReal_add_mem_slitPlane hμ (sq_nonneg ‖v + p‖))).congr
      (propagatorIntegrandC_eqOn_translated r p μ b v)⟩
  obtain ⟨hst, heq⟩ := tadpoleC_parallel_translated hr p b hμ
  exact ⟨⟨⟨1, hst⟩, hadm⟩, heq⟩

/-- **[P0.U3a]** `M²` lies in the slit plane for `M ≠ 0`. -/
theorem sq_mem_slitPlane {M : ℝ} (hM : 0 < M) : (M : ℂ) ^ 2 ∈ slitPlane := by
  rw [← ofReal_pow]; exact ofReal_mem_slitPlane.mpr (by positivity)

/-- **[P0.U3b] The bump as a tadpole.** In `r` parallel and the continued transverse
dimensions, `b(‖v‖² + k_⊥²) = (M²/π) (‖v‖² + k_⊥² + M²)^{−2}`. -/
theorem uvBump_eq_smul {r : ℕ} {M : ℝ} (hM : 0 < M) :
    (fun (v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) => uvBump M (‖v‖ ^ 2 + ρ ^ 2)) =
      ((M ^ 2 / Real.pi : ℝ) : ℂ) • propagatorIntegrandC r 0 ((M : ℂ) ^ 2) 2 := by
  funext v ρ
  have hpos : 0 < ‖v‖ ^ 2 + ρ ^ 2 + M ^ 2 := by positivity
  have hne : ((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + (M : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_add]; exact_mod_cast hpos.ne'
  simp only [uvBump, propagatorIntegrandC, add_zero, Pi.smul_apply, smul_eq_mul]
  rw [cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- **[P0.U3] The bump at `r ≥ 1` is good**, with value `(M²/π) · π^{s/2} Γ(2 − s/2) M^{s−4}`
(the `b = 2` tadpole) off a discrete set. -/
theorem splitGood_uvBump {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 0 < M) :
    SplitGood r (fun v ρ => uvBump M (‖v‖ ^ 2 + ρ ^ 2)) ∧
      splitDR r (fun v ρ => uvBump M (‖v‖ ^ 2 + ρ ^ 2)) =ᶠ[codiscrete ℂ]
        fun s => ((M ^ 2 / Real.pi : ℝ) : ℂ) * tadpoleC s 2 ((M : ℂ) ^ 2) := by
  rw [uvBump_eq_smul hM]
  obtain ⟨hg, hv⟩ := splitGood_propagatorIntegrandC hr 0 2 (sq_mem_slitPlane hM)
  have h := SplitGood.add_smul hg (splitGood_zero r) ((M ^ 2 / Real.pi : ℝ) : ℂ)
  rw [add_zero] at h
  refine ⟨h.1, ?_⟩
  obtain ⟨-, hz⟩ := splitDR_const r 0
  filter_upwards [h.2, hv, hz] with s h1 h2 h3
  rw [h1, h2, show (0 : DRIntegrand r) = fun _ _ => (0 : ℂ) from rfl, h3, add_zero]

/-- **[P0.U5a] The option (iii′) subtraction as an `r`-dimensional integrand**, at fixed `l⁺`:
`F₀ + A/(t + M²) − C · b(t)` with `t = ‖v‖² + k_⊥²` ([G.35s.d8] with coefficients given). -/
noncomputable def uvTermIntegrand (r : ℕ) (F₀ A C : ℂ) (M : ℝ) : DRIntegrand r :=
  fun v ρ => F₀ + A / (((‖v‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + (M : ℂ) ^ 2) - C * uvBump M (‖v‖ ^ 2 + ρ ^ 2)

/-- **[P0.U5] The option (iii′) subtraction at `r ≥ 1` is good**, and off a discrete set of `s`
its regulated value is `A · T₁(s) − C · (M²/π) · T₂(s)`, with
`T_b(s) = π^{s/2} Γ(b − s/2)/Γ(b) (M²)^{s/2−b}`: the constant `F₀` is scaleless. -/
theorem splitGood_uvTermIntegrand {r : ℕ} (hr : 1 ≤ r) (F₀ A C : ℂ) {M : ℝ} (hM : 0 < M) :
    SplitGood r (uvTermIntegrand r F₀ A C M) ∧
      splitDR r (uvTermIntegrand r F₀ A C M) =ᶠ[codiscrete ℂ] fun s =>
        A * tadpoleC s 1 ((M : ℂ) ^ 2) -
          C * (((M ^ 2 / Real.pi : ℝ) : ℂ) * tadpoleC s 2 ((M : ℂ) ^ 2)) := by
  set f₁ : DRIntegrand r := fun _ _ => (1 : ℂ)
  set f₂ := propagatorIntegrandC r 0 ((M : ℂ) ^ 2) 1
  set f₃ : DRIntegrand r := fun v ρ => uvBump M (‖v‖ ^ 2 + ρ ^ 2)
  have e : uvTermIntegrand r F₀ A C M = F₀ • f₁ + (A • f₂ + ((-C) • f₃ + 0)) := by
    funext v ρ
    simp only [uvTermIntegrand, f₁, f₂, f₃, propagatorIntegrandC, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, cpow_neg_one]
    push_cast
    ring
  obtain ⟨g₂, v₂⟩ := splitGood_propagatorIntegrandC hr 0 1 (sq_mem_slitPlane hM)
  obtain ⟨g₃, v₃⟩ := splitGood_uvBump hr hM
  obtain ⟨-, v₁⟩ := splitDR_const r 1
  obtain ⟨-, v₀⟩ := splitDR_const r 0
  have h₃ := SplitGood.add_smul g₃ (splitGood_zero r) (-C)
  have h₂ := SplitGood.add_smul g₂ h₃.1 A
  have h₁ := SplitGood.add_smul (splitGood_const r 1) h₂.1 F₀
  rw [e]
  refine ⟨h₁.1, ?_⟩
  filter_upwards [h₁.2, h₂.2, h₃.2, v₁, v₂, v₃, v₀] with s a1 a2 a3 b1 b2 b3 b0
  rw [a1, a2, a3, b1, b2, b3, show (0 : DRIntegrand r) = fun _ _ => (0 : ℂ) from rfl, b0]
  ring

end DISFact.DR
