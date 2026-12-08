import DISFact.Renorm.PDF
import DISFact.Renorm.Laurent

/-!
# Chapter 6 — Ward identity for the electromagnetic current at one loop (`Z₁^γ = Z₂`)

Decision of the project lead, 2026-12-03 (B16): the current counterterm `ctCurrent` is a vertex
kind ([G.6]), and H1 finiteness includes the one-loop off-shell quark self-energy
([H1.fin] `se_finite`). The one-loop Ward identity `ct (ctCurrent f 1) = ct (ctQuark f 1)` (near
`ε = 0`) then follows from finiteness:
* [W.1b] (TODO, needs [G.34]): with the self-energy finite, the poles of the `k = 2` DIS sum of a
  flavor-`f` target are `κ (ct (ctCurrent f 1) − ct (ctQuark f 1)) F⁽⁰⁾` plus a part with a limit;
* [W.1a]: an `S_ε` times pure pole with a finite limit vanishes near `0`;
* [W.1]: hence the two counterterms agree near `0` whenever `F⁽⁰⁾ ≠ 0` somewhere.
-/

namespace DISFact

open Filter Topology Complex

variable {th : QCDTheory}

/-- **[W.0] `S_ε → 1` as `ε → 0`:** the MS-bar factor is continuous at `0` with value `1`. -/
theorem tendsto_msbarFactor_zero : Tendsto msbarFactor (𝓝 0) (𝓝 1) := by
  have h4π : (4 * Real.pi : ℂ) ≠ 0 := by
    have : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hG : ContinuousAt (fun ε : ℂ => Gamma (1 - ε)) 0 :=
    (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 - ε) (by fun_prop)
      (by simp)).continuousAt
  have h := (continuousAt_const_cpow (b := 0) h4π).div hG (by simp)
  have h1 : msbarFactor 0 = 1 := by simp [msbarFactor]
  rw [← h1]
  exact h

/-- **[W.1a] A pure pole (times `S_ε^j`) with a finite limit vanishes near `0`.** If
`Δ(ε)/S_ε^j = P(1/ε)` near `0` for a polynomial `P` without constant term, and `Δ` has a limit as
`ε → 0`, then `Δ = 0` on a punctured neighbourhood of `0`. -/
theorem eventually_eq_zero_of_poly_of_tendsto {Δ : ℂ → ℂ} {j : ℕ} {P : Polynomial ℂ}
    (hP0 : P.eval 0 = 0) (hP : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Δ ε / msbarFactor ε ^ j = P.eval ε⁻¹)
    {L : ℂ} (hL : Tendsto Δ (𝓝[≠] 0) (𝓝 L)) : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Δ ε = 0 := by
  have hS : Tendsto (fun ε => msbarFactor ε ^ j) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa using (tendsto_msbarFactor_zero.mono_left nhdsWithin_le_nhds).pow j
  have hfin : Tendsto (fun ε : ℂ => P.eval ε⁻¹) (𝓝[≠] 0) (𝓝 (L / 1)) :=
    (hL.div hS one_ne_zero).congr' hP
  have hPz : P = 0 := by
    by_contra hne
    have hdeg : 0 < P.degree := by
      by_contra hle
      refine hne ?_
      rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 hle), Polynomial.coeff_zero_eq_eval_zero,
        hP0, map_zero]
    have hinf : Tendsto (fun ε : ℂ => ‖P.eval ε⁻¹‖) (𝓝[≠] 0) atTop :=
      P.tendsto_norm_atTop hdeg tendsto_norm_inv_nhdsNE_zero_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hfin.norm hinf
  have hne : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), msbarFactor ε ^ j ≠ 0 :=
    (msbarFactor_ne_zero_near.filter_mono nhdsWithin_le_nhds).mono fun ε h => pow_ne_zero j h
  filter_upwards [hP, hne] with ε h1 h2
  rw [hPz, Polynomial.eval_zero, div_eq_zero_iff] at h1
  exact h1.resolve_right h2

/-- **[W.1b] (TODO, needs [G.34]) Pole structure of the `k = 2` DIS sum.** For a target whose
quark legs all have flavor `f`, with H1 finiteness (in particular the one-loop quark self-energy,
`se_finite`, which pins `ct (ctQuark f 1)`): there is a nonzero constant `κ` (`±2`, one per
current vertex; the sign depends on the vertex-factor conventions, `NOTES/questions.md` Q4) such
that the `k = 2` DIS sum is `κ (ct (ctCurrent f 1) − ct (ctQuark f 1)) F⁽⁰⁾` plus a function with
a limit at `ε → 0`. Every `g_s⁰` graph has both photon vertices on flavor-`f` lines; at one loop the
vertex UV pole and the target-leg self-energy UV pole cancel (`Λ^μ(p, p) = −∂Σ/∂p_μ`), the cut-line
and IR poles cancel once `ct (ctQuark f 1)` is the self-energy pole, and the current and
quark-field counterterms are left in the combination shown (`NOTES/blockers.md` B16). -/
theorem disSum_two_eq_wardPole (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (f : Fin th.nf)
    (hflav : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 → ∀ j (f' : Fin th.nf),
      ((legs.get j).1 = .quark f' ∨ (legs.get j).1 = .antiquark f') → f' = f) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (i : StructFn) (x Q μr : ℝ), 0 < x → x < 1 → 0 < Q → 0 < μr →
      ∃ G : ℂ → ℂ, (∃ L, Tendsto G (𝓝[≠] 0) (𝓝 L)) ∧
        ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.disSum T 2 i x Q μr ε =
          G ε + κ * (ren.ct (.ctCurrent f 1) ε - ren.ct (.ctQuark f 1) ε) * F ren T 0 i x Q μr := by
  sorry

/-- **[W.1] One-loop Ward identity for the electromagnetic current, `Z₁^γ = Z₂`** (decision of the
project lead, 2026-12-03, B16). For a valid MS-bar scheme and a flavor-`f` target with H3, H1
finiteness (including the quark self-energy) and a nonzero `g_s⁰` structure function at some
admissible point, the one-loop current counterterm equals the one-loop quark-field counterterm
on a punctured neighbourhood of `ε = 0` (H2 constrains counterterms only there, [R.1a]).

**All-orders:** only `j = 1`; every order needs one of the B16 options (#56). -/
theorem ct_ctCurrent_eq_ctQuark (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (f : Fin th.nf)
    (hflav : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 → ∀ j (f' : Fin th.nf),
      ((legs.get j).1 = .quark f' ∨ (legs.get j).1 = .antiquark f') → f' = f)
    {i : StructFn} {x Q μr : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (hQ : 0 < Q) (hμr : 0 < μr)
    (hF0 : F ren T 0 i x Q μr ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.ct (.ctCurrent f 1) ε = ren.ct (.ctQuark f 1) ε := by
  obtain ⟨κ, hκ, hdec⟩ := disSum_two_eq_wardPole ren hren T hT hfin f hflav
  obtain ⟨G, ⟨LG, hG⟩, heq⟩ := hdec i x Q μr hx₀ hx₁ hQ hμr
  obtain ⟨LS, hS⟩ := hfin.dis_finite 2 le_rfl i x Q μr hx₀ hx₁ hQ hμr
  set Δ : ℂ → ℂ := fun ε => ren.ct (.ctCurrent f 1) ε - ren.ct (.ctQuark f 1) ε with hΔdef
  have hc : κ * F ren T 0 i x Q μr ≠ 0 := mul_ne_zero hκ hF0
  -- `Δ` has a limit
  have hΔ : Tendsto Δ (𝓝[≠] 0) (𝓝 ((LS - LG) / (κ * F ren T 0 i x Q μr))) := by
    refine ((hS.sub hG).div_const _).congr' ?_
    filter_upwards [heq] with ε hε
    rw [hε]
    field_simp
    ring
  -- `Δ / S_ε` is a pure pole near `0`
  obtain ⟨c₁, hc₁, he₁⟩ := hren.ct_msbar (.ctCurrent f 1) 1 rfl
  obtain ⟨c₂, hc₂, he₂⟩ := hren.ct_msbar (.ctQuark f 1) 1 rfl
  obtain ⟨P₁, hP₁0, hP₁⟩ := hc₁.exists_poly
  obtain ⟨P₂, hP₂0, hP₂⟩ := hc₂.exists_poly
  have hpole : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Δ ε / msbarFactor ε ^ 1 = (P₁ - P₂).eval ε⁻¹ := by
    filter_upwards [he₁, he₂] with ε h1 h2
    rw [Polynomial.eval_sub, ← hP₁, ← hP₂, ← h1, ← h2, hΔdef, sub_div]
  have h0 := eventually_eq_zero_of_poly_of_tendsto
    (by rw [Polynomial.eval_sub, hP₁0, hP₂0, sub_zero]) hpole hΔ
  filter_upwards [h0] with ε h
  exact sub_eq_zero.1 h

/-- **[W.1c] One-loop Ward identity from H2 alone, every flavor** (decision of the project lead,
2026-12-08, B53 option (B)): for a valid MS-bar scheme, `ct (ctCurrent f 1) = ct (ctQuark f 1)`
near `ε = 0` for every flavor `f`, the clause [H2.w] of `Valid`. [W.1] derives the same equality
from H1 for a single-flavor target. -/
theorem ct_ctCurrent_eq_ctQuark_of_valid {D : DimReg} (ren : MSbarScheme th D) (hren : ren.Valid)
    (f : Fin th.nf) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.ct (.ctCurrent f 1) ε = ren.ct (.ctQuark f 1) ε :=
  hren.ct_ward f

end DISFact
