import DISFact.Assembly.UVCancelCatEarsResidue
import DISFact.Assembly.WitnessStruckRules

/-!
# [R.15a.3.p3.s27]–[R.15a.3.p3.s29] The loop input of the struck line (B95)

The analogue of [R.15a.3.p2.v171], [R.15a.3.p2.v172] for a struck-line self-energy: one region (the target vertex), the residue
terms [GE.14r] of `b` and `T_{0} b`, and the half per side of [R.15a.d1r].
-/

namespace DISFact

open CtGraphs MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s27] The loop input of a struck-line self-energy:** for `t` and `t₀ = T_{T} t` the residue term [GE.14r]
exists, and `∫ dl⁻ A₀` of it is `c B` and `c B₀` for almost every outer point. -/
structure StruckInput {Γ : CutGraph th.nf} (t t₀ : GE.Term Γ) (u : Fin Γ.g.loops) (c : ℂ)
    (B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ) : Prop where
  /-- the exact term -/
  exact : ∃ t', GE.struckSE t = some t' ∧ ∀ᵐ b : {k // k ≠ u} → LF.Momentum,
    ∫ l : ℝ, uvLogCoeff (GE.uvBarInput t' u (GE.withHard u b l 0) 0) = c * B b
  /-- the region term -/
  region : ∃ t', GE.struckSE t₀ = some t' ∧ ∀ᵐ b : {k // k ≠ u} → LF.Momentum,
    ∫ l : ℝ, uvLogCoeff (GE.uvBarInput t' u (GE.withHard u b l 0) 0) = c * B₀ b

/-- **[R.15a.3.p3.s28]** The value [R.15a.d1r] of one struck-line term from its `l⁻` integral, near `ε = 0`. -/
theorem struckUVValueD_eventually_eq {Γ : CutGraph th.nf} {t t' : GE.Term Γ} (hξ : t.kin.gaugeParam = 1)
    (hs : GE.struckSE t = some t') (hg : Γ.g.gPower = 2) (hhas : GE.hasCt (Γ := Γ) = false)
    (hpdf : t.kin.pdf = none) (hμ : 0 < t.kin.μ) {u : Fin Γ.g.loops} {k : GE.UVKind} (hu : t.uvSub = [⟨u, k⟩]) {c : ℂ}
    {B : ({k // k ≠ u} → LF.Momentum) → ℂ}
    (hB : ∀ᵐ b : {k // k ≠ u} → LF.Momentum,
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput t' u (GE.withHard u b l 0) 0) = c * B b) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      struckUVValueD radialDimReg t ε = CatEarsResidue.poleFactor ε / ε * (1 / 2 * c * ∫ b, B b) := by
  obtain ⟨r, rfl⟩ := GE.struckSE_eq_withRes hs
  have hpin : (GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus (t.withRes r) k.1) = volume :=
    GE.pinMeasure_of_none _ fun k => GE.pinPlus_dis _ hpdf _
  have h := CatEarsResidue.uvSubValueD_coupling_eventually_eq (t.withRes r) u hμ c B (by rw [hpin]; exact hB)
  rw [hpin] at h
  filter_upwards [h] with ε hε
  have hco := GE.ctCoeff_mul_couplingFactor_of_hasCt (t.withRes r) hhas ε
  have h2 : FR.couplingFactor (t.withRes r).kin.μ ε 2 = FR.couplingSqFactor (t.withRes r).kin.μ ε := by
    simpa using FR.couplingFactor_two_mul (t.withRes r).kin.μ ε 1
  have hu' : (t.withRes r).uvSub = [⟨u, k⟩] := hu
  simp only [struckUVValueD, hξ, ne_eq, not_true_eq_false, ite_false, hs]
  rw [hco, hg, h2, hu']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hε]
  ring

/-- **[R.15a.3.p3.s29] The UV value from the loop input:** near `ε = 0` the residue terms of `t` and `T_{T} t` combine to
`P̃(ε)/ε · ½ c (∫B − ∫B₀)` (as [R.15a.3.p2.v172]). -/
theorem StruckInput.value {Γ : CutGraph th.nf} {t t₀ : GE.Term Γ} {u : Fin Γ.g.loops} {c : ℂ}
    {B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ} (h : StruckInput t t₀ u c B B₀) (hg : Γ.g.gPower = 2)
    (hhas : GE.hasCt (Γ := Γ) = false) (hk : t₀.kin = t.kin) (hξ : t.kin.gaugeParam = 1) (hpdf : t.kin.pdf = none)
    (hμ : 0 < t.kin.μ) {k : GE.UVKind} (hu : t.uvSub = [⟨u, k⟩]) (hu₀ : t₀.uvSub = [⟨u, k⟩]) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      struckUVValueD radialDimReg t ε - struckUVValueD radialDimReg t₀ ε =
        CatEarsResidue.poleFactor ε / ε * (1 / 2 * c * ((∫ b, B b) - ∫ b, B₀ b)) := by
  obtain ⟨t', h1, h2⟩ := h.exact
  obtain ⟨t₀', h3, h4⟩ := h.region
  filter_upwards [struckUVValueD_eventually_eq hξ h1 hg hhas hpdf hμ hu h2,
    struckUVValueD_eventually_eq (by rw [hk]; exact hξ) h3 hg hhas (by rw [hk]; exact hpdf) (by rw [hk]; exact hμ)
      hu₀ h4] with ε e1 e2
  rw [e1, e2]
  ring

end DISFact
