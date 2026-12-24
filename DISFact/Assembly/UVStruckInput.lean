import DISFact.Assembly.UVCancelCatEarsResidue
import DISFact.Assembly.UVStruckLeftExact
import DISFact.Assembly.UVStruckLeftHard
import DISFact.Assembly.WitnessStruckRules

/-!
# [R.15a.3.p3.s27]–[R.15a.3.p3.s33] The loop input of the struck line on `selfEnergyCutLeft` (B95)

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

/-- **[R.15a.3.p3.s30]** The residue term [GE.14r] of any term on `selfEnergyCutLeft`. -/
theorem struckLeft_struckSE (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) :
    GE.struckSE t = some (t.withRes (GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))) := by
  have S := selfEnergyCutLeft_struckGraph f
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs t.route
  refine GE.struckSE_struck S t rfl (.inl ⟨rfl, rfl⟩) rfl rfl rfl h4.symm (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s30]** The cut line `7` of `selfEnergyCutLeft` carries the outer loop only. -/
theorem struckLeft_oneCut (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis t.route (2 : Fin 12) (6 : Fin 12) u o) : GE.OneCut t (7 : Fin 12) o u := by
  have S := selfEnergyCutLeft_struckGraph f
  have h3 := (S.coeffs t.route).2.2.1
  exact
  { reps := S.cutReps_left rfl rfl rfl rfl
    ne := B.ne.symm
    all := fun j => (B.two j).symm
    co := by rw [h3 o]; exact B.at'
    cu := (h3 u).trans B.ag
    eik := S.eikCoord t.route
    tgt := B.tgtLoop S }

/-- **[R.15a.3.p3.s31]** The outer loop is the only inflow loop of the target vertex. -/
theorem struckLeft_inflow (f : Fin th.nf) {R : GE.MomentumRouting (selfEnergyCutLeft f)}
    {o u : Fin (selfEnergyCutLeft f).g.loops} (B : GE.StruckBasis R (2 : Fin 12) (6 : Fin 12) u o)
    (j : Fin (selfEnergyCutLeft f).g.loops) : j ∈ inflowLoops R {(0 : Fin 5)} ↔ j = o := by
  have S := selfEnergyCutLeft_struckGraph f
  have h10 : R.loopCoeff 10 = R.loopCoeff 2 := (S.leg_coeffs R).2.trans (funext (S.coeffs R).2.2.1)
  have h3 : R.loopCoeff 3 = -R.loopCoeff 2 := by rw [← (S.leg_coeffs R).1]; exact R.pair_loop 0
  constructor
  · intro hj
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, ha, hc⟩ := hj
    refine (B.two j).resolve_left fun hju => hc ?_
    have : h = 3 ∨ h = 10 := by
      revert ha
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases h <;> simp
    rcases this with rfl | rfl
    · rw [h3, hju, Pi.neg_apply, B.ag, neg_zero]
    · rw [h10, hju, B.ag]
  · rintro rfl
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨10, ?_, ?_⟩
    · simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨by change (2 : Fin 5) ≠ 0; decide, rfl⟩
    · rw [h10]; rcases B.at' with h | h <;> rw [h] <;> decide

/-- **[R.15a.3.p3.s31]** The hard-part substitution of `T_{0}` is the target substitution [P5.V.d2]. -/
theorem struckLeft_hardSub (f : Fin th.nf) {R : GE.MomentumRouting (selfEnergyCutLeft f)}
    {o u : Fin (selfEnergyCutLeft f).g.loops} (B : GE.StruckBasis R (2 : Fin 12) (6 : Fin 12) u o) :
    (hardSub R {(0 : Fin 5)}).comp (GE.MomSub.id _) = GE.tgtSub o := by
  funext j k
  have hj := struckLeft_inflow f B j
  simp only [GE.MomSub.comp, hardSub, GE.MomSub.id, GE.tgtSub, hj]
  by_cases h : j = k
  · subst h
    rw [Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp),
      Finset.sum_eq_single j (by intro m _ hm; simp [hm]) (by simp)]
    simp
  · simp only [h, ite_false]
    congr 1 <;> refine Finset.sum_eq_zero fun m _ => ?_ <;> by_cases h1 : j = m
    all_goals first
      | (subst h1; simp [h]; done)
      | (simp [h1]; done)

/-- **[R.15a.3.p3.s32]** `T_{0} b` with the residue rules satisfies the hypotheses [P5.V.d2] of the target term. -/
theorem struckLeft_targetTerm (f : Fin th.nf) (b : GE.Term (selfEnergyCutLeft f)) (hp : b.pairProj = [])
    (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1) (hg : ∀ h, b.gnum h = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hbm : b.blobMap = none) {o u : Fin (selfEnergyCutLeft f).g.loops}
    (B : GE.StruckBasis b.route (2 : Fin 12) (6 : Fin 12) u o) (r : Fin 12 → Option (GE.LineRes (selfEnergyCutLeft f))) :
    GE.TargetTerm ((GE.pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b).withRes r) 0 (2 : Fin 12) (4 : Fin 12) (7 : Fin 12)
      (6 : Fin 12) (0 : Fin 12) (10 : Fin 12) o := by
  have hs := struckLeft_hardSub f B
  have hL : ∀ h : Fin 12, (selfEnergyCutLeft f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (selfEnergyCutLeft f).g.vtx ((selfEnergyCutLeft f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) →
      ((GE.pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b).withRes r).lsub h = GE.tgtSub o := fun h hh => by
    change (if (selfEnergyCutLeft f).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (selfEnergyCutLeft f).g.vtx ((selfEnergyCutLeft f).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) then
      (hardSub b.route {(0 : Fin 5)}).comp (b.lsub h) else b.lsub h) = _
    rw [if_pos hh, hl, hs]
  exact
  { pdf := hpdf
    pair := by
      change (if b.pairProj.isEmpty then [GE.PairProj.quark 0 1] else b.pairProj) = _
      rw [hp]; rfl
    gnum := fun h => by
      change (GE.pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b).gnum h = _
      simp only [GE.pairRegionTerm, onShellHard, addPair, kGluonsExcept, momProj]
      split_ifs with hh
      · exfalso
        obtain ⟨h1, h2, -⟩ := hh
        revert h1 h2
        simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases h <;> simp [selfEnergyCutLeft]
      · exact hg h
    gauge := hξ
    ins := hins
    la := hL 2 (by simp)
    lb := hL 4 (by simp)
    lc := hL 7 (by simp)
    lg := hL 6 (by simp)
    lg' := hL 9 (by simp)
    vT := by
      change (if (0 : Fin 5) ∈ ({(0 : Fin 5)} : Finset (Fin 5)) then b.vsub 0 else
        (hardSub b.route {(0 : Fin 5)}).comp (b.vsub 0)) = _
      rw [if_pos (Finset.mem_singleton_self _), hv]
    blob := hbm
    hard := (struckLeft_oneCut f b B).region_hardPlus (.quark 0 1) {(0 : Fin 5)} }

/-- **[R.15a.3.p3.s33] The input [R.15a.3.p3.s27] on `selfEnergyCutLeft`** (quark flow, loop left of the cut), `ξ = 1`, for the
exact term `b` of [GE.19] and `T_{0} b`: `c = −π (4π)² Q_f²`, `B` and `B₀` the trees [R.15a.3.p3.s20]. -/
theorem struckLeft_struckInput (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting (selfEnergyCutLeft f)}
    {o u : Fin (selfEnergyCutLeft f).g.loops} (B : GE.StruckBasis R (2 : Fin 12) (6 : Fin 12) u o)
    (lu : List (GE.UVSub (selfEnergyCutLeft f))) {b : GE.Term (selfEnergyCutLeft f)}
    (hb : b = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := lu }) :
    let ρ := GE.struckRules (Γ := selfEnergyCutLeft f) (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12)
    let b₀ := GE.pairRegionTerm (Γ := selfEnergyCutLeft f) (.quark 0 1) {(0 : Fin 5)} b
    StruckInput b b₀ u (struckLeftC f b)
      (fun z => struckLeftTree f (b.withRes ρ) 7 o u (GE.withHard u z 0 0))
      (fun z => struckLeftTreeHard f (b₀.withRes ρ) o u (GE.withHard u z 0 0)) := by
  intro ρ b₀
  have hB : GE.StruckBasis b.route (2 : Fin 12) (6 : Fin 12) u o := by rw [hb]; exact B
  have hB₀ : GE.StruckBasis b₀.route (2 : Fin 12) (6 : Fin 12) u o := hB
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hpdf : b.kin.pdf = none := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hg : ∀ h, b.gnum h = .feynman := by rw [hb]; exact fun _ => rfl
  have hξ' : b.kin.gaugeParam = 1 := by rw [hb]; exact hξ
  have hv : b.vsub 0 = GE.MomSub.id _ := by rw [hb]; rfl
  have hl : ∀ h, b.lsub h = GE.MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have hbm : b.blobMap = none := by rw [hb]; rfl
  have hlp : b.leadingPower = false := by rw [hb]; rfl
  clear hb
  refine ⟨⟨_, struckLeft_struckSE f b hB, ae_of_all _ fun z => ?_⟩, ⟨_, struckLeft_struckSE f b₀ hB₀, ae_of_all _ fun z => ?_⟩⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    exact struckLeft_integral_uvLogCoeff f (b.withRes ρ) hp hpdf hins rfl (hg 6) (hg 9) hξ' hv hl hh hlp hB
      (struckLeft_oneCut f (b.withRes ρ) hB) (GE.withHard u z 0 0) 0
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (GE.uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    exact struckLeft_integral_uvLogCoeff_target f (b₀.withRes ρ)
      (struckLeft_targetTerm f b hp hpdf hins hg hξ' hv hl hbm hB ρ) rfl hB₀
      (struckLeft_oneCut f (b₀.withRes ρ) hB₀) (GE.withHard u z 0 0) 0

end DISFact
