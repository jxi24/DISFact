import DISFact.Assembly.WitnessStruckAmp

/-!
# The edge of the target support in the struck-line graph [P5.V.d2]

Between the real and the virtual cuts `P⁺` differs by `ΔP⁺ = P⁻ δ²/(2 l⁻ (P⁻ − l⁻))`. Where the support edge of the
amplitude lies in between, the real and virtual `1/δ²` do not cancel pointwise, and no bounded `M` exists. At fixed `δ` and
minus components these `P_T` form a shell of area `≤ 2π P⁻ ΔP⁺ ∼ δ²`, so the jump term is integrable at `δ = 0`.
-/

open MeasureTheory Filter Topology

namespace DISFact

namespace LF

/-- **[P5.V.d2]** Area of a transverse shell: `|{v : A − ε < v² ≤ A}| ≤ π ε`. -/
theorem volume_shell_le (A : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    volume {v : EuclideanSpace ℝ (Fin 2) | A - ε < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ A} ≤ ENNReal.ofReal (Real.pi * ε) := by
  rcases lt_or_ge A 0 with hA | hA
  · have h0 : {v : EuclideanSpace ℝ (Fin 2) | A - ε < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ A} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      exact lt_of_lt_of_le hA (sq_nonneg _)
    rw [h0, measure_empty]
    exact zero_le
  have big : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt A)) =
      ENNReal.ofReal (Real.pi * A) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hA,
      ← ENNReal.ofReal_mul hA, mul_comm]
  have sub : {v : EuclideanSpace ℝ (Fin 2) | A - ε < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ A} ⊆
      Metric.closedBall 0 (Real.sqrt A) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le hv.2
  rcases lt_or_ge (A - ε) 0 with hB | hB
  · refine (measure_mono sub).trans ?_
    rw [big]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  · have small : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (A - ε))) =
        ENNReal.ofReal (Real.pi * (A - ε)) := by
      rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hB,
        ← ENNReal.ofReal_mul hB, mul_comm]
    have sub' : {v : EuclideanSpace ℝ (Fin 2) | A - ε < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ A} ⊆
        Metric.closedBall 0 (Real.sqrt A) \ Metric.closedBall 0 (Real.sqrt (A - ε)) := by
      intro v hv
      refine ⟨sub hv, fun h => ?_⟩
      rw [mem_closedBall_zero_iff] at h
      have h2 := pow_le_pow_left₀ (norm_nonneg v) h 2
      rw [Real.sq_sqrt hB] at h2
      exact absurd hv.1 (not_lt.mpr h2)
    refine (measure_mono sub').trans ?_
    rw [measure_sdiff (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith)))
      measurableSet_closedBall.nullMeasurableSet (by rw [small]; exact ENNReal.ofReal_ne_top), big, small,
      ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le hB)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **[P5.V.d2] The jump at the support edge is integrable at `δ = 0`:** `1/δ²` on the shell `A − c δ² < P_T² ≤ A`, over
`P_T` and `|δ| ≤ Λ`, is at most `π c · π Λ²`. -/
theorem lintegral_edge_le (A : ℝ) {c : ℝ} (hc : 0 ≤ c) (Λ : ℝ) :
    ∫⁻ δ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ, ∫⁻ v : EuclideanSpace ℝ (Fin 2),
        Set.indicator {v : EuclideanSpace ℝ (Fin 2) | A - c * ‖δ‖ ^ 2 < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ A}
          (fun _ => ENNReal.ofReal (1 / ‖δ‖ ^ 2)) v ≤
      ENNReal.ofReal (Real.pi * c) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Λ) := by
  rw [← setLIntegral_const]
  refine lintegral_mono fun δ => ?_
  have hm : MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | A - c * ‖δ‖ ^ 2 < ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ A} :=
    (measurableSet_lt measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
  rw [lintegral_indicator_const hm]
  refine (mul_le_mul_right (volume_shell_le A (mul_nonneg hc (sq_nonneg ‖δ‖))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne (‖δ‖ ^ 2) 0 with h | h
  · rw [h]
    simpa using mul_nonneg Real.pi_pos.le hc
  · have hn : ‖δ‖ ≠ 0 := fun e => h (by rw [e]; norm_num)
    exact le_of_eq (by field_simp)

/-- **[P5.V.d2]** The edge `E` lies between `P⁺` on the virtual and on the real cut iff `P_T` is in the shell of
`lintegral_edge_le`, with `A = 2 P⁻ E` and `c = P⁻²/(l⁻ (P⁻ − l⁻))`. -/
theorem struck_edge_iff {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) (E : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) :
    (‖PT‖ ^ 2 / (2 * Pm) ≤ E ∧ E < struckPlusReal Pm lm PT lT) ↔
      (2 * Pm * E - Pm ^ 2 / (lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 < ‖PT‖ ^ 2 ∧ ‖PT‖ ^ 2 ≤ 2 * Pm * E) := by
  have hP : 0 < Pm := h0.trans h1
  have hv := struck_virtuality h0.ne' (sub_pos.mpr h1).ne' hP.ne' PT lT
  rw [← hv, div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨by nlinarith [mul_lt_mul_of_pos_left h3 hP], by linarith⟩
  · rintro ⟨h2, h3⟩
    refine ⟨by linarith, ?_⟩
    have h4 : Pm * E < Pm * struckPlusReal Pm lm PT lT := by linarith
    exact lt_of_mul_lt_mul_left h4 hP.le

/-- **[P5.V.d2]** In `T_{T}Γ` (`P_T = 0`) the edge stays away from the collinear point: it is only crossed for
`δ² > 2 P⁻ E/c`, with `c = P⁻²/(l⁻ (P⁻ − l⁻))` and the distance `E` of `P⁺_on = 0` to the edge. -/
theorem struck_edge_zero {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {E : ℝ} (hE : 0 ≤ E) {lT : EuclideanSpace ℝ (Fin 2)}
    (h : E < struckPlusReal Pm lm 0 lT) :
    2 * Pm * E < Pm ^ 2 / (lm * (Pm - lm)) * ‖struckRel Pm lm 0 lT‖ ^ 2 := by
  have h2 := ((struck_edge_iff h0 h1 E 0 lT).mp ⟨by simpa using hE, h⟩).1
  rw [norm_zero] at h2
  linarith

/-- **[P5.V.d2]** `|P⁺_real − P⁺_on|` off the collinear point. -/
theorem abs_struckPlusReal_sub {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) (PT lT : EuclideanSpace ℝ (Fin 2)) :
    |struckPlusReal Pm lm PT lT - ‖PT‖ ^ 2 / (2 * Pm)| =
      Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  rw [struckPlusReal_sub h0.ne' h2.ne' hP.ne', abs_of_nonneg (by positivity)]

/-- **[P5.V.d2]** The prefactor of the cut sum times the jump over `|ΔP⁺|`: no endpoint singularity in `l⁻`. -/
theorem struck_jump_factor {Pm lm D : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) (hD : D ≠ 0) (j w : ℝ) :
    Real.pi ^ 2 / (2 * Pm * lm * (Pm - lm)) * (2 * (j / (Pm / (2 * lm * (Pm - lm)) * D ^ 2)) + 2 * w) =
      2 * Real.pi ^ 2 / (Pm ^ 2 * D ^ 2) * j + Real.pi ^ 2 / (Pm * lm * (Pm - lm)) * w := by
  have hP : Pm ≠ 0 := (h0.trans h1).ne'
  have h2 : Pm - lm ≠ 0 := (sub_pos.mpr h1).ne'
  have h3 : lm ≠ 0 := h0.ne'
  field_simp
  <;> ring

end LF

/-- **[P5.V.d2]** The spacelike witness amplitude vanishes for a leg off the support `0 < k⁺ ≤ 1`. -/
theorem spacelikeQuarkTarget_amp_off (nf : ℕ) (f : Fin nf) (φ φ' : FieldKind nf) {u : LC}
    (hu : ¬ (0 < u.plus ∧ u.plus ≤ 1))
    (spins : (j : Fin [(φ, true), (φ', false)].length) → ([(φ, true), (φ', false)].get j).1.spinIdx)
    (colors : (j : Fin [(φ, true), (φ', false)].length) → ([(φ, true), (φ', false)].get j).1.colorIdx) :
    (spacelikeQuarkTarget nf f).amp [(φ, true), (φ', false)] ![u, u] spins colors = 0 := by
  by_contra h
  have h1 := (spacelikeQuarkTarget_collinearScaling nf f).support _ _ _ _ h
  refine hu ?_
  simpa [Finset.sum_filter, Fin.sum_univ_two, spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, gaussQuarkTarget,
    TargetSubgraph.mulWeight, gaussTarget] using h1

namespace GE

variable {nf : ℕ}

section OneCut

variable {Γ : CutGraph nf} {f f₀ : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The functionals of `Γ` and of `T_{T}Γ` vanish for a leg momentum off the support. -/
theorem struckPhi_witness_off (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sy : Γ.side y = false) (t : Term Γ) (hT : t.kin.T = spacelikeQuarkTarget nf f₀) (hb : t.blobMap = none)
    (hv : t.vsub T = MomSub.id Γ) (L : FullLoop Γ) (η : ℝ)
    (hu : ¬ (0 < (t.vertexMom l L).plus ∧ (t.vertexMom l L).plus ≤ 1)) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L η T x y a c l r N = 0 ∧ struckPhiP t L η T x y a c l r N = 0 := by
  have h0 : ∀ σ : Assign Γ, targetFactor t σ L T = 0 := by
    intro σ
    rw [S.targetFactor_eq sx sy t hb hv L σ, hT]
    exact spacelikeQuarkTarget_amp_off nf f₀ _ _ hu _ _
  constructor
  · simp [struckPhi, struckOuter, h0]
  · simp [struckPhiP, struckOuterP, h0]

end OneCut

variable {G : FGraph nf} {s s' : Fin G.nV → Bool} {f f₀ : Fin nf} {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}

/-- **[P5.V.d2] The jump of the witness functional is confined to the edge:** if the values on the real and on the virtual
cuts differ, exactly one of the two leg momenta is in the support.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhi_witness_edge (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hkin : t'.kin = t.kin)
    (hT : t.kin.T = spacelikeQuarkTarget nf f₀) (hlp : t'.leadingPower = t.leadingPower)
    (hi : ∀ h, t.ins h = 1) (hi' : ∀ h, t'.ins h = 1) (hb : t.blobMap = none) (hb' : t'.blobMap = none)
    (hv : t.vsub T = MomSub.id _) (hv' : t'.vsub T = MomSub.id _)
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf))
    (hm : (t.vertexMom l L).minus = (t'.vertexMom l L').minus)
    (hp : (t.vertexMom l L).perp = (t'.vertexMom l L').perp)
    (h : (0 < (t.vertexMom l L).plus ∧ (t.vertexMom l L).plus ≤ 1) ↔
      (0 < (t'.vertexMom l L').plus ∧ (t'.vertexMom l L').plus ≤ 1)) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L 0 T x y a c l r N = struckPhi t' L' 0 T x y a c l r N ∧
      struckPhiP t L 0 T x y a c l r N = struckPhiP t' L' 0 T x y a c l r N := by
  by_cases h1 : 0 < (t.vertexMom l L).plus ∧ (t.vertexMom l L).plus ≤ 1
  · have key := struckPhi_witness S S' hpre sx sy sx' sy' t t' hkin hT hlp hi hi' hb hb' hv hv' L L' hm hp h1 (h.mp h1) N 0
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at key
    exact key
  · obtain ⟨e1, e2⟩ := struckPhi_witness_off S sx sy t hT hb hv L 0 h1 N
    obtain ⟨e3, e4⟩ := struckPhi_witness_off S' sx' sy' t' (by rw [hkin]; exact hT) hb' hv' L' 0 (fun h2 => h1 (h.mpr h2)) N
    exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩

/-- **[P5.V.d2] The three cuts of `Γ`.** Without a bound `M`: the jump `Φ_real − Φ_virtual` stands with
`2π²/(P⁻² δ²)`. For the witness it vanishes off the shell of `LF.struck_edge_iff` (`struckPhi_witness_edge`), where
`LF.lintegral_edge_le` applies. -/
theorem norm_struck_three_cuts_jump {G : FGraph nf} {s₀ s₁ s₂ : Fin G.nV → Bool} {T p q x y : Fin G.nV}
    {a b c g l r : Fin G.nH} (S₀ : StruckGraph (⟨G, s₀⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₁ : StruckGraph (⟨G, s₁⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₂ : StruckGraph (⟨G, s₂⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hD₀ : (⟨G, s₀⟩ : CutGraph nf).IsDIS) (hD₁ : (⟨G, s₁⟩ : CutGraph nf).IsDIS)
    (hD₂ : (⟨G, s₂⟩ : CutGraph nf).IsDIS)
    (σ₀ : s₀ x = true ∧ s₀ p = true ∧ s₀ q = false ∧ s₀ y = false)
    (σ₁ : s₁ x = true ∧ s₁ p = true ∧ s₁ q = true ∧ s₁ y = false)
    (σ₂ : s₂ x = true ∧ s₂ p = false ∧ s₂ q = false ∧ s₂ y = false)
    (t₀ : Term (⟨G, s₀⟩ : CutGraph nf)) (t₁ : Term (⟨G, s₁⟩ : CutGraph nf))
    (t₂ : Term (⟨G, s₂⟩ : CutGraph nf)) (E₀ : ExactTerm t₀) (E₁ : ExactTerm t₁) (E₂ : ExactTerm t₂)
    (hk₁ : t₁.kin = t₀.kin) (hk₂ : t₂.kin = t₀.kin)
    (hc₁ : t₁.route.loopCoeff = t₀.route.loopCoeff) (hc₂ : t₂.route.loopCoeff = t₀.route.loopCoeff)
    (hq₁ : t₁.route.qCoeff = t₀.route.qCoeff) (hq₂ : t₂.route.qCoeff = t₀.route.qCoeff)
    (hg2 : G.gPower = 2) (hct₁ : hasCt (Γ := (⟨G, s₁⟩ : CutGraph nf)) = false)
    (hct₂ : hasCt (Γ := (⟨G, s₂⟩ : CutGraph nf)) = false)
    (hp₁ : t₁.pdfCt = none) (hp₂ : t₂.pdfCt = none) {jg jt : Fin G.loops}
    (B₀ : StruckBasis t₀.route a g jg jt) (hlen : (solveLoops t₀).length = 2)
    (ℓ : LoopMomenta (⟨G, s₀⟩ : CutGraph nf)) :
    let L := assembleMinusD t₀ 0 0 ℓ 0
    let L₁ := assembleMinusD t₁ 0 0 ℓ 0
    let P := lineMomentum t₀.route t₀.kin.q a L
    let k := lineMomentum t₀.route t₀.kin.q g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    ‖limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t₀ ℓ η) +
        (struckEval t₁ ℓ + struckRays t₁ c a b g ℓ) + (struckEval t₂ ℓ + struckRays t₂ a c b g ℓ)‖ ≤
      ‖struckC (⟨G, s₀⟩ : CutGraph nf)‖ *
        (2 * Real.pi ^ 2 / (P.minus ^ 2 * ‖LF.struckRel P.minus k.minus P.perp k.perp‖ ^ 2) *
            ‖struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec k)) -
              struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec k))‖ +
          Real.pi ^ 2 / (P.minus * k.minus * (P.minus - k.minus)) *
            ‖struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))‖) := by
  intro L L₁ P k h0 h1 hd
  obtain ⟨-, hPp, -⟩ := tendsto_struck_real_basis S₀ hD₀ t₀ E₀ σ₀.1 σ₀.2.1 σ₀.2.2.1 σ₀.2.2.2 B₀ hlen ℓ h0 h1 hd
  have hN : ‖LF.struckRel P.minus k.minus P.perp k.perp‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hab := LF.abs_struckPlusReal_sub h0 h1 P.perp k.perp
  rw [← hPp] at hab
  have hne : |P.plus - ‖P.perp‖ ^ 2 / (2 * P.minus)| ≠ 0 := by
    have h2 : 0 < P.minus - k.minus := sub_pos.mpr h1
    have h3 : 0 < P.minus := h0.trans h1
    rw [hab]
    positivity
  have key := norm_struck_three_cuts_le S₀ S₁ S₂ hD₀ hD₁ hD₂ σ₀ σ₁ σ₂ t₀ t₁ t₂ E₀ E₁ E₂ hk₁ hk₂ hc₁ hc₂ hq₁ hq₂ hg2 hct₁ hct₂
    hp₁ hp₂ B₀ hlen ℓ
    (‖struckPhi t₀ L 0 T x y a c l r (DiracModel4.γ (cvec k)) -
      struckPhi t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec k))‖ / |P.plus - ‖P.perp‖ ^ 2 / (2 * P.minus)|)
    h0 h1 hd (div_mul_cancel₀ _ hne).ge
  refine key.trans (le_of_eq (congrArg _ ?_))
  rw [hab]
  exact LF.struck_jump_factor h0 h1 hN _ _

/-- **[P5.V.d2] The three cuts of `T_{T}Γ`.** Without a bound `M`: the jump `Φ_real − Φ_virtual` stands with
`2π²/(P⁻² δ²)`. For the witness it vanishes off the shell of `LF.struck_edge_iff` (`struckPhi_witness_edge`), where
`LF.lintegral_edge_le` applies. -/
theorem norm_struck_target_cuts_jump {G : FGraph nf} {s₀ s₁ s₂ : Fin G.nV → Bool} {T p q x y : Fin G.nV}
    {a b c g l r : Fin G.nH} (S₀ : StruckGraph (⟨G, s₀⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₁ : StruckGraph (⟨G, s₁⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S₂ : StruckGraph (⟨G, s₂⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hD₀ : (⟨G, s₀⟩ : CutGraph nf).IsDIS) (hD₁ : (⟨G, s₁⟩ : CutGraph nf).IsDIS)
    (hD₂ : (⟨G, s₂⟩ : CutGraph nf).IsDIS)
    (σ₀ : s₀ x = true ∧ s₀ p = true ∧ s₀ q = false ∧ s₀ y = false)
    (σ₁ : s₁ x = true ∧ s₁ p = true ∧ s₁ q = true ∧ s₁ y = false)
    (σ₂ : s₂ x = true ∧ s₂ p = false ∧ s₂ q = false ∧ s₂ y = false)
    (t₀ : Term (⟨G, s₀⟩ : CutGraph nf)) (t₁ : Term (⟨G, s₁⟩ : CutGraph nf))
    (t₂ : Term (⟨G, s₂⟩ : CutGraph nf)) {jg jt : Fin G.loops} (E₀ : TargetTerm t₀ T a b c g l r jt)
    (E₁ : TargetTerm t₁ T a b c g l r jt) (E₂ : TargetTerm t₂ T a b c g l r jt) (hres : ∀ h, t₀.res h = none)
    (hk₁ : t₁.kin = t₀.kin) (hk₂ : t₂.kin = t₀.kin) (hp₁ : t₁.leadingPower = t₀.leadingPower)
    (hp₂ : t₂.leadingPower = t₀.leadingPower)
    (hc₁ : t₁.route.loopCoeff = t₀.route.loopCoeff) (hc₂ : t₂.route.loopCoeff = t₀.route.loopCoeff)
    (hq₁ : t₁.route.qCoeff = t₀.route.qCoeff) (hq₂ : t₂.route.qCoeff = t₀.route.qCoeff)
    (hg2 : G.gPower = 2) (hct₁ : hasCt (Γ := (⟨G, s₁⟩ : CutGraph nf)) = false)
    (hct₂ : hasCt (Γ := (⟨G, s₂⟩ : CutGraph nf)) = false)
    (hd₁ : t₁.pdfCt = none) (hd₂ : t₂.pdfCt = none)
    (B₀ : StruckBasis t₀.route a g jg jt) (hlen : (solveLoops t₀).length = 2)
    (ℓ : LoopMomenta (⟨G, s₀⟩ : CutGraph nf)) :
    let L := (hardMapMinus t₀ 0 0 ℓ 0).1
    let L₁ := (hardMapMinus t₁ 0 0 ℓ 0).1
    let P := t₀.factorTerm.propMom a L
    let k := t₀.factorTerm.propMom g L
    0 < k.minus → k.minus < P.minus → LF.struckRel P.minus k.minus P.perp k.perp ≠ 0 →
    ‖limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t₀ ℓ η) +
        (struckEval t₁ ℓ + struckRays t₁ c a b g ℓ) + (struckEval t₂ ℓ + struckRays t₂ a c b g ℓ)‖ ≤
      ‖struckC (⟨G, s₀⟩ : CutGraph nf)‖ *
        (2 * Real.pi ^ 2 / (P.minus ^ 2 * ‖LF.struckRel P.minus k.minus P.perp k.perp‖ ^ 2) *
            ‖struckPhiP t₀ L 0 T x y a c l r (DiracModel4.γ (cvec k)) -
              struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec k))‖ +
          Real.pi ^ 2 / (P.minus * k.minus * (P.minus - k.minus)) *
            ‖struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩))‖) := by
  intro L L₁ P k h0 h1 hd
  obtain ⟨-, hPp, -⟩ := tendsto_termEvalAt_target_real S₀ hD₀ t₀ E₀ hres B₀ hlen σ₀.1 σ₀.2.1 σ₀.2.2.1 σ₀.2.2.2 ℓ h0 h1 hd
  have hN : ‖LF.struckRel P.minus k.minus P.perp k.perp‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hab := LF.abs_struckPlusReal_sub h0 h1 P.perp k.perp
  rw [← hPp] at hab
  have hne : |P.plus - ‖P.perp‖ ^ 2 / (2 * P.minus)| ≠ 0 := by
    have h2 : 0 < P.minus - k.minus := sub_pos.mpr h1
    have h3 : 0 < P.minus := h0.trans h1
    rw [hab]
    positivity
  have key := norm_struck_target_cuts_le S₀ S₁ S₂ hD₀ hD₁ hD₂ σ₀ σ₁ σ₂ t₀ t₁ t₂ E₀ E₁ E₂ hres hk₁ hk₂ hp₁ hp₂ hc₁ hc₂ hq₁ hq₂
    hg2 hct₁ hct₂ hd₁ hd₂ B₀ hlen ℓ
    (‖struckPhiP t₀ L 0 T x y a c l r (DiracModel4.γ (cvec k)) -
      struckPhiP t₁ L₁ 0 T x y a c l r (DiracModel4.γ (cvec k))‖ / |P.plus - ‖P.perp‖ ^ 2 / (2 * P.minus)|)
    h0 h1 hd (div_mul_cancel₀ _ hne).ge
  refine key.trans (le_of_eq (congrArg _ ?_))
  rw [hab]
  exact LF.struck_jump_factor h0 h1 hN _ _

end GE

end DISFact
