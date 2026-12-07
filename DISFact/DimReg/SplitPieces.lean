import DISFact.DimReg.SplitIRFamily

/-!
# Chapter 2 — Pieces of the massless hard loop (P0.G4 helpers)

Tools to cut the parallel-space integral of a hard-loop integrand with masses in
`complexMassDomain` into pieces: the closed form of the transverse continuation wherever all
masses at `v` are in `lowerSlit`, continuations of pieces from integrals of `∏⟨eₗ, v⟩ J_b`,
pieces where the masses stay in a rotated half-plane (entire), homogeneity of the numerator, and
additivity over disjoint pieces ([P0.G4], issue #46).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {n r K : ℕ}

/-- **[P0.G4.h74] A common rotation for masses in `complexMassDomain`, strict on the massive
ones:** `ω = 1 + iL` with `Re(ω μⱼ) ≥ 0` for all `j` and `Re(ω μⱼ) ≥ m > 0` when `μⱼ ≠ 0`. -/
theorem exists_rotation_cmd' {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) :
    ∃ ω : ℂ, ω.re = 1 ∧ ∃ m : ℝ, 0 < m ∧ ∀ j, 0 ≤ (ω * μ j).re ∧ (μ j ≠ 0 → m ≤ (ω * μ j).re) := by
  set μ' : Fin (n + 1) → ℂ := fun j => if μ j = 0 then 1 else μ j
  have hμ' : ∀ j, μ' j ∈ lowerSlit := fun j => by
    by_cases h : μ j = 0
    · simp only [μ', h, ite_true]; right; simp
    · simp only [μ', h, ite_false]; exact mem_lowerSlit_of_mem_complexMassDomain (hμ j) h
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ'
  refine ⟨ω, hωr, m, hm, fun j => ?_⟩
  by_cases h : μ j = 0
  · simp [h]
  · have := hmμ j
    simp only [μ', h, ite_false] at this
    exact ⟨by linarith, fun _ => this⟩

/-- **[P0.G4.h75]** `Re(ω μⱼ(v)) = ‖v + pⱼ‖² + Re(ω μⱼ)` when `Re ω = 1`. -/
theorem re_mul_massAt {ω : ℂ} (hωr : ω.re = 1) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) (v : EuclideanSpace ℝ (Fin r)) (j : Fin (n + 1)) :
    (ω * massAt p μ v j).re = ‖v + p j‖ ^ 2 + (ω * μ j).re := by
  simp only [massAt]
  rw [mul_add, add_re, mul_comm ω, re_ofReal_mul, hωr, mul_one]

/-- **[P0.G4.h76]** A mass `μⱼ(v)` with `μⱼ ∈ complexMassDomain` is in `lowerSlit` unless `μⱼ = 0`
and `v = −pⱼ`. -/
theorem massAt_mem_lowerSlit_cmd (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) {v : EuclideanSpace ℝ (Fin r)}
    {j : Fin (n + 1)} (h : μ j = 0 → v + p j ≠ 0) : massAt p μ v j ∈ lowerSlit := by
  by_cases h0 : μ j = 0
  · simp only [massAt, h0, add_zero]
    exact Or.inr ⟨ofReal_im _, by
      rw [ofReal_re]; exact pow_pos (norm_pos_iff.mpr (h h0)) 2⟩
  · exact ofReal_add_mem_lowerSlit (mem_lowerSlit_of_mem_complexMassDomain (hμ j) h0)
      (sq_nonneg _)

/-- **[P0.G4.h77] Closed form of the transverse continuation at a point** where all masses are in
`lowerSlit`. -/
theorem transverseDR_hardLoop_of_slit (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) {s : ℂ}
    (hs : s - r ∉ propagatorPoles a (∑ i, b i)) {v : EuclideanSpace ℝ (Fin r)}
    (hμv : ∀ i, massAt p μ v i ∈ lowerSlit) :
    transverseDR s r (hardLoopIntegrand a p μ b e) v =
      hardLoopPrefactor r a b s *
        (linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) := by
  rw [transverseDR, show hardLoopIntegrand a p μ b e v =
      fun ρ => linProd e v * radialProductC a (massAt p μ v) b ρ from rfl,
    radialDRAny_const_mul (nonempty_radialAdmissible_radialProductC a hμv b), mul_left_comm,
    sphereArea_mul_radialDRAny_radialProductC a hμv hb hs, hardLoopPrefactor]
  ring

/-- **[P0.G4.h78] Continuing a piece from the Feynman-parameter integral.** If almost every point
of `A` has all masses in `lowerSlit`, and off a discrete subset of `U` the integral
`∫_A ∏⟨eₗ, v⟩ J_b(s − r + a; μ(v))` converges and equals `Ĝ(s)` with `Ĝ` meromorphic, then the
piece over `A` is continued from `U` by `prefactor · Ĝ`. -/
theorem continuesPiece_hardLoop {A : Set (EuclideanSpace ℝ (Fin r))} (a : ℂ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (e : Fin K → EuclideanSpace ℝ (Fin r))
    (hslit : ∀ᵐ v ∂(volume.restrict A), ∀ i, massAt p μ v i ∈ lowerSlit) {U : Set ℂ}
    {G : ℂ → ℂ} (hG : MeromorphicOn G univ)
    (hU : ∀ᶠ s in codiscreteWithin U,
      IntegrableOn (fun v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) A ∧
        G s = ∫ v in A, linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) :
    ContinuesPiece r (hardLoopIntegrand a p μ b e) A U
      (fun s => hardLoopPrefactor r a b s * G s) := by
  refine ⟨fun s _ => ((meromorphicOn_hardLoopPrefactor r a b) s trivial).mul (hG s trivial), ?_⟩
  filter_upwards [(eventually_sub_not_mem_propagatorPoles a (∑ i, b i) r).filter_mono
    (codiscreteWithin_mono (subset_univ U)), hU] with s hs hsU
  obtain ⟨hint, hval⟩ := hsU
  have heq : transverseDR s r (hardLoopIntegrand a p μ b e) =ᵐ[volume.restrict A]
      fun v => hardLoopPrefactor r a b s *
        (linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b) := by
    filter_upwards [hslit] with v hv
    exact transverseDR_hardLoop_of_slit a p μ hb e hs hv
  refine ⟨(hint.const_mul _).congr heq.symm, ?_⟩
  rw [pieceIntegral, integral_congr_ae heq, integral_const_mul, hval]

/-- **[P0.G4.h79] Pieces where the masses stay in a rotated half-plane are entire.** If `A` is
bounded and measurable, and on `A` all masses are in `lowerSlit` with `Re(ω μᵢ(v)) ≥ m > 0`, then
`∫_A q(v) J_b(s − r + a; μ(v))` converges for every `s` and is entire. -/
theorem hardLoop_benign {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A) {R : ℝ}
    (hAR : A ⊆ Metric.closedBall 0 R) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) {ω : ℂ} (hωr : ω.re = 1) {m : ℝ} (hm : 0 < m)
    (hlow : ∀ v ∈ A, ∀ i, m ≤ (ω * massAt p μ v i).re)
    (hslit : ∀ v ∈ A, ∀ i, massAt p μ v i ∈ lowerSlit)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (a : ℂ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) :
    (∀ s, IntegrableOn (fun v => q v * feynMassIntegralC (s - r + a) (massAt p μ v) b) A) ∧
    Differentiable ℂ fun s => ∫ v in A, q v * feynMassIntegralC (s - r + a) (massAt p μ v) b := by
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  set lo := m / ‖ω‖
  have hlo : 0 < lo := div_pos hm hω
  set hi := ∑ i, ((|R| + ‖p i‖) ^ 2 + ‖μ i‖)
  set B := ∑ i, b i
  have hball : ∀ v ∈ A, ‖v‖ ≤ |R| := fun v hv => by
    have := hAR hv
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_abs_self R]
  have hΔ : ∀ v ∈ A, ∀ᵐ x ∂simplexMeasure n, ‖feynMassC (massAt p μ v) x‖ ∈ Icc lo hi := by
    intro v hv
    filter_upwards [ae_simplexMeasure n] with x hx
    have h := norm_feynMassC_mem_Icc hωr (hlow v hv) hx
    exact ⟨h.1, h.2.trans (Finset.sum_le_sum fun i _ => norm_massAt_le p μ (hball v hv) i)⟩
  set W := ∫ x, ‖feynWeight b x‖ ∂simplexMeasure n
  obtain ⟨Cq, hCq⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) |R|).exists_bound_of_continuousOn
    hq.continuousOn
  have hCq0 : ∀ v ∈ A, ‖q v‖ ≤ Cq := fun v hv =>
    hCq v (by rw [Metric.mem_closedBall, dist_zero_right]; exact hball v hv)
  have key : ∀ s₀ s : ℂ, ‖s - s₀‖ < 1 → ∀ v ∈ A,
      ‖q v * feynMassIntegralC (s - r + a) (massAt p μ v) b‖ ≤
        Cq * (W * cpowBound lo hi ((s₀ - r + a) / 2 - B)) := by
    intro s₀ s hs v hv
    rw [norm_mul]
    refine mul_le_mul (hCq0 v hv) (norm_feynMassIntegralC_le hb hlo (hΔ v hv) ?_)
      (norm_nonneg _) ((norm_nonneg _).trans (hCq0 v hv))
    rw [show s - r + a - (s₀ - r + a) = s - s₀ by ring]
    linarith
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable
      (fun v => q v * feynMassIntegralC (s - r + a) (massAt p μ v) b) (volume.restrict A) :=
    fun s => (hq.measurable.mul (measurable_feynMassIntegralC_massAt _ p μ b)).aestronglyMeasurable
  have hfin : volume A ≠ ⊤ :=
    (measure_lt_top_of_subset hAR measure_closedBall_lt_top.ne).ne
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin r) => (1 : ℝ)) A :=
    integrableOn_const hfin
  refine ⟨fun s => ?_, fun s₀ => ?_⟩
  · refine Integrable.mono' (hconst.mul_const
      (Cq * (W * cpowBound lo hi ((s - r + a) / 2 - B)))) (hmeas s) ?_
    filter_upwards [ae_restrict_mem hA] with v hv
    simpa using key s s (by simp) v hv
  · refine differentiableAt_integral_of_holo one_pos
      (bound := fun _ => Cq * (W * cpowBound lo hi ((s₀ - r + a) / 2 - B)))
      (by simpa using hconst.mul_const (Cq * (W * cpowBound lo hi ((s₀ - r + a) / 2 - B))))
      (fun s _ => hmeas s) ?_ ?_
    · filter_upwards [ae_restrict_mem hA] with v hv
      have hd := ((differentiable_feynMassIntegralC (hslit v hv) hb).comp
        (f := fun s : ℂ => s - r + a) (by fun_prop)).const_mul (q v)
      exact hd.differentiableOn
    · filter_upwards [ae_restrict_mem hA] with v hv s hs
      rw [Metric.mem_ball, dist_eq_norm] at hs
      exact key s₀ s hs v hv

/-- **[P0.G4.d13] Partial numerator** `∏_{l ∈ T} ⟨eₗ, u⟩`. -/
noncomputable def dirProd (e : Fin K → EuclideanSpace ℝ (Fin r)) (T : Finset (Fin K))
    (u : EuclideanSpace ℝ (Fin r)) : ℂ :=
  ∏ l ∈ T, ((inner ℝ (e l) u : ℝ) : ℂ)

/-- **[P0.G4.h80]** Partial numerators are continuous. -/
theorem continuous_dirProd (e : Fin K → EuclideanSpace ℝ (Fin r)) (T : Finset (Fin K)) :
    Continuous (dirProd e T) := by
  unfold dirProd
  exact continuous_finsetProd _ fun l _ =>
    continuous_ofReal.comp (continuous_const.inner continuous_id)

/-- **[P0.G4.h81] Homogeneity:** `∏_{l∈T} ⟨eₗ, v⟩ = |v|^{|T|} ∏_{l∈T} ⟨eₗ, v̂⟩` for `v ≠ 0`. -/
theorem dirProd_eq_norm_pow (e : Fin K → EuclideanSpace ℝ (Fin r)) (T : Finset (Fin K))
    {v : EuclideanSpace ℝ (Fin r)} (hv : v ≠ 0) :
    dirProd e T v = ((‖v‖ ^ T.card : ℝ) : ℂ) * dirProd e T (‖v‖⁻¹ • v) := by
  have hn : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  simp only [dirProd, inner_smul_right, ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]

/-- **[P0.G4.h82]** `linProd e = dirProd e univ`. -/
theorem linProd_eq_dirProd (e : Fin K → EuclideanSpace ℝ (Fin r)) :
    linProd e = dirProd e Finset.univ := rfl

/-- **[P0.G4.h83] Additivity of continuations over disjoint pieces.** -/
theorem ContinuesPiece.union {f : DRIntegrand r} {A B : Set (EuclideanSpace ℝ (Fin r))}
    {H : Set ℂ} {G₁ G₂ : ℂ → ℂ} (h₁ : ContinuesPiece r f A H G₁)
    (h₂ : ContinuesPiece r f B H G₂) (hd : Disjoint A B) (hB : MeasurableSet B) :
    ContinuesPiece r f (A ∪ B) H (G₁ + G₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  filter_upwards [h₁.2, h₂.2] with s hs₁ hs₂
  obtain ⟨i₁, v₁⟩ := hs₁
  obtain ⟨i₂, v₂⟩ := hs₂
  refine ⟨i₁.union i₂, ?_⟩
  rw [pieceIntegral, setIntegral_union hd hB i₁ i₂, Pi.add_apply, v₁, v₂, pieceIntegral,
    pieceIntegral]

/-- **[P0.G4.h84] Radial admissibility** of every transverse profile of a hard-loop integrand
with masses in `complexMassDomain`. -/
theorem nonempty_radialAdmissible_hardLoop_cmd (a : ℂ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain) (b : Fin (n + 1) → ℂ)
    (e : Fin K → EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin r)) :
    Nonempty (RadialAdmissible (hardLoopIntegrand a p μ b e v)) := by
  obtain ⟨P⟩ := nonempty_radialAdmissible_propagatorProductC
    (List.ofFn fun i => (p i, μ i, b i)) (fun t ht => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact hμ i) v
  obtain ⟨Z⟩ := nonempty_radialAdmissible_zero
  refine ⟨(Z.addSmul ((scalelessAdmissible a).mul P) (linProd e v)).congr fun ρ _ => ?_⟩
  rw [hardLoopIntegrand_eq]
  simp only [zero_add]
  ring

end DISFact.DR
