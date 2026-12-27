import DISFact.Regions.Examples
import DISFact.Subtraction.Remainder

/-!
# [R.15a.3.E.h2p] The cat's-ears tree value is power suppressed

Helpers for [R.15a.3.E.h2] (`Factorize.lean`; route: `NOTES/blockers/B67.md`, sections
"E.h2 power bound vs H1–H5 (check)" and "E.h2p route"). Every cut of the `gPower = 0` cat's-ears
forward graph `(catEars f).g` has no region, so its collinear scale is `Q` ([RG.12h]) and its
remainder is its integrand ([RG.15.1]); H5 `hard` and H4 `envelope_bound` at `k = 0` then bound
its forward value [R.15a.3.E.h2v] by `O((m/Q)^p log^N(Q/m))`.
-/

namespace DISFact

open Filter Set Topology MeasureTheory Asymptotics

/-- **[RG.ex1a]** No cut of the cat's-ears forward graph has a region (the cut `catEars f` itself
is [RG.ex1]): both legs of the current vertex `1` attach to `A ∋ target` on the side of vertex
`1`, and both are quark-like. -/
theorem catEars_isEmpty_region_cut {nf : ℕ} (f : Fin nf) (s : Fin 3 → Bool) :
    IsEmpty (Region (⟨(catEars f).g, s⟩ : CutGraph nf)) := by
  constructor
  rintro ⟨A, hA⟩
  have h0 : (0 : Fin 3) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 3) ∉ A := hA.current_not_mem 1 f rfl
  have m0 : (0 : Fin 8) ∈ (⟨(catEars f).g, s⟩ : CutGraph nf).attachments A (s 1) := by
    simp [CutGraph.attachments, h0, h1]
  have m1 : (1 : Fin 8) ∈ (⟨(catEars f).g, s⟩ : CutGraph nf).attachments A (s 1) := by
    simp [CutGraph.attachments, h0, h1]
  exact absurd (hA.attach_one_quark (s 1) 0 m0 1 m1 trivial trivial) (by simp)

/-- **[RG.12h.1]** If no cut of `G` has a region, the collinear scale of `G` is `Q`. -/
theorem fwdCollinearScale_of_isEmpty {nf : ℕ} (T : TargetSubgraph nf) (k : ℕ) (G : FGraph nf)
    (Q : ℝ) (ℓ : FwdLoop G) (h : ∀ s, IsEmpty (Region (⟨G, s⟩ : CutGraph nf))) :
    fwdCollinearScale T k G Q ℓ = Q := by
  unfold fwdCollinearScale
  simp only [dite_eq_right_iff]
  rintro ⟨⟨s, R⟩, -⟩
  exact ((h s).false R).elim

/-- **[RG.15.2]** A DIS cut graph with no region is its own remainder. -/
theorem regionRemainder_of_isEmpty (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (h : IsEmpty (Region Γ)) :
    regionRemainder th ct T Γ i x Q μr = disIntegrand th ct T Γ i x Q μr := by
  rw [regionRemainder_eq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]

/-- **[RG.ex1b]** The cat's-ears forward graph is a forward graph with `gPower = 0`. -/
theorem catEars_g_mem_forwardGraphs {nf : ℕ} (f : Fin nf) :
    (catEars f).g ∈ forwardGraphs nf 0 := by
  simp only [forwardGraphs, Finset.mem_image]
  exact ⟨_, catEars_mem_disGraphs f, rfl⟩

/-- **[R.15a.3.E.h2v] Cat's-ears tree value:** the `k = 0` forward value
`∫ Σ_s disIntegrand(⟨(catEars f).g, s⟩)` of the cat's-ears forward graph for flavor `f`, summed
over its cuts ([RG.12g]) and integrated with [RG.12e]. By B67 ("E.h2 power bound vs H1–H5", (v))
it is `Σ_s T₀,s^{F1}(0)` for `i = F1`, the quantity the order-two non-`Keep` limit is a multiple
of. -/
noncomputable def catEarsTreeValue (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) : ℂ :=
  ∫ ℓ, sumCuts 0 (catEars f).g (fun Γ => disIntegrand th ct T Γ i x Q μr) ℓ
    ∂fwdMeasure (catEars f).g

/-- **[R.15a.3.E.h2v1] The cat's-ears tree value is power suppressed** (B67, "E.h2 power bound
vs H1–H5", step 2): no cut has a region ([RG.ex1a]), so the collinear scale is `Q` and the
remainder is the integrand; H5 `hard` at `k = 0` bounds the integrand by `C (m/Q)^b E` a.e., and
H4 `envelope_bound` at `k = 0` (with `min(1, (m/Q)^b) = (m/Q)^b` for `Q ≥ m`) makes `∫ (m/Q)^b E`
power suppressed. -/
theorem isBigO_catEarsTreeValue {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {hLR : LeadingRegions.InclusiveDIS ren T}
    (hPC : ApproximatorBounds ren T hLR) (f : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1)
    {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => catEarsTreeValue th ren.ct T f i x Q μr) =O[atTop] powerScale T.m p N := by
  have hG := catEars_g_mem_forwardGraphs (nf := th.nf) f
  have hE := catEars_isEmpty_region_cut (nf := th.nf) f
  have hscale : ∀ Q ℓ, fwdCollinearScale T 0 (catEars f).g Q ℓ = Q := fun Q ℓ =>
    fwdCollinearScale_of_isEmpty T 0 _ Q ℓ hE
  have hrem : ∀ Q, sumCuts 0 (catEars f).g (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) =
      sumCuts 0 (catEars f).g (fun Γ => disIntegrand th ren.ct T Γ i x Q μr) := by
    intro Q
    funext ℓ
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [regionRemainder_of_isEmpty _ _ _ _ _ _ _ _ (hE s)]
  obtain ⟨C, hC⟩ := hPC.hard 0 (by norm_num) i x μr hμr _ hG
  obtain ⟨hint, p, hp, N, hO⟩ := hLR.envelope_bound 0 (by norm_num) i x μr hμr _ hG
  refine ⟨p, hp, N, IsBigO.trans (IsBigO.of_bound |C| ?_) hO⟩
  filter_upwards [hC, hint, eventually_ge_atTop T.m] with Q hCQ hiQ hQm
  have hQ0 : 0 < Q := T.m_pos.trans_le hQm
  have hb0 : 0 ≤ (T.m / Q) ^ hLR.b := Real.rpow_nonneg (div_nonneg T.m_pos.le hQ0.le) _
  have hw : accuracyWeight T.m hLR.a hLR.b Q Q = (T.m / Q) ^ hLR.b := by
    rw [accuracyWeight, div_self hQ0.ne', Real.one_rpow]
    exact min_eq_right (Real.rpow_le_one (div_nonneg T.m_pos.le hQ0.le)
      ((div_le_one hQ0).2 hQm) hLR.b_pos.le)
  simp only [hscale, hw] at hCQ hiQ ⊢
  rw [hrem Q] at hCQ
  unfold catEarsTreeValue
  calc ‖∫ ℓ, sumCuts 0 (catEars f).g (fun Γ => disIntegrand th ren.ct T Γ i x Q μr) ℓ
        ∂fwdMeasure (catEars f).g‖
      ≤ ∫ ℓ, |C| * ((T.m / Q) ^ hLR.b * hLR.envelope i x μr (catEars f).g Q ℓ)
          ∂fwdMeasure (catEars f).g := by
        refine norm_integral_le_of_norm_le (hiQ.const_mul |C|) (hCQ.mono fun ℓ h => h.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C)
          (mul_nonneg hb0 (hLR.envelope_nonneg _ _ _ _ _ _))
    _ = |C| * ∫ ℓ, (T.m / Q) ^ hLR.b * hLR.envelope i x μr (catEars f).g Q ℓ
          ∂fwdMeasure (catEars f).g := integral_const_mul _ _
    _ ≤ |C| * ‖∫ ℓ, (T.m / Q) ^ hLR.b * hLR.envelope i x μr (catEars f).g Q ℓ
          ∂fwdMeasure (catEars f).g‖ :=
        mul_le_mul_of_nonneg_left (Real.le_norm_self _) (abs_nonneg _)

/-- **[P3.f]** The sum of two power-suppressed functions is power suppressed (used by [P5.1a] to
add the [P3] remainder bound and the bound of [R.15a.3.E]). -/
theorem isBigO_add_powerScale {m : ℝ} (hm : 0 < m) {f g : ℝ → ℂ} {p₁ p₂ : ℝ} {N₁ N₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf : f =O[atTop] powerScale m p₁ N₁)
    (hg : g =O[atTop] powerScale m p₂ N₂) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => f Q + g Q) =O[atTop] powerScale m p N :=
  ⟨min p₁ p₂ / 2, by positivity, 0,
    (hf.trans (powerScale_isBigO_of_lt hm (by linarith [min_le_left p₁ p₂, lt_min hp₁ hp₂]) N₁)).add
      (hg.trans (powerScale_isBigO_of_lt hm (by linarith [min_le_right p₁ p₂, lt_min hp₁ hp₂]) N₂))⟩

/-- **[P3.f1]** A finite sum of power-suppressed functions is power suppressed. -/
theorem isBigO_sum_powerScale {m : ℝ} (hm : 0 < m) {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℂ) (h : ∀ j ∈ s, ∃ p > (0 : ℝ), ∃ N : ℕ, F j =O[atTop] powerScale m p N) :
    ∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => ∑ j ∈ s, F j Q) =O[atTop] powerScale m p N := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨1, one_pos, 0, by simpa using isBigO_zero (powerScale m 1 0) atTop⟩
  · intro a s ha ih h
    obtain ⟨p₁, hp₁, N₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨p₂, hp₂, N₂, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    exact isBigO_add_powerScale hm hp₁ hp₂ h₁ h₂

/-- **[R.15a.3.E.h2p] The order-two non-`Keep` limit candidate is power suppressed** ((A-pw),
project lead 2026-12-21, B67, section "E.h2p route"): for coefficients `c f = O(1)` (the
`2ξC_F`, `2ξC_F Pq/Pt2` of B67 and the normalization of the identification (v)), the sum
`Σ_f c f Q · V_f(Q)` of the cat's-ears tree values [R.15a.3.E.h2v] at `i = F1` is
`O((m/Q)^p log^N(Q/m))` ([R.15a.3.E.h2v1], [P3.f1]). -/
theorem isBigO_sum_catEarsTreeValue {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {hLR : LeadingRegions.InclusiveDIS ren T}
    (hPC : ApproximatorBounds ren T hLR) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (c : Fin th.nf → ℝ → ℂ) (hc : ∀ f, c f =O[atTop] (fun _ => (1 : ℝ))) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∑ f, c f Q * catEarsTreeValue th ren.ct T f .F1 x Q μr)
        =O[atTop] powerScale T.m p N := by
  refine isBigO_sum_powerScale T.m_pos _
    (fun f Q => c f Q * catEarsTreeValue th ren.ct T f .F1 x Q μr) fun f _ => ?_
  obtain ⟨p, hp, N, hV⟩ := isBigO_catEarsTreeValue hPC f .F1 x hμr
  exact ⟨p, hp, N, by simpa only [one_mul] using (hc f).mul hV⟩


/-! ### Two-flavour cat's ears (lead decision 2026-12-22, B67 "E.h2 S9" fix (a)) -/

/-- **[R.15a.3.E.h2v2] Two-flavour cat's-ears graph** for flavors `f` (left photon vertex `1`)
and `g` (right photon vertex `2`): the cat's-ears graph [G.45] whose left current vertex and its
two target legs have flavor `f`, the right ones flavor `g` (target legs `q_f q̄_f q_g q̄_g`, as in
the counterterm skeletons [R.15a.3.E.h2g14a]). `catEarsFG f f` is `catEars f` ([R.15a.3.E.h2v3]).
`catEarsFG f g` and `catEarsFG g f` are different graphs for `f ≠ g` (the flavor of the left
photon vertex is relabelling-invariant, as in [R.15a.3.E.h2s11]). -/
abbrev catEarsFG {nf : ℕ} (f g : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 8
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2]
      kind := ![.target, .current f, .current g]
      pair := ![5, 4, 7, 6, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark g, .antiquark g, .quark f, .antiquark f,
        .quark g, .antiquark g] }
  side := ![true, true, false]

/-- **[R.15a.3.E.h2v3]** On the diagonal the two-flavour cat's ears is the cat's ears [G.45]. -/
theorem catEarsFG_self {nf : ℕ} (f : Fin nf) : catEarsFG f f = catEars f := rfl

/-- **[R.15a.3.E.h2v4]** The two-flavour cat's-ears graph is a DIS cut graph with `gPower = 0`. -/
theorem catEarsFG_mem_disGraphs {nf : ℕ} (f g : Fin nf) : catEarsFG f g ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, g, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK] at hv
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, g, rfl, .refl⟩ }

/-- **[R.15a.3.E.h2v5]** The two-flavour cat's-ears forward graph is a forward graph with
`gPower = 0`. -/
theorem catEarsFG_g_mem_forwardGraphs {nf : ℕ} (f g : Fin nf) :
    (catEarsFG f g).g ∈ forwardGraphs nf 0 := by
  simp only [forwardGraphs, Finset.mem_image]
  exact ⟨_, catEarsFG_mem_disGraphs f g, rfl⟩

/-- **[R.15a.3.E.h2v6]** No cut of the two-flavour cat's-ears forward graph has a region (as
[RG.ex1a]: both legs of the current vertex `1` attach to `A ∋ target` and are quark-like). -/
theorem catEarsFG_isEmpty_region_cut {nf : ℕ} (f g : Fin nf) (s : Fin 3 → Bool) :
    IsEmpty (Region (⟨(catEarsFG f g).g, s⟩ : CutGraph nf)) := by
  constructor
  rintro ⟨A, hA⟩
  have h0 : (0 : Fin 3) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 3) ∉ A := hA.current_not_mem 1 f rfl
  have m0 : (0 : Fin 8) ∈ (⟨(catEarsFG f g).g, s⟩ : CutGraph nf).attachments A (s 1) := by
    simp [CutGraph.attachments, h0, h1]
  have m1 : (1 : Fin 8) ∈ (⟨(catEarsFG f g).g, s⟩ : CutGraph nf).attachments A (s 1) := by
    simp [CutGraph.attachments, h0, h1]
  exact absurd (hA.attach_one_quark (s 1) 0 m0 1 m1 trivial trivial) (by simp)

/-- **[R.15a.3.E.h2v7] Two-flavour cat's-ears tree value:** the `k = 0` forward value of
`(catEarsFG f g).g`, defined as [R.15a.3.E.h2v]; on the diagonal it is [R.15a.3.E.h2v]
([R.15a.3.E.h2v8]). -/
noncomputable def catEarsTreeValueFG (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ) : ℂ :=
  ∫ ℓ, sumCuts 0 (catEarsFG f g).g (fun Γ => disIntegrand th ct T Γ i x Q μr) ℓ
    ∂fwdMeasure (catEarsFG f g).g

/-- **[R.15a.3.E.h2v8]** On the diagonal the two-flavour tree value is the cat's-ears tree
value [R.15a.3.E.h2v]. -/
theorem catEarsTreeValueFG_self (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) :
    catEarsTreeValueFG th ct T f f i x Q μr = catEarsTreeValue th ct T f i x Q μr := rfl

/-- **[R.15a.3.E.h2v9] The forward value of a `k = 0` forward graph with no region is power
suppressed** (the argument of [R.15a.3.E.h2v1] for any such graph): H5 `hard` and H4
`envelope_bound` at `k = 0`, the collinear scale being `Q` ([RG.12h.1]) and the remainder the
integrand ([RG.15.2]). -/
theorem isBigO_fwdValue_of_isEmpty {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {hLR : LeadingRegions.InclusiveDIS ren T}
    (hPC : ApproximatorBounds ren T hLR) (G : FGraph th.nf) (hG : G ∈ forwardGraphs th.nf 0)
    (hE : ∀ s, IsEmpty (Region (⟨G, s⟩ : CutGraph th.nf))) (i : StructFn) (x : Ioo (0 : ℝ) 1)
    {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∫ ℓ, sumCuts 0 G (fun Γ => disIntegrand th ren.ct T Γ i x Q μr) ℓ ∂fwdMeasure G)
        =O[atTop] powerScale T.m p N := by
  have hscale : ∀ Q ℓ, fwdCollinearScale T 0 G Q ℓ = Q := fun Q ℓ =>
    fwdCollinearScale_of_isEmpty T 0 _ Q ℓ hE
  have hrem : ∀ Q, sumCuts 0 G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) =
      sumCuts 0 G (fun Γ => disIntegrand th ren.ct T Γ i x Q μr) := by
    intro Q
    funext ℓ
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [regionRemainder_of_isEmpty _ _ _ _ _ _ _ _ (hE s)]
  obtain ⟨C, hC⟩ := hPC.hard 0 (by norm_num) i x μr hμr _ hG
  obtain ⟨hint, p, hp, N, hO⟩ := hLR.envelope_bound 0 (by norm_num) i x μr hμr _ hG
  refine ⟨p, hp, N, IsBigO.trans (IsBigO.of_bound |C| ?_) hO⟩
  filter_upwards [hC, hint, eventually_ge_atTop T.m] with Q hCQ hiQ hQm
  have hQ0 : 0 < Q := T.m_pos.trans_le hQm
  have hb0 : 0 ≤ (T.m / Q) ^ hLR.b := Real.rpow_nonneg (div_nonneg T.m_pos.le hQ0.le) _
  have hw : accuracyWeight T.m hLR.a hLR.b Q Q = (T.m / Q) ^ hLR.b := by
    rw [accuracyWeight, div_self hQ0.ne', Real.one_rpow]
    exact min_eq_right (Real.rpow_le_one (div_nonneg T.m_pos.le hQ0.le)
      ((div_le_one hQ0).2 hQm) hLR.b_pos.le)
  simp only [hscale, hw] at hCQ hiQ ⊢
  rw [hrem Q] at hCQ
  calc ‖∫ ℓ, sumCuts 0 G (fun Γ => disIntegrand th ren.ct T Γ i x Q μr) ℓ ∂fwdMeasure G‖
      ≤ ∫ ℓ, |C| * ((T.m / Q) ^ hLR.b * hLR.envelope i x μr G Q ℓ) ∂fwdMeasure G := by
        refine norm_integral_le_of_norm_le (hiQ.const_mul |C|) (hCQ.mono fun ℓ h => h.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C)
          (mul_nonneg hb0 (hLR.envelope_nonneg _ _ _ _ _ _))
    _ = |C| * ∫ ℓ, (T.m / Q) ^ hLR.b * hLR.envelope i x μr G Q ℓ ∂fwdMeasure G :=
        integral_const_mul _ _
    _ ≤ |C| * ‖∫ ℓ, (T.m / Q) ^ hLR.b * hLR.envelope i x μr G Q ℓ ∂fwdMeasure G‖ :=
        mul_le_mul_of_nonneg_left (Real.le_norm_self _) (abs_nonneg _)

/-- **[R.15a.3.E.h2v10] The two-flavour cat's-ears tree value is power suppressed** (FG analogue
of [R.15a.3.E.h2v1], from the same H4/H5 inputs, [R.15a.3.E.h2v9]). -/
theorem isBigO_catEarsTreeValueFG {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {hLR : LeadingRegions.InclusiveDIS ren T}
    (hPC : ApproximatorBounds ren T hLR) (f g : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1)
    {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => catEarsTreeValueFG th ren.ct T f g i x Q μr) =O[atTop] powerScale T.m p N :=
  isBigO_fwdValue_of_isEmpty hPC _ (catEarsFG_g_mem_forwardGraphs f g)
    (catEarsFG_isEmpty_region_cut f g) i x hμr

/-- **[R.15a.3.E.h2pFG] The two-flavour order-two non-`Keep` limit candidate is power
suppressed** (lead decision 2026-12-22, B67 "E.h2 S9" fix (a)): for coefficients `c f g = O(1)`,
`Σ_{f,g} c f g Q · V_{fg}(Q)` of the two-flavour tree values [R.15a.3.E.h2v7] at `i = F1` is
`O((m/Q)^p log^N(Q/m))` ([R.15a.3.E.h2v10], [P3.f1]). -/
theorem isBigO_sum_catEarsTreeValueFG {th : QCDTheory} {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {hLR : LeadingRegions.InclusiveDIS ren T}
    (hPC : ApproximatorBounds ren T hLR) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (c : Fin th.nf → Fin th.nf → ℝ → ℂ) (hc : ∀ f g, c f g =O[atTop] (fun _ => (1 : ℝ))) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∑ f, ∑ g, c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr)
        =O[atTop] powerScale T.m p N := by
  refine isBigO_sum_powerScale T.m_pos _
    (fun f Q => ∑ g, c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr) fun f _ => ?_
  refine isBigO_sum_powerScale T.m_pos _
    (fun g Q => c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr) fun g _ => ?_
  obtain ⟨p, hp, N, hV⟩ := isBigO_catEarsTreeValueFG hPC f g .F1 x hμr
  exact ⟨p, hp, N, by simpa only [one_mul] using (hc f g).mul hV⟩

end DISFact
