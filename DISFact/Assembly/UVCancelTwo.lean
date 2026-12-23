import DISFact.Assembly.UVCancel
import DISFact.Assembly.UVCancelNonCt
import DISFact.Graphs.SelfEnergy

/-!
# [R.15a.3.p3] / [R.15a.3.E.h2] Shared infrastructure for the order-two UV cancellations

Helpers shared by [R.15a.3.p3] at `k = 2` (`Keep` graphs, no counterterm vertex, B62) and by
[R.15a.3.E.h2] (cat's-ears graphs, B67). Plan and progress: `NOTES/blockers/B62.md`, section
"k = 2 infrastructure (agent-p3-k2)".
* [R.15a.3.p3.h5a] the value [R.15a.d1a] of one UV subtraction depends on the term only through
  its [GE.E30a] input on that loop, its scale `μ` and its pinned plus components [GE.E31a]: terms
  with the same data have the same value for every `ε` (no integrability needed); a tool of the
  termwise route of h5 (B62, "Decided by agent").
* [R.15a.3.p3.h5b] where the `l⁺` integrand is not integrable the value is `0` (Bochner
  convention); the terms `T₁V`, `T₀T₁V` (`A₀ ∼ 1/l⁺`, B65) are handled this way.
* [R.15a.3.p3.h4a]–[R.15a.3.p3.h4d] (h4, shared entry shape at `k = 2`): every vertex carrying a
  power of `g_s` lies on the loop of every [GE.19a] entry (the methods of [R.15c.1.h32] and
  [R.15c.1.h37], with the two `g_s` vertices kept / the `gPower ≤ 1` bound used only on the loop).
* [R.15a.3.E.h3] the counterterm side of the residue identity: under H2 (`Valid`) and [H1.fin]
  (`se_finite`), the one-loop current and quark-field counterterms of every flavor both equal the
  MS-bar `δ₂ = −ξ C_F S_ε/ε` [G.34a.4a] near `ε = 0` ([G.34a.5] and [H2.w]).
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5a] Congruence of one UV subtraction value:** two terms of the same graph with
the same scale `μ`, the same pinned plus components [GE.E31a] and the same [GE.E30a] input on the
loops `u`, `u'` (with `u = u'`) have the same value [R.15a.d1a], for every `ε`. -/
theorem uvSubValueD_congr (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ) (hpin : ∀ k, GE.pinPlus t k = GE.pinPlus t' k)
    (hbar : ∀ ℓ, GE.uvBarInput t u ℓ = GE.uvBarInput t' u ℓ) (ε : ℂ) :
    uvSubValueD D t u ε = uvSubValueD D t' u ε := by
  have hpin' : (fun k : {k // k ≠ u} => GE.pinPlus t k.1) =
      fun k : {k // k ≠ u} => GE.pinPlus t' k.1 := funext fun k => hpin k.1
  simp only [uvSubValueD, hμ, hbar, hpin']

/-- **[R.15a.3.p3.h5b] Non-integrable `l⁺` integrand, value `0`:** if for almost every value of
the other loops' variables (pinned measure [GE.E31a]) the `l⁺` integrand of [R.15a.d1a] on loop `u`
is not Lebesgue integrable, the value [R.15a.d1a] is `0` (Bochner convention). This is the termwise
route of h5 (B62, "Decided by agent") for the terms whose `l⁺` coefficient `A₀ ∼ 1/l⁺` is not
integrable (`T₁V`, `T₀T₁V`, B65). -/
theorem uvSubValueD_eq_zero_of_not_integrable (D : DimReg) {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (ε : ℂ)
    (h : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1),
      ¬ Integrable (fun lp : ℝ => D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
        uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) t.kin.μ ε (ρ ^ 2)))) :
    uvSubValueD D t u ε = 0 := by
  rw [uvSubValueD, integral_eq_zero_of_ae (h.mono fun b hb => integral_undef hb), mul_zero]

/-- **[R.15a.3.p3.h5d] The subtraction [G.35s.d8] sees only the UV coefficients:** if for every
`ε` the input `F ε` has a degree-0 limit `L ε` and a `t⁻¹` coefficient `A ε` at `t → ∞`, and
`t (F ε t − G ε t) → 0`, then `F` and `G` have the same subtraction term. The reduction of the
cancellation lemma for `T₁V`, `T₀T₁V` (B62, lead ruling 2026-12-15): their [GE.E30a] inputs have
equal UV coefficients `u⁰–u²`; the `O(u³)` difference is UV-finite and belongs to the remainder. -/
theorem uvSubtraction_congr_of_tendsto {F G : ℂ → ℝ → ℂ} {L A : ℂ → ℂ}
    (hL : ∀ ε, Tendsto (F ε) atTop (𝓝 (L ε)))
    (hA : ∀ ε, Tendsto (fun t : ℝ => (t : ℂ) * (F ε t - L ε)) atTop (𝓝 (A ε)))
    (hFG : ∀ ε, Tendsto (fun t : ℝ => (t : ℂ) * (F ε t - G ε t)) atTop (𝓝 0))
    (μ : ℝ) (ε : ℂ) (t : ℝ) :
    uvSubtraction F μ ε t = uvSubtraction G μ ε t := by
  have hinv : Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using h
  have hG : ∀ ε, Tendsto (G ε) atTop (𝓝 (L ε)) := by
    intro ε
    have h0 : Tendsto (fun t : ℝ => F ε t - G ε t) atTop (𝓝 0) := by
      have h := hinv.mul (hFG ε)
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with t ht
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      field_simp
    simpa using (hL ε).sub h0
  have hGA : ∀ ε, Tendsto (fun t : ℝ => (t : ℂ) * (G ε t - L ε)) atTop (𝓝 (A ε)) := by
    intro ε
    have h := (hA ε).sub (hFG ε)
    rw [sub_zero] at h
    exact h.congr fun t => by ring
  have hlF : ∀ ε, uvLead (F ε) = L ε := fun ε => (hL ε).limUnder_eq
  have hlG : ∀ ε, uvLead (G ε) = L ε := fun ε => (hG ε).limUnder_eq
  have hcF : ∀ ε, uvLogCoeff (F ε) = A ε := fun ε => by
    rw [uvLogCoeff, hlF]; exact (hA ε).limUnder_eq
  have hcG : ∀ ε, uvLogCoeff (G ε) = A ε := fun ε => by
    rw [uvLogCoeff, hlG]; exact (hGA ε).limUnder_eq
  have hC : uvCompensator F = uvCompensator G := by
    simp only [uvCompensator, hcF, hcG]
  simp only [uvSubtraction, hlF, hlG, hcF, hcG, hC]

/-- **[R.15a.3.p3.h5d] `Re ε < 1` form** (B62 "After #194", decided by lead: (A)): with the
three limits only for `Re ε < 1` (an open set around `0`), the compensator `∂_ε A_ε|_{ε=0}` still
agrees, so the subtraction terms agree at every `ε` with `Re ε < 1`. -/
theorem uvSubtraction_congr_of_tendsto_re_lt_one {F G : ℂ → ℝ → ℂ} {L A : ℂ → ℂ}
    (hL : ∀ ε : ℂ, ε.re < 1 → Tendsto (F ε) atTop (𝓝 (L ε)))
    (hA : ∀ ε : ℂ, ε.re < 1 → Tendsto (fun t : ℝ => (t : ℂ) * (F ε t - L ε)) atTop (𝓝 (A ε)))
    (hFG : ∀ ε : ℂ, ε.re < 1 → Tendsto (fun t : ℝ => (t : ℂ) * (F ε t - G ε t)) atTop (𝓝 0))
    (μ : ℝ) {ε : ℂ} (hε : ε.re < 1) (t : ℝ) :
    uvSubtraction F μ ε t = uvSubtraction G μ ε t := by
  have hinv : Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using h
  have hG : ∀ e : ℂ, e.re < 1 → Tendsto (G e) atTop (𝓝 (L e)) := by
    intro e he
    have h0 : Tendsto (fun t : ℝ => F e t - G e t) atTop (𝓝 0) := by
      have h := hinv.mul (hFG e he)
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with t ht
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      field_simp
    simpa using (hL e he).sub h0
  have hGA : ∀ e : ℂ, e.re < 1 →
      Tendsto (fun t : ℝ => (t : ℂ) * (G e t - L e)) atTop (𝓝 (A e)) := by
    intro e he
    have h := (hA e he).sub (hFG e he)
    rw [sub_zero] at h
    exact h.congr fun t => by ring
  have hlF : ∀ e : ℂ, e.re < 1 → uvLead (F e) = L e := fun e he => (hL e he).limUnder_eq
  have hlG : ∀ e : ℂ, e.re < 1 → uvLead (G e) = L e := fun e he => (hG e he).limUnder_eq
  have hcF : ∀ e : ℂ, e.re < 1 → uvLogCoeff (F e) = A e := fun e he => by
    rw [uvLogCoeff, hlF e he]; exact (hA e he).limUnder_eq
  have hcG : ∀ e : ℂ, e.re < 1 → uvLogCoeff (G e) = A e := fun e he => by
    rw [uvLogCoeff, hlG e he]; exact (hGA e he).limUnder_eq
  have hU : ∀ᶠ e in 𝓝 (0 : ℂ), e.re < 1 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  have hC : uvCompensator F = uvCompensator G := by
    simp only [uvCompensator]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU] with e he
    rw [hcF e he, hcG e he]
  have h0 : (0 : ℂ).re < 1 := by simp
  simp only [uvSubtraction, hlF ε hε, hlG ε hε, hcF 0 h0, hcG 0 h0, hC]

/-- **[R.15a.3.p3.h5e] Congruence of one UV subtraction value by UV coefficients:** two terms of
the same graph with the same scale `μ` and pinned plus components [GE.E31a], whose [GE.E30a] inputs
on loop `u` have, at every `ℓ`, the same UV coefficients in the sense of [R.15a.3.p3.h5d], have the
same value [R.15a.d1a] for every `ε`. The form in which the `T₁V`/`T₀T₁V` cancellation lemma (B62,
lead ruling 2026-12-15) enters next to the uses of [R.15a.3.p3.h5b]. -/
theorem uvSubValueD_congr_of_tendsto (D : DimReg) {Γ : CutGraph th.nf} {t t' : GE.Term Γ}
    (u : Fin Γ.g.loops) (hμ : t.kin.μ = t'.kin.μ) (hpin : ∀ k, GE.pinPlus t k = GE.pinPlus t' k)
    (hbar : ∀ ℓ, ∃ L A : ℂ → ℂ, (∀ ε, Tendsto (GE.uvBarInput t u ℓ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t u ℓ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t u ℓ ε s - GE.uvBarInput t' u ℓ ε s))
        atTop (𝓝 0))
    (ε : ℂ) :
    uvSubValueD D t u ε = uvSubValueD D t' u ε := by
  have key : ∀ ℓ μ ε s, uvSubtraction (GE.uvBarInput t u ℓ) μ ε s =
      uvSubtraction (GE.uvBarInput t' u ℓ) μ ε s := by
    intro ℓ μ ε s
    obtain ⟨L, A, h1, h2, h3⟩ := hbar ℓ
    exact uvSubtraction_congr_of_tendsto h1 h2 h3 μ ε s
  have hpin' : (fun k : {k // k ≠ u} => GE.pinPlus t k.1) =
      fun k : {k // k ≠ u} => GE.pinPlus t' k.1 := funext fun k => hpin k.1
  simp only [uvSubValueD, hμ, hpin', key]

/-- **[R.15a.3.E.h3] One-loop counterterm residues** (counterterm side of the residue identity,
B62 step 3, B67 "Scope of E"): for a valid MS-bar scheme (H2) that is finite for a target through
any order (its `se_finite` field, [H1.fin]), the one-loop current and quark-field counterterms of
every flavor are both the MS-bar `δ₂ = −ξ C_F S_ε/ε` [G.34a.4a] on a punctured neighbourhood of
`0` ([G.34a.5], [H2.w]). -/
theorem ct_oneLoop_eq_msbarDelta2 (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    {T : TargetSubgraph th.nf} {K : ℕ} (hfin : ren.FiniteFor T K) (f : Fin th.nf) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.ct (.ctCurrent f 1) ε = SE.msbarDelta2 th.gaugeParam ε ∧
      ren.ct (.ctQuark f 1) ε = SE.msbarDelta2 th.gaugeParam ε := by
  have hq := SE.ct_ctQuark_eq_msbarDelta2 ren hren f (p2 := -1) (μ := 1) (by norm_num) one_pos
    (hfin.se_finite f (-1) 1 (by norm_num) one_pos)
  filter_upwards [hq, hren.ct_ward f] with ε h1 h2
  exact ⟨h2.trans h1, h1⟩

namespace GE

/-- **[R.15a.3.p3.h4a] Both `g_s` vertices of a quark self-energy entry lie on its loop** (the
method of [R.15c.1.h32], with the two vertices kept): in a well-formed cut graph with a target
vertex and no `pdfOp` vertex, a `.selfEnergy` entry of [GE.19a] `uvSubsOf R` has two distinct
vertices carrying a power of `g_s`, each the vertex of a half-edge of the entry's loop. -/
theorem exists_gVertex_pair_on_loop_of_selfEnergy {nf : ℕ} {Γ : CutGraph nf}
    (hwf : Γ.g.WellFormed) (htgt : ∃ t, Γ.g.kind t = .target)
    (hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a)
    (R : MomentumRouting Γ) {e : UVSub Γ} (he : e ∈ uvSubsOf R) (hk : e.kind = .selfEnergy) :
    ∃ x y : Fin Γ.g.nV, x ≠ y ∧ 0 < (Γ.g.kind x).gPower ∧ 0 < (Γ.g.kind y).gPower ∧
      (∃ h, R.loopCoeff h e.loop ≠ 0 ∧ Γ.g.vtx h = x) ∧
      (∃ h, R.loopCoeff h e.loop ≠ 0 ∧ Γ.g.vtx h = y) := by
  classical
  -- the two lines of the loop
  obtain ⟨a, b, hca, hcb, hqa, hgb, hS, hTa, hTb⟩ : ∃ a b : Fin Γ.g.nH,
      R.loopCoeff a e.loop ≠ 0 ∧ R.loopCoeff b e.loop ≠ 0 ∧
      (Γ.g.field a).quarkLike = true ∧ Γ.g.field b = .gluon ∧
      (∀ h, R.loopCoeff h e.loop ≠ 0 →
        h = a ∨ h = Γ.g.pair a ∨ h = b ∨ h = Γ.g.pair b) ∧
      (Γ.g.kind (Γ.g.vtx a) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target) ∧
      (Γ.g.kind (Γ.g.vtx b) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target) := by
    unfold uvSubsOf at he
    obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
    dsimp only at hu
    set L := (List.finRange Γ.g.nH).filter
      (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
    have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
      intro h
      simp [hL]
    split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
    all_goals try (simp at hk; done)
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, beq_iff_eq]
      at h1
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h2
    obtain ⟨⟨hlen, a, haL, hqa⟩, b, hbL, hgb⟩ := h2
    have hab : a ≠ b := by
      rintro rfl
      rw [hgb] at hqa
      simp at hqa
    have key : ∀ h, R.loopCoeff h u ≠ 0 → h < Γ.g.pair h → h = a ∨ h = b := fun h hc hlt =>
      List.eq_or_eq_of_length_eq_two hlen haL hbL hab ((hmem h).mpr ⟨hlt, hc⟩)
    refine ⟨a, b, ((hmem a).mp haL).2, ((hmem b).mp hbL).2, hqa, hgb, ?_, ?_, ?_⟩
    · intro h hh
      rcases lt_trichotomy h (Γ.g.pair h) with hlt | heq | hgt
      · rcases key h hh hlt with rfl | rfl <;> simp
      · exact absurd heq.symm (hwf.no_external h)
      · have hc' : R.loopCoeff (Γ.g.pair h) u ≠ 0 := by
          rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]
          exact hh
        have hlt' : Γ.g.pair h < Γ.g.pair (Γ.g.pair h) := by rwa [Γ.g.pair_invol]
        rcases key _ hc' hlt' with h' | h'
        · exact Or.inr (Or.inl (by rw [← h', Γ.g.pair_invol]))
        · exact Or.inr (Or.inr (Or.inr (by rw [← h', Γ.g.pair_invol])))
    · exact h1.1 a haL
    · exact h1.1 b hbL
  set u := e.loop
  -- conservation: a line of the loop at `v` has a partner line of the loop at `v`
  have cons2 : ∀ h0, R.loopCoeff h0 u ≠ 0 →
      ∃ h1, h1 ≠ h0 ∧ Γ.g.vtx h1 = Γ.g.vtx h0 ∧ R.loopCoeff h1 u ≠ 0 := by
    intro h0 hc
    by_contra hno
    push Not at hno
    have hsum := congrFun (R.cons_loop (Γ.g.vtx h0)) u
    rw [Finset.sum_apply, Finset.sum_eq_single h0, Pi.zero_apply] at hsum
    · exact hc hsum
    · intro h1 hh1 hne
      exact hno h1 hne (by simpa [FGraph.halfEdgesAt] using hh1)
    · intro hn
      simp [FGraph.halfEdgesAt] at hn
  have hqpa : (Γ.g.field (Γ.g.pair a)).quarkLike = true := by
    rw [hwf.dual]
    revert hqa
    cases Γ.g.field a <;> simp [FieldKind.dual, FieldKind.quarkLike]
  have hgpb : Γ.g.field (Γ.g.pair b) = .gluon := by rw [hwf.dual, hgb]; rfl
  have hcpa : R.loopCoeff (Γ.g.pair a) u ≠ 0 := by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hca
  have hcpb : R.loopCoeff (Γ.g.pair b) u ≠ 0 := by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hcb
  have hQG : ∀ h, R.loopCoeff h u ≠ 0 →
      (Γ.g.field h).quarkLike = true ∨ Γ.g.field h = .gluon := by
    intro h hh
    rcases hS h hh with rfl | rfl | rfl | rfl
    · exact Or.inl hqa
    · exact Or.inl hqpa
    · exact Or.inr hgb
    · exact Or.inr hgpb
  -- a vertex where a gluon line of the loop ends carries a power of `g_s`
  have gpos : ∀ h0, Γ.g.field h0 = .gluon → R.loopCoeff h0 u ≠ 0 →
      Γ.g.kind (Γ.g.vtx h0) ≠ .target → 0 < (Γ.g.kind (Γ.g.vtx h0)).gPower := by
    intro h0 hg hc hT
    obtain ⟨h1, hne, hv, hc1⟩ := cons2 h0 hc
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ hT
    have F := VertexKind.countP_facts _ hsig (hwf.ct_pos _)
    apply F.1
    · have := FGraph.card_le_countP hwf hsig (hpdf _) (· = .gluon) {h0} (by simp [hg])
      simpa using this
    · have := FGraph.card_le_countP hwf hsig (hpdf _)
        (fun x => x.quarkLike = true ∨ x = .gluon) {h0, h1} (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨rfl, Or.inr hg⟩
          · exact ⟨hv, hQG _ hc1⟩)
      rwa [Finset.card_pair hne.symm] at this
  have gx := gpos b hgb hcb hTb.1
  have gx' := gpos (Γ.g.pair b) hgpb hcpb hTb.2
  by_cases hxx : Γ.g.vtx b = Γ.g.vtx (Γ.g.pair b)
  swap
  · exact ⟨_, _, hxx, gx, gx', ⟨b, hcb, rfl⟩, ⟨Γ.g.pair b, hcpb, rfl⟩⟩
  -- the gluon line is a tadpole at `x`
  set x := Γ.g.vtx b with hx
  obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ hTb.1
  have F := VertexKind.countP_facts _ hsig (hwf.ct_pos _)
  have hg2 : 2 ≤ sig.countP (· = .gluon) := by
    have := FGraph.card_le_countP hwf hsig (hpdf _) (· = .gluon) {b, Γ.g.pair b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hgb⟩
      · exact ⟨hxx.symm, hgpb⟩)
    rwa [Finset.card_pair (hwf.no_external b).symm] at this
  have hya : Γ.g.vtx a ≠ x := by
    intro hax
    refine F.2.1 hg2 ?_
    have := FGraph.card_le_countP hwf hsig (hpdf _) (fun x => x.quarkLike = true) {a}
      (by simp [hax, hqa])
    simpa using this
  have hypa : Γ.g.vtx (Γ.g.pair a) ≠ x := by
    intro hax
    refine F.2.1 hg2 ?_
    have := FGraph.card_le_countP hwf hsig (hpdf _) (fun x => x.quarkLike = true)
      {Γ.g.pair a} (by simp [hax, hqpa])
    simpa using this
  -- the quark line is a tadpole at `y = vtx a`
  have hpa : Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx a := by
    obtain ⟨h1, hne, hv, hc1⟩ := cons2 a hca
    rcases hS h1 hc1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hv
    · exact absurd hv.symm hya
    · exact absurd (hv.symm.trans hxx.symm) hya
  obtain ⟨sigy, hsigy, -⟩ := VertexKind.signature_card_le _ hTa.1
  have Fy := VertexKind.countP_facts _ hsigy (hwf.ct_pos _)
  have hq2 : 2 ≤ sigy.countP (fun x => x.quarkLike = true) := by
    have := FGraph.card_le_countP hwf hsigy (hpdf _) (fun x => x.quarkLike = true)
      {a, Γ.g.pair a} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hqa⟩
      · exact ⟨hpa, hqpa⟩)
    rwa [Finset.card_pair (hwf.no_external a).symm] at this
  rcases Fy.2.2 hq2 with hgy | hcard
  · exact ⟨_, _, hya.symm, gx, hgy, ⟨b, hcb, rfl⟩, ⟨a, hca, rfl⟩⟩
  -- `y` is a two-leg vertex: isolated, so it is the only vertex, against the target
  exfalso
  have hcardH : (Γ.g.halfEdgesAt (Γ.g.vtx a)).card = 2 := by
    rcases hwf.signature _ sigy hsigy with h | ⟨c, hc, -⟩
    · rw [← hcard, ← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdf _ c)
  have hsub : ({a, Γ.g.pair a} : Finset _) ⊆ Γ.g.halfEdgesAt (Γ.g.vtx a) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [FGraph.halfEdgesAt, hpa]
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [hcardH, Finset.card_pair (hwf.no_external a).symm])
  have hiso : ∀ h, Γ.g.vtx h = Γ.g.vtx a → Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx a := by
    intro h hh
    have : h ∈ ({a, Γ.g.pair a} : Finset _) := by
      rw [heq]; simp [FGraph.halfEdgesAt, hh]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hpa
    · rw [Γ.g.pair_invol]
  obtain ⟨t, ht⟩ := htgt
  exact hTa.1 (FGraph.eq_of_isolated hwf hiso t ▸ ht)

end GE

namespace GE

/-- **[R.15a.3.p3.h4c] No current-vertex UV entry with one `g_s` vertex on its loop** (the method of
[R.15c.1.h37], with the global `gPower ≤ 1` replaced by its use on the loop): in a DIS cut graph,
a `.vertex` entry of [GE.19a] `uvSubsOf R` whose loop meets at most one vertex carrying `g_s`,
with power `≤ 1`, does not exist (the loop's three lines would have only the `2 + 3 < 6` legs of
the photon vertex and that vertex). -/
theorem uvSub_kind_ne_vertex_of_loop {nf : ℕ} {Γ : CutGraph nf} (hdis : Γ.IsDIS)
    (R : MomentumRouting Γ) {e : UVSub Γ} (he : e ∈ uvSubsOf R)
    (hle : ∀ h, R.loopCoeff h e.loop ≠ 0 → (Γ.g.kind (Γ.g.vtx h)).gPower ≤ 1)
    (hone : ∀ h h', R.loopCoeff h e.loop ≠ 0 → R.loopCoeff h' e.loop ≠ 0 →
      0 < (Γ.g.kind (Γ.g.vtx h)).gPower → 0 < (Γ.g.kind (Γ.g.vtx h')).gPower →
      Γ.g.vtx h = Γ.g.vtx h') :
    e.kind ≠ .vertex := by
  classical
  intro hkv
  have hwf := hdis.wf
  -- the loop's half-edges
  obtain ⟨hnt, hside, hcard6, h0, hc0, hph0⟩ :
      (∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.g.kind (Γ.g.vtx h) ≠ .target) ∧
      (∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h))) ∧
      6 ≤ (Finset.univ.filter fun h => R.loopCoeff h e.loop ≠ 0).card ∧
      ∃ h0, R.loopCoeff h0 e.loop ≠ 0 ∧ (Γ.g.kind (Γ.g.vtx h0)).photonFlavor.isSome := by
    unfold uvSubsOf at he
    obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
    dsimp only at hu
    set L := (List.finRange Γ.g.nH).filter
      (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
    have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
      intro h
      simp [hL]
    split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
    all_goals try (simp at hkv; done)
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, beq_iff_eq]
      at h1
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.or_eq_true,
      Option.isSome_iff_exists] at h3
    obtain ⟨hlen, c, hcL, hcC⟩ := h3
    have hpc : ∀ h, R.loopCoeff h u ≠ 0 → R.loopCoeff (Γ.g.pair h) u ≠ 0 := fun h hh => by
      rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
    -- every half-edge of the loop is a line of `L` or the partner of one
    have hLor : ∀ h, R.loopCoeff h u ≠ 0 → h ∈ L ∨ Γ.g.pair h ∈ L := by
      intro h hh
      rcases lt_trichotomy h (Γ.g.pair h) with hlt | heq | hgt
      · exact Or.inl ((hmem h).mpr ⟨hlt, hh⟩)
      · exact absurd heq.symm (hwf.no_external h)
      · exact Or.inr ((hmem _).mpr ⟨by rwa [Γ.g.pair_invol], hpc h hh⟩)
    refine ⟨fun h hh => ?_, fun h hh => ?_, ?_, ?_⟩
    · rcases hLor h hh with hL' | hL'
      · exact (h1.1 h hL').1
      · have := (h1.1 _ hL').2
        rwa [Γ.g.pair_invol] at this
    · have key : ∀ h ∈ L, Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := by
        intro h hL'
        have hcut := h1.2 h hL'
        have hnt := h1.1 h hL'
        simp only [Canon.isCut, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and,
          not_not] at hcut
        exact hcut hnt
      rcases hLor h hh with hL' | hL'
      · exact key h hL'
      · have := key _ hL'
        rw [Γ.g.pair_invol] at this
        exact this.symm
    · have hnd : L.Nodup := (List.nodup_finRange _).filter _
      have hinj : Function.Injective Γ.g.pair := fun x y hxy => by
        rw [← Γ.g.pair_invol x, hxy, Γ.g.pair_invol]
      have hdisj : Disjoint L.toFinset (L.toFinset.image Γ.g.pair) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        rw [List.mem_toFinset] at hx hy
        have h1 := ((hmem _).mp hx).1
        have h2 := ((hmem _).mp hy).1
        rw [Γ.g.pair_invol] at h1
        exact absurd (h1.trans h2) (lt_irrefl _)
      calc 6 = (L.toFinset ∪ L.toFinset.image Γ.g.pair).card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
              List.toFinset_card_of_nodup hnd, hlen]
        _ ≤ _ := Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with hx | ⟨y, hy, rfl⟩
            · exact ((hmem x).mp hx).2
            · exact hpc y ((hmem y).mp hy).2)
    · have hcc := ((hmem c).mp hcL).2
      rcases hcC with ⟨f, hf⟩ | ⟨f, hf⟩
      · exact ⟨c, hcc, by rw [hf]; rfl⟩
      · exact ⟨Γ.g.pair c, hpc c hcc, by rw [hf]; rfl⟩
  set u := e.loop
  -- local facts
  have hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a := hdis.no_pdfOp
  have htgt : ∃ t, Γ.g.kind t = .target := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hcardH : ∀ v sig, (Γ.g.kind v).signature = some sig →
      (Γ.g.halfEdgesAt v).card = Multiset.card sig := by
    intro v sig hsig
    rcases hwf.signature v sig hsig with h | ⟨c, hc, -⟩
    · rw [← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdf _ c)
  have hphoton : ∀ x y, (Γ.g.kind x).photonFlavor.isSome → (Γ.g.kind y).photonFlavor.isSome →
      x ≠ y → Γ.side x ≠ Γ.side y := by
    obtain ⟨f, f', v, w, hvw, -, -, hsv, hsw, huniq⟩ := hdis.currents
    intro x y hx hy hxy
    obtain ⟨fx, hfx⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨fy, hfy⟩ := Option.isSome_iff_exists.mp hy
    rcases huniq x fx hfx with rfl | rfl <;> rcases huniq y fy hfy with rfl | rfl
    · exact absurd rfl hxy
    · rw [hsv, hsw]; decide
    · rw [hsv, hsw]; decide
    · exact absurd rfl hxy
  have cons2 : ∀ h0, R.loopCoeff h0 u ≠ 0 →
      ∃ h1, h1 ≠ h0 ∧ Γ.g.vtx h1 = Γ.g.vtx h0 ∧ R.loopCoeff h1 u ≠ 0 := by
    intro h0 hc
    by_contra hno
    push Not at hno
    have hsum := congrFun (R.cons_loop (Γ.g.vtx h0)) u
    rw [Finset.sum_apply, Finset.sum_eq_single h0, Pi.zero_apply] at hsum
    · exact hc hsum
    · intro h1 hh1 hne
      exact hno h1 hne (by simpa [FGraph.halfEdgesAt] using hh1)
    · intro hn
      simp [FGraph.halfEdgesAt] at hn
  -- a loop line at a photon vertex ends on a vertex carrying `g_s`, on the same side
  have P : ∀ h, R.loopCoeff h u ≠ 0 → (Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome →
      0 < (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).gPower := by
    intro h hh hph
    obtain ⟨h1, hne, hv, -⟩ := cons2 h hh
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ (hnt h hh)
    have F := VertexKind.gPower_facts _ hsig (hwf.ct_pos _) (hpdf _)
    have hsub : ({h, h1} : Finset _) ⊆ Γ.g.halfEdgesAt (Γ.g.vtx h) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [FGraph.halfEdgesAt, hv]
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hcardH _ _ hsig, F.2.1 hph, Finset.card_pair hne.symm])
    have hY : Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx h := by
      intro hY
      have hm : Γ.g.pair h ∈ ({h, h1} : Finset _) := by
        rw [heq]; simp [FGraph.halfEdgesAt, hY]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hwf.no_external h hm
      · obtain ⟨t, ht⟩ := htgt
        refine hnt h hh (FGraph.eq_of_isolated hwf (v := Γ.g.vtx h) (fun z hz => ?_) t ▸ ht)
        have : z ∈ ({h, h1} : Finset _) := by rw [heq]; simp [FGraph.halfEdgesAt, hz]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hY
        · rw [← hm, Γ.g.pair_invol]
    by_contra hg
    obtain ⟨sigY, hsigY, -⟩ := VertexKind.signature_card_le _
      (by have := hnt _ (by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh)
          exact this)
    have FY := VertexKind.gPower_facts _ hsigY (hwf.ct_pos _) (hpdf _)
    exact hphoton _ _ hph (FY.1 (by omega)) hY.symm (hside h hh)
  -- every half-edge of the loop sits at `C` or at `N`
  set C := Γ.g.vtx h0
  set N := Γ.g.vtx (Γ.g.pair h0)
  have hN := P h0 hc0 hph0
  have hc0' : R.loopCoeff (Γ.g.pair h0) u ≠ 0 := by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hc0
  have hCN : Γ.side N = Γ.side C := (hside h0 hc0).symm
  have hsub : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0) ⊆
      Γ.g.halfEdgesAt C ∪ Γ.g.halfEdgesAt N := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Finset.mem_union, FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hg : 0 < (Γ.g.kind (Γ.g.vtx h)).gPower
    · exact Or.inr (hone _ _ hh hc0' hg hN)
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ (hnt h hh)
    have F := VertexKind.gPower_facts _ hsig (hwf.ct_pos _) (hpdf _)
    have hph := F.1 (by omega)
    by_contra hno
    push Not at hno
    have hN' := P h hh hph
    have := hone _ _ (by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh) hc0' hN' hN
    exact hphoton _ _ hph hph0 hno.1 (by rw [hside h hh, this, hCN])
  obtain ⟨sigC, hsigC, -⟩ := VertexKind.signature_card_le _ (hnt h0 hc0)
  obtain ⟨sigN, hsigN, -⟩ := VertexKind.signature_card_le _
    (hnt _ (by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hc0))
  have FC := VertexKind.gPower_facts _ hsigC (hwf.ct_pos _) (hpdf _)
  have FN := VertexKind.gPower_facts _ hsigN (hwf.ct_pos _) (hpdf _)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hcardH _ _ hsigC, hcardH _ _ hsigN, FC.2.1 hph0] at this
  have := FN.2.2 (hle _ hc0')
  omega


end GE

/-- **[R.15a.3.p3.h4b] At `k = 2` every `g_s` vertex lies on a self-energy entry's loop:** for a DIS
cut graph of order `k = 2` and any routing `R`, every vertex carrying a power of `g_s` is the
vertex of a half-edge of the loop of any `.selfEnergy` entry of [GE.19a] `uvSubsOf R`
([R.15a.3.p3.h4a] and [R.15c.1.h27]: there are at most two such vertices). -/
theorem gVertex_on_loop_of_selfEnergy_two {nf : ℕ} {Γ : CutGraph nf}
    (hΓ : Γ ∈ disGraphs nf 2) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) (hse : e.kind = .selfEnergy) (v : Fin Γ.g.nV)
    (hv : 0 < (Γ.g.kind v).gPower) : ∃ h, R.loopCoeff h e.loop ≠ 0 ∧ Γ.g.vtx h = v := by
  classical
  have hcard := card_gPower_pos_le hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hdis, -⟩ := hΓ
  have htgt : ∃ t, Γ.g.kind t = .target := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  obtain ⟨x, y, hxy, hx, hy, hxL, hyL⟩ :=
    GE.exists_gVertex_pair_on_loop_of_selfEnergy hdis.wf htgt hdis.no_pdfOp R he hse
  by_cases hvx : v = x
  · exact hvx ▸ hxL
  by_cases hvy : v = y
  · exact hvy ▸ hyL
  exfalso
  have h3 : ({x, y, v} : Finset _) ⊆ Finset.univ.filter fun v => 0 < (Γ.g.kind v).gPower := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  have := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hvx]),
    Finset.card_pair (Ne.symm hvy)] at this
  omega


/-- **[R.15a.3.p3.h4d] At `k = 2` every `g_s` vertex lies on the loop of every UV entry:** for a DIS
cut graph of order `k = 2`, any routing `R` and any entry `e` of [GE.19a] `uvSubsOf R`, every
vertex carrying a power of `g_s` is the vertex of a half-edge of `e.loop` (self-energy:
[R.15a.3.p3.h4b]; current vertex: otherwise the loop meets at most one `g_s` vertex, of power `≤ 1`,
against [R.15a.3.p3.h4c]). This is the shared input of the `k = 2` classification (B62, h4). -/
theorem gVertex_on_loop_two {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (v : Fin Γ.g.nV)
    (hv : 0 < (Γ.g.kind v).gPower) : ∃ h, R.loopCoeff h e.loop ≠ 0 ∧ Γ.g.vtx h = v := by
  classical
  by_cases hse : e.kind = .selfEnergy
  · exact gVertex_on_loop_of_selfEnergy_two hΓ R he hse v hv
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hdis, hg⟩ := hΓ
  have hsum : ∀ s : Finset (Fin Γ.g.nV), ∑ w ∈ s, (Γ.g.kind w).gPower ≤ 2 := fun s => by
    calc ∑ w ∈ s, (Γ.g.kind w).gPower ≤ ∑ w, (Γ.g.kind w).gPower :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.zero_le _
      _ = Γ.g.gPower := rfl
      _ = 2 := hg
  by_contra hno
  push Not at hno
  have hle : ∀ h, R.loopCoeff h e.loop ≠ 0 → (Γ.g.kind (Γ.g.vtx h)).gPower ≤ 1 := by
    intro h hh
    have := hsum {Γ.g.vtx h, v}
    rw [Finset.sum_pair (hno h hh)] at this
    omega
  have hone : ∀ h h', R.loopCoeff h e.loop ≠ 0 → R.loopCoeff h' e.loop ≠ 0 →
      0 < (Γ.g.kind (Γ.g.vtx h)).gPower → 0 < (Γ.g.kind (Γ.g.vtx h')).gPower →
      Γ.g.vtx h = Γ.g.vtx h' := by
    intro h h' hh hh' hp hp'
    by_contra hne
    have := hsum {Γ.g.vtx h, Γ.g.vtx h', v}
    rw [Finset.sum_insert (by simp [hne, hno h hh]), Finset.sum_pair (hno h' hh')] at this
    omega
  have hvx := GE.uvSub_kind_ne_vertex_of_loop hdis R he hle hone
  cases h : e.kind
  · exact hvx h
  · exact hse h

/-- **[R.15a.3.p3.h4e] An entry is determined by its loop:** two entries of [GE.19a] `uvSubsOf R`
with the same loop index are equal (each loop index gives at most one entry). -/
theorem GE.uvSubsOf_eq_of_loop_eq {nf : ℕ} {Γ : CutGraph nf} (R : GE.MomentumRouting Γ)
    {e e' : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (he' : e' ∈ GE.uvSubsOf R)
    (hl : e.loop = e'.loop) : e = e' := by
  classical
  unfold GE.uvSubsOf at he he'
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
  obtain ⟨u', -, hu'⟩ := List.mem_filterMap.mp he'
  have h1 : e.loop = u := by
    have h := hu
    dsimp only at h
    split_ifs at h <;> first | (simp at h; done) | (cases Option.some.inj h; rfl)
  have h2 : e'.loop = u' := by
    have h := hu'
    dsimp only at h
    split_ifs at h <;> first | (simp at h; done) | (cases Option.some.inj h; rfl)
  have huu : u = u' := h1.symm.trans (hl.trans h2)
  subst huu
  exact Option.some.inj (hu.symm.trans hu')

/-- **[R.15a.3.p3.h4f] Closed vertex sets are everything:** in a well-formed (hence connected)
graph, a nonempty set of vertices that contains the far end of every half-edge leaving it
contains every vertex (B62, h4 (i) step (b)). -/
theorem GE.mem_of_closed {nf : ℕ} {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (W : Set (Fin Γ.g.nV)) {v : Fin Γ.g.nV} (hv : v ∈ W)
    (hcl : ∀ h, Γ.g.vtx h ∈ W → Γ.g.vtx (Γ.g.pair h) ∈ W) (w : Fin Γ.g.nV) : w ∈ W := by
  have hr := hwf.connected v w
  induction hr with
  | refl => exact hv
  | tail _ hab ih =>
    obtain ⟨h, h1, h2⟩ := hab
    exact h2 ▸ hcl h (h1 ▸ ih)

/-- **[R.15a.3.p3.h4g] A loop momentum never ends at a vertex:** if a half-edge at `v` carries
loop `u` (`loopCoeff ≠ 0`), another half-edge at `v` carries it too ([GE] `cons_loop`; B62,
h4 (i) step (a)). -/
theorem GE.MomentumRouting.exists_ne_loopCoeff_ne_zero {nf : ℕ} {Γ : CutGraph nf}
    (R : GE.MomentumRouting Γ) (u : Fin Γ.g.loops) {h : Fin Γ.g.nH}
    (hh : R.loopCoeff h u ≠ 0) :
    ∃ h', h' ≠ h ∧ Γ.g.vtx h' = Γ.g.vtx h ∧ R.loopCoeff h' u ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  have hc := congrFun (R.cons_loop (Γ.g.vtx h)) u
  rw [Finset.sum_apply, Finset.sum_eq_single h] at hc
  · exact hh hc
  · intro b hb hbh
    by_contra hb0
    exact hb0 (hno b hbh (Finset.mem_filter.mp hb).2)
  · intro hn
    exact absurd (by simp [FGraph.halfEdgesAt]) hn

/-- **[R.15a.3.p3.h4h] The coordinate half-edge separates loops:** for `u ≠ u'`, the coordinate
half-edge of loop `u` carries `u` and not `u'` ([GE] `coord_loop`; B62, h4 (i)). -/
theorem GE.MomentumRouting.coord_sep {nf : ℕ} {Γ : CutGraph nf} (R : GE.MomentumRouting Γ)
    {u u' : Fin Γ.g.loops} (hne : u ≠ u') :
    R.loopCoeff (R.coord u) u = 1 ∧ R.loopCoeff (R.coord u) u' = 0 := by
  rw [R.coord_loop u]
  exact ⟨Pi.single_eq_same _ _, Pi.single_eq_of_ne' hne _⟩

/-- **[R.15a.3.p3.h4i] Entry loops avoid the target:** every half-edge carrying the loop of an
entry of [GE.19a] `uvSubsOf R` has both ends at non-target vertices (the `atT` filter). -/
theorem GE.uvSubsOf_loop_ne_target {nf : ℕ} {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {h : Fin Γ.g.nH}
    (hh : R.loopCoeff h e.loop ≠ 0) :
    Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by
  classical
  unfold GE.uvSubsOf at he
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
  dsimp only at hu
  set L := (List.finRange Γ.g.nH).filter
    (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
  have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
    intro h
    simp [hL]
  split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
  all_goals
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, beq_iff_eq]
      at h1
    have hpc : ∀ h, R.loopCoeff h u ≠ 0 → R.loopCoeff (Γ.g.pair h) u ≠ 0 := fun h hh => by
      rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
    rcases lt_trichotomy h (Γ.g.pair h) with hlt | heq | hgt
    · exact h1.1 h ((hmem h).mpr ⟨hlt, hh⟩)
    · exact absurd heq.symm (hwf.no_external h)
    · have := h1.1 _ ((hmem _).mpr ⟨by rwa [Γ.g.pair_invol], hpc h hh⟩)
      rw [Γ.g.pair_invol] at this
      exact ⟨this.2, this.1⟩

/-- **[R.15a.3.p3.h4j] A two-legged vertex on a loop carries it on both legs:** if `v` has
exactly two half-edges and one of them carries loop `u`, every half-edge at `v` carries `u`
([R.15a.3.p3.h4g]; used for the current vertices in B62, h4 (i)). -/
theorem GE.MomentumRouting.loopCoeff_ne_zero_of_card_two {nf : ℕ} {Γ : CutGraph nf}
    (R : GE.MomentumRouting Γ) (u : Fin Γ.g.loops) {h : Fin Γ.g.nH}
    (hh : R.loopCoeff h u ≠ 0) (h2 : (Γ.g.halfEdgesAt (Γ.g.vtx h)).card = 2)
    {k : Fin Γ.g.nH} (hk : Γ.g.vtx k = Γ.g.vtx h) : R.loopCoeff k u ≠ 0 := by
  classical
  obtain ⟨h', hne, hv', hh'⟩ := R.exists_ne_loopCoeff_ne_zero u hh
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
  have hmem : ∀ j, Γ.g.vtx j = Γ.g.vtx h → j = x ∨ j = y := fun j hj => by
    have : j ∈ Γ.g.halfEdgesAt (Γ.g.vtx h) := by simp [FGraph.halfEdgesAt, hj]
    rw [hs] at this
    simpa using this
  rcases hmem k hk with rfl | rfl <;> rcases hmem h rfl with rfl | rfl <;>
    rcases hmem h' hv' with rfl | rfl <;> first | assumption | exact absurd rfl hne

/-- **[R.15a.3.p3.h4k] Pair-closed half-edge sets are even:** in a well-formed graph a set of
half-edges closed under `pair` has even cardinality (the parity input of B62, h4 (i)). -/
theorem GE.even_card_of_pair_closed {nf : ℕ} {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (S : Finset (Fin Γ.g.nH)) (hS : ∀ h ∈ S, Γ.g.pair h ∈ S) : Even S.card := by
  classical
  set A := S.filter fun h => h < Γ.g.pair h with hA
  have hB : S.filter (fun h => ¬ h < Γ.g.pair h) = A.image Γ.g.pair := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_image, hA]
    constructor
    · rintro ⟨hS', hlt⟩
      refine ⟨Γ.g.pair h, ⟨hS h hS', ?_⟩, Γ.g.pair_invol h⟩
      rw [Γ.g.pair_invol]
      exact lt_of_le_of_ne (not_lt.mp hlt) (hwf.no_external h)
    · rintro ⟨k, ⟨hk, hlt⟩, rfl⟩
      exact ⟨hS k hk, by rw [Γ.g.pair_invol]; exact not_lt.mpr hlt.le⟩
  have hinj : Set.InjOn Γ.g.pair A := fun x _ y _ hxy => by
    simpa [Γ.g.pair_invol] using congrArg Γ.g.pair hxy
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun h => h < Γ.g.pair h), hB,
    Finset.card_image_of_injOn hinj]
  exact ⟨_, rfl⟩

/-- **[R.15a.3.p3.h4l] A covered, target-free half-edge set is empty:** in a DIS graph, a
nonempty, `pair`-closed set `U` of half-edges that avoids the target and contains every
half-edge at each vertex it touches cannot exist (connectivity; B62, h4 (i) step (b)). -/
theorem GE.false_of_closed_cover {nf : ℕ} {Γ : CutGraph nf} (hdis : Γ.IsDIS)
    (U : Fin Γ.g.nH → Prop) (hU : ∀ h, U h → U (Γ.g.pair h))
    (hUt : ∀ h, U h → Γ.g.kind (Γ.g.vtx h) ≠ .target) (h0 : ∃ h, U h)
    (hcov : ∀ h k, U h → Γ.g.vtx k = Γ.g.vtx h → U k) : False := by
  classical
  obtain ⟨h0, hh0⟩ := h0
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
  have htk : Γ.g.kind t = .target := (Finset.mem_filter.mp ht).2
  have hW := GE.mem_of_closed hdis.wf {v | ∃ h, Γ.g.vtx h = v ∧ U h}
    (v := Γ.g.vtx h0) ⟨h0, rfl, hh0⟩ (fun h ⟨k, hk, hUk⟩ => ⟨_, rfl, hU h (hcov k h hUk hk.symm)⟩) t
  obtain ⟨h, rfl, hUh⟩ := hW
  exact hUt h hUh htk

/-- **[R.15a.3.p3.h4m] Two entries leave a half-edge uncovered at a vertex of valence `≠ 2`:**
for any two entries (possibly equal) of [GE.19a] `uvSubsOf R` of a DIS graph, some vertex
`v` with `≠ 2` half-edges has a half-edge carrying `u` or `u'` and a half-edge carrying neither
([R.15a.3.p3.h4i], [h4j], [h4l]). This reduces B62 h4 (i) to the `g_s` vertices of valence `≥ 3`. -/
theorem GE.exists_uncovered_of_two_entries {nf : ℕ} {Γ : CutGraph nf} (hdis : Γ.IsDIS)
    (R : GE.MomentumRouting Γ) {e e' : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R)
    (he' : e' ∈ GE.uvSubsOf R) :
    ∃ h k, (R.loopCoeff h e.loop ≠ 0 ∨ R.loopCoeff h e'.loop ≠ 0) ∧ Γ.g.vtx k = Γ.g.vtx h ∧
      ¬ (R.loopCoeff k e.loop ≠ 0 ∨ R.loopCoeff k e'.loop ≠ 0) ∧
      (Γ.g.halfEdgesAt (Γ.g.vtx h)).card ≠ 2 := by
  classical
  by_contra hno
  push Not at hno
  have hpc : ∀ u h, R.loopCoeff h u ≠ 0 → R.loopCoeff (Γ.g.pair h) u ≠ 0 := fun u h hh => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  refine GE.false_of_closed_cover hdis
    (fun h => R.loopCoeff h e.loop ≠ 0 ∨ R.loopCoeff h e'.loop ≠ 0)
    (fun h hh => hh.imp (hpc _ h) (hpc _ h)) (fun h hh => ?_) ⟨R.coord e.loop, Or.inl ?_⟩
    (fun h k hh hk => ?_)
  · rcases hh with hh | hh
    · exact (GE.uvSubsOf_loop_ne_target hdis.wf R he hh).1
    · exact (GE.uvSubsOf_loop_ne_target hdis.wf R he' hh).1
  · rw [R.coord_loop]; simp
  · by_cases h2 : (Γ.g.halfEdgesAt (Γ.g.vtx h)).card = 2
    · rcases hh with hh | hh
      · exact Or.inl (R.loopCoeff_ne_zero_of_card_two _ hh h2 hk)
      · exact Or.inr (R.loopCoeff_ne_zero_of_card_two _ hh h2 hk)
    · by_contra hk'
      push Not at hk'
      exact h2 (hno h k hh hk hk')

/-- **[R.15a.3.p3.h4n] Valence bound by the `g_s` power:** in a well-formed graph a non-target
vertex has at most `gPower + 2` half-edges ([G.7], [G.8]: the three-leg vertices carry at least
`g_s`, the four-leg ones at least `g_s²`; B62, h4 (i) kind split). -/
theorem GE.card_halfEdgesAt_le_gPower_add_two {nf : ℕ} {G : FGraph nf} (hG : G.WellFormed)
    (v : Fin G.nV) (hv : G.kind v ≠ .target) :
    (G.halfEdgesAt v).card ≤ (G.kind v).gPower + 2 := by
  obtain ⟨sig, hsig, -⟩ := (G.kind v).signature_card_le hv
  rcases hG.signature v sig hsig with h | ⟨a, -, h⟩
  · have := congrArg Multiset.card h
    simp only [Multiset.card_map] at this
    rw [Finset.card_def, this]
    generalize G.kind v = k at hsig ⊢
    cases k with
    | pdfOp a =>
      cases a <;> simp [VertexKind.signature] at hsig <;> subst hsig <;> simp [VertexKind.gPower]
    | _ =>
      simp [VertexKind.signature] at hsig <;> subst hsig <;> simp [VertexKind.gPower]
  · have := congrArg Multiset.card h
    simp only [Multiset.card_map] at this
    rw [Finset.card_def, this]
    simp

/-- **[R.15a.3.p3.h4q] At `k = 2` two loops of entries meet each vertex of valence `≠ 2` in exactly
two half-edges** (B62, h4 (i)/(ii)): for a DIS cut graph of order `k = 2`, any routing `R` and
entries `e, e'` (possibly equal) of [GE.19a] `uvSubsOf R`, a vertex `v` of valence `≠ 2` with a
half-edge carrying `e.loop` or `e'.loop` has exactly two such half-edges. Proof: every touched vertex
has `≥ 2` of them ([R.15a.3.p3.h4g]); their total is even ([R.15a.3.p3.h4k], two-leg vertices give
`2`); the valence bound [R.15a.3.p3.h4n], `gPower = 2` and the uncovered vertex of
[R.15a.3.p3.h4m] leave no room for a third. With `e = e'` this says the entry's loop passes each
`g_s` vertex on two legs (h4 (ii)). -/
theorem GE.card_loopLegs_eq_two {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (R : GE.MomentumRouting Γ) {e e' : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R)
    (he' : e' ∈ GE.uvSubsOf R) (v : Fin Γ.g.nV)
    (hv : ∃ h, Γ.g.vtx h = v ∧ (R.loopCoeff h e.loop ≠ 0 ∨ R.loopCoeff h e'.loop ≠ 0))
    (h2 : (Γ.g.halfEdgesAt v).card ≠ 2) :
    ((Γ.g.halfEdgesAt v).filter
      fun x => R.loopCoeff x e.loop ≠ 0 ∨ R.loopCoeff x e'.loop ≠ 0).card = 2 := by
  classical
  have hΓ' := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨hdis, hg⟩ := hΓ'
  obtain ⟨U, hU⟩ : ∃ U : Fin Γ.g.nH → Prop,
      ∀ h, U h ↔ (R.loopCoeff h e.loop ≠ 0 ∨ R.loopCoeff h e'.loop ≠ 0) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin Γ.g.nV → ℕ, ∀ v, n v = ((Γ.g.halfEdgesAt v).filter U).card :=
    ⟨_, fun _ => rfl⟩
  have hmemF : ∀ v x, x ∈ (Γ.g.halfEdgesAt v).filter U ↔ Γ.g.vtx x = v ∧ U x := by
    intro v x
    simp [FGraph.halfEdgesAt]
  have hpc : ∀ w h, R.loopCoeff h w ≠ 0 → R.loopCoeff (Γ.g.pair h) w ≠ 0 := fun w h hh => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  -- every vertex touched by `U` has at least two `U`-legs
  have hn2 : ∀ h, U h → 2 ≤ n (Γ.g.vtx h) := by
    intro h hh
    have key : ∀ w, R.loopCoeff h w ≠ 0 → (∀ x, R.loopCoeff x w ≠ 0 → U x) →
        2 ≤ n (Γ.g.vtx h) := by
      intro w hw hwU
      obtain ⟨h', hne', hv', hh'⟩ := R.exists_ne_loopCoeff_ne_zero w hw
      have hsub : ({h, h'} : Finset _) ⊆ (Γ.g.halfEdgesAt (Γ.g.vtx h)).filter U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [hmemF]
        rcases hx with rfl | rfl
        · exact ⟨rfl, hwU _ hw⟩
        · exact ⟨hv', hwU _ hh'⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne'.symm, ← hn] at this
    rcases (hU h).mp hh with hh | hh
    · exact key _ hh fun x hx => (hU x).mpr (Or.inl hx)
    · exact key _ hh fun x hx => (hU x).mpr (Or.inr hx)
  have hnle : ∀ v, n v ≤ (Γ.g.halfEdgesAt v).card := fun v => by
    rw [hn]; exact Finset.card_filter_le _ _
  have hex : ∀ v, 0 < n v → ∃ x, Γ.g.vtx x = v ∧ U x := fun v hv => by
    rw [hn] at hv
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hv
    exact ⟨x, (hmemF v x).mp hx⟩
  have hpos : ∀ v, 0 < n v → 2 ≤ n v := fun v hv => by
    obtain ⟨x, rfl, hxU⟩ := hex v hv
    exact hn2 x hxU
  have hnt : ∀ v, 0 < n v → Γ.g.kind v ≠ .target := fun v hv => by
    obtain ⟨x, rfl, hxU⟩ := hex v hv
    rcases (hU x).mp hxU with hx | hx
    · exact (GE.uvSubsOf_loop_ne_target hdis.wf R he hx).1
    · exact (GE.uvSubsOf_loop_ne_target hdis.wf R he' hx).1
  -- parity of the number of `U`-legs
  have heven : Even (∑ v, n v) := by
    have h1 := GE.even_card_of_pair_closed hdis.wf (Finset.univ.filter U) (fun h hh => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU] at hh ⊢
      exact hh.imp (hpc _ h) (hpc _ h))
    rw [Finset.card_eq_sum_card_fiberwise (f := Γ.g.vtx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)] at h1
    have hfib : ∀ v, n v = ((Finset.univ.filter U).filter fun h => Γ.g.vtx h = v).card := by
      intro v
      rw [hn]
      congr 1
      ext x
      simp [FGraph.halfEdgesAt, and_comm]
    rwa [show (∑ v, n v) = ∑ v, ((Finset.univ.filter U).filter fun h => Γ.g.vtx h = v).card
      from Finset.sum_congr rfl fun v _ => hfib v]
  obtain ⟨V3, hV3⟩ : ∃ V3 : Finset (Fin Γ.g.nV),
      V3 = Finset.univ.filter fun v => 0 < n v ∧ (Γ.g.halfEdgesAt v).card ≠ 2 := ⟨_, rfl⟩
  have hmemV : ∀ v, v ∈ V3 ↔ 0 < n v ∧ (Γ.g.halfEdgesAt v).card ≠ 2 := fun v => by
    simp [hV3]
  have hV3even : Even (∑ v ∈ V3, n v) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v => 0 < n v ∧ (Γ.g.halfEdgesAt v).card ≠ 2), ← hV3] at heven
    have h2 : Even (∑ v ∈ Finset.univ.filter
        (fun v => ¬ (0 < n v ∧ (Γ.g.halfEdgesAt v).card ≠ 2)), n v) :=
      Finset.even_sum _ fun v hv => by
        have hv' := (Finset.mem_filter.mp hv).2
        by_cases h0 : n v = 0
        · rw [h0]; exact ⟨0, rfl⟩
        · have hc : (Γ.g.halfEdgesAt v).card = 2 := by
            by_contra hc; exact hv' ⟨Nat.pos_of_ne_zero h0, hc⟩
          have := hnle v
          have := hpos v (Nat.pos_of_ne_zero h0)
          exact ⟨1, by omega⟩
    exact (Nat.even_add.mp heven).mpr h2
  -- counting: exactly two `U`-legs at every vertex of `V3`
  obtain ⟨h0, k0, hh0, hk0, hnk0, hc0⟩ := GE.exists_uncovered_of_two_entries hdis R he he'
  have hv0 : Γ.g.vtx h0 ∈ V3 := (hmemV _).mpr
    ⟨by have := hn2 h0 ((hU h0).mpr hh0); omega, hc0⟩
  have hlt : ∑ v ∈ V3, n v < ∑ v ∈ V3, (Γ.g.halfEdgesAt v).card := by
    refine Finset.sum_lt_sum (fun v _ => hnle v) ⟨_, hv0, ?_⟩
    rw [hn]
    apply Finset.card_lt_card
    rw [Finset.filter_ssubset]
    exact ⟨k0, by simp [FGraph.halfEdgesAt, hk0], fun hu => hnk0 ((hU k0).mp hu)⟩
  have hval : ∑ v ∈ V3, (Γ.g.halfEdgesAt v).card ≤ ∑ v ∈ V3, ((Γ.g.kind v).gPower + 2) :=
    Finset.sum_le_sum fun v hv =>
      GE.card_halfEdgesAt_le_gPower_add_two hdis.wf v (hnt v ((hmemV v).mp hv).1)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hval
  have hgs : ∑ v ∈ V3, (Γ.g.kind v).gPower ≤ 2 := by
    calc ∑ v ∈ V3, (Γ.g.kind v).gPower ≤ ∑ v, (Γ.g.kind v).gPower :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.zero_le _
      _ = Γ.g.gPower := rfl
      _ = 2 := hg
  have hge : ∑ v ∈ V3, (fun _ => 2) v ≤ ∑ v ∈ V3, n v :=
    Finset.sum_le_sum fun v hv => hpos v ((hmemV v).mp hv).1
  have heq : ∑ v ∈ V3, (fun _ => 2) v = ∑ v ∈ V3, n v := by
    simp only [Finset.sum_const, smul_eq_mul] at hge ⊢
    obtain ⟨m, hm⟩ := hV3even
    omega
  have hn2' : ∀ v ∈ V3, n v = 2 := fun v hv =>
    ((Finset.sum_eq_sum_iff_of_le fun v hv => hpos v ((hmemV v).mp hv).1).mp heq v hv).symm
  obtain ⟨h, rfl, hh⟩ := hv
  have := hn2' _ ((hmemV _).mpr ⟨by have := hn2 h ((hU h).mpr hh); omega, h2⟩)
  rwa [hn, Finset.filter_congr (fun x _ => hU x)] at this

/-- **[R.15a.3.p3.h4o] At `k = 2` all UV entries share one loop** (B62, h4 (i)): for a DIS cut
graph of order `k = 2`, any routing `R` and entries `e, e'` of [GE.19a] `uvSubsOf R`,
`e.loop = e'.loop`. Proof: with `U` the half-edges carrying `e.loop` or `e'.loop`, every vertex
touched by `U` has `≥ 2` `U`-legs ([R.15a.3.p3.h4g]); parity ([R.15a.3.p3.h4k]), the valence bound
[R.15a.3.p3.h4n], `gPower = 2` and the uncovered vertex of [R.15a.3.p3.h4m] force exactly two
`U`-legs at every vertex of valence `≠ 2`. Then the half-edges carrying `e.loop` but not `e'.loop`
form a closed cover ([R.15a.3.p3.h4j] at two-leg vertices; at the others both loops would need
a third `U`-leg by [R.15a.3.p3.h4d]), which [R.15a.3.p3.h4l] excludes; it is nonempty when
`e.loop ≠ e'.loop` ([R.15a.3.p3.h4h]). -/
theorem GE.uvSubsOf_loop_eq_two {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (R : GE.MomentumRouting Γ) {e e' : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R)
    (he' : e' ∈ GE.uvSubsOf R) : e.loop = e'.loop := by
  classical
  have hΓ' := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨hdis, hg⟩ := hΓ'
  by_contra hne
  obtain ⟨U, hU⟩ : ∃ U : Fin Γ.g.nH → Prop,
      ∀ h, U h ↔ (R.loopCoeff h e.loop ≠ 0 ∨ R.loopCoeff h e'.loop ≠ 0) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin Γ.g.nV → ℕ, ∀ v, n v = ((Γ.g.halfEdgesAt v).filter U).card :=
    ⟨_, fun _ => rfl⟩
  have hmemF : ∀ v x, x ∈ (Γ.g.halfEdgesAt v).filter U ↔ Γ.g.vtx x = v ∧ U x := by
    intro v x
    simp [FGraph.halfEdgesAt]
  have hpc : ∀ w h, R.loopCoeff h w ≠ 0 → R.loopCoeff (Γ.g.pair h) w ≠ 0 := fun w h hh => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  -- every vertex touched by `U` has at least two `U`-legs
  have hn2 : ∀ h, U h → 2 ≤ n (Γ.g.vtx h) := by
    intro h hh
    have key : ∀ w, R.loopCoeff h w ≠ 0 → (∀ x, R.loopCoeff x w ≠ 0 → U x) →
        2 ≤ n (Γ.g.vtx h) := by
      intro w hw hwU
      obtain ⟨h', hne', hv', hh'⟩ := R.exists_ne_loopCoeff_ne_zero w hw
      have hsub : ({h, h'} : Finset _) ⊆ (Γ.g.halfEdgesAt (Γ.g.vtx h)).filter U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [hmemF]
        rcases hx with rfl | rfl
        · exact ⟨rfl, hwU _ hw⟩
        · exact ⟨hv', hwU _ hh'⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne'.symm, ← hn] at this
    rcases (hU h).mp hh with hh | hh
    · exact key _ hh fun x hx => (hU x).mpr (Or.inl hx)
    · exact key _ hh fun x hx => (hU x).mpr (Or.inr hx)
  have hnle : ∀ v, n v ≤ (Γ.g.halfEdgesAt v).card := fun v => by
    rw [hn]; exact Finset.card_filter_le _ _
  have hex : ∀ v, 0 < n v → ∃ x, Γ.g.vtx x = v ∧ U x := fun v hv => by
    rw [hn] at hv
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hv
    exact ⟨x, (hmemF v x).mp hx⟩
  have hpos : ∀ v, 0 < n v → 2 ≤ n v := fun v hv => by
    obtain ⟨x, rfl, hxU⟩ := hex v hv
    exact hn2 x hxU
  have hnt : ∀ v, 0 < n v → Γ.g.kind v ≠ .target := fun v hv => by
    obtain ⟨x, rfl, hxU⟩ := hex v hv
    rcases (hU x).mp hxU with hx | hx
    · exact (GE.uvSubsOf_loop_ne_target hdis.wf R he hx).1
    · exact (GE.uvSubsOf_loop_ne_target hdis.wf R he' hx).1
  -- the half-edges carrying `e.loop` but not `e'.loop` form a closed cover
  have hsep := R.coord_sep hne
  refine GE.false_of_closed_cover hdis
    (fun h => R.loopCoeff h e.loop ≠ 0 ∧ R.loopCoeff h e'.loop = 0)
    (fun h hh => ⟨hpc _ h hh.1, by rw [R.pair_loop, Pi.neg_apply, hh.2, neg_zero]⟩)
    (fun h hh => (GE.uvSubsOf_loop_ne_target hdis.wf R he hh.1).1)
    ⟨R.coord e.loop, by rw [hsep.1, hsep.2]; exact ⟨one_ne_zero, rfl⟩⟩ ?_
  intro h k hh hk
  by_cases h2 : (Γ.g.halfEdgesAt (Γ.g.vtx h)).card = 2
  · refine ⟨R.loopCoeff_ne_zero_of_card_two _ hh.1 h2 hk, ?_⟩
    by_contra hk'
    exact R.loopCoeff_ne_zero_of_card_two _ hk' (by rw [hk]; exact h2) hk.symm hh.2
  · exfalso
    have hUh : U h := (hU h).mpr (Or.inl hh.1)
    have hnv : n (Γ.g.vtx h) = 2 := by
      rw [hn, Finset.filter_congr (fun x _ => hU x)]
      exact GE.card_loopLegs_eq_two hΓ R he he' _ ⟨h, rfl, Or.inl hh.1⟩ h2
    have hgp : 0 < (Γ.g.kind (Γ.g.vtx h)).gPower := by
      have := GE.card_halfEdgesAt_le_gPower_add_two hdis.wf (Γ.g.vtx h) (hnt (Γ.g.vtx h) (by omega))
      have := hnle (Γ.g.vtx h)
      omega
    obtain ⟨x, hx, hxv⟩ := gVertex_on_loop_two hΓ R he' _ hgp
    obtain ⟨x', hxx', hx'v, hx'⟩ := R.exists_ne_loopCoeff_ne_zero _ hx
    have hsub : ({h, x, x'} : Finset _) ⊆ (Γ.g.halfEdgesAt (Γ.g.vtx h)).filter U := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [hmemF]
      rcases hy with rfl | rfl | rfl
      · exact ⟨rfl, hUh⟩
      · exact ⟨hxv, (hU _).mpr (Or.inr hx)⟩
      · exact ⟨hx'v.trans hxv, (hU _).mpr (Or.inr hx')⟩
    have hcard := Finset.card_le_card hsub
    rw [← hn, hnv, Finset.card_insert_of_notMem, Finset.card_pair hxx'.symm] at hcard
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => by subst e; exact hx hh.2, fun e => by subst e; exact hx' hh.2⟩

/-- **[R.15a.3.p3.h4p] At `k = 2` there is at most one UV entry** (B62, h4 (i)): for a DIS cut
graph of order `k = 2` and any routing `R`, two entries of [GE.19a] `uvSubsOf R` are equal
([R.15a.3.p3.h4o], [R.15a.3.p3.h4e]). -/
theorem GE.uvSubsOf_eq_two {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (R : GE.MomentumRouting Γ) {e e' : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R)
    (he' : e' ∈ GE.uvSubsOf R) : e = e' :=
  GE.uvSubsOf_eq_of_loop_eq R he he' (GE.uvSubsOf_loop_eq_two hΓ R he he')

/-- **[R.15a.3.p3.h5c] [R.15a.3.h13] for a finite separable `ε`-dependence of `A_ε`:** if, for
almost every outer point `z = (b, l⁺)` and every `ε` in a fixed disc `‖ε‖ < r`, the UV coefficient
[G.35s.d6] of the [GE.E30a] input is `A_ε(z) = Σ_j f_j(ε) c_j(z)` with each `f_j` complex
differentiable at `0` and each `c_j` integrable, then the dim-reg value [R.15a.d1a] of the UV
subtraction is the pole `P(ε)/ε · ∫ A₀` of [R.15a.3.h10] up to `o(1)`. All hypotheses of
[R.15a.3.h13] are discharged, with `g = Σ_j ‖c_j‖`. The affine case of B62 is `f = (1, ε)`; the
general form also covers the rational `ε`-factors of the photon projector [GE.E24] (`1/(d − 2)`,
`(d − 1)/(d − 2)`), which multiply the chain's coefficient. -/
theorem uvSubValueD_sub_pole_tendsto_of_sum {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n : ℕ} (f : Fin n → ℂ → ℂ)
    (c : Fin n → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ) (hf : ∀ j, DifferentiableAt ℂ (f j) 0)
    (hc : ∀ j, Integrable (c j) ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume)) {r : ℝ} (hr : 0 < r)
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume), ∀ ε : ℂ, ‖ε‖ < r →
      uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) = ∑ j, f j ε * c j z) :
    Tendsto (fun ε => uvSubValueD radialDimReg t u ε -
        (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) * ((t.kin.μ : ℂ) ^ 2) ^ (-ε) *
          (Real.pi : ℂ) * Complex.Gamma (1 + ε) / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0) ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume))
      (𝓝[≠] 0) (𝓝 0) := by
  set A : ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ → ℂ :=
    fun z ε => uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) with hAdef
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr
  have hev : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume), A z =ᶠ[𝓝 0] fun ε => ∑ j, f j ε * c j z := by
    filter_upwards [hA] with z hz
    filter_upwards [hball] with ε hε
    exact hz ε (by simpa using hε)
  have hder : ∀ z, HasDerivAt (fun ε => ∑ j, f j ε * c j z) (∑ j, deriv (f j) 0 * c j z) 0 :=
    fun z => HasDerivAt.fun_sum fun j _ => ((hf j).hasDerivAt).mul_const (c j z)
  have hC : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume), uvCompensator (GE.uvBarInput t u (GE.withHard u z.1 z.2 0)) =
      ∑ j, deriv (f j) 0 * c j z := by
    filter_upwards [hev] with z hz
    exact ((hder z).congr_of_eventuallyEq hz).deriv
  have hint_sum : ∀ a : Fin n → ℂ, Integrable (fun z => ∑ j, a j * c j z) ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume) :=
    fun a => integrable_finsetSum _ fun j _ => (hc j).const_mul (a j)
  have hAe : ∀ ε : ℂ, ‖ε‖ < r → (fun z => A z ε) =ᵐ[((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod volume)] fun z => ∑ j, f j ε * c j z := by
    intro ε hε
    filter_upwards [hA] with z hz
    exact hz ε hε
  have hslope : ∀ j, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖(f j ε - f j 0) / ε - deriv (f j) 0‖ < 1 := by
    intro j
    have h := (hasDerivAt_iff_tendsto_slope.mp (hf j).hasDerivAt).sub_const (deriv (f j) 0)
    rw [sub_self] at h
    have h2 := h.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))
    filter_upwards [h2] with ε hε
    simpa [slope_def_field] using hε
  refine uvSubValueD_sub_pole_tendsto t u hμ (fun z => ∑ j, ‖c j z‖) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hint_sum fun j => f j 0).congr (hAe 0 (by simpa using hr)).symm
  · filter_upwards [nhdsWithin_le_nhds hball] with ε hε
    exact (hint_sum fun j => f j ε).aestronglyMeasurable.congr
      (hAe ε (by simpa using hε)).symm
  · exact (hint_sum fun j => deriv (f j) 0).aestronglyMeasurable.congr
      (by filter_upwards [hC] with z hz; exact hz.symm)
  · filter_upwards [hev] with z hz
    exact ((hder z).congr_of_eventuallyEq hz).differentiableAt
  · exact integrable_finsetSum _ fun j _ => (hc j).norm
  · filter_upwards [nhdsWithin_le_nhds hball, (Filter.eventually_all.mpr hslope)] with ε hε hsl
    filter_upwards [hA, hC] with z hz hzC
    rw [hz ε (by simpa using hε), hz 0 (by simpa using hr), hzC]
    have key : (∑ j, f j ε * c j z - ∑ j, f j 0 * c j z) / ε - ∑ j, deriv (f j) 0 * c j z =
        ∑ j, ((f j ε - f j 0) / ε - deriv (f j) 0) * c j z := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [key]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hsl j).le

end DISFact
