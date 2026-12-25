import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The `η → 0⁺` limit taken at `Re ε < 0` and continued to a ball around `ε = 0`

B102, option (E) (project lead 2026-12-22); design in `NOTES/design-dimreg-limit.md`, section 1.
For a family `v η ε` whose limit `η → 0⁺` exists only for `Re ε < 0`, the value near `ε = 0` is the
meromorphic function on a ball around `0` that equals the limit on the left half of the ball. The
identity theorem on the ball and the normal form make the value independent of the choice.
-/

namespace DISFact

open Complex Filter Set Topology

namespace DR

/-- **[P0.d40]** `G` continues the `η → 0⁺` limit of `v` to the ball of radius `r` around `0`: it is
meromorphic there, in normal form, and equals the limit at every point with `Re z < 0`. -/
def IsLimCont (v : ℝ → ℂ → ℂ) (G : ℂ → ℂ) (r : ℝ) : Prop :=
  MeromorphicNFOn G (Metric.ball 0 r) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 → Tendsto (fun η => v η z) (𝓝[>] (0 : ℝ)) (𝓝 (G z))

/-- **[P0.d41] The continued limit** (B102 (E), project lead 2026-12-22): at `ε`, the value of any
continuation [P0.d40] on a ball that contains `ε`, and `0` if there is none. At `ε = 0` it is the
normal-form value: the limit `ε → 0` if the continuation is regular there, `0` at a pole. -/
noncomputable def limCont (v : ℝ → ℂ → ℂ) (ε : ℂ) : ℂ :=
  open Classical in
  if h : ∃ p : (ℂ → ℂ) × ℝ, ‖ε‖ < p.2 ∧ IsLimCont v p.1 p.2 then h.choose.1 ε else 0

/-- **[P0.d40a] Uniqueness:** two continuations agree at every point of both balls. -/
theorem IsLimCont.eq {v : ℝ → ℂ → ℂ} {G G' : ℂ → ℂ} {r r' : ℝ} (h : IsLimCont v G r)
    (h' : IsLimCont v G' r') {ε : ℂ} (hε : ‖ε‖ < r) (hε' : ‖ε‖ < r') : G ε = G' ε := by
  obtain ⟨s, hs⟩ : ∃ s, s = min r r' := ⟨_, rfl⟩
  have hεs : ε ∈ Metric.ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, hs]; exact lt_min hε hε'
  have hs0 : 0 < s := by
    rw [mem_ball_zero_iff] at hεs; exact (norm_nonneg ε).trans_lt hεs
  have hsub : Metric.ball (0 : ℂ) s ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (hs ▸ min_le_left _ _)
  have hsub' : Metric.ball (0 : ℂ) s ⊆ Metric.ball 0 r' :=
    Metric.ball_subset_ball (hs ▸ min_le_right _ _)
  have hG : MeromorphicOn G (Metric.ball 0 s) := fun z hz => (h.1 (hsub hz)).meromorphicAt
  have hG' : MeromorphicOn G' (Metric.ball 0 s) := fun z hz => (h'.1 (hsub' hz)).meromorphicAt
  have hd : MeromorphicOn (G - G') (Metric.ball 0 s) := hG.sub hG'
  have hx : (((-(s / 2) : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hs0)]
    exact half_lt_self hs0
  have htop : meromorphicOrderAt (G - G') (((-(s / 2) : ℝ)) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have h1 : ∀ᶠ z in 𝓝 (((-(s / 2) : ℝ)) : ℂ), z ∈ Metric.ball (0 : ℂ) s :=
      Metric.isOpen_ball.mem_nhds hx
    have h2 : ∀ᶠ z in 𝓝 (((-(s / 2) : ℝ)) : ℂ), z.re < 0 :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by
        change (((-(s / 2) : ℝ)) : ℂ).re < 0
        rw [Complex.ofReal_re]; linarith)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [h1, h2] with z hz hr
    rw [Pi.sub_apply, tendsto_nhds_unique (h.2 z (hsub hz) hr) (h'.2 z (hsub' hz) hr), sub_self]
  have hall := hd.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (0 : ℂ) s).isPreconnected hx hεs htop
  rw [meromorphicOrderAt_eq_top_iff] at hall
  have he : G =ᶠ[𝓝[≠] ε] G' := by
    filter_upwards [hall] with z hz
    simpa [sub_eq_zero] using hz
  exact (((h.1 (hsub hεs)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (h'.1 (hsub' hεs))).1
    he).eq_of_nhds

/-- **[P0.d41a]** The continued limit is the value of any continuation [P0.d40]. -/
theorem limCont_eq {v : ℝ → ℂ → ℂ} {G : ℂ → ℂ} {r : ℝ} (h : IsLimCont v G r) {ε : ℂ}
    (hε : ‖ε‖ < r) : limCont v ε = G ε := by
  have hex : ∃ p : (ℂ → ℂ) × ℝ, ‖ε‖ < p.2 ∧ IsLimCont v p.1 p.2 := ⟨(G, r), hε, h⟩
  unfold limCont
  rw [dif_pos hex]
  exact hex.choose_spec.2.eq h hex.choose_spec.1 hε

/-- **[P0.d40b] Existence:** a function that is meromorphic at `0` and equals the limit for `Re ε < 0`
near `0` gives, in normal form at `0`, a continuation on some ball. -/
theorem exists_isLimCont {v : ℝ → ℂ → ℂ} {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (hv : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0,
      Tendsto (fun η => v η z) (𝓝[>] (0 : ℝ)) (𝓝 (G z))) :
    ∃ r > 0, IsLimCont v (toMeromorphicNFAt G 0) r := by
  have hNF : MeromorphicNFAt (toMeromorphicNFAt G 0) 0 := meromorphicNFAt_toMeromorphicNFAt
  have ha := eventually_nhdsWithin_iff.1 hNF.meromorphicAt.eventually_analyticAt
  have he := eventually_nhdsWithin_iff.1 hG.eq_nhdsNE_toMeromorphicNFAt
  have hv' := eventually_nhdsWithin_iff.1 hv
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((ha.and he).and hv')
  refine ⟨r, hr, fun z hz => ?_, fun z hz hre => ?_⟩
  · by_cases h0 : z = 0
    · rw [h0]; exact hNF
    · exact ((hb z hz).1.1 h0).meromorphicNFAt
  · have h0 : z ≠ 0 := by rintro rfl; simp at hre
    rw [← (hb z hz).1.2 h0]
    exact (hb z hz).2 hre

/-- **[P0.d42] The practical lemma:** if `G` is meromorphic at `0` and the `η → 0⁺` limit of `v` is `G`
for `Re ε < 0` near `0`, the continued limit [P0.d41] is `G` on a punctured neighbourhood of `0`. -/
theorem limCont_eventuallyEq {v : ℝ → ℂ → ℂ} {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (hv : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0,
      Tendsto (fun η => v η z) (𝓝[>] (0 : ℝ)) (𝓝 (G z))) :
    limCont v =ᶠ[𝓝[≠] 0] G := by
  obtain ⟨r, hr, h⟩ := exists_isLimCont hG hv
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)
  filter_upwards [hb, hG.eq_nhdsNE_toMeromorphicNFAt] with z hz he
  rw [limCont_eq h (mem_ball_zero_iff.1 hz), ← he]

/-- **[P0.d42a] Nothing changes where the limit exists on both sides:** if the limit exists on a
punctured neighbourhood of `0` and is meromorphic at `0`, the continued limit is the limit there. -/
theorem limCont_eventuallyEq_limUnder {v : ℝ → ℂ → ℂ} {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (hv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Tendsto (fun η => v η z) (𝓝[>] (0 : ℝ)) (𝓝 (G z))) :
    limCont v =ᶠ[𝓝[≠] 0] fun ε => limUnder (𝓝[>] (0 : ℝ)) fun η => v η ε := by
  have hsub : {z : ℂ | z.re < 0} ⊆ {(0 : ℂ)}ᶜ := by
    rintro z hz rfl
    simp at hz
  filter_upwards [limCont_eventuallyEq hG (hv.filter_mono (nhdsWithin_mono _ hsub)), hv]
    with z h1 h2
  rw [h1, h2.limUnder_eq]

/-- **[P0.d42b]** The continued limit depends only on `v η` for small `η > 0`. -/
theorem limCont_congr {v w : ℝ → ℂ → ℂ}
    (h : ∀ z, (fun η => v η z) =ᶠ[𝓝[>] (0 : ℝ)] fun η => w η z) : limCont v = limCont w := by
  have he : IsLimCont v = IsLimCont w := funext₂ fun G r => propext <|
    and_congr_right fun _ => forall₂_congr fun z _ => forall_congr' fun _ => tendsto_congr' (h z)
  funext ε
  unfold limCont
  rw [he]

/-- **[P0.d42c]** The continued limit of the zero family is `0`, at every `ε`. -/
theorem limCont_zero (ε : ℂ) : limCont (fun _ _ => 0) ε = 0 :=
  limCont_eq (G := fun _ => 0) (r := ‖ε‖ + 1)
    ⟨AnalyticOnNhd.meromorphicNFOn analyticOnNhd_const, fun _ _ _ => tendsto_const_nhds⟩
    (lt_add_one _)

/-- **[P0.d42d] Additivity near `0`:** if both limits have a continuation, the continued limit of
the sum is the sum. -/
theorem limCont_add {v w : ℝ → ℂ → ℂ} {G K : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (hK : MeromorphicAt K 0)
    (hv : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0, Tendsto (fun η => v η z) (𝓝[>] (0 : ℝ)) (𝓝 (G z)))
    (hw : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0, Tendsto (fun η => w η z) (𝓝[>] (0 : ℝ)) (𝓝 (K z))) :
    limCont (fun η z => v η z + w η z) =ᶠ[𝓝[≠] 0] fun ε => limCont v ε + limCont w ε := by
  have hs : limCont (fun η z => v η z + w η z) =ᶠ[𝓝[≠] 0] G + K :=
    limCont_eventuallyEq (hG.add hK) (by
      filter_upwards [hv, hw] with z h1 h2 using h1.add h2)
  filter_upwards [hs, limCont_eventuallyEq hG hv, limCont_eventuallyEq hK hw] with z h1 h2 h3
  rw [h1, h2, h3, Pi.add_apply]

end DR

end DISFact
