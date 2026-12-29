import DISFact.Regions.DecayMargin

/-!
# Chapter 5 — A spacelike witness target for [P5.V]

Decision of the project lead, 2026-12-04 (`NOTES/questions.md` Q-H3-witness, amendment;
`NOTES/blockers.md` B15, B17): the joint non-vacuity statement [P5.V]
`oneLoop_hypotheses_nonvacuous` uses a **spacelike** witness, a variant of the quark-only Gaussian
`gaussQuarkTarget` [H3.1.d3] whose amplitude vanishes unless every leg has `k⁻ < 0`. On its support
every leg also has `k⁺ > 0`, so `k² = 2k⁺k⁻ − |k_T|² < 0`: every one-loop external invariant is
spacelike or lightlike, there are no non-pinch ring zeros (B15) and every one-loop mass is `≥ 0`
(so B17's mixed-sign `i0` limits do not arise).

Since 2026-12-24 (Q-TIMELIKE, option (A), project lead) H3 asks for a total momentum with square `≤ 0`.
The Gaussian targets obey only the other clauses [H3.b1], and `spacelikeQuarkTarget` is also the H3.1
witness: [H3.1] and [H3.1.g] are proved here, with unchanged statements.

The cutoff in `k⁻` is the Lipschitz ramp `ψ(u) = min(1, max(0, −u))` [H3.1.d5], not a sharp
indicator: H3's Hölder clause measures `collinearDist`, which contains `|Δk⁻|`. A ramp is bounded,
so the decay clause is untouched; H3 follows from [H3.1.e] by the momentum-dependent version
[H3.3.e] of [H3.2.b].
-/

namespace DISFact

open Finset

/-- **[H3.d7] Target with a momentum-dependent weight:** the same `P⁺` and `m`, and the amplitude
multiplied by a function `w` of the leg species, momenta, spins and colours (the momentum-dependent
version of [H3.d6] `mulWeight`). The weight is invariant under identical-leg exchanges (B46). -/
def TargetSubgraph.mulMomWeight {nf : ℕ} (T : TargetSubgraph nf)
    (w : (legs : List (FieldKind nf × Bool)) → (Fin legs.length → LC) →
      ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ)
    (hw : TargetLegAmplitude.ExchangeLaw w (fun _ => 1)) : TargetSubgraph nf :=
  { T with
    amp := fun legs ks spins colors => w legs ks spins colors * T.amp legs ks spins colors
    amp_exchange := T.weighted_amp_exchange _ hw }

/-- **[H3.3.a] Lowering a Hölder exponent:** if `X ≤ C d^α S` and `X ≤ K S` with `d, S, C ≥ 0`,
then `X ≤ max(C, K) d^γ S` for every `0 < γ ≤ α` (use the first bound for `d ≤ 1`, the second for
`d ≥ 1`). -/
theorem le_max_mul_rpow_mul_of_le {X C K d S α γ : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ) (hγα : γ ≤ α)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (h1 : X ≤ C * d ^ α * S) (h2 : X ≤ K * S) :
    X ≤ max C K * d ^ γ * S := by
  rcases le_total d 1 with hd1 | hd1
  · have hle : d ^ α ≤ d ^ γ := Real.rpow_le_rpow_of_exponent_ge' hd hd1 hγ.le hγα
    calc X ≤ C * d ^ α * S := h1
      _ ≤ max C K * d ^ γ * S := by
          gcongr
          · exact le_max_left _ _
  · have hle : 1 ≤ d ^ γ := Real.one_le_rpow hd1 hγ.le
    have hM : K ≤ max C K := le_max_right _ _
    calc X ≤ K * S := h2
      _ = K * 1 * S := by ring
      _ ≤ max C K * d ^ γ * S := by gcongr

/-- **[H3.3.b] Interior lower bound of the small-`k⁺` factor:** on interior configurations at margin
`δ > 0` ([H3.d3]) and for `η ≤ 1`, `(δ^{1−η})ⁿ ≤ ∏ⱼ |kⱼ⁺/P⁺|^{1−η}`. -/
theorem TargetSubgraph.interior_prod_plus_ge {nf : ℕ} (T : TargetSubgraph nf) {δ η : ℝ}
    (hδ : 0 < δ) (hη : η ≤ 1) {legs : List (FieldKind nf × Bool)} {ks : Fin legs.length → LC}
    (h : T.InteriorConserving δ legs ks) :
    (δ ^ (1 - η)) ^ legs.length ≤ ∏ j, |(ks j).plus / T.Pplus| ^ (1 - η) := by
  have hc : (δ ^ (1 - η)) ^ legs.length = ∏ _j : Fin legs.length, δ ^ (1 - η) := by simp
  rw [hc]
  refine Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg hδ.le _) fun j _ => ?_
  refine Real.rpow_le_rpow hδ.le ?_ (by linarith)
  rw [abs_div, abs_of_pos T.Pplus_pos, le_div_iff₀ T.Pplus_pos]
  exact (h.2.2.1 j).1

/-- **[H3.3.f] Interior bound from the clauses [H3.b1]:** if `T` obeys them, then for every margin `δ > 0`
and power `N` there is `K ≥ 0` with `|amp| ≤ K w_N` on interior configurations (the decay clause,
with the small-`k⁺` factor bounded below by [H3.3.b]). -/
theorem TargetSubgraph.CollinearScalingBase.interior_amp_le {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScalingBase) (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) {δ : ℝ} (hδ : 0 < δ) (N : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ks, T.InteriorConserving δ legs ks →
      ‖T.amp legs ks spins colors‖ ≤ K * T.decayWeight N ks := by
  obtain ⟨η, -, hη1, hd⟩ := hT.decayMargin.margin
  obtain ⟨C, -, hC⟩ := hd legs spins colors δ hδ N
  have hq : 0 < (δ ^ (1 - η)) ^ legs.length := pow_pos (Real.rpow_pos_of_pos hδ _) _
  refine ⟨max C 0 / (δ ^ (1 - η)) ^ legs.length, div_nonneg (le_max_right _ _) hq.le,
    fun ks h => ?_⟩
  have hW : 0 ≤ T.decayWeight N ks :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _
  have h1 := hC ks h.2.1
  have h2 := T.interior_prod_plus_ge hδ hη1 h
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  calc ‖T.amp legs ks spins colors‖ * (δ ^ (1 - η)) ^ legs.length
      ≤ ‖T.amp legs ks spins colors‖ * ∏ j, |(ks j).plus / T.Pplus| ^ (1 - η) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C * T.decayWeight N ks := by rw [mul_comm]; exact h1
    _ ≤ max C 0 * T.decayWeight N ks := mul_le_mul_of_nonneg_right (le_max_left _ _) hW

/-- **[H3.3.c] Interior bound of an H3 amplitude:** if `T` obeys H3, then for every margin `δ > 0`
and power `N` there is `K ≥ 0` with `|amp| ≤ K w_N` on interior configurations (the decay clause,
with the small-`k⁺` factor bounded below by [H3.3.b]). -/
theorem TargetSubgraph.CollinearScaling.interior_amp_le {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScaling) (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) {δ : ℝ} (hδ : 0 < δ) (N : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ks, T.InteriorConserving δ legs ks →
      ‖T.amp legs ks spins colors‖ ≤ K * T.decayWeight N ks :=
  hT.toBase.interior_amp_le legs spins colors hδ N

/-- **[H3.3.g] Hölder estimate of a product** of a bounded weight `u` and an amplitude `a`, with exponent
`min(α, β)` (the estimate behind [H3.3.e]). -/
theorem norm_mul_sub_mul_le_rpow {u u' a a' : ℂ} {d α β v v' C K B L : ℝ} (hd : 0 ≤ d) (hα : 0 < α)
    (hβ : 0 < β) (hv : 0 ≤ v) (hv' : 0 ≤ v') (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h1 : ‖a - a'‖ ≤ C * d ^ α * (v + v')) (ha : ‖a‖ ≤ K * v) (ha' : ‖a'‖ ≤ K * v')
    (hu : ‖u‖ ≤ B) (hu' : ‖u'‖ ≤ B) (h2 : ‖u - u'‖ ≤ L * d ^ β) :
    ‖u * a - u' * a'‖ ≤ (B * max C K + max L (2 * B) * K) * d ^ min α β * (v + v') := by
  have hγ : 0 < min α β := lt_min hα hβ
  have hS : 0 ≤ v + v' := add_nonneg hv hv'
  have hdγ : 0 ≤ d ^ min α β := Real.rpow_nonneg hd _
  have hA : ‖a - a'‖ ≤ max C K * d ^ min α β * (v + v') :=
    le_max_mul_rpow_mul_of_le hd hγ (min_le_left _ _) hS hC h1
      ((norm_sub_le _ _).trans ((add_le_add ha ha').trans_eq (by ring)))
  have hU : ‖u - u'‖ ≤ max L (2 * B) * d ^ min α β * 1 :=
    le_max_mul_rpow_mul_of_le hd hγ (min_le_right _ _) zero_le_one hL (by rwa [mul_one])
      ((norm_sub_le _ _).trans ((add_le_add hu hu').trans_eq (by ring)))
  have ha'S : ‖a'‖ ≤ K * (v + v') :=
    ha'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) hK)
  have hM : 0 ≤ max L (2 * B) := hL.trans (le_max_left _ _)
  have hsplit : u * a - u' * a' = u * (a - a') + (u - u') * a' := by ring
  rw [hsplit]
  calc ‖u * (a - a') + (u - u') * a'‖ ≤ ‖u‖ * ‖a - a'‖ + ‖u - u'‖ * ‖a'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ B * (max C K * d ^ min α β * (v + v')) +
        (max L (2 * B) * d ^ min α β * 1) * (K * (v + v')) := by
        gcongr
    _ = _ := by ring

/-- **[H3.3.h] Size on the neighbourhoods [H3.d3m]:** for `N ≥ 0` part (1) of `gluon_zero` gives
`|amp| ≤ max(C, 0) δ^{−(1−β) n} w_N`, `n` the number of legs. -/
theorem TargetSubgraph.gluonSet_amp_le {nf : ℕ} (T : TargetSubgraph nf) {δ₀ δ β ρ C N : ℝ}
    (hδ : 0 < δ) (hβ : β ≤ 1) (hN : 0 ≤ N) (hρ : 0 ≤ ρ) {legs : List (FieldKind nf × Bool)} {S : Finset (Fin legs.length)}
    {ks : Fin legs.length → LC} {spins : (j : Fin legs.length) → (legs.get j).1.spinIdx}
    {colors : (j : Fin legs.length) → (legs.get j).1.colorIdx}
    (h : T.GluonSetConserving δ₀ δ legs S ks)
    (h1 : (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β)) * ‖T.amp legs ks spins colors‖ ≤
      C * (T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks)) :
    ‖T.amp legs ks spins colors‖ ≤ max C 0 * δ ^ (-((1 - β) * legs.length)) * T.decayWeight N ks := by
  have hW : 0 ≤ T.decayWeight N ks :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _
  have hV0 : 0 ≤ T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks :=
    mul_nonneg (mul_nonneg hW (T.totalWeight_nonneg _ _)) (T.gluonMinusWeight_nonneg _ _ _)
  have hV : T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks ≤ T.decayWeight N ks :=
    (mul_le_of_le_one_right (mul_nonneg hW (T.totalWeight_nonneg _ _))
      (T.gluonMinusWeight_le_one hρ _ _)).trans (mul_le_of_le_one_right hW (T.totalWeight_le_one hN _))
  have hq : 0 < δ ^ ((1 - β) * legs.length) := Real.rpow_pos_of_pos hδ _
  have hp1 : δ ^ (1 - β) ≤ 1 := Real.rpow_le_one hδ.le (h.margin_le_one T) (by linarith)
  have hp0 : 0 ≤ δ ^ (1 - β) := Real.rpow_nonneg hδ.le _
  have hprod : δ ^ ((1 - β) * legs.length) ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) := by
    calc δ ^ ((1 - β) * legs.length) = (δ ^ (1 - β)) ^ legs.length := by
          rw [Real.rpow_mul hδ.le, Real.rpow_natCast]
      _ ≤ (δ ^ (1 - β)) ^ (Sᶜ).card := pow_le_pow_of_le_one hp0 hp1
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      _ = ∏ _j ∈ Sᶜ, δ ^ (1 - β) := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => hp0) fun j hj => by
          refine Real.rpow_le_rpow hδ.le ?_ (by linarith)
          rw [abs_div, abs_of_pos T.Pplus_pos, le_div_iff₀ T.Pplus_pos]
          exact h.2.2.2.2.2.1 j (Finset.mem_compl.1 hj)
  rw [Real.rpow_neg hδ.le, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hq, mul_comm]
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
    (h1.trans (mul_le_mul (le_max_left _ _) hV hV0 (le_max_right _ _)))

/-- **[H3.3.e] The clauses [H3.b1] are preserved by a bounded Hölder momentum-dependent weight:** if `T`
obeys them,
`w` is permutation-invariant with `‖w‖ ≤ B` and is Hölder with exponent `β ∈ (0, 1]` in `collinearDist` on interior
configurations and across zero gluon plus ([H3.d3s]; B83, option (B), project lead 2026-12-18; sets of gluon legs: B134 (A)), then the
reweighted target obeys them, with the same `η` and Hölder exponent
`min(α, β)`. Old → new (B161 (A)): the hypothesis `hA` (decay bound on the gluon-endpoint domain) is dropped, it
follows from part (1) of `gluon_zero` ([H3.3.h]). -/
theorem TargetSubgraph.CollinearScalingBase.mulMomWeight {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScalingBase)
    (w : (legs : List (FieldKind nf × Bool)) → (Fin legs.length → LC) →
      ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ)
    (hw : TargetLegAmplitude.ExchangeLaw w (fun _ => 1))
    {B L β : ℝ} (hB0 : 0 ≤ B) (hB : ∀ legs ks spins colors, ‖w legs ks spins colors‖ ≤ B)
    (hβ0 : 0 < β)
    (hL : ∀ legs spins colors (δ : ℝ), 0 < δ → ∀ ks ks', T.InteriorConserving δ legs ks →
      T.InteriorConserving δ legs ks' →
        ‖w legs ks spins colors - w legs ks' spins colors‖ ≤ L * T.collinearDist ks ks' ^ β)
    (hLg : ∀ legs spins colors (δ : ℝ), 0 < δ → ∀ (S : Finset (Fin legs.length)) ks ks',
      T.GluonSetEndpointConserving δ legs S ks → T.GluonSetEndpointConserving δ legs S ks' →
        ‖w legs ks spins colors - w legs ks' spins colors‖ ≤ L * T.collinearDist ks ks' ^ β) :
    (T.mulMomWeight w hw).CollinearScalingBase where
  support legs ks spins colors h := hT.support legs ks spins colors (right_ne_zero_of_mul h)
  leg_support legs ks spins colors h := hT.leg_support legs ks spins colors (right_ne_zero_of_mul h)
  conservation legs ks spins colors h :=
    hT.conservation legs ks spins colors (right_ne_zero_of_mul h)
  decay := by
    obtain ⟨η, N₀, hη0, hη1, hN₀, hd⟩ := hT.decay
    refine ⟨η, N₀, hη0, hη1, hN₀, fun legs spins colors => ?_⟩
    suffices key : ∀ (N C : ℝ) ks,
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks →
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖w legs ks spins colors * T.amp legs ks spins colors‖ ≤
          B * C * T.decayWeight N ks by
      refine ⟨fun δ hδ N => ?_, ?_⟩
      · obtain ⟨C, hC⟩ := (hd legs spins colors).1 δ hδ N
        exact ⟨B * C, fun ks hk => key N C ks (hC ks hk)⟩
      · obtain ⟨C, hC⟩ := (hd legs spins colors).2
        exact ⟨B * C, fun ks => key N₀ C ks (hC ks)⟩
    intro N C ks h1
    have h0 : 0 ≤ (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ :=
      mul_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
    rw [norm_mul]
    calc (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) *
          (‖w legs ks spins colors‖ * ‖T.amp legs ks spins colors‖)
        = ‖w legs ks spins colors‖ *
            ((∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖) := by ring
      _ ≤ B * (C * T.decayWeight N ks) :=
          mul_le_mul (hB legs ks spins colors) h1 h0 hB0
      _ = B * C * T.decayWeight N ks := by ring
  holder := by
    obtain ⟨α, hα0, hα1, hh⟩ := hT.holder
    refine ⟨min α β, lt_min hα0 hβ0, (min_le_left _ _).trans hα1,
      fun legs spins colors δ hδ N => ?_⟩
    obtain ⟨C, hC⟩ := hh legs spins colors δ hδ N
    obtain ⟨K, hK0, hK⟩ := hT.interior_amp_le legs spins colors hδ N
    refine ⟨B * max (max C 0) K + max (max L 0) (2 * B) * K, fun ks ks' h h' => ?_⟩
    change ‖w legs ks spins colors * T.amp legs ks spins colors -
        w legs ks' spins colors * T.amp legs ks' spins colors‖ ≤
      (B * max (max C 0) K + max (max L 0) (2 * B) * K) * T.collinearDist ks ks' ^ min α β *
        (T.decayWeight N ks + T.decayWeight N ks')
    have hW : ∀ k : Fin legs.length → LC, 0 ≤ T.decayWeight N k := fun k =>
      Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _
    set d := T.collinearDist ks ks' with hd_def
    set S := T.decayWeight N ks + T.decayWeight N ks' with hS_def
    set a := T.amp legs ks spins colors
    set a' := T.amp legs ks' spins colors
    set u := w legs ks spins colors
    set u' := w legs ks' spins colors
    have hd : 0 ≤ d := Finset.sum_nonneg fun j _ => by
      have := T.Pplus_pos; have := T.m_pos; positivity
    have hS : 0 ≤ S := add_nonneg (hW ks) (hW ks')
    have hγ : 0 < min α β := lt_min hα0 hβ0
    have hdγ : 0 ≤ d ^ min α β := Real.rpow_nonneg hd _
    have ha := hK ks h
    have ha' := hK ks' h'
    -- the amplitude difference
    have hA : ‖a - a'‖ ≤ max (max C 0) K * d ^ min α β * S := by
      refine le_max_mul_rpow_mul_of_le hd hγ (min_le_left _ _) hS (le_max_right _ _)
        ((hC ks ks' h h').trans ?_) ?_
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _)) hS
      · calc ‖a - a'‖ ≤ ‖a‖ + ‖a'‖ := norm_sub_le _ _
          _ ≤ K * T.decayWeight N ks + K * T.decayWeight N ks' := add_le_add ha ha'
          _ = K * S := by ring
    -- the weight difference
    have hU : ‖u - u'‖ ≤ max (max L 0) (2 * B) * d ^ min α β * 1 := by
      refine le_max_mul_rpow_mul_of_le hd hγ (min_le_right _ _) zero_le_one (le_max_right _ _) ?_ ?_
      · rw [mul_one]
        exact (hL legs spins colors δ hδ ks ks' h h').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _))
      · calc ‖u - u'‖ ≤ ‖u‖ + ‖u'‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB legs ks spins colors) (hB legs ks' spins colors)
          _ = 2 * B * 1 := by ring
    have ha'S : ‖a'‖ ≤ K * S := ha'.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hW ks)) hK0)
    have hsplit : u * a - u' * a' = u * (a - a') + (u - u') * a' := by ring
    rw [hsplit]
    calc ‖u * (a - a') + (u - u') * a'‖ ≤ ‖u‖ * ‖a - a'‖ + ‖u - u'‖ * ‖a'‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ B * (max (max C 0) K * d ^ min α β * S) +
          (max (max L 0) (2 * B) * d ^ min α β * 1) * (K * S) := by
          gcongr
          · exact hB legs ks spins colors
      _ = (B * max (max C 0) K + max (max L 0) (2 * B) * K) * d ^ min α β * S := by ring
  gluon_zero := by
    obtain ⟨α, hα0, hα1, hh⟩ := hT.gluon_zero
    refine ⟨min α β, lt_min hα0 hβ0, (min_le_left _ _).trans hα1,
      fun legs spins colors δ₀ hδ₀ N => ?_⟩
    obtain ⟨b, ρ, M, C, hb0, hb1, hρ, hM, hC⟩ := hh legs spins colors δ₀ hδ₀ (max N 0)
    have hN' : 0 ≤ max N 0 := le_max_right _ _
    have hW : ∀ k : Fin legs.length → LC, 0 ≤ T.decayWeight (max N 0) k := fun k =>
      Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _
    set e : ℝ := (1 - b) * legs.length with he_def
    have he : 0 ≤ e := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    set C0 := max C 0 with hC0_def
    have hC0 : 0 ≤ C0 := le_max_right _ _
    set X := max (max L 0) (2 * B) with hX_def
    have hX : 0 ≤ X := (le_max_right L 0).trans (le_max_left _ _)
    refine ⟨b, ρ, M + e, B * C0 + X * C0, hb0, hb1, hρ, add_nonneg hM he, ?_⟩
    refine TargetSubgraph.GluonZeroBound.mono (le_max_left N 0)
      (add_nonneg (mul_nonneg hB0 hC0) (mul_nonneg hX hC0)) ?_
    refine (fun S δ hδ => ⟨fun ks h => ?_, fun ks ks' h h' => ?_⟩)
    · have h1 := (hC S δ hδ).1 ks h
      have h0 : 0 ≤ (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - b)) * ‖T.amp legs ks spins colors‖ :=
        mul_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
      change (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - b)) *
          ‖w legs ks spins colors * T.amp legs ks spins colors‖ ≤
        (B * C0 + X * C0) *
          (T.decayWeight (max N 0) ks * T.totalWeight (max N 0) ks * T.gluonMinusWeight ρ S ks)
      have hV : 0 ≤ T.decayWeight (max N 0) ks * T.totalWeight (max N 0) ks * T.gluonMinusWeight ρ S ks :=
        mul_nonneg (mul_nonneg (hW ks) (T.totalWeight_nonneg _ _)) (T.gluonMinusWeight_nonneg _ _ _)
      rw [norm_mul, mul_left_comm]
      set V := T.decayWeight (max N 0) ks * T.totalWeight (max N 0) ks * T.gluonMinusWeight ρ S ks
      calc _ ≤ B * (C * V) := mul_le_mul (hB legs ks spins colors) h1 h0 hB0
        _ ≤ B * (C0 * V) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hV) hB0
        _ = B * C0 * V := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hX hC0)) hV
    · have hδ1 := h.margin_le_one T
      have hamp : ∀ k, T.GluonSetConserving δ₀ δ legs S k →
          ‖T.amp legs k spins colors‖ ≤ C0 * δ ^ (-e) * T.decayWeight (max N 0) k := fun k hk =>
        T.gluonSet_amp_le hδ hb1 hN' (zero_le_one.trans hρ.le) hk ((hC S δ hδ).1 k hk)
      have hd : 0 ≤ T.collinearDist ks ks' := Finset.sum_nonneg fun j _ => by
        have := T.Pplus_pos; have := T.m_pos; positivity
      have hδM : 0 ≤ δ ^ (-M) := Real.rpow_nonneg hδ.le _
      have hδe : 0 ≤ δ ^ (-e) := Real.rpow_nonneg hδ.le _
      have hS : 0 ≤ T.decayWeight (max N 0) ks + T.decayWeight (max N 0) ks' := add_nonneg (hW ks) (hW ks')
      have hD := norm_mul_sub_mul_le_rpow hd hα0 hβ0 (hW ks) (hW ks') (mul_nonneg hC0 hδM)
        (mul_nonneg hC0 hδe) hB0 (le_max_right L 0)
        (((hC S δ hδ).2 ks ks' h h').trans (by gcongr; exact le_max_left _ _))
        (hamp ks h) (hamp ks' h') (hB legs ks spins colors) (hB legs ks' spins colors)
        ((hLg legs spins colors _ (lt_min hδ₀ hδ) S ks ks' (h.toEndpoint T) (h'.toEndpoint T)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _)))
      refine hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg hd _)) hS)
      have hM' : δ ^ (-M) ≤ δ ^ (-(M + e)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have he' : δ ^ (-e) ≤ δ ^ (-(M + e)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      calc B * max (C0 * δ ^ (-M)) (C0 * δ ^ (-e)) + X * (C0 * δ ^ (-e))
          ≤ B * (C0 * δ ^ (-(M + e))) + X * (C0 * δ ^ (-(M + e))) := by
            gcongr
            exact max_le (mul_le_mul_of_nonneg_left hM' hC0) (mul_le_mul_of_nonneg_left he' hC0)
        _ = (B * C0 + X * C0) * δ ^ (-(M + e)) := by ring

/-- **[H3.3] H3 is preserved by a bounded Hölder momentum-dependent weight:** if `T` obeys H3,
`w` is permutation-invariant with `‖w‖ ≤ B` and is Hölder with exponent `β ∈ (0, 1]` in `collinearDist` on interior
configurations and across zero gluon plus ([H3.d3s]; B83, option (B), project lead 2026-12-18; sets of gluon legs: B134 (A)), then the
reweighted target obeys H3, with the same `η` and Hölder exponent
`min(α, β)`. Old → new (B161 (A)): the hypothesis `hA` (decay bound on the gluon-endpoint domain) is dropped, it
follows from part (1) of `gluon_zero` ([H3.3.h]). -/
theorem TargetSubgraph.CollinearScaling.mulMomWeight {nf : ℕ} {T : TargetSubgraph nf}
    (hT : T.CollinearScaling)
    (w : (legs : List (FieldKind nf × Bool)) → (Fin legs.length → LC) →
      ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
      ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ)
    (hw : TargetLegAmplitude.ExchangeLaw w (fun _ => 1))
    {B L β : ℝ} (hB0 : 0 ≤ B) (hB : ∀ legs ks spins colors, ‖w legs ks spins colors‖ ≤ B)
    (hβ0 : 0 < β)
    (hL : ∀ legs spins colors (δ : ℝ), 0 < δ → ∀ ks ks', T.InteriorConserving δ legs ks →
      T.InteriorConserving δ legs ks' →
        ‖w legs ks spins colors - w legs ks' spins colors‖ ≤ L * T.collinearDist ks ks' ^ β)
    (hLg : ∀ legs spins colors (δ : ℝ), 0 < δ → ∀ (S : Finset (Fin legs.length)) ks ks',
      T.GluonSetEndpointConserving δ legs S ks → T.GluonSetEndpointConserving δ legs S ks' →
        ‖w legs ks spins colors - w legs ks' spins colors‖ ≤ L * T.collinearDist ks ks' ^ β) :
    (T.mulMomWeight w hw).CollinearScaling :=
  (hT.toBase.mulMomWeight w hw hB0 hB hβ0 hL hLg).toCollinearScaling
    fun legs ks spins colors h => hT.spacelike legs ks spins colors (right_ne_zero_of_mul h)

/-- **[H3.3.d]** For factors with `|aⱼ|, |bⱼ| ≤ 1`, `|∏ⱼ aⱼ − ∏ⱼ bⱼ| ≤ Σⱼ |aⱼ − bⱼ|`. -/
theorem abs_prod_sub_prod_le_sum {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hb : ∀ j, |b j| ≤ 1) : |∏ j, a j - ∏ j, b j| ≤ ∑ j, |a j - b j| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih' := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => ha _) (fun j => hb _)
    have hA : |∏ j : Fin n, a j.succ| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => ha _
    have hsplit : a 0 * ∏ j : Fin n, a j.succ - b 0 * ∏ j : Fin n, b j.succ =
        (a 0 - b 0) * ∏ j : Fin n, a j.succ +
          b 0 * (∏ j : Fin n, a j.succ - ∏ j : Fin n, b j.succ) := by ring
    rw [hsplit]
    calc |(a 0 - b 0) * ∏ j : Fin n, a j.succ +
          b 0 * (∏ j : Fin n, a j.succ - ∏ j : Fin n, b j.succ)|
        ≤ |a 0 - b 0| * |∏ j : Fin n, a j.succ| +
            |b 0| * |∏ j : Fin n, a j.succ - ∏ j : Fin n, b j.succ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |a 0 - b 0| * 1 + 1 * ∑ j : Fin n, |a j.succ - b j.succ| := by
          gcongr
          · exact hb 0
      _ = _ := by ring

/-- **[H3.1.d5] Spacelike cutoff** `ψ(u) = min(1, max(0, −u))`: zero for `u ≥ 0`, one for
`u ≤ −1`, linear in between (a Lipschitz ramp, so that the Hölder clause of H3 survives). -/
noncomputable def spacelikeCutoff (u : ℝ) : ℝ := min 1 (max 0 (-u))

/-- **[H3.1.c13]** `0 ≤ ψ ≤ 1`, so `|ψ(u)| ≤ 1`. -/
theorem abs_spacelikeCutoff_le (u : ℝ) : |spacelikeCutoff u| ≤ 1 := by
  unfold spacelikeCutoff
  rw [abs_le]
  exact ⟨le_min (by norm_num) (by linarith [le_max_left 0 (-u)]), min_le_left _ _⟩

/-- **[H3.1.c14]** `ψ` is 1-Lipschitz: `|ψ(u) − ψ(v)| ≤ |u − v|`. -/
theorem abs_spacelikeCutoff_sub_le (u v : ℝ) :
    |spacelikeCutoff u - spacelikeCutoff v| ≤ |u - v| := by
  unfold spacelikeCutoff
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  rw [abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- **[H3.1.c15]** `ψ(u) ≠ 0` implies `u < 0`. -/
theorem neg_of_spacelikeCutoff_ne_zero {u : ℝ} (h : spacelikeCutoff u ≠ 0) : u < 0 := by
  by_contra hu
  rw [not_lt] at hu
  apply h
  unfold spacelikeCutoff
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- **[H3.1.c16]** `ψ(−1) = 1`. -/
theorem spacelikeCutoff_neg_one : spacelikeCutoff (-1) = 1 := by
  unfold spacelikeCutoff; norm_num

/-- **[H3.1.d6] Spacelike weight:** `∏ⱼ ψ(kⱼ⁻)` over all legs, independent of species, spins and
colours. -/
noncomputable def spacelikeWeight {nf : ℕ} (legs : List (FieldKind nf × Bool))
    (ks : Fin legs.length → LC) (_spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (_colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) : ℂ :=
  ((∏ j, spacelikeCutoff (ks j).minus : ℝ) : ℂ)

/-- **[H3.1.d6a]** The spacelike weight is invariant under identical same-side swaps. -/
theorem spacelikeWeight_exchange {nf : ℕ} :
    TargetLegAmplitude.ExchangeLaw (spacelikeWeight (nf := nf)) (fun _ => 1) := by
  intro legs s ks spins colors
  simp only [spacelikeWeight, one_mul, Function.comp_apply]
  rw [Equiv.prod_comp s.perm (fun j => spacelikeCutoff (ks j).minus)]

/-- **[H3.1.d4] Spacelike quark-only witness target** of flavor `f` (decision of the project lead,
2026-12-04, Q-H3-witness amendment): the quark-only Gaussian [H3.1.d3] times the spacelike weight
[H3.1.d6]. On the quark pair `[(.quark f, true), (.antiquark f, false)]` at leg momenta `(k, k)` its
amplitude is `(γ⁻)_{ij} δ_{cc'} ψ(k⁻)² exp(−2(|k⁻| + |k_T|²))` on the H3 support (`P⁺ = m = 1`); it
vanishes on every other leg list and whenever some leg has `k⁻ ≥ 0`. -/
noncomputable def spacelikeQuarkTarget (nf : ℕ) (f : Fin nf) : TargetSubgraph nf :=
  (gaussQuarkTarget nf f).mulMomWeight spacelikeWeight spacelikeWeight_exchange

/-- **[H3.1.c17]** The quark-only weight [H3.1.d2] vanishes on every leg list other than the quark
pair `[(.quark f, true), (.antiquark f, false)]`. -/
theorem eq_of_quarkPairWeight_ne_zero {nf : ℕ} {f : Fin nf} {legs : List (FieldKind nf × Bool)}
    {spins : (j : Fin legs.length) → (legs.get j).1.spinIdx}
    {colors : (j : Fin legs.length) → (legs.get j).1.colorIdx}
    (h : quarkPairWeight f legs spins colors ≠ 0) :
    legs = [(.quark f, true), (.antiquark f, false)] := by
  unfold quarkPairWeight at h
  split at h
  · split_ifs at h with hf
    · obtain ⟨rfl, rfl⟩ := hf; rfl
    all_goals simp at h
  · exact absurd rfl h

/-- **[H3.1.h1] The spacelike witness obeys the clauses [H3.b1]** ([H3.3.e] with [H3.1.e]: the weight is bounded by
`1` ([H3.1.c13]) and 1-Lipschitz in `Σⱼ |Δkⱼ⁻| ≤ collinearDist` ([H3.3.d], [H3.1.c14])). -/
theorem spacelikeQuarkTarget_collinearScalingBase (nf : ℕ) (f : Fin nf) :
    (spacelikeQuarkTarget nf f).CollinearScalingBase := by
  refine (gaussQuarkTarget_collinearScaling nf f).mulMomWeight spacelikeWeight spacelikeWeight_exchange zero_le_one
    (fun legs ks spins colors => ?_) one_pos
    (L := 1) (fun legs spins colors δ hδ ks ks' _ _ => ?_)
    (fun legs spins colors δ hδ i ks ks' _ _ => ?_)
  · rw [spacelikeWeight, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => abs_spacelikeCutoff_le _
  · rw [spacelikeWeight, spacelikeWeight, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.rpow_one, one_mul]
    refine (abs_prod_sub_prod_le_sum _ _ (fun j => abs_spacelikeCutoff_le _)
      (fun j => abs_spacelikeCutoff_le _)).trans ?_
    simp only [TargetSubgraph.collinearDist, gaussQuarkTarget, TargetSubgraph.mulWeight,
      gaussTarget, one_pow, div_one, mul_one]
    exact Finset.sum_le_sum fun j _ => (abs_spacelikeCutoff_sub_le _ _).trans (by
      linarith [abs_nonneg ((ks j).plus - (ks' j).plus), norm_nonneg ((ks j).perp - (ks' j).perp)])
  · rw [spacelikeWeight, spacelikeWeight, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.rpow_one, one_mul]
    refine (abs_prod_sub_prod_le_sum _ _ (fun j => abs_spacelikeCutoff_le _)
      (fun j => abs_spacelikeCutoff_le _)).trans ?_
    simp only [TargetSubgraph.collinearDist, gaussQuarkTarget, TargetSubgraph.mulWeight,
      gaussTarget, one_pow, div_one, mul_one]
    exact Finset.sum_le_sum fun j _ => (abs_spacelikeCutoff_sub_le _ _).trans (by
      linarith [abs_nonneg ((ks j).plus - (ks' j).plus), norm_nonneg ((ks j).perp - (ks' j).perp)])

/-- **[H3.1.i] Every leg on the support of the spacelike witness is spacelike:** if the amplitude
is nonzero, every leg has `k⁺ > 0` and `k⁻ < 0`, hence `k² = 2k⁺k⁻ − |k_T|² < 0`. -/
theorem spacelikeQuarkTarget_leg_spacelike (nf : ℕ) (f : Fin nf)
    (legs : List (FieldKind nf × Bool)) (ks : Fin legs.length → LC)
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (h : (spacelikeQuarkTarget nf f).amp legs ks spins colors ≠ 0) (j : Fin legs.length) :
    0 < (ks j).plus ∧ (ks j).minus < 0 ∧ LC.dot (ks j) (ks j) < 0 := by
  have hw : spacelikeWeight legs ks spins colors ≠ 0 := left_ne_zero_of_mul h
  have hg : (gaussQuarkTarget nf f).amp legs ks spins colors ≠ 0 := right_ne_zero_of_mul h
  have hminus : ∀ i, (ks i).minus < 0 := by
    intro i
    rw [spacelikeWeight, Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff] at hw
    exact neg_of_spacelikeCutoff_ne_zero (hw i (Finset.mem_univ i))
  have hplus : ∀ i, 0 < (ks i).plus := by
    have hq : quarkPairWeight f legs spins colors ≠ 0 := left_ne_zero_of_mul hg
    have hsupp := (gaussQuarkTarget_collinearScaling nf f).support legs ks spins colors hg
    have hcons := ((gaussQuarkTarget_collinearScaling nf f).conservation legs ks spins colors
      hg).1
    obtain rfl := eq_of_quarkPairWeight_ne_zero hq
    have h0 : 0 < (ks 0).plus := by
      simpa [Finset.sum_filter, Fin.sum_univ_two, gaussQuarkTarget, TargetSubgraph.mulWeight,
        gaussTarget] using hsupp.1
    have h01 : (ks 0).plus = (ks 1).plus := by
      simpa [Finset.sum_filter, Fin.sum_univ_two] using hcons
    intro i
    fin_cases i
    · exact h0
    · exact h01 ▸ h0
  refine ⟨hplus j, hminus j, ?_⟩
  have hdot : LC.dot (ks j) (ks j) = 2 * (ks j).plus * (ks j).minus - ‖(ks j).perp‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  rw [hdot]
  have := mul_neg_of_pos_of_neg (hplus j) (hminus j)
  nlinarith [sq_nonneg ‖(ks j).perp‖]

/-- **[H3.1.h] The spacelike witness obeys H3:** the clauses [H3.b1] by [H3.1.h1]; its only leg list is the
quark pair, so the total momentum on the left is that of the quark leg, spacelike by [H3.1.i]. -/
theorem spacelikeQuarkTarget_collinearScaling (nf : ℕ) (f : Fin nf) :
    (spacelikeQuarkTarget nf f).CollinearScaling := by
  refine (spacelikeQuarkTarget_collinearScalingBase nf f).toCollinearScaling
    fun legs ks spins colors h => ?_
  have hq : quarkPairWeight f legs spins colors ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hd := spacelikeQuarkTarget_leg_spacelike nf f legs ks spins colors h
  obtain rfl := eq_of_quarkPairWeight_ne_zero hq
  have h0 : LC.dot (ks 0) (ks 0) ≤ 0 := (hd 0).2.2.le
  have e1 : (∑ j with ([(FieldKind.quark f, true), (FieldKind.antiquark f, false)].get j).2 = true,
      (ks j).plus) = (ks 0).plus := by simp [Finset.sum_filter, Fin.sum_univ_two]
  have e2 : (∑ j with ([(FieldKind.quark f, true), (FieldKind.antiquark f, false)].get j).2 = true,
      (ks j).minus) = (ks 0).minus := by simp [Finset.sum_filter, Fin.sum_univ_two]
  have e3 : (∑ j with ([(FieldKind.quark f, true), (FieldKind.antiquark f, false)].get j).2 = true,
      (ks j).perp) = (ks 0).perp := by simp [Finset.sum_filter, Fin.sum_univ_two]
  rw [e1, e2, e3]
  exact h0

/-- **[H3.1.j] The spacelike witness has a nonzero tree-level quark density:** at
`k = (½, −1, 0_T)` the integrand [H3.d4] is `3 · tr[(γ⁺/2) γ⁻] · e^{−2} = 6 e^{−2}` (`ψ(−1) = 1`,
and each of the two legs contributes `e^{−|k⁻|} = e^{−1}`). -/
theorem spacelikeQuarkTarget_treeQuarkDensity (nf : ℕ) (f : Fin nf) :
    (spacelikeQuarkTarget nf f).treeQuarkDensity f ⟨1 / 2, -1, 0⟩ =
      6 * ((Real.exp (-2) : ℝ) : ℂ) := by
  have hamp : ∀ (i j : Fin 4) (c : Fin 3),
      (spacelikeQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
        ![⟨1 / 2, -1, 0⟩, ⟨1 / 2, -1, 0⟩] (Fin.cons i (Fin.cons j finZeroElim))
        (Fin.cons c (Fin.cons c finZeroElim)) = ((Real.exp (-2) : ℝ) : ℂ) * gammaMinus i j := by
    intro i j c
    simp only [spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, spacelikeWeight,
      gaussQuarkTarget, TargetSubgraph.mulWeight, quarkPairWeight, gaussTarget, and_self,
      ite_true]
    split_ifs with hc hg
    · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, one_div, Fin.prod_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_mul, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, mul_one,
        one_pow, div_one, neg_add_rev, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, abs_neg, abs_one, zero_add, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat, spacelikeCutoff_neg_one]
      rw [one_mul, ← Complex.exp_add, mul_comm]
      congr 1
      norm_num
    · exact absurd (by
        simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, gaussLegs_quarkPair]
        norm_num) hg
    · exact absurd rfl hc
    · exact absurd rfl hc
  simp only [TargetSubgraph.treeQuarkDensity, hamp, mul_left_comm _ ((Real.exp (-2) : ℝ) : ℂ),
    ← Finset.mul_sum, trace_half_gammaPlus_mul_gammaMinus, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **[H3.1.k] Spacelike witness, summary:** for every flavor `f` there is a target obeying H3
whose amplitude vanishes unless every leg is spacelike (`k⁺ > 0`, `k⁻ < 0`, `k² < 0`) and whose
tree-level quark density is nonzero. It is the intended witness of [P5.V] (decision of the project
lead, 2026-12-04). -/
theorem exists_collinearScaling_spacelike_quarkDensity_ne_zero (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧
      (∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
        ∀ j, LC.dot (ks j) (ks j) < 0) ∧
      ∃ k, T.treeQuarkDensity f k ≠ 0 :=
  ⟨spacelikeQuarkTarget nf f, spacelikeQuarkTarget_collinearScaling nf f,
    fun legs ks spins colors h j =>
      (spacelikeQuarkTarget_leg_spacelike nf f legs ks spins colors h j).2.2,
    ⟨1 / 2, -1, 0⟩, by
      rw [spacelikeQuarkTarget_treeQuarkDensity]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')⟩

/-- **[H3.1] H3 is not vacuous:** some target subgraph with a nonzero two-quark amplitude
satisfies collinear scaling, including per-leg support, momentum conservation, decay faster
than any power, Hölder continuity in the interior of the support, and a spacelike total momentum.
Witness, old → new (Q-TIMELIKE, project lead 2026-12-24): [H3.1.d1] `gaussTarget` → [H3.1.d4]
`spacelikeQuarkTarget`; the statement is unchanged. -/
theorem exists_collinearScaling_nontrivial (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧
      ∃ ks spins colors, T.amp [(.quark f, true), (.antiquark f, false)] ks spins colors ≠ 0 := by
  refine ⟨spacelikeQuarkTarget nf f, spacelikeQuarkTarget_collinearScaling nf f, ?_⟩
  by_contra hcon
  push Not at hcon
  have h := spacelikeQuarkTarget_treeQuarkDensity nf f
  simp only [TargetSubgraph.treeQuarkDensity, hcon, mul_zero, Finset.sum_const_zero] at h
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h.symm

/-- **[H3.1.g] Quark-only witness, summary:** for every flavor `f` there is a target obeying H3
whose tree-level quark density is nonzero. Witness, old → new (Q-TIMELIKE, project lead 2026-12-24):
[H3.1.d3] `gaussQuarkTarget` → [H3.1.d4] `spacelikeQuarkTarget`; the statement is unchanged. -/
theorem exists_collinearScaling_quarkDensity_ne_zero (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧ ∃ k, T.treeQuarkDensity f k ≠ 0 :=
  ⟨spacelikeQuarkTarget nf f, spacelikeQuarkTarget_collinearScaling nf f, ⟨1 / 2, -1, 0⟩, by
    rw [spacelikeQuarkTarget_treeQuarkDensity]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')⟩

/-- **[H3.1.d8] Spacelike target with gluon legs:** the Gaussian [H3.1.d1] on all its leg lists, times the spacelike
weight [H3.1.d6]. -/
noncomputable def spacelikeGaussTarget (nf : ℕ) : TargetSubgraph nf :=
  (gaussTarget nf).mulMomWeight spacelikeWeight spacelikeWeight_exchange

/-- **[H3.1.k1]** The target [H3.1.d8] obeys the clauses [H3.b1]. -/
theorem spacelikeGaussTarget_collinearScalingBase (nf : ℕ) :
    (spacelikeGaussTarget nf).CollinearScalingBase := by
  have key : ∀ (legs : List (FieldKind nf × Bool)) (ks ks' : Fin legs.length → LC) spins colors,
      ‖spacelikeWeight legs ks spins colors - spacelikeWeight legs ks' spins colors‖ ≤
        1 * (gaussTarget nf).collinearDist ks ks' ^ (1 : ℝ) := by
    intro legs ks ks' spins colors
    rw [spacelikeWeight, spacelikeWeight, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.rpow_one, one_mul]
    refine (abs_prod_sub_prod_le_sum _ _ (fun j => abs_spacelikeCutoff_le _)
      (fun j => abs_spacelikeCutoff_le _)).trans ?_
    simp only [TargetSubgraph.collinearDist, gaussTarget, one_pow, div_one, mul_one]
    exact Finset.sum_le_sum fun j _ => (abs_spacelikeCutoff_sub_le _ _).trans (by
      linarith [abs_nonneg ((ks j).plus - (ks' j).plus), norm_nonneg ((ks j).perp - (ks' j).perp)])
  refine (gaussTarget_collinearScaling nf).mulMomWeight spacelikeWeight spacelikeWeight_exchange zero_le_one
    (fun legs ks spins colors => ?_) one_pos
    (L := 1) (fun legs spins colors _ _ ks ks' _ _ => key legs ks ks' spins colors)
    (fun legs spins colors _ _ _ ks ks' _ _ => key legs ks ks' spins colors)
  rw [spacelikeWeight, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => abs_spacelikeCutoff_le _

/-- **[H3.1.k2] A target with gluon legs obeys all of H3** (B165): on its support every leg has `k⁻ < 0` and the
total plus momentum is positive, so the total momentum is spacelike. -/
theorem spacelikeGaussTarget_collinearScaling (nf : ℕ) : (spacelikeGaussTarget nf).CollinearScaling := by
  refine (spacelikeGaussTarget_collinearScalingBase nf).toCollinearScaling
    fun legs ks spins colors h => ?_
  have hw : spacelikeWeight legs ks spins colors ≠ 0 := left_ne_zero_of_mul h
  have hminus : ∀ i, (ks i).minus < 0 := by
    intro i
    rw [spacelikeWeight, Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff] at hw
    exact neg_of_spacelikeCutoff_ne_zero (hw i (Finset.mem_univ i))
  have hP : 0 < ∑ j with (legs.get j).2 = true, (ks j).plus := by
    have := ((spacelikeGaussTarget_collinearScalingBase nf).support legs ks spins colors h).1
    simpa [spacelikeGaussTarget, TargetSubgraph.mulMomWeight, gaussTarget] using this
  have hM : ∑ j with (legs.get j).2 = true, (ks j).minus ≤ 0 :=
    Finset.sum_nonpos fun j _ => (hminus j).le
  simp only [LC.dot, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg hP.le (neg_nonneg.2 hM),
    sq_nonneg ‖∑ j with (legs.get j).2 = true, (ks j).perp‖]

/-- **[H3.1.k3] The gluon clause of H3 is tested:** some target obeys all of H3 and has a nonzero amplitude with
two gluon legs at zero plus momentum. -/
theorem exists_collinearScaling_twoGluon (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧ ∀ spins colors,
      T.amp [(.quark f, true), (.gluon, true), (.gluon, true), (.antiquark f, false)]
        ![⟨1 / 2, -1, 0⟩, ⟨0, -1, 0⟩, ⟨0, -1, 0⟩, ⟨1 / 2, -3, 0⟩] spins colors ≠ 0 := by
  refine ⟨spacelikeGaussTarget nf, spacelikeGaussTarget_collinearScaling nf, fun spins colors => ?_⟩
  refine mul_ne_zero ?_ (gaussTarget_twoGluon_ne_zero nf f spins colors)
  rw [spacelikeWeight, Complex.ofReal_ne_zero]
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  have h3 : spacelikeCutoff (-3) = 1 := by unfold spacelikeCutoff; norm_num
  change Fin 4 at j
  fin_cases j
  · exact spacelikeCutoff_neg_one.trans_ne one_ne_zero
  · exact spacelikeCutoff_neg_one.trans_ne one_ne_zero
  · exact spacelikeCutoff_neg_one.trans_ne one_ne_zero
  · exact h3.trans_ne one_ne_zero

end DISFact
