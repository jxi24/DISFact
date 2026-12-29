import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.PartnerIdentityProjectedDecay

/-!
# [P4.h14.b] The tree PDF `f⁰` is bounded and Hölder in the interior (from H3)

`f⁰(ξ) = (2π)^{−4} ∫ d²k_T dk⁻ ρ(ξP⁺, k⁻, k_T)` ([P4.h4], [GE.E33u]) with `ρ` a finite combination of two-leg
target amplitudes at `![k, k]`. [H3] `decay` at `N = 2` gives a majorant integrable in `(k_T, k⁻)`, uniform for
`ξ ≥ δ`; [H3] `holder` gives the difference bound with the same majorant. This is the input of [P4.h14.a2].
-/

namespace DISFact

open Filter Topology MeasureTheory Set

variable {nf : ℕ}

/-- **[P4.h14.b1]** Majorant in `(k⁻, k_T)` of the two-leg amplitude for plus fractions `≥ δ`:
`(1 + (2δP⁺ k⁻/m²)²)^{−3/4} (1 + ‖k_T/m‖²)^{−3/2}`, of total power `3 > 2`. -/
noncomputable def treeDom (T : TargetSubgraph nf) (δ : ℝ) (km : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + (2 * (δ * T.Pplus) / T.m ^ 2 * km) ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + ‖T.m⁻¹ • kT‖ ^ 2) ^ (-(3 : ℝ) / 2)

/-- **[P4.h14.b2]** The majorant [P4.h14.b1] is nonnegative. -/
theorem treeDom_nonneg (T : TargetSubgraph nf) (δ km : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ treeDom T δ km kT := by
  unfold treeDom; positivity

/-- **[P4.h14.b3]** The majorant [P4.h14.b1] is integrable in `(k_T, k⁻)` for `δ > 0`. -/
theorem integrable_treeDom (T : TargetSubgraph nf) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => treeDom T δ p.2 p.1) := by
  have hP := T.Pplus_pos
  have hm := T.m_pos
  have h0 : Integrable fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have h1 : Integrable fun km : ℝ => (1 + (2 * (δ * T.Pplus) / T.m ^ 2 * km) ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    h0.comp_mul_left' (by positivity)
  have h2 : Integrable fun kT : EuclideanSpace ℝ (Fin 2) => (1 + ‖T.m⁻¹ • kT‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
    (integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)).comp_smul (inv_ne_zero hm.ne')
  refine (h2.mul_prod h1).congr (Eventually.of_forall fun p => ?_)
  simp only [treeDom]
  ring

/-- **[P4.h14.b4] The [H3] weight at `N ≥ 3/2`** of `![k, k]`, `k = (ξP⁺, k⁻, k_T)`, is at most the majorant
[P4.h14.b1] for `ξ ≥ δ > 0`. -/
theorem decayWeight_le_treeDom (T : TargetSubgraph nf) (l r : FieldKind nf) {N δ ξ : ℝ} (hN : 3 / 2 ≤ N) (hδ : 0 < δ)
    (hξ : δ ≤ ξ) (km : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) :
    T.decayWeight (legs := [(l, true), (r, false)]) N
      ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩] ≤ treeDom T δ km kT := by
  refine (T.decayWeight_anti hN _).trans ?_
  have hP := T.Pplus_pos
  have hm := T.m_pos
  have hks : ∀ j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length,
      (![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩] : Fin 2 → LC) j = ⟨ξ * T.Pplus, km, kT⟩ := by
    intro j; fin_cases j <;> rfl
  have hdot : LC.dot ⟨ξ * T.Pplus, km, kT⟩ ⟨ξ * T.Pplus, km, kT⟩ =
      2 * (ξ * T.Pplus) * km - ‖kT‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  simp only [TargetSubgraph.decayWeight, hks, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, List.length_cons, List.length_nil, hdot]
  set S := |2 * (ξ * T.Pplus) * km - ‖kT‖ ^ 2| + ‖kT‖ ^ 2 with hS
  have hS1 : 2 * (δ * T.Pplus) * |km| ≤ S := by
    have a1 : 2 * (δ * T.Pplus) * |km| ≤ 2 * (ξ * T.Pplus) * |km| := by gcongr
    have a2 : 2 * (ξ * T.Pplus) * |km| = |2 * (ξ * T.Pplus) * km| := by
      rw [abs_mul, abs_of_pos (by have := hδ.trans_le hξ; positivity : 0 < 2 * (ξ * T.Pplus))]
    have a3 := abs_add_le (2 * (ξ * T.Pplus) * km - ‖kT‖ ^ 2) (‖kT‖ ^ 2)
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg ‖kT‖)] at a3
    linarith
  have hS2 : ‖kT‖ ^ 2 ≤ S := le_add_of_nonneg_left (abs_nonneg _)
  have hS0 : 0 ≤ S := (sq_nonneg _).trans hS2
  set b := 1 + S / T.m ^ 2 with hb
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have h1 : 1 + (2 * (δ * T.Pplus) / T.m ^ 2 * km) ^ 2 ≤ b ^ 2 := by
    have e : |2 * (δ * T.Pplus) / T.m ^ 2 * km| ≤ S / T.m ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (δ * T.Pplus) / T.m ^ 2), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hS1 (by positivity)
    have e2 := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs] at e2
    have e3 : 0 ≤ S / T.m ^ 2 := by positivity
    rw [hb]
    nlinarith
  have h2 : 1 + ‖T.m⁻¹ • kT‖ ^ 2 ≤ b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm), mul_pow, inv_pow, ← div_eq_inv_mul, hb]
    exact add_le_add_right (div_le_div_of_nonneg_right hS2 (by positivity)) 1
  have e1 : b ^ (-(3 / 2 : ℝ)) = (b ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have e2 : b ^ (-(3 / 2 : ℝ)) = b ^ (-(3 : ℝ) / 2) := by norm_num
  unfold treeDom
  calc (b ^ (-(3 / 2 : ℝ))) ^ (0 + 1 + 1) = (b ^ 2) ^ (-(3 / 2 : ℝ) / 2) * b ^ (-(3 : ℝ) / 2) := by
        rw [← e1, ← e2]; ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
        (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)) (by positivity) (by positivity)

/-- **[P4.h14.b5] Bounds of a leg density** `ρ` as a function of the plus fraction, with exponent `α`: for every
margin `δ > 0` a constant `C` with a uniform majorant bound for `ξ ∈ [δ, 1]`, the Hölder bound for
`ξ, ξ' ∈ [δ, 1 − δ]` with the same majorant, and continuity in `(k_T, k⁻)` at interior `ξ`. -/
def HolderDensity (T : TargetSubgraph nf) (α : ℝ) (ρ : LC → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    (∀ ξ ∈ Icc δ 1, ∀ km kT, ‖ρ ⟨ξ * T.Pplus, km, kT⟩‖ ≤ C * treeDom T δ km kT) ∧
    (∀ ξ ∈ Icc δ (1 - δ), ∀ ξ' ∈ Icc δ (1 - δ), ∀ km kT,
      ‖ρ ⟨ξ * T.Pplus, km, kT⟩ - ρ ⟨ξ' * T.Pplus, km, kT⟩‖ ≤ C * |ξ - ξ'| ^ α * treeDom T δ km kT) ∧
    ∀ ξ ∈ Icc δ (1 - δ), Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ρ ⟨ξ * T.Pplus, p.2, p.1⟩

/-- **[P4.h14.b6]** Finite sums of densities with [P4.h14.b5] have it. -/
theorem HolderDensity.sum {T : TargetSubgraph nf} {α : ℝ} {ι : Type*} (s : Finset ι) {ρ : ι → LC → ℂ}
    (h : ∀ i ∈ s, HolderDensity T α (ρ i)) : HolderDensity T α fun k => ∑ i ∈ s, ρ i k := by
  intro δ hδ
  classical
  choose! C hC0 hb hH hc using fun i (hi : i ∈ s) => h i hi δ hδ
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg hC0, fun ξ hξ km kT => ?_, fun ξ hξ ξ' hξ' km kT => ?_,
    fun ξ hξ => continuous_finsetSum s fun i hi => hc i hi ξ hξ⟩
  · rw [Finset.sum_mul]
    exact norm_sum_le_of_le s fun i hi => hb i hi ξ hξ km kT
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    exact norm_sum_le_of_le s fun i hi => hH i hi ξ hξ ξ' hξ' km kT

/-- **[P4.h14.b7]** Constant multiples of a density with [P4.h14.b5] have it. -/
theorem HolderDensity.const_mul {T : TargetSubgraph nf} {α : ℝ} {ρ : LC → ℂ} (h : HolderDensity T α ρ)
    (c : ℂ) : HolderDensity T α fun k => c * ρ k := by
  intro δ hδ
  obtain ⟨C, hC0, hb, hH, hc⟩ := h δ hδ
  refine ⟨‖c‖ * C, by positivity, fun ξ hξ km kT => ?_, fun ξ hξ ξ' hξ' km kT => ?_,
    fun ξ hξ => continuous_const.mul (hc ξ hξ)⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb ξ hξ km kT) (norm_nonneg _)
  · rw [← mul_sub, norm_mul, mul_assoc, mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hH ξ hξ ξ' hξ' km kT) (norm_nonneg _)

/-- **[P4.h14.b8] The two-leg amplitude at `![k, k]` has the bounds [P4.h14.b5]**, from [H3] `decay` at `N = 3/2` and
`holder` at `N = 2`, with the exponent `α` of `holder`. -/
theorem exists_holderDensity_amp {T : TargetSubgraph nf} (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ (l r : FieldKind nf)
      (spins : (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length) →
        (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
      (colors : (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length) →
        (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx),
      HolderDensity T α fun k => T.amp [(l, true), (r, false)] ![k, k] spins colors := by
  obtain ⟨α, hα, hα1, hhol⟩ := hT.holder
  obtain ⟨η, N₀, -, hη1, hN₀, hdec⟩ := hT.decayMargin.uniform
  have hP := T.Pplus_pos
  have hm := T.m_pos
  refine ⟨α, hα, hα1, fun l r spins colors δ hδ => ?_⟩
  obtain ⟨C₁, -, hC₁⟩ := hdec [(l, true), (r, false)] spins colors (3 / 2) hN₀.le
  obtain ⟨C₂, hC₂⟩ := hhol [(l, true), (r, false)] spins colors δ hδ 2
  have hks : ∀ (k : LC) (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length),
      (![k, k] : Fin 2 → LC) j = k := by
    intro k j; fin_cases j <;> rfl
  have hint : ∀ ξ ∈ Icc δ (1 - δ), ∀ km kT, T.InteriorConserving δ
      ([(l, true), (r, false)] : List (FieldKind nf × Bool))
      ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩] := by
    intro ξ hξ km kT
    have he : ξ * T.Pplus / T.Pplus = ξ := mul_div_cancel_right₀ _ hP.ne'
    exact CtGraphs.interiorConserving_two_leg_handbag T l r _ (by rw [he]; exact hξ.1)
      (by rw [he]; exact hξ.2) (mul_pos (hδ.trans_le hξ.1) hP)
  set c₀ : ℝ := (δ ^ (1 - η)) ^ 2 with hc₀
  have hc₀p : 0 < c₀ := pow_pos (Real.rpow_pos_of_pos hδ _) 2
  refine ⟨max (max C₁ 0 / c₀) (max C₂ 0 * 2 ^ α * 2), by positivity, ?_, ?_, ?_⟩
  · intro ξ hξ km kT
    have hξ0 : 0 < ξ := hδ.trans_le hξ.1
    have h := hC₁ ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩]
    have hw := decayWeight_le_treeDom T l r le_rfl hδ hξ.1 km kT
    have hw0 : 0 ≤ T.decayWeight (legs := [(l, true), (r, false)]) (3 / 2)
        ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩] := by
      unfold TargetSubgraph.decayWeight
      exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
    simp only [hks, Finset.prod_const, Finset.card_univ, Fintype.card_fin, List.length_cons,
      List.length_nil, mul_div_cancel_right₀ _ hP.ne', abs_of_pos hξ0] at h
    have hle : c₀ ≤ (ξ ^ (1 - η)) ^ 2 := by
      rw [hc₀]
      have := Real.rpow_le_rpow hδ.le hξ.1 (sub_nonneg.2 hη1)
      have h0 := Real.rpow_nonneg hδ.le (1 - η)
      gcongr
    have hA : c₀ * ‖T.amp [(l, true), (r, false)]
        ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩] spins colors‖ ≤
          max C₁ 0 * treeDom T δ km kT := by
      refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (h.trans ?_)
      exact (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hw0).trans
        (mul_le_mul_of_nonneg_left hw (le_max_right _ _))
    have hB : ‖T.amp [(l, true), (r, false)]
        ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩] spins colors‖ ≤
          max C₁ 0 / c₀ * treeDom T δ km kT := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀p, mul_comm]
      exact hA
    exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (treeDom_nonneg _ _ _ _))
  · intro ξ hξ ξ' hξ' km kT
    have h := hC₂ _ _ (hint ξ hξ km kT) (hint ξ' hξ' km kT)
    have hw := decayWeight_le_treeDom T l r (N := 2) (by norm_num) hδ hξ.1 km kT
    have hw' := decayWeight_le_treeDom T l r (N := 2) (by norm_num) hδ hξ'.1 km kT
    have hd : T.collinearDist (legs := [(l, true), (r, false)])
        ![(⟨ξ * T.Pplus, km, kT⟩ : LC), ⟨ξ * T.Pplus, km, kT⟩]
        ![(⟨ξ' * T.Pplus, km, kT⟩ : LC), ⟨ξ' * T.Pplus, km, kT⟩] = 2 * |ξ - ξ'| := by
      have he : |ξ * T.Pplus - ξ' * T.Pplus| / T.Pplus = |ξ - ξ'| := by
        rw [← sub_mul, abs_mul, abs_of_pos hP, mul_div_cancel_right₀ _ hP.ne']
      simp only [TargetSubgraph.collinearDist, hks, he, sub_self, abs_zero, norm_zero, zero_mul,
        zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, List.length_cons,
        List.length_nil, nsmul_eq_mul]
      norm_num
    rw [hd, Real.mul_rpow zero_le_two (abs_nonneg _)] at h
    have hr0 : 0 ≤ |ξ - ξ'| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    have h20 : (0 : ℝ) ≤ 2 ^ α := by positivity
    have hD0 := treeDom_nonneg T δ km kT
    have hnn : ∀ ks : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length → LC,
        0 ≤ T.decayWeight 2 ks := fun ks => by
      unfold TargetSubgraph.decayWeight
      exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
    refine h.trans ?_
    calc C₂ * (2 ^ α * |ξ - ξ'| ^ α) * (T.decayWeight 2 _ + T.decayWeight 2 _)
        ≤ max C₂ 0 * (2 ^ α * |ξ - ξ'| ^ α) * (treeDom T δ km kT + treeDom T δ km kT) := by
          refine mul_le_mul ?_ (add_le_add hw hw') (add_nonneg (hnn _) (hnn _)) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max C₂ 0 * 2 ^ α * 2 * (|ξ - ξ'| ^ α * treeDom T δ km kT) := by ring
      _ ≤ max (max C₁ 0 / c₀) (max C₂ 0 * 2 ^ α * 2) * (|ξ - ξ'| ^ α * treeDom T δ km kT) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hr0 hD0)
      _ = _ := by ring
  · intro ξ hξ
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    refine CtGraphs.continuousAt_amp_of_holder hT [(l, true), (r, false)] spins colors
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
        ![(⟨ξ * T.Pplus, p.2, p.1⟩ : LC), ⟨ξ * T.Pplus, p.2, p.1⟩]) p₀ ?_ hδ
      (Eventually.of_forall fun p => hint ξ hξ p.2 p.1)
    have hd : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
        T.collinearDist (legs := [(l, true), (r, false)])
          ![(⟨ξ * T.Pplus, p.2, p.1⟩ : LC), ⟨ξ * T.Pplus, p.2, p.1⟩]
          ![(⟨ξ * T.Pplus, p₀.2, p₀.1⟩ : LC), ⟨ξ * T.Pplus, p₀.2, p₀.1⟩]) := by
      simp only [TargetSubgraph.collinearDist, hks, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, List.length_cons, List.length_nil]
      fun_prop
    have h0 : T.collinearDist (legs := [(l, true), (r, false)])
        ![(⟨ξ * T.Pplus, p₀.2, p₀.1⟩ : LC), ⟨ξ * T.Pplus, p₀.2, p₀.1⟩]
        ![(⟨ξ * T.Pplus, p₀.2, p₀.1⟩ : LC), ⟨ξ * T.Pplus, p₀.2, p₀.1⟩] = 0 := by
      simp [TargetSubgraph.collinearDist]
    have := hd.tendsto p₀
    rwa [h0] at this

/-- **[P4.h14.b9] The tree PDF of a density with [P4.h14.b5]** is bounded on `[δ, 1]` and Hölder with
exponent `α` on `[δ, 1 − δ]`, for every `δ > 0`. -/
theorem HolderDensity.collinsTreePdf_bounds {T : TargetSubgraph nf} {α : ℝ} {ρ : LC → ℂ}
    (h : HolderDensity T α ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ ξ ∈ Icc δ 1, ‖collinsTreePdf T ρ ξ‖ ≤ C) ∧
      ∀ ξ ∈ Icc δ (1 - δ), ∀ ξ' ∈ Icc δ (1 - δ),
        ‖collinsTreePdf T ρ ξ - collinsTreePdf T ρ ξ'‖ ≤ C * |ξ - ξ'| ^ α := by
  obtain ⟨C, hC0, hb, hH, hc⟩ := h δ hδ
  have hD := integrable_treeDom T hδ
  set I : ℝ := ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ km : ℝ, treeDom T δ km kT with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => integral_nonneg fun _ => treeDom_nonneg _ _ _ _
  have key : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ) (B : ℝ),
      (∀ kT km, ‖g kT km‖ ≤ B * treeDom T δ km kT) → ‖∫ kT, ∫ km, g kT km‖ ≤ B * I := by
    intro g B hg
    have hin : ∀ᵐ kT : EuclideanSpace ℝ (Fin 2),
        ‖∫ km, g kT km‖ ≤ B * ∫ km, treeDom T δ km kT := by
      filter_upwards [hD.prod_right_ae] with kT hk
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hk.const_mul B) (Eventually.of_forall (hg kT))
    rw [hI, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hD.integral_prod_left.const_mul B) hin
  have hint : ∀ ξ ∈ Icc δ (1 - δ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ρ ⟨ξ * T.Pplus, p.2, p.1⟩) := fun ξ hξ =>
    (hD.const_mul C).mono' (hc ξ hξ).aestronglyMeasurable
      (Eventually.of_forall fun p => hb ξ ⟨hξ.1, hξ.2.trans (by linarith)⟩ p.2 p.1)
  set c : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹
  refine ⟨‖c‖ * (C * I), by positivity, fun ξ hξ => ?_, fun ξ hξ ξ' hξ' => ?_⟩
  · unfold collinsTreePdf
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (key _ C fun kT km => hb ξ hξ km kT) (norm_nonneg _)
  · unfold collinsTreePdf
    rw [← mul_sub, norm_mul]
    have hs := integral_integral_sub (hint ξ hξ) (hint ξ' hξ')
    simp only at hs
    rw [← hs]
    calc _ ≤ ‖c‖ * (C * |ξ - ξ'| ^ α * I) :=
          mul_le_mul_of_nonneg_left (key _ _ fun kT km => hH ξ hξ ξ' hξ' km kT) (norm_nonneg _)
      _ = _ := by ring

/-- **[P4.h14.b10] Endpoint form for [P4.h14.a2]:** for `x ∈ (0, 1)` a function bounded on every `[δ, 1]` and
Hölder on every `[δ, 1 − δ]` is bounded on `[x, 1]`, continuous on `(x, 1)`, and Hölder at `x` up to `y = 1`. -/
theorem exists_holderAt_of_interior {f : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ (∀ ξ ∈ Icc δ 1, ‖f ξ‖ ≤ C) ∧
      ∀ ξ ∈ Icc δ (1 - δ), ∀ ξ' ∈ Icc δ (1 - δ), ‖f ξ - f ξ'‖ ≤ C * |ξ - ξ'| ^ α)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ F L : ℝ, 0 ≤ L ∧ (∀ y ∈ Icc x 1, ‖f y‖ ≤ F) ∧
      (∀ y ∈ Icc x 1, ‖f y - f x‖ ≤ L * (y - x) ^ α) ∧ ContinuousOn f (Ioo x 1) := by
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  set δ := min x ((1 - x) / 2) with hδdef
  have hδ : 0 < δ := lt_min hx.1 (by linarith)
  have hδx : δ ≤ x := min_le_left _ _
  have hδ1 : δ ≤ (1 - x) / 2 := min_le_right _ _
  obtain ⟨C, hC0, hb, hH⟩ := h δ hδ
  set c : ℝ := ((1 - x) / 2) ^ α with hc
  have hcp : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  have hbx : ∀ y ∈ Icc x 1, ‖f y‖ ≤ C := fun y hy => hb y ⟨hδx.trans hy.1, hy.2⟩
  refine ⟨C, C + 2 * C / c, by positivity, hbx, fun y hy => ?_, fun y hy => ?_⟩
  · have hr : 0 ≤ (y - x) ^ α := Real.rpow_nonneg (sub_nonneg.2 hy.1) _
    rcases le_or_gt y (1 - δ) with hy1 | hy1
    · have h1 := hH y ⟨hδx.trans hy.1, hy1⟩ x ⟨hδx, by linarith⟩
      rw [abs_of_nonneg (sub_nonneg.2 hy.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr)
    · have h2 : c ≤ (y - x) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα.le
      calc ‖f y - f x‖ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith [hbx y hy, hbx x ⟨le_rfl, hx.2.le⟩]
        _ = 2 * C / c * c := (div_mul_cancel₀ _ hcp.ne').symm
        _ ≤ 2 * C / c * (y - x) ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) hr
  · refine ContinuousAt.continuousWithinAt ?_
    have hy0 : 0 < y := hx.1.trans hy.1
    set δ' := min y (1 - y) / 2 with hδ'
    have hm : 0 < min y (1 - y) := lt_min hy0 (sub_pos.2 hy.2)
    have h1 : δ' < y := by have := min_le_left y (1 - y); rw [hδ']; linarith
    have h2 : y < 1 - δ' := by have := min_le_right y (1 - y); rw [hδ']; linarith
    obtain ⟨C', -, -, hH'⟩ := h δ' (half_pos hm)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t => C' * |t - y| ^ α) (𝓝 y) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => |t - y|) (𝓝 y) (𝓝 0) := by
        have : Continuous fun t : ℝ => |t - y| := by fun_prop
        simpa using this.tendsto y
      simpa [Real.zero_rpow hα.ne'] using (h0.rpow_const (Or.inr hα.le)).const_mul C'
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [Icc_mem_nhds h1 h2] with t ht
    exact hH' t ht y ⟨h1.le, h2.le⟩

/-- **[P4.h14.b] The tree PDFs `f⁰` under H3** ([P4.h4]): one exponent `α ∈ (0, 1]` such that for every quark or
antiquark flavour and `x ∈ (0, 1)`, `f⁰` is bounded on `[x, 1]`, Hölder at `x` with exponent `α`, and continuous
on `(x, 1)`. These are the hypotheses on `f` in [P4.h14.a2]. -/
theorem exists_treePdf_holderAt {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ (f : Fin th.nf) (anti : Bool) (μf μr x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      ∃ F L : ℝ, 0 ≤ L ∧
        (∀ y ∈ Icc x 1, ‖pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr y‖ ≤ F) ∧
        (∀ y ∈ Icc x 1, ‖pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr y -
          pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr x‖ ≤ L * (y - x) ^ α) ∧
        ContinuousOn (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) (Ioo x 1) := by
  obtain ⟨α, hα, hα1, hamp⟩ := exists_holderDensity_amp hT
  refine ⟨α, hα, hα1, fun f anti μf μr x hx => ?_⟩
  have hq : HolderDensity T α (T.treeQuarkDensity f) :=
    HolderDensity.sum _ fun c _ => HolderDensity.sum _ fun i _ => HolderDensity.sum _ fun j _ =>
      (hamp _ _ _ _).const_mul _
  have ha : HolderDensity T α (T.treeAntiquarkDensity f) :=
    HolderDensity.sum _ fun c _ => HolderDensity.sum _ fun i _ => HolderDensity.sum _ fun j _ =>
      (hamp _ _ _ _).const_mul _
  cases anti
  · have he : pdf ren T 0 (.quark f) μf μr = collinsTreePdf T (T.treeQuarkDensity f) :=
      funext fun ξ => (pdf_tree_eq_collins ren hren T f μf μr ξ).1
    simp only [Bool.false_eq_true, ↓reduceIte, he]
    exact exists_holderAt_of_interior hα (fun δ hδ => hq.collinsTreePdf_bounds hδ) hx
  · have he : pdf ren T 0 (.antiquark f) μf μr = collinsTreePdf T (T.treeAntiquarkDensity f) :=
      funext fun ξ => (pdf_tree_eq_collins ren hren T f μf μr ξ).2
    simp only [↓reduceIte, he]
    exact exists_holderAt_of_interior hα (fun δ hδ => ha.collinsTreePdf_bounds hδ) hx

end DISFact
