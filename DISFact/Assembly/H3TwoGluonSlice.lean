import DISFact.Assembly.H3TwoPole
import DISFact.Assembly.H3TwoGluonPole
import DISFact.Assembly.H3TwoGluonWeight
import DISFact.Assembly.WilsonTwoSlice

/-!
# [H3.y1–y14] The bounds at two poles for a slice of the target amplitude

`SliceLegs` collects what the three placements of two target gluons have in common: linear leg momenta, plus momenta that
depend only on the pole variables, and the weights of `gluon_zero`. For such a slice the clause gives the bounds
`TwoPoleBound` [H3.w4]: size `G(y) h(s) h(t)` and difference `G(y) |t|^κ h(s)`, `h` a power `> −1` of the distance to the end
points (B165, "Plus integrals").
-/

namespace DISFact

namespace OrderTwo

open Filter MeasureTheory Set Topology OrderOne

/-- **[H3.y1]** Distance of a pole variable to the end points `A`, `±P`, `A ± P`, at most `min(A, P − A)`. -/
noncomputable def poleDist (P A s : ℝ) : ℝ :=
  min (min A (P - A)) (min |s - A| (min |s - P| (min |s + P| (min |s - (A - P)| |s - (A + P)|))))

/-- **[H3.y1c]** The distance [H3.y1] is at most each of its entries. -/
theorem poleDist_facts (P A s : ℝ) : poleDist P A s ≤ A ∧ poleDist P A s ≤ P - A ∧ poleDist P A s ≤ |s - A| ∧
    poleDist P A s ≤ |s - P| ∧ poleDist P A s ≤ |s + P| ∧ poleDist P A s ≤ |s - (A - P)| ∧
    poleDist P A s ≤ |s - (A + P)| := by
  have h : poleDist P A s ≤ poleDist P A s := le_rfl
  conv at h => rhs; unfold poleDist
  simp only [le_min_iff] at h
  tauto

/-- **[H3.y1d]** The distance [H3.y1] is nonnegative. -/
theorem poleDist_nonneg {P A : ℝ} (hA : 0 ≤ A) (hAP : A ≤ P) (s : ℝ) : 0 ≤ poleDist P A s := by
  unfold poleDist
  have : 0 ≤ P - A := by linarith
  positivity

/-- **[H3.y1e]** The distance [H3.y1] is continuous. -/
theorem continuous_poleDist (P A : ℝ) : Continuous (poleDist P A) := by
  unfold poleDist; fun_prop

/-- **[H3.y1a]** Away from the end points: near the poles. -/
theorem half_le_poleDist {P A s : ℝ} (hA : 0 < A) (hAP : A < P) (hs : |s| ≤ min A (P - A) / 4) :
    min A (P - A) / 2 ≤ poleDist P A s := by
  have h1 := min_le_left A (P - A)
  have h2 := min_le_right A (P - A)
  have h0 : 0 < min A (P - A) := lt_min hA (by linarith)
  obtain ⟨h3, h4⟩ := abs_le.1 hs
  unfold poleDist
  refine le_min (by linarith) (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
  · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

/-- **[H3.y1b]** Almost every pole variable is off the end points. -/
theorem ae_poleDist_pos {P A : ℝ} (hA : 0 < A) (hAP : A < P) : ∀ᵐ s : ℝ, 0 < poleDist P A s := by
  have hfin : ({A, P, -P, A - P, A + P} : Set ℝ).Finite := by simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)] with s hs
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
  obtain ⟨p1, p2, p3, p4, p5⟩ := hs
  unfold poleDist
  exact lt_min (lt_min hA (by linarith)) (lt_min (abs_pos.2 (sub_ne_zero.2 p1)) (lt_min (abs_pos.2 (sub_ne_zero.2 p2))
    (lt_min (abs_pos.2 fun h => p3 (by linarith)) (lt_min (abs_pos.2 (sub_ne_zero.2 p4)) (abs_pos.2 (sub_ne_zero.2 p5))))))

/-- **[H3.y2]** Growth at the end points: `(dist/P)^{−γ}` on `|s| ≤ 2P`. -/
noncomputable def edgeMaj (P A γ : ℝ) (s : ℝ) : ℝ :=
  (Icc (-(2 * P)) (2 * P)).indicator (fun s => (poleDist P A s / P) ^ (-γ)) s

/-- **[H3.y2b]** [H3.y2] is nonnegative. -/
theorem edgeMaj_nonneg {P A : ℝ} (hA : 0 < A) (hAP : A < P) (γ s : ℝ) : 0 ≤ edgeMaj P A γ s :=
  indicator_nonneg (fun s _ => Real.rpow_nonneg (div_nonneg (poleDist_nonneg hA.le hAP.le s) (by linarith)) _) s

/-- **[H3.y2c]** A power of a minimum is at most the sum of the powers. -/
theorem min_rpow_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min x y ^ r ≤ x ^ r + y ^ r := by
  rcases min_choice x y with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)

/-- **[H3.y2a]** [H3.y2] is integrable for `γ < 1`. -/
theorem integrable_edgeMaj {P A γ : ℝ} (hA : 0 < A) (hAP : A < P) (hγ : γ < 1) : Integrable (edgeMaj P A γ) := by
  have hP : 0 < P := hA.trans hAP
  have hI : MeasurableSet (Icc (-(2 * P)) (2 * P)) := measurableSet_Icc
  have h1 : ∀ c : ℝ, |c| ≤ 2 * P → IntegrableOn (fun s : ℝ => |s - c| ^ (-γ)) (Icc (-(2 * P)) (2 * P)) := by
    intro c hc
    have h := ((integrableOn_treePole_majorant (a := 5 * P) (α := 1 - γ) (by linarith) (by linarith) 1).integrable_indicator
      measurableSet_Ioo).comp_sub_right c
    refine h.integrableOn.congr_fun (fun s hs => ?_) hI
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    have hm : s - c ∈ Ioo (-(5 * P)) (5 * P) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [indicator_of_mem hm, one_mul]
    congr 1; ring
  have a0 : |A| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have a1 : |P| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |-P| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have a3 : |A - P| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have a4 : |A + P| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have hc : IntegrableOn (fun _ : ℝ => min A (P - A) ^ (-γ)) (Icc (-(2 * P)) (2 * P)) :=
    integrableOn_const (by simp)
  have hs := (hc.add ((h1 _ a0).add ((h1 _ a1).add ((h1 _ a2).add ((h1 _ a3).add (h1 _ a4)))))).div_const (P ^ (-γ))
  refine IntegrableOn.integrable_indicator ?_ hI
  refine Integrable.mono' hs ?_ (ae_of_all _ fun s => ?_)
  · exact (((continuous_poleDist P A).measurable.div_const P).pow_const (-γ)).aestronglyMeasurable
  · have hD := poleDist_nonneg hA.le hAP.le s
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hD hP.le) _), Real.div_rpow hD hP.le]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hP.le _)
    have hm : 0 ≤ min A (P - A) := le_min hA.le (by linarith)
    simp only [Pi.add_apply, sub_neg_eq_add]
    unfold poleDist
    refine (min_rpow_le hm (by positivity)).trans (add_le_add_right ?_ _)
    refine (min_rpow_le (by positivity) (by positivity)).trans (add_le_add_right ?_ _)
    refine (min_rpow_le (by positivity) (by positivity)).trans (add_le_add_right ?_ _)
    refine (min_rpow_le (by positivity) (by positivity)).trans (add_le_add_right ?_ _)
    exact min_rpow_le (by positivity) (by positivity)

/-- **[H3.y3] The difference bound inside the margin** in one variable: `x` is the distance to the end points over `P`, `r` the
distance to the pole. -/
theorem holder_pair_le {C W M θ α β x q P r d e w w' n : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) (hP : 0 < P) (hr : 0 ≤ r) (hd : 0 ≤ d) (hdr : d ≤ 2 * r / P) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hw' : 0 ≤ w') (hβ1 : β ≤ 1) (hM : 0 ≤ M) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθM : θ * (M + 1) ≤ β / 2)
    (hW : w * e ^ (1 - θ) ≤ W) (hW' : w' * e ^ (1 - θ) ≤ W)
    (hn : n ≤ C * min ((x ^ (1 - β) * q ^ (1 - β))⁻¹ * e) ((x / 2) ^ (-M) * d ^ α) * (w + w')) :
    n ≤ 2 * C * q ^ (-(1 - β)) * 2 ^ (θ * M) * (2 / P) ^ (θ * α) * W * (r ^ (θ * α) * x ^ (-(1 - β / 2))) := by
  have hp : 0 < x ^ (1 - β) * q ^ (1 - β) := by positivity
  have h1 := TargetSubgraph.min_size_holder_le (M := M) (α := α) hp he (half_pos hx) hd hθ hθ1
  have h2 : (x ^ (1 - β) * q ^ (1 - β)) ^ (-(1 - θ)) ≤ x ^ (-((1 - β) * (1 - θ))) * q ^ (-(1 - β)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le, ← Real.rpow_mul hq.le]
    refine mul_le_mul (le_of_eq (by congr 1; ring)) (Real.rpow_le_rpow_of_exponent_ge hq hq1 ?_) (by positivity)
      (by positivity)
    nlinarith [mul_nonneg hθ (sub_nonneg.2 hβ1)]
  have h3 : (x / 2) ^ (-(θ * M)) = x ^ (-(θ * M)) * 2 ^ (θ * M) := by
    rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have h4 : d ^ (θ * α) ≤ (2 / P) ^ (θ * α) * r ^ (θ * α) := by
    rw [← Real.mul_rpow (by positivity) hr]
    exact Real.rpow_le_rpow hd (hdr.trans_eq (by ring)) (by positivity)
  have h5 : x ^ (-((1 - β) * (1 - θ))) * x ^ (-(θ * M)) ≤ x ^ (-(1 - β / 2)) := by
    rw [← Real.rpow_add hx]
    refine Real.rpow_le_rpow_of_exponent_ge hx hx1 ?_
    nlinarith [mul_nonneg hθ (sub_nonneg.2 hβ1)]
  have hs : e ^ (1 - θ) * (w + w') ≤ 2 * W := by linarith [mul_comm (e ^ (1 - θ)) (w + w'), add_mul w w' (e ^ (1 - θ))]
  have hW0 : 0 ≤ W := (mul_nonneg hw (Real.rpow_nonneg he _)).trans hW
  calc n ≤ C * ((x ^ (1 - β) * q ^ (1 - β)) ^ (-(1 - θ)) * e ^ (1 - θ) * ((x / 2) ^ (-(θ * M)) * d ^ (θ * α))) * (w + w') :=
        hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (add_nonneg hw hw'))
    _ = C * ((x ^ (1 - β) * q ^ (1 - β)) ^ (-(1 - θ)) * ((x / 2) ^ (-(θ * M)) * d ^ (θ * α))) * (e ^ (1 - θ) * (w + w')) := by ring
    _ ≤ C * ((x ^ (-((1 - β) * (1 - θ))) * q ^ (-(1 - β))) *
        ((x ^ (-(θ * M)) * 2 ^ (θ * M)) * ((2 / P) ^ (θ * α) * r ^ (θ * α)))) * (2 * W) := by
        rw [h3]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 (by positivity))
          (by positivity) (by positivity)) hC) hs (by positivity) (by positivity)
    _ = 2 * C * q ^ (-(1 - β)) * 2 ^ (θ * M) * (2 / P) ^ (θ * α) * W *
        (r ^ (θ * α) * (x ^ (-((1 - β) * (1 - θ))) * x ^ (-(θ * M)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)

/-- **[H3.y4] The difference bound outside the margin**, `x P ≤ 2r`: from the size alone. -/
theorem size_pair_le {C W M θ α β x q P r n n' : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : 0 < q) (hP : 0 < P) (hr : 0 ≤ r) (hxr : x * P ≤ 2 * r) (hM : 0 ≤ M) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ)
    (hθM : θ * (M + 1) ≤ β / 2) (h1 : n ≤ C * W * (x ^ (-(1 - β)) * q ^ (-(1 - β))))
    (h2 : n' ≤ C * W * (x ^ (-(1 - β)) * q ^ (-(1 - β)))) :
    n + n' ≤ 2 * C * q ^ (-(1 - β)) * 2 ^ (θ * M) * (2 / P) ^ (θ * α) * W * (r ^ (θ * α) * x ^ (-(1 - β / 2))) := by
  have h3 : 1 ≤ (2 / P) ^ (θ * α) * r ^ (θ * α) * x ^ (-(θ * α)) := by
    rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, ← Real.mul_rpow (by positivity) hr,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.one_le_rpow ?_ (by positivity)
    rw [show 2 / P * r * x⁻¹ = 2 * r / (x * P) by field_simp]
    exact (one_le_div (by positivity)).2 hxr
  have h4 : (1 : ℝ) ≤ 2 ^ (θ * M) := Real.one_le_rpow (by norm_num) (by positivity)
  have h5 : x ^ (-(1 - β)) * x ^ (-(θ * α)) ≤ x ^ (-(1 - β / 2)) := by
    rw [← Real.rpow_add hx]
    refine Real.rpow_le_rpow_of_exponent_ge hx hx1 ?_
    nlinarith [mul_nonneg hθ hM, mul_le_mul_of_nonneg_left hα1 hθ]
  have h6 : 1 ≤ 2 ^ (θ * M) * ((2 / P) ^ (θ * α) * r ^ (θ * α) * x ^ (-(θ * α))) := one_le_mul_of_one_le_of_one_le h4 h3
  calc n + n' ≤ 2 * C * W * q ^ (-(1 - β)) * x ^ (-(1 - β)) * 1 := by linarith
    _ ≤ 2 * C * W * q ^ (-(1 - β)) * x ^ (-(1 - β)) *
        (2 ^ (θ * M) * ((2 / P) ^ (θ * α) * r ^ (θ * α) * x ^ (-(θ * α)))) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 2 * C * q ^ (-(1 - β)) * 2 ^ (θ * M) * (2 / P) ^ (θ * α) * W *
        (r ^ (θ * α) * (x ^ (-(1 - β)) * x ^ (-(θ * α)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)

variable {nf : ℕ}

/-- **[H3.y5]** All legs are inside the support with margin `δ`, and the legs outside `S` are off zero plus momentum. -/
def LegsIn {n : ℕ} (P : ℝ) (S : Finset (Fin n)) (pl : Fin n → ℝ → ℝ → ℝ) (δ s t : ℝ) : Prop :=
  ∀ j, |pl j s t| ≤ P - δ ∧ (j ∉ S → δ ≤ |pl j s t|)

/-- **[H3.y5a]** One leg is outside the support. -/
def LegsOut {n : ℕ} (P : ℝ) (pl : Fin n → ℝ → ℝ → ℝ) (s t : ℝ) : Prop := ∃ j, P < |pl j s t|

/-- **[H3.y6]** The weight of the gluon minus momenta: `1 + (|g₁⁻| + |g₂⁻|) P/m²`. -/
noncomputable def gluonOmega (T : TargetSubgraph nf) (y : TwoVar) : ℝ :=
  1 + (|y.2.1.1| + |y.2.2.1|) * T.Pplus / T.m ^ 2

/-- **[H3.y7] Slices with two target gluons:** `K⁺ = A`, `pl` the plus momenta of the legs, `S` the gluon legs. -/
structure SliceLegs (T : TargetSubgraph nf) (A : ℝ) (legs : List (FieldKind nf × Bool)) (S : Finset (Fin legs.length))
    (pl : Fin legs.length → ℝ → ℝ → ℝ) (ks : TwoVar → ℝ → ℝ → Fin legs.length → LC) : Prop where
  S_ne : S.Nonempty
  S_gluon : ∀ i ∈ S, (legs.get i).1 = FieldKind.gluon
  plus_eq : ∀ y s t j, (ks y s t j).plus = pl j s t
  total : ∀ y s t, ∑ j with (legs.get j).2 = true, (ks y s t j).plus = A
  cons : ∀ y s t, (∑ j with (legs.get j).2 = true, (ks y s t j).plus) =
        ∑ j with (legs.get j).2 = false, (ks y s t j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks y s t j).minus) =
        ∑ j with (legs.get j).2 = false, (ks y s t j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks y s t j).perp) =
        ∑ j with (legs.get j).2 = false, (ks y s t j).perp
  cont_plus : ∀ j, Continuous fun q : ℝ × ℝ => pl j q.1 q.2
  cont_minus : ∀ j, Continuous fun q : TwoVar × ℝ × ℝ => (ks q.1 q.2.1 q.2.2 j).minus
  cont_perp : ∀ j, Continuous fun q : TwoVar × ℝ × ℝ => (ks q.1 q.2.1 q.2.2 j).perp
  null : ∀ᵐ q : ℝ × ℝ, ∀ j, |pl j q.1 q.2| ≠ T.Pplus
  near₁ : ∀ s, 0 < poleDist T.Pplus A s →
    (∀ t, |t| < poleDist T.Pplus A s / 2 → LegsIn T.Pplus S pl (poleDist T.Pplus A s / 2) s t) ∨
      ∀ t, |t| < poleDist T.Pplus A s / 2 → LegsOut T.Pplus pl s t
  near₂ : ∀ t, 0 < poleDist T.Pplus A t →
    (∀ s, |s| < poleDist T.Pplus A t / 2 → LegsIn T.Pplus S pl (poleDist T.Pplus A t / 2) s t) ∨
      ∀ s, |s| < poleDist T.Pplus A t / 2 → LegsOut T.Pplus pl s t
  far : ∀ s t, 2 * T.Pplus < |s| ∨ 2 * T.Pplus < |t| → LegsOut T.Pplus pl s t
  quark : ∀ s t b : ℝ, 0 ≤ b → (poleDist T.Pplus A s / T.Pplus) ^ b * (poleDist T.Pplus A t / T.Pplus) ^ b ≤
    ∏ j ∈ Sᶜ, |pl j s t / T.Pplus| ^ b
  dist₁ : ∀ y s t, T.collinearDist (ks y s t) (ks y s 0) ≤ 2 * |t| / T.Pplus
  dist₂ : ∀ y s t, T.collinearDist (ks y s t) (ks y 0 t) ≤ 2 * |s| / T.Pplus
  weight_y : ∀ ρ y s t, T.totalWeight 30 (ks y s t) * T.gluonMinusWeight ρ S (ks y s t) =
    legZ T.m ⟨A, y.1.1, y.1.2⟩ ^ (-30 : ℝ) * gluonOmega T y ^ (-ρ)
  weight_le : ∀ σ, 0 ≤ σ → σ ≤ 2 → ∀ y s t, T.decayWeight 30 (ks y s t) *
    (legZ T.m ⟨A, y.1.1, y.1.2⟩ ^ (-15 : ℝ) * gluonOmega T y ^ (-σ)) ≤ 64 ^ 3 * twoMaj (2 * (A / 3) / T.m ^ 2) T.m σ y

section

variable {T : TargetSubgraph nf} {A : ℝ} {legs : List (FieldKind nf × Bool)} {S : Finset (Fin legs.length)}
  {pl : Fin legs.length → ℝ → ℝ → ℝ} {ks : TwoVar → ℝ → ℝ → Fin legs.length → LC}

/-- **[H3.y8]** Outside the support the amplitude vanishes. -/
theorem SliceLegs.amp_eq_zero (L : SliceLegs T A legs S pl ks) (hT : T.CollinearScaling) {s t : ℝ}
    (h : LegsOut T.Pplus pl s t) (y : TwoVar) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) : T.amp legs (ks y s t) spins colors = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := h
  have := hT.leg_support _ _ _ _ hne j
  rw [L.plus_eq] at this
  exact absurd this (not_le.2 hj)

/-- **[H3.y9]** Inside the support the slice is in the region [H3.d3m] of the clause. -/
theorem SliceLegs.conserving (L : SliceLegs T A legs S pl ks) {δ s t : ℝ}
    (h : LegsIn T.Pplus S pl δ s t) (y : TwoVar) :
    T.GluonSetConserving (min A (T.Pplus - A) / T.Pplus) (δ / T.Pplus) legs S (ks y s t) := by
  have hP := T.Pplus_pos
  have e : δ / T.Pplus * T.Pplus = δ := div_mul_cancel₀ _ hP.ne'
  refine ⟨L.S_ne, L.S_gluon, ?_, ?_, fun j => ?_, fun j hj => ?_, L.cons y s t⟩
  · rw [L.total]; exact div_le_div_of_nonneg_right (min_le_left _ _) hP.le
  · rw [L.total, div_le_iff₀ hP, sub_mul, div_mul_cancel₀ _ hP.ne', one_mul]
    linarith [min_le_right A (T.Pplus - A)]
  · rw [L.plus_eq, sub_mul, e, one_mul]; exact (h j).1
  · rw [L.plus_eq, e]; exact (h j).2 hj

/-- **[H3.y10]** Off the boundary the slice is inside or outside the support. -/
theorem SliceLegs.inside_or_out (L : SliceLegs T A legs S pl ks) (hA : 0 < A) (hAP : A < T.Pplus) {s t : ℝ}
    (hs : 0 < poleDist T.Pplus A s) (ht : 0 < poleDist T.Pplus A t) (hn : ∀ j, |pl j s t| ≠ T.Pplus) :
    (∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ s t) ∨ LegsOut T.Pplus pl s t := by
  have hP := T.Pplus_pos
  by_cases ho : LegsOut T.Pplus pl s t
  · exact Or.inr ho
  left
  simp only [LegsOut, not_exists, not_lt] at ho
  have hq := L.quark s t 1 zero_le_one
  simp only [Real.rpow_one] at hq
  have hpos : 0 < ∏ j ∈ Sᶜ, |pl j s t / T.Pplus| := lt_of_lt_of_le (by positivity) hq
  have hne : ∀ j, j ∉ S → 0 < |pl j s t| := fun j hj => by
    have h1 := Finset.prod_ne_zero_iff.1 hpos.ne' j (Finset.mem_compl.2 hj)
    refine abs_pos.2 fun h0 => h1 (by simp [h0])
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, |pl j s t| ≤ T.Pplus - δ ∧ (j ∉ S → δ ≤ |pl j s t|) := by
    refine eventually_all.2 fun j => ?_
    have h1 : ∀ᶠ δ : ℝ in 𝓝 0, δ < T.Pplus - |pl j s t| :=
      gt_mem_nhds (sub_pos.2 (lt_of_le_of_ne (ho j) (hn j)))
    refine (h1.filter_mono nhdsWithin_le_nhds).and ?_ |>.mono fun δ hδ => ⟨by linarith [hδ.1], hδ.2⟩
    by_cases hj : j ∈ S
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact ((gt_mem_nhds (hne j hj)).filter_mono nhdsWithin_le_nhds).mono fun δ hδ _ => hδ.le
  obtain ⟨δ, hδ, h⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, h, hδ⟩

/-- **[H3.y11] Continuity of the slice inside the support**, zero gluon plus momenta included. -/
theorem SliceLegs.continuousOn (L : SliceLegs T A legs S pl ks) (hT : T.CollinearScaling) (hA : 0 < A) (hAP : A < T.Pplus)
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx) (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    ContinuousOn (fun q : TwoVar × ℝ × ℝ => T.amp legs (ks q.1 q.2.1 q.2.2) spins colors)
      {q | ∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ q.2.1 q.2.2} := by
  have hP := T.Pplus_pos
  obtain ⟨α, hα, -, H⟩ := hT.gluon_zero
  obtain ⟨β, ρ, M, C, -, -, -, -, hC⟩ := H legs spins colors (min A (T.Pplus - A) / T.Pplus)
    (div_pos (lt_min hA (by linarith)) hP) 0
  rintro q₀ ⟨δ, hδ, hq₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  have cp : ∀ j, Continuous fun q : TwoVar × ℝ × ℝ => (ks q.1 q.2.1 q.2.2 j).plus := fun j => by
    simp only [L.plus_eq]; exact (L.cont_plus j).comp continuous_snd
  have hev : ∀ᶠ q : TwoVar × ℝ × ℝ in 𝓝 q₀, LegsIn T.Pplus S pl (δ / 2) q.2.1 q.2.2 := by
    refine eventually_all.2 fun j => ?_
    have c : ContinuousAt (fun q : TwoVar × ℝ × ℝ => |pl j q.2.1 q.2.2|) q₀ :=
      ((L.cont_plus j).comp continuous_snd).abs.continuousAt
    have h1 := c.eventually (gt_mem_nhds (show |pl j q₀.2.1 q₀.2.2| < T.Pplus - δ / 2 by linarith [(hq₀ j).1]))
    by_cases hj : j ∈ S
    · exact h1.mono fun q hq => ⟨hq.le, fun h => absurd hj h⟩
    · have h2 := c.eventually (lt_mem_nhds (show δ / 2 < |pl j q₀.2.1 q₀.2.2| by linarith [(hq₀ j).2 hj]))
      exact (h1.and h2).mono fun q hq => ⟨hq.1.le, fun _ => hq.2.le⟩
  have hq₀' : LegsIn T.Pplus S pl (δ / 2) q₀.2.1 q₀.2.2 :=
    fun j => ⟨by linarith [(hq₀ j).1], fun hj => by linarith [(hq₀ j).2 hj]⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let D : TwoVar × ℝ × ℝ → ℝ := fun q => C * (δ / 2 / T.Pplus) ^ (-M) *
    T.collinearDist (ks q.1 q.2.1 q.2.2) (ks q₀.1 q₀.2.1 q₀.2.2) ^ α * (1 + 1)
  have hD : Continuous D := by
    have hdist : Continuous fun q : TwoVar × ℝ × ℝ => T.collinearDist (ks q.1 q.2.1 q.2.2) (ks q₀.1 q₀.2.1 q₀.2.2) := by
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((((cp j).sub continuous_const).abs.div_const _).add
        ((((L.cont_minus j).sub continuous_const).abs.mul continuous_const).div_const _)).add
        (((L.cont_perp j).sub continuous_const).norm.div_const _)
    exact (continuous_const.mul (hdist.rpow_const fun _ => Or.inr hα.le)).mul continuous_const
  have hD0 : D q₀ = 0 := by
    simp [D, TargetSubgraph.collinearDist, Real.zero_rpow hα.ne']
  have hlim : Tendsto D (𝓝 q₀) (𝓝 0) := by
    have := hD.tendsto q₀
    rwa [hD0] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hev] with q hq
  have := (hC S (δ / 2 / T.Pplus) (by positivity)).2 _ _ (L.conserving hq q.1) (L.conserving hq₀' q₀.1)
  rwa [T.decayWeight_zero, T.decayWeight_zero] at this

/-- **[H3.y12] Measurability of the slice** along a continuous map that is almost everywhere off the boundary. -/
theorem SliceLegs.aestronglyMeasurable (L : SliceLegs T A legs S pl ks) (hT : T.CollinearScaling) (hA : 0 < A)
    (hAP : A < T.Pplus) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {r : X → TwoVar × ℝ × ℝ} (hr : Continuous r)
    (hae : ∀ᵐ x ∂μ, (∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ (r x).2.1 (r x).2.2) ∨ LegsOut T.Pplus pl (r x).2.1 (r x).2.2) :
    AEStronglyMeasurable (fun x => T.amp legs (ks (r x).1 (r x).2.1 (r x).2.2) spins colors) μ := by
  set U : Set X := {x | ∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ (r x).2.1 (r x).2.2} with hU
  have hUo : IsOpen U := by
    rw [isOpen_iff_eventually]
    rintro x ⟨δ, hδ, hx⟩
    have : ∀ᶠ z in 𝓝 x, LegsIn T.Pplus S pl (δ / 2) (r z).2.1 (r z).2.2 := by
      refine eventually_all.2 fun j => ?_
      have c : ContinuousAt (fun z => |pl j (r z).2.1 (r z).2.2|) x :=
        ((L.cont_plus j).comp (continuous_snd.comp hr)).abs.continuousAt
      have h1 := c.eventually (gt_mem_nhds (show |pl j (r x).2.1 (r x).2.2| < T.Pplus - δ / 2 by linarith [(hx j).1]))
      by_cases hj : j ∈ S
      · exact h1.mono fun q hq => ⟨hq.le, fun h => absurd hj h⟩
      · have h2 := c.eventually (lt_mem_nhds (show δ / 2 < |pl j (r x).2.1 (r x).2.2| by linarith [(hx j).2 hj]))
        exact (h1.and h2).mono fun q hq => ⟨hq.1.le, fun _ => hq.2.le⟩
    exact this.mono fun z hz => ⟨δ / 2, half_pos hδ, hz⟩
  have hc : ContinuousOn (fun x => T.amp legs (ks (r x).1 (r x).2.1 (r x).2.2) spins colors) U :=
    (L.continuousOn hT hA hAP spins colors).comp hr.continuousOn fun x hx => hx
  refine ((aestronglyMeasurable_indicator_iff hUo.measurableSet).2 (hc.aestronglyMeasurable hUo.measurableSet)).congr ?_
  filter_upwards [hae] with x hx
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU]
    exact (L.amp_eq_zero hT (hx.resolve_left hxU) _ spins colors).symm

/-- **[H3.y6a]** The variable [H3.y6] is at least one. -/
theorem one_le_gluonOmega (T : TargetSubgraph nf) (y : TwoVar) : 1 ≤ gluonOmega T y := by
  have := T.Pplus_pos
  exact le_add_of_nonneg_right (by positivity)

/-- **[H3.y13]** The power `1 − θ` of the weights still has the powers `15` and `σ > 1`. -/
theorem weight_rpow_le {Z Ω ρ θ σ : ℝ} (hZ : 1 ≤ Z) (hΩ : 1 ≤ Ω) (hθ : θ ≤ 1 / 2) (hσ : σ ≤ ρ * (1 - θ)) :
    (Z ^ (-30 : ℝ) * Ω ^ (-ρ)) ^ (1 - θ) ≤ Z ^ (-15 : ℝ) * Ω ^ (-σ) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hΩ0 : 0 ≤ Ω := by linarith
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hZ0, ← Real.rpow_mul hΩ0]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hZ (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hΩ (by linarith)) (by positivity) (by positivity)

/-- **[H3.y14] Two target gluons at two poles:** every component of a slice [H3.y7] is regular at the two poles. -/
theorem SliceLegs.twoPoleRegular (L : SliceLegs T A legs S pl ks) (hT : T.CollinearScaling) (hA : 0 < A)
    (hAP : A < T.Pplus) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    TwoPoleRegular (min (min A (T.Pplus - A) / 4) 1) (volume : Measure TwoVar)
      (fun y s t => T.amp legs (ks y s t) spins colors) := by
  have hP := T.Pplus_pos
  have hm := T.m_pos
  obtain ⟨α, hα, hα1, H⟩ := hT.gluon_zero_min
  set d₀ := min A (T.Pplus - A) with hd₀
  have hd : 0 < d₀ := lt_min hA (by linarith)
  have hdP : d₀ < T.Pplus := (min_le_left _ _).trans_lt hAP
  obtain ⟨β, ρ, M, C, hβ, hβ1, hρ, hM, hC, hB⟩ := H legs spins colors (d₀ / T.Pplus) (div_pos hd hP) 30
  -- the interpolation exponent
  obtain ⟨θ, hθ, hθ2, hθM, hθρ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ θ * (M + 1) ≤ β / 2 ∧ 1 < ρ * (1 - θ) := by
    refine ⟨min (1 / 2) (min (β / (2 * (M + 1))) ((ρ - 1) / (2 * ρ))), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith) (by linarith)))
    · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)).trans_eq ?_
      field_simp
    · have h1 := mul_le_mul_of_nonneg_left ((min_le_right (1 / 2) (min (β / (2 * (M + 1))) ((ρ - 1) / (2 * ρ)))).trans
        (min_le_right _ _)) (by linarith : (0 : ℝ) ≤ ρ)
      have h2 : ρ * ((ρ - 1) / (2 * ρ)) = (ρ - 1) / 2 := by field_simp
      rw [h2] at h1
      rw [mul_sub, mul_one]
      linarith
  have hθ1 : θ ≤ 1 := by linarith
  set σ := min (ρ * (1 - θ)) 2 with hσdef
  have hσ1 : 1 < σ := lt_min hθρ (by norm_num)
  have hσ2 : σ ≤ 2 := min_le_right _ _
  set c := 2 * (A / 3) / T.m ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set W : TwoVar → ℝ := fun y => 64 ^ 3 * twoMaj c T.m σ y with hW
  have hW0 : ∀ y, 0 ≤ W y := fun y => mul_nonneg (by norm_num) (twoMaj_nonneg hc0.le hm σ y)
  have hWi : Integrable W := (integrable_twoMaj hc0 hm hσ1).const_mul _
  set e : TwoVar → ℝ := fun y => legZ T.m ⟨A, y.1.1, y.1.2⟩ ^ (-30 : ℝ) * gluonOmega T y ^ (-ρ) with he
  have hZ1 : ∀ y : TwoVar, 1 ≤ legZ T.m ⟨A, y.1.1, y.1.2⟩ := fun y => one_le_legZ _ _
  have hΩ1 := one_le_gluonOmega T
  have he0 : ∀ y, 0 ≤ e y := fun y => mul_nonneg (Real.rpow_nonneg (by linarith [hZ1 y]) _)
    (Real.rpow_nonneg (by linarith [hΩ1 y]) _)
  have he1 : ∀ y, e y ≤ 1 := fun y => mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos (hZ1 y) (by norm_num))
    (Real.rpow_nonneg (by linarith [hΩ1 y]) _) (Real.rpow_le_one_of_one_le_of_nonpos (hΩ1 y) (by linarith))
  have hw0 : ∀ k : Fin legs.length → LC, 0 ≤ T.decayWeight 30 k := fun k =>
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
  have hwe : ∀ y s t, T.decayWeight 30 (ks y s t) * e y ^ (1 - θ) ≤ W y := fun y s t =>
    (mul_le_mul_of_nonneg_left (weight_rpow_le (hZ1 y) (hΩ1 y) hθ2 (min_le_left _ _)) (hw0 _)).trans
      (L.weight_le σ (by linarith) hσ2 y s t)
  have hwe1 : ∀ y s t, T.decayWeight 30 (ks y s t) * e y ≤ W y := fun y s t =>
    (mul_le_mul_of_nonneg_left ((Real.rpow_one (e y)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge' (he0 y) (he1 y) (by linarith) (by linarith))) (hw0 _)).trans (hwe y s t)
  -- the distance to the end points
  set x : ℝ → ℝ := fun s => poleDist T.Pplus A s / T.Pplus with hx
  have hx1 : ∀ s, x s ≤ 1 := fun s => (div_le_one hP).2 (((poleDist_facts T.Pplus A s).1).trans hAP.le)
  have hx0 : ∀ s, 0 ≤ x s := fun s => div_nonneg (poleDist_nonneg hA.le hAP.le s) hP.le
  have hxp : ∀ {s}, 0 < poleDist T.Pplus A s → 0 < x s := fun h => div_pos h hP
  set q := d₀ / T.Pplus / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    have := (div_le_one hP).2 hdP.le
    rw [hq]; linarith
  have hqx : ∀ s, |s| ≤ d₀ / 4 → q ≤ x s := fun s hs => by
    have := div_le_div_of_nonneg_right (half_le_poleDist hA hAP hs) hP.le
    calc q = d₀ / 2 / T.Pplus := by rw [hq]; ring
      _ ≤ _ := this
  have hb : 0 ≤ 1 - β := by linarith
  -- size
  have hsize : ∀ y s t, 0 < poleDist T.Pplus A s → 0 < poleDist T.Pplus A t →
      ((∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ s t) ∨ LegsOut T.Pplus pl s t) →
      ‖T.amp legs (ks y s t) spins colors‖ ≤ C * W y * (x s ^ (-(1 - β)) * x t ^ (-(1 - β))) := by
    intro y s t hs ht h
    have xs := hxp hs
    have xt := hxp ht
    have h0 : 0 ≤ C * W y * (x s ^ (-(1 - β)) * x t ^ (-(1 - β))) := mul_nonneg (mul_nonneg hC (hW0 y)) (by positivity)
    rcases h with ⟨δ, hδ, h⟩ | h
    · have h1 := (hB S (δ / T.Pplus) (x s ^ (1 - β) * x t ^ (1 - β)) (e y) (by positivity) (by positivity)).1
        (ks y s t) (L.conserving h y) (by simpa only [L.plus_eq] using L.quark s t (1 - β) hb) (L.weight_y ρ y s t).le
      refine h1.trans ?_
      rw [mul_inv, ← Real.rpow_neg xs.le, ← Real.rpow_neg xt.le]
      calc _ = C * (T.decayWeight 30 (ks y s t) * e y) * (x s ^ (-(1 - β)) * x t ^ (-(1 - β))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwe1 y s t) hC) (by positivity)
    · rw [L.amp_eq_zero hT h, norm_zero]; exact h0
  have hsizeq : ∀ {u : ℝ}, q ≤ u → u ^ (-(1 - β)) ≤ q ^ (-(1 - β)) := fun hu =>
    Real.rpow_le_rpow_of_nonpos hq0 hu (by linarith)
  -- difference
  set K := 2 * C * q ^ (-(1 - β)) * 2 ^ (θ * M) * (2 / T.Pplus) ^ (θ * α) with hK
  have hK0 : 0 ≤ K := by positivity
  have ha4 : min (d₀ / 4) 1 ≤ d₀ / 4 := min_le_left _ _
  have h04 : |(0 : ℝ)| ≤ d₀ / 4 := by rw [abs_zero]; positivity
  have hdist0 : ∀ k k' : Fin legs.length → LC, 0 ≤ T.collinearDist k k' := fun k k' =>
    Finset.sum_nonneg fun j _ => by positivity
  have hhalf : ∀ u, poleDist T.Pplus A u / 2 / T.Pplus = x u / 2 := fun u => by simp only [hx]; ring
  have hdiff₁ : ∀ y s t, |t| ≤ d₀ / 4 → 0 < poleDist T.Pplus A s →
      ((∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ s t) ∨ LegsOut T.Pplus pl s t) →
      ((∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ s 0) ∨ LegsOut T.Pplus pl s 0) →
      ‖T.amp legs (ks y s t) spins colors - T.amp legs (ks y s 0) spins colors‖ ≤
        K * W y * (|t| ^ (θ * α) * x s ^ (-(1 - β / 2))) := by
    intro y s t ht hs h h'
    have xs := hxp hs
    have qt := hqx t ht
    have q0' := hqx 0 h04
    have dt : 0 < poleDist T.Pplus A t := lt_of_lt_of_le (by positivity) (half_le_poleDist hA hAP ht)
    have d0 : 0 < poleDist T.Pplus A 0 := lt_of_lt_of_le (by positivity) (half_le_poleDist hA hAP h04)
    rcases lt_or_ge |t| (poleDist T.Pplus A s / 2) with hts | hts
    · have h0s : |(0 : ℝ)| < poleDist T.Pplus A s / 2 := by rw [abs_zero]; positivity
      rcases L.near₁ s hs with hin | hout
      · have pq : ∀ u, q ≤ x u → x s ^ (1 - β) * q ^ (1 - β) ≤ ∏ j ∈ Sᶜ, |(ks y s u j).plus / T.Pplus| ^ (1 - β) :=
          fun u hu => by
            simp only [L.plus_eq]
            exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le hu hb) (by positivity)).trans (L.quark s u _ hb)
        have h1 := (hB S (x s / 2) (x s ^ (1 - β) * q ^ (1 - β)) (e y) (by positivity) (by positivity)).2
          (ks y s t) (ks y s 0) (hhalf s ▸ L.conserving (hin t hts) y) (hhalf s ▸ L.conserving (hin 0 h0s) y)
          (pq t qt) (pq 0 q0') (L.weight_y ρ y s t).le (L.weight_y ρ y s 0).le
        exact holder_pair_le hC xs (hx1 s) hq0 hq1 hP (abs_nonneg t) (hdist0 _ _) (L.dist₁ y s t) (he0 y) (hw0 _) (hw0 _)
          hβ1 hM hα.le hθ.le hθ1 hθM (hwe y s t) (hwe y s 0) h1
      · rw [L.amp_eq_zero hT (hout t hts), L.amp_eq_zero hT (hout 0 h0s), sub_zero, norm_zero]
        have := hW0 y
        positivity
    · refine (norm_sub_le _ _).trans ?_
      have hCW := mul_nonneg hC (hW0 y)
      refine size_pair_le hC (hW0 y) xs (hx1 s) hq0 hP (abs_nonneg t) ?_ hM hα.le hα1 hθ.le hθM
        ((hsize y s t hs dt h).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsizeq qt) (by positivity)) hCW))
        ((hsize y s 0 hs d0 h').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsizeq q0') (by positivity)) hCW))
      simp only [hx]
      rw [div_mul_cancel₀ _ hP.ne']
      linarith
  have hdiff₂ : ∀ y s t, |s| ≤ d₀ / 4 → 0 < poleDist T.Pplus A t →
      ((∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ s t) ∨ LegsOut T.Pplus pl s t) →
      ((∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ 0 t) ∨ LegsOut T.Pplus pl 0 t) →
      ‖T.amp legs (ks y s t) spins colors - T.amp legs (ks y 0 t) spins colors‖ ≤
        K * W y * (|s| ^ (θ * α) * x t ^ (-(1 - β / 2))) := by
    intro y s t hs ht h h'
    have xt := hxp ht
    have qs := hqx s hs
    have q0' := hqx 0 h04
    have ds : 0 < poleDist T.Pplus A s := lt_of_lt_of_le (by positivity) (half_le_poleDist hA hAP hs)
    have d0 : 0 < poleDist T.Pplus A 0 := lt_of_lt_of_le (by positivity) (half_le_poleDist hA hAP h04)
    rcases lt_or_ge |s| (poleDist T.Pplus A t / 2) with hts | hts
    · have h0s : |(0 : ℝ)| < poleDist T.Pplus A t / 2 := by rw [abs_zero]; positivity
      rcases L.near₂ t ht with hin | hout
      · have pq : ∀ u, q ≤ x u → x t ^ (1 - β) * q ^ (1 - β) ≤ ∏ j ∈ Sᶜ, |(ks y u t j).plus / T.Pplus| ^ (1 - β) :=
          fun u hu => by
            simp only [L.plus_eq]
            rw [mul_comm]
            exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq0.le hu hb) (by positivity)).trans (L.quark u t _ hb)
        have h1 := (hB S (x t / 2) (x t ^ (1 - β) * q ^ (1 - β)) (e y) (by positivity) (by positivity)).2
          (ks y s t) (ks y 0 t) (hhalf t ▸ L.conserving (hin s hts) y) (hhalf t ▸ L.conserving (hin 0 h0s) y)
          (pq s qs) (pq 0 q0') (L.weight_y ρ y s t).le (L.weight_y ρ y 0 t).le
        exact holder_pair_le hC xt (hx1 t) hq0 hq1 hP (abs_nonneg s) (hdist0 _ _) (L.dist₂ y s t) (he0 y) (hw0 _) (hw0 _)
          hβ1 hM hα.le hθ.le hθ1 hθM (hwe y s t) (hwe y 0 t) h1
      · rw [L.amp_eq_zero hT (hout s hts), L.amp_eq_zero hT (hout 0 h0s), sub_zero, norm_zero]
        have := hW0 y
        positivity
    · refine (norm_sub_le _ _).trans ?_
      have hCW := mul_nonneg hC (hW0 y)
      refine size_pair_le hC (hW0 y) xt (hx1 t) hq0 hP (abs_nonneg s) ?_ hM hα.le hα1 hθ.le hθM
        ((hsize y s t ds ht h).trans (mul_le_mul_of_nonneg_left ((mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_left (hsizeq qs) (by positivity))) hCW))
        ((hsize y 0 t d0 ht h').trans (mul_le_mul_of_nonneg_left ((mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_left (hsizeq q0') (by positivity))) hCW))
      simp only [hx]
      rw [div_mul_cancel₀ _ hP.ne']
      linarith
  -- assembly
  set E : Set (ℝ × ℝ) := {q | 0 < poleDist T.Pplus A q.1 ∧ 0 < poleDist T.Pplus A q.2 ∧
    ((∃ δ, 0 < δ ∧ LegsIn T.Pplus S pl δ q.1 q.2) ∨ LegsOut T.Pplus pl q.1 q.2)} with hE
  have d0 : 0 < poleDist T.Pplus A 0 := lt_of_lt_of_le (by positivity) (half_le_poleDist hA hAP h04)
  have E₁ : ∀ s, 0 < poleDist T.Pplus A s → (s, (0 : ℝ)) ∈ E := fun s hs => by
    have h0s : |(0 : ℝ)| < poleDist T.Pplus A s / 2 := by rw [abs_zero]; positivity
    exact ⟨hs, d0, (L.near₁ s hs).imp (fun h => ⟨_, half_pos hs, h 0 h0s⟩) fun h => h 0 h0s⟩
  have E₂ : ∀ t, 0 < poleDist T.Pplus A t → ((0 : ℝ), t) ∈ E := fun t ht => by
    have h0t : |(0 : ℝ)| < poleDist T.Pplus A t / 2 := by rw [abs_zero]; positivity
    exact ⟨d0, ht, (L.near₂ t ht).imp (fun h => ⟨_, half_pos ht, h 0 h0t⟩) fun h => h 0 h0t⟩
  have hDae := ae_poleDist_pos hA hAP
  have hEae : ∀ᵐ q : ℝ × ℝ, q ∈ E := by
    have e1 : ∀ᵐ q : ℝ × ℝ, 0 < poleDist T.Pplus A q.1 := Measure.quasiMeasurePreserving_fst.ae hDae
    have e2 : ∀ᵐ q : ℝ × ℝ, 0 < poleDist T.Pplus A q.2 := Measure.quasiMeasurePreserving_snd.ae hDae
    filter_upwards [e1, e2, L.null] with q h1 h2 h3
    exact ⟨h1, h2, L.inside_or_out hA hAP h1 h2 h3⟩
  set h := edgeMaj T.Pplus A (1 - β / 2) with hh
  have hh0 := edgeMaj_nonneg hA hAP (1 - β / 2)
  have hin : ∀ s, ¬ 2 * T.Pplus < |s| → h s = x s ^ (-(1 - β / 2)) := fun s hs =>
    indicator_of_mem (abs_le.1 (not_lt.1 hs)) _
  have hup : ∀ s, 0 < poleDist T.Pplus A s → x s ^ (-(1 - β)) ≤ x s ^ (-(1 - β / 2)) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_ge (hxp hs) (hx1 s) (by linarith)
  have hG0 : ∀ y, 0 ≤ (C + K) * W y := fun y => mul_nonneg (add_nonneg hC hK0) (hW0 y)
  have hB' : TwoPoleBound (min (d₀ / 4) 1) (θ * α) (volume : Measure TwoVar) (fun y => (C + K) * W y) h E
      (fun y s t => T.amp legs (ks y s t) spins colors) := by
    refine ⟨lt_min (by positivity) one_pos, min_le_right _ _, mul_pos hθ hα, hG0, hWi.const_mul _, hh0,
      integrable_edgeMaj hA hAP (by linarith), ⟨q ^ (-(1 - β / 2)), fun s hs => ?_⟩, E₁ 0 d0, hDae.mono E₁, hDae.mono E₂, hEae,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hs4 := hs.trans ha4
      rw [hin s (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos hq0 (hqx s hs4) (by linarith)
    · rintro y s t ⟨hs, ht, hst⟩
      by_cases hf : 2 * T.Pplus < |s| ∨ 2 * T.Pplus < |t|
      · rw [L.amp_eq_zero hT (L.far s t hf), norm_zero]
        exact mul_nonneg (hG0 y) (mul_nonneg (hh0 _) (hh0 _))
      · rw [not_or] at hf
        rw [hin s hf.1, hin t hf.2]
        have xs := hxp hs
        have xt := hxp ht
        refine (hsize y s t hs ht hst).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK0) (hW0 y))
          (mul_le_mul (hup s hs) (hup t ht) (by positivity) (by positivity)) (by positivity) (hG0 y))
    · rintro y s t htt ⟨hs, ht, hst⟩ ⟨-, -, hs0⟩
      by_cases hf : 2 * T.Pplus < |s|
      · rw [L.amp_eq_zero hT (L.far s t (Or.inl hf)), L.amp_eq_zero hT (L.far s 0 (Or.inl hf)), sub_zero, norm_zero]
        exact mul_nonneg (hG0 y) (mul_nonneg (by positivity) (hh0 _))
      · rw [hin s hf]
        have xs := hxp hs
        exact (hdiff₁ y s t (htt.trans ha4) hs hst hs0).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (hW0 y)) (by positivity))
    · rintro y s t hss ⟨hs, ht, hst⟩ ⟨-, -, hs0⟩
      by_cases hf : 2 * T.Pplus < |t|
      · rw [L.amp_eq_zero hT (L.far s t (Or.inr hf)), L.amp_eq_zero hT (L.far 0 t (Or.inr hf)), sub_zero, norm_zero]
        exact mul_nonneg (hG0 y) (mul_nonneg (by positivity) (hh0 _))
      · rw [hin t hf]
        have xt := hxp ht
        exact (hdiff₂ y s t (hss.trans ha4) ht hst hs0).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (hW0 y)) (by positivity))
    · exact L.aestronglyMeasurable hT hA hAP spins colors (r := fun y : TwoVar => (y, (0 : ℝ), (0 : ℝ))) (by fun_prop)
        (ae_of_all _ fun _ => (E₁ 0 d0).2.2)
    · refine L.aestronglyMeasurable hT hA hAP spins colors (r := fun q : TwoVar × ℝ => (q.1, q.2, (0 : ℝ))) (by fun_prop) ?_
      exact (Measure.quasiMeasurePreserving_snd.ae hDae).mono fun q hq => (E₁ _ hq).2.2
    · refine L.aestronglyMeasurable hT hA hAP spins colors (r := fun q : TwoVar × ℝ => (q.1, (0 : ℝ), q.2)) (by fun_prop) ?_
      exact (Measure.quasiMeasurePreserving_snd.ae hDae).mono fun q hq => (E₂ _ hq).2.2
    · refine L.aestronglyMeasurable hT hA hAP spins colors (r := fun q : TwoVar × ℝ × ℝ => q) continuous_id ?_
      exact (Measure.quasiMeasurePreserving_snd.ae hEae).mono fun q hq => hq.2.2
  exact hB'.regular

end

end OrderTwo

end DISFact
