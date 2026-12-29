import DISFact.Assembly.WilsonTwoPole

/-!
# [H3.w1–w6] Two poles: regularity from a size bound and two difference bounds

If the numerator `F(y,s,t)` is at most `G(y) h(s) h(t)` with integrable `G`, `h`, and its change in `t` between `0` and
`|t| ≤ a` is at most `G(y) |t|^κ h(s)` (and the same for `s`), then `F` is regular at the two poles [P4.h12.b.d1].
-/

namespace DISFact

namespace OrderTwo

open Filter MeasureTheory Set Topology OrderOne

/-- **[H3.w1]** Majorant of one subtracted pole: `|s|^{κ/2 − 1}` near the pole, `h` and the cutoff away from it. -/
noncomputable def poleMaj (a κ : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Ioo (-a) a).indicator (fun s => 1 * |s| ^ (κ / 2 - 1)) s + (h s + wilsonCutoff a s)

/-- **[H3.w1a]** [H3.w1] is integrable. -/
theorem integrable_poleMaj {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable (poleMaj a κ h) :=
  ((integrableOn_treePole_majorant ha (half_pos hκ) 1).integrable_indicator measurableSet_Ioo).add
    (hh.add (integrable_wilsonCutoff ha))

/-- **[H3.w1b]** The cutoff part is at most [H3.w1]. -/
theorem le_poleMaj (a κ : ℝ) (h : ℝ → ℝ) (s : ℝ) : h s + wilsonCutoff a s ≤ poleMaj a κ h s :=
  le_add_of_nonneg_left (indicator_nonneg (fun s _ => by positivity) s)

/-- **[H3.w1c]** Near the pole `|s|^κ/|s| ≤ |s|^{κ/2}/|s|`, which is at most [H3.w1]. -/
theorem rpow_div_le_poleMaj {a κ : ℝ} {h : ℝ → ℝ} {s : ℝ} (hh : 0 ≤ h s) (hs : |s| < a) (hs0 : s ≠ 0) :
    |s| ^ (κ / 2) / |s| ≤ poleMaj a κ h s := by
  have hp : 0 < |s| := abs_pos.2 hs0
  have h1 : (Ioo (-a) a).indicator (fun s => 1 * |s| ^ (κ / 2 - 1)) s = |s| ^ (κ / 2) / |s| := by
    rw [indicator_of_mem (by exact abs_lt.1 hs), one_mul, Real.rpow_sub hp, Real.rpow_one]
  rw [poleMaj, h1]
  exact le_add_of_nonneg_right (add_nonneg hh (wilsonCutoff_mem_Icc a s).1)

/-- **[H3.w1d]** Half of the exponent can be given away for `|s| ≤ 1`. -/
theorem rpow_le_rpow_half {κ s : ℝ} (hκ : 0 < κ) (hs : |s| ≤ 1) : |s| ^ κ ≤ |s| ^ (κ / 2) := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [Real.zero_rpow hκ.ne', Real.zero_rpow (half_pos hκ).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.2 h0) hs (by linarith)

/-- **[H3.w2] One subtracted pole, pointwise.** -/
theorem norm_linePole_le {a κ H g : ℝ} {h : ℝ → ℝ} {s : ℝ} {x z : ℂ} (ha : 0 < a) (ha1 : a ≤ 1) (hκ : 0 < κ)
    (hH : 1 ≤ H) (hg : 0 ≤ g) (hh : 0 ≤ h s) (hs0 : s ≠ 0) (hx : ‖x‖ ≤ g * (h s * H)) (hz : ‖z‖ ≤ g * (H * H))
    (hd : |s| ≤ a → ‖x - z‖ ≤ g * (|s| ^ κ * H)) :
    ‖(x - z * (wilsonCutoff a s : ℂ)) / (s : ℂ)‖ ≤ H * H / a * (g * poleMaj a κ h s) := by
  have hp : 0 < |s| := abs_pos.2 hs0
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨c0, c1⟩ := wilsonCutoff_mem_Icc a s
  have hψ := le_poleMaj a κ h s
  have hψ0 : 0 ≤ poleMaj a κ h s := (add_nonneg hh c0).trans hψ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge |s| a with hs | hs
  · rw [wilsonCutoff_eq_one ha hs.le, Complex.ofReal_one, mul_one]
    have h1 : ‖x - z‖ / |s| ≤ g * H * (|s| ^ (κ / 2) / |s|) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]
      refine (hd hs.le).trans ?_
      have := mul_le_mul_of_nonneg_left (rpow_le_rpow_half hκ (hs.le.trans ha1)) (mul_nonneg hg hH0)
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_left (rpow_div_le_poleMaj hh hs hs0) (mul_nonneg hg hH0)).trans ?_)
    have h2 : H ≤ H * H / a := by
      rw [le_div_iff₀ ha]; exact mul_le_mul_of_nonneg_left (ha1.trans hH) hH0
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hg hψ0)
    linarith
  · have h1 : ‖x - z * (wilsonCutoff a s : ℂ)‖ ≤ H * H * (g * poleMaj a κ h s) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
      have e1 : ‖z‖ * wilsonCutoff a s ≤ g * (H * H) * wilsonCutoff a s := mul_le_mul_of_nonneg_right hz c0
      have e2 : g * (h s * H) ≤ g * (h s * (H * H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) hh) hg
      have e3 := mul_le_mul_of_nonneg_left hψ (mul_nonneg (mul_nonneg hH0 hH0) hg)
      nlinarith
    calc _ ≤ H * H * (g * poleMaj a κ h s) / a := div_le_div₀ (by positivity) h1 ha hs
      _ = _ := by ring

/-- **[H3.w3] The plane where only `t` is near its pole, pointwise.** -/
theorem norm_stripPole_le {a κ H g : ℝ} {h : ℝ → ℝ} {s t : ℝ} {x u v z : ℂ} (ha : 0 < a) (ha1 : a ≤ 1) (hκ : 0 < κ)
    (hH : 1 ≤ H) (hg : 0 ≤ g) (hhs : 0 ≤ h s) (hht : 0 ≤ h t) (hs : a ≤ |s|) (ht : |t| < a) (ht0 : t ≠ 0)
    (h1 : ‖x - u‖ ≤ g * (|t| ^ κ * h s)) (h2 : ‖v - z‖ ≤ g * (|t| ^ κ * H)) :
    ‖x - u * (wilsonCutoff a t : ℂ) - v * (wilsonCutoff a s : ℂ) + z * ((wilsonCutoff a s : ℂ) * (wilsonCutoff a t : ℂ))‖ /
      (|s| * |t|) ≤ H / a * (g * (poleMaj a κ h s * poleMaj a κ h t)) := by
  have hp : 0 < |t| := abs_pos.2 ht0
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨c0, c1⟩ := wilsonCutoff_mem_Icc a s
  have hψ := le_poleMaj a κ h s
  have hψ0 : 0 ≤ poleMaj a κ h s := (add_nonneg hhs c0).trans hψ
  have hτ := rpow_div_le_poleMaj (κ := κ) hht ht ht0
  have hk := rpow_le_rpow_half hκ (ht.le.trans ha1)
  have hk0 : 0 ≤ |t| ^ κ := by positivity
  rw [wilsonCutoff_eq_one ha ht.le, Complex.ofReal_one, mul_one, mul_one]
  have e : x - u - v * (wilsonCutoff a s : ℂ) + z * (wilsonCutoff a s : ℂ) =
      (x - u) - (v - z) * (wilsonCutoff a s : ℂ) := by ring
  have hn : ‖x - u - v * (wilsonCutoff a s : ℂ) + z * (wilsonCutoff a s : ℂ)‖ ≤
      H * g * poleMaj a κ h s * |t| ^ (κ / 2) := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
    have e1 := mul_le_mul_of_nonneg_right h2 c0
    have e2 : g * (|t| ^ κ * h s) ≤ g * (|t| ^ κ * (H * h s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) hk0) hg
    calc _ ≤ g * (|t| ^ κ * (H * h s)) + g * (|t| ^ κ * H) * wilsonCutoff a s := add_le_add (h1.trans e2) e1
      _ = H * g * (h s + wilsonCutoff a s) * |t| ^ κ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hψ (mul_nonneg hH0 hg)) hk hk0 (by positivity)
  calc _ ≤ H * g * poleMaj a κ h s * |t| ^ (κ / 2) / (a * |t|) :=
        div_le_div₀ (by positivity) hn (by positivity) (mul_le_mul_of_nonneg_right hs hp.le)
    _ = H * g * poleMaj a κ h s / a * (|t| ^ (κ / 2) / |t|) := by field_simp
    _ ≤ H * g * poleMaj a κ h s / a * poleMaj a κ h t := mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = _ := by ring

variable {Y : Type*} [MeasurableSpace Y]

/-- **[H3.w4] Bounds of a numerator at two poles:** `E` is the set of good pole variables, `G` the majorant in the other
variables, `h` the integrable end-point growth, `κ` the Hölder exponent, `a` the size of the neighbourhood. -/
structure TwoPoleBound (a κ : ℝ) (μ : Measure Y) (G : Y → ℝ) (h : ℝ → ℝ) (E : Set (ℝ × ℝ)) (F : Y → ℝ → ℝ → ℂ) : Prop where
  a_pos : 0 < a
  a_le : a ≤ 1
  κ_pos : 0 < κ
  G_nonneg : ∀ y, 0 ≤ G y
  G_int : Integrable G μ
  h_nonneg : ∀ s, 0 ≤ h s
  h_int : Integrable h
  h_bdd : ∃ H, ∀ s, |s| ≤ a → h s ≤ H
  corner_mem : ((0 : ℝ), (0 : ℝ)) ∈ E
  line₁_mem : ∀ᵐ s : ℝ, (s, (0 : ℝ)) ∈ E
  line₂_mem : ∀ᵐ t : ℝ, ((0 : ℝ), t) ∈ E
  plane_mem : ∀ᵐ q : ℝ × ℝ, q ∈ E
  size : ∀ y s t, (s, t) ∈ E → ‖F y s t‖ ≤ G y * (h s * h t)
  diff₁ : ∀ y s t, |t| ≤ a → (s, t) ∈ E → (s, (0 : ℝ)) ∈ E → ‖F y s t - F y s 0‖ ≤ G y * (|t| ^ κ * h s)
  diff₂ : ∀ y s t, |s| ≤ a → (s, t) ∈ E → ((0 : ℝ), t) ∈ E → ‖F y s t - F y 0 t‖ ≤ G y * (|s| ^ κ * h t)
  meas_corner : AEStronglyMeasurable (fun y => F y 0 0) μ
  meas_line₁ : AEStronglyMeasurable (fun q : Y × ℝ => F q.1 q.2 0) (μ.prod volume)
  meas_line₂ : AEStronglyMeasurable (fun q : Y × ℝ => F q.1 0 q.2) (μ.prod volume)
  meas_plane : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => F q.1 q.2.1 q.2.2) (μ.prod (volume.prod volume))

/-- **[H3.w5] The bounds [H3.w4] make the numerator regular at the two poles** [P4.h12.b.d1]. -/
theorem TwoPoleBound.regular {a κ : ℝ} {μ : Measure Y} [SFinite μ] {G : Y → ℝ} {h : ℝ → ℝ} {E : Set (ℝ × ℝ)}
    {F : Y → ℝ → ℝ → ℂ} (B : TwoPoleBound a κ μ G h E F) : TwoPoleRegular a μ F := by
  have ha := B.a_pos
  have ha1 := B.a_le
  have hκ := B.κ_pos
  obtain ⟨H₀, hH₀⟩ := B.h_bdd
  set H := max H₀ 1 with hHdef
  have hH : 1 ≤ H := le_max_right _ _
  have hH0 : 0 ≤ H := by linarith
  have hHs : ∀ s, |s| ≤ a → h s ≤ H := fun s hs => (hH₀ s hs).trans (le_max_left _ _)
  have h0 : h 0 ≤ H := hHs 0 (by simpa using ha.le)
  have hψ := integrable_poleMaj ha hκ B.h_int
  have hχm : Measurable fun s : ℝ => (wilsonCutoff a s : ℂ) :=
    Complex.measurable_ofReal.comp (continuous_wilsonCutoff a).measurable
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℝ)) 0)
  have hzz : ∀ y, ‖F y 0 0‖ ≤ G y * (H * H) := fun y => (B.size y 0 0 B.corner_mem).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul h0 h0 (B.h_nonneg 0) hH0) (B.G_nonneg y))
  have hs0 : ∀ y s, (s, (0 : ℝ)) ∈ E → ‖F y s 0‖ ≤ G y * (h s * H) := fun y s hs => (B.size y s 0 hs).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (B.h_nonneg s)) (B.G_nonneg y))
  have h0t : ∀ y t, ((0 : ℝ), t) ∈ E → ‖F y 0 t‖ ≤ G y * (h t * H) := fun y t ht => (B.size y 0 t ht).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h0 (B.h_nonneg t)).trans_eq (mul_comm _ _)) (B.G_nonneg y))
  have hd₁ : ∀ y t, |t| ≤ a → ((0 : ℝ), t) ∈ E → ‖F y 0 t - F y 0 0‖ ≤ G y * (|t| ^ κ * H) := fun y t ht hE =>
    (B.diff₁ y 0 t ht hE B.corner_mem).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by positivity)) (B.G_nonneg y))
  have hd₂ : ∀ y s, |s| ≤ a → (s, (0 : ℝ)) ∈ E → ‖F y s 0 - F y 0 0‖ ≤ G y * (|s| ^ κ * H) := fun y s hs hE =>
    (B.diff₂ y s 0 hs hE B.corner_mem).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by positivity)) (B.G_nonneg y))
  have hfst : AEStronglyMeasurable (fun q : Y × ℝ => F q.1 0 0) (μ.prod volume) := B.meas_corner.comp_fst
  have hχ2 : AEStronglyMeasurable (fun q : Y × ℝ => (wilsonCutoff a q.2 : ℂ)) (μ.prod volume) :=
    (hχm.comp measurable_snd).aestronglyMeasurable
  have hinv : AEStronglyMeasurable (fun q : Y × ℝ => ((q.2 : ℂ))⁻¹) (μ.prod volume) :=
    ((Complex.measurable_ofReal.comp measurable_snd).inv).aestronglyMeasurable
  have hmaj := (B.G_int.mul_prod hψ).const_mul (H * H / a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (B.G_int.mul_const (H * H)).mono' B.meas_corner (ae_of_all _ hzz)
  · refine hmaj.mono' ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (B.meas_line₁.sub (hfst.mul hχ2)).mul hinv
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae B.line₁_mem, Measure.quasiMeasurePreserving_snd.ae hne]
        with q hq hq0
      exact norm_linePole_le ha ha1 hκ hH (B.G_nonneg _) (B.h_nonneg _) hq0 (hs0 _ _ hq) (hzz _) fun hs => hd₂ _ _ hs hq
  · refine hmaj.mono' ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (B.meas_line₂.sub (hfst.mul hχ2)).mul hinv
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae B.line₂_mem, Measure.quasiMeasurePreserving_snd.ae hne]
        with q hq hq0
      exact norm_linePole_le ha ha1 hκ hH (B.G_nonneg _) (B.h_nonneg _) hq0 (h0t _ _ hq) (hzz _) fun hs => hd₁ _ _ hs hq
  · have q₁ : Measure.QuasiMeasurePreserving (fun q : Y × ℝ × ℝ => (q.1, q.2.1)) (μ.prod (volume.prod volume))
        (μ.prod volume) := (Measure.QuasiMeasurePreserving.id μ).prodMap Measure.quasiMeasurePreserving_fst
    have q₂ : Measure.QuasiMeasurePreserving (fun q : Y × ℝ × ℝ => (q.1, q.2.2)) (μ.prod (volume.prod volume))
        (μ.prod volume) := (Measure.QuasiMeasurePreserving.id μ).prodMap Measure.quasiMeasurePreserving_snd
    have m₁ : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => F q.1 q.2.1 0) (μ.prod (volume.prod volume)) :=
      B.meas_line₁.comp_quasiMeasurePreserving q₁
    have m₂ : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => F q.1 0 q.2.2) (μ.prod (volume.prod volume)) :=
      B.meas_line₂.comp_quasiMeasurePreserving q₂
    have m₀ : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => F q.1 0 0) (μ.prod (volume.prod volume)) :=
      B.meas_corner.comp_fst
    have c₁ : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => (wilsonCutoff a q.2.1 : ℂ)) (μ.prod (volume.prod volume)) :=
      (hχm.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
    have c₂ : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => (wilsonCutoff a q.2.2 : ℂ)) (μ.prod (volume.prod volume)) :=
      (hχm.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
    have i₁ : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => ((q.2.1 : ℂ) * (q.2.2 : ℂ))⁻¹) (μ.prod (volume.prod volume)) :=
      (((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
        (Complex.measurable_ofReal.comp (measurable_snd.comp measurable_snd))).inv).aestronglyMeasurable
    refine ((B.G_int.mul_prod (hψ.mul_prod hψ)).const_mul (4 * (H * H) / (a * a))).mono' ?_ ?_
    · simp only [div_eq_mul_inv, twoPoleRem]
      exact (((B.meas_plane.sub (m₁.mul c₂)).sub (m₂.mul c₁)).add (m₀.mul (c₁.mul c₂))).mul i₁
    · have e₁ : ∀ᵐ q : ℝ × ℝ, (q.1, (0 : ℝ)) ∈ E ∧ q.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae (B.line₁_mem.and hne)
      have e₂ : ∀ᵐ q : ℝ × ℝ, ((0 : ℝ), q.2) ∈ E ∧ q.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae (B.line₂_mem.and hne)
      have e : ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), q ∈ E ∧ ((q.1, (0 : ℝ)) ∈ E ∧ q.1 ≠ 0) ∧
        ((0 : ℝ), q.2) ∈ E ∧ q.2 ≠ 0 := B.plane_mem.and (e₁.and e₂)
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae e] with ⟨y, s, t⟩ hq
      obtain ⟨hE, ⟨hE1, hs⟩, hE2, ht⟩ := hq
      simp only at hE hE1 hE2 hs ht ⊢
      have hG := B.G_nonneg y
      have hhs := B.h_nonneg s
      have hht := B.h_nonneg t
      have ps : 0 < |s| := abs_pos.2 hs
      have pt : 0 < |t| := abs_pos.2 ht
      obtain ⟨c0, -⟩ := wilsonCutoff_mem_Icc a s
      obtain ⟨d0, -⟩ := wilsonCutoff_mem_Icc a t
      have hψs := le_poleMaj a κ h s
      have hψt := le_poleMaj a κ h t
      have hψs0 : 0 ≤ poleMaj a κ h s := (add_nonneg hhs c0).trans hψs
      have hψt0 : 0 ≤ poleMaj a κ h t := (add_nonneg hht d0).trans hψt
      have hW : 0 ≤ G y * (poleMaj a κ h s * poleMaj a κ h t) := by positivity
      have haa : a * a ≤ a := by nlinarith
      have hK : H / a ≤ 4 * (H * H) / (a * a) := by
        rw [div_le_div_iff₀ ha (by positivity)]
        have : H * (a * a) ≤ H * a := mul_le_mul_of_nonneg_left haa hH0
        have : H * a ≤ H * H * a := mul_le_mul_of_nonneg_right (by nlinarith) ha.le
        nlinarith [mul_nonneg (mul_nonneg hH0 hH0) ha.le]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, twoPoleRem]
      rcases lt_or_ge |s| a with hsa | hsa <;> rcases lt_or_ge |t| a with hta | hta
      · rw [wilsonCutoff_eq_one ha hsa.le, wilsonCutoff_eq_one ha hta.le, Complex.ofReal_one]
        simp only [mul_one]
        have r₁ : ‖F y s t - F y s 0 - F y 0 t + F y 0 0‖ ≤ 2 * H * G y * |t| ^ κ := by
          rw [show F y s t - F y s 0 - F y 0 t + F y 0 0 = (F y s t - F y s 0) - (F y 0 t - F y 0 0) by ring]
          refine (norm_sub_le _ _).trans ((add_le_add ((B.diff₁ y s t hta.le hE hE1).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHs s hsa.le) (by positivity)) hG))
            (hd₁ y t hta.le hE2)).trans_eq (by ring))
        have r₂ : ‖F y s t - F y s 0 - F y 0 t + F y 0 0‖ ≤ 2 * H * G y * |s| ^ κ := by
          rw [show F y s t - F y s 0 - F y 0 t + F y 0 0 = (F y s t - F y 0 t) - (F y s 0 - F y 0 0) by ring]
          refine (norm_sub_le _ _).trans ((add_le_add ((B.diff₂ y s t hsa.le hE hE2).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHs t hta.le) (by positivity)) hG))
            (hd₂ y s hsa.le hE1)).trans_eq (by ring))
        have r : ‖F y s t - F y s 0 - F y 0 t + F y 0 0‖ ≤ 2 * H * G y * (|s| ^ (κ / 2) * |t| ^ (κ / 2)) := by
          have hh : ∀ x : ℝ, 0 < x → x ^ κ = x ^ (κ / 2) * x ^ (κ / 2) := fun x hx => by
            rw [← Real.rpow_add hx, add_halves]
          have hc : 0 ≤ 2 * H * G y := by positivity
          rcases le_total |s| |t| with hle | hle
          · refine r₂.trans (mul_le_mul_of_nonneg_left ?_ hc)
            rw [hh _ ps]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ps.le hle (by positivity)) (by positivity)
          · refine r₁.trans (mul_le_mul_of_nonneg_left ?_ hc)
            rw [hh _ pt]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow pt.le hle (by positivity)) (by positivity)
        have hK' : 2 * H ≤ 4 * (H * H) / (a * a) := by
          rw [le_div_iff₀ (by positivity)]
          have : 2 * H * (a * a) ≤ 2 * H * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
          nlinarith
        calc _ ≤ 2 * H * G y * (|s| ^ (κ / 2) * |t| ^ (κ / 2)) / (|s| * |t|) :=
              div_le_div_of_nonneg_right r (by positivity)
          _ = 2 * H * G y * (|s| ^ (κ / 2) / |s| * (|t| ^ (κ / 2) / |t|)) := by field_simp
          _ ≤ 2 * H * G y * (poleMaj a κ h s * poleMaj a κ h t) := mul_le_mul_of_nonneg_left
              (mul_le_mul (rpow_div_le_poleMaj hhs hsa hs) (rpow_div_le_poleMaj hht hta ht) (by positivity) hψs0)
              (by positivity)
          _ = 2 * H * (G y * (poleMaj a κ h s * poleMaj a κ h t)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hK' hW
      · have := norm_stripPole_le (x := F y s t) (u := F y 0 t) (v := F y s 0) (z := F y 0 0) ha ha1 hκ hH hG hht hhs
          hta hsa hs (B.diff₂ y s t hsa.le hE hE2) (hd₂ y s hsa.le hE1)
        refine (le_of_eq ?_).trans (this.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring)))
        rw [mul_comm |s| |t|]
        congr 2
        ring
      · exact (norm_stripPole_le ha ha1 hκ hH hG hhs hht hsa hta ht (B.diff₁ y s t hta.le hE hE1)
          (hd₁ y t hta.le hE2)).trans (mul_le_mul_of_nonneg_right hK hW)
      · have hn : ‖F y s t - F y s 0 * (wilsonCutoff a t : ℂ) - F y 0 t * (wilsonCutoff a s : ℂ) +
            F y 0 0 * ((wilsonCutoff a s : ℂ) * (wilsonCutoff a t : ℂ))‖ ≤
            H * H * (G y * (poleMaj a κ h s * poleMaj a κ h t)) := by
          refine (norm_add_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans
            (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_)
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0, abs_of_nonneg d0]
          have x1 := B.size y s t hE
          have x2 := mul_le_mul_of_nonneg_right (hs0 y s hE1) d0
          have x3 := mul_le_mul_of_nonneg_right (h0t y t hE2) c0
          have x4 := mul_le_mul_of_nonneg_right (hzz y) (mul_nonneg c0 d0)
          have hHH : 1 ≤ H * H := by nlinarith
          have hHH' : H ≤ H * H := by nlinarith
          have y1 : G y * (h s * h t) ≤ H * H * (G y * (h s * h t)) := le_mul_of_one_le_left (by positivity) hHH
          have y2 : G y * (h s * H) * wilsonCutoff a t ≤ H * H * (G y * (h s * wilsonCutoff a t)) := by
            have := mul_le_mul_of_nonneg_right hHH' (by positivity : 0 ≤ G y * (h s * wilsonCutoff a t))
            linarith
          have y3 : G y * (h t * H) * wilsonCutoff a s ≤ H * H * (G y * (h t * wilsonCutoff a s)) := by
            have := mul_le_mul_of_nonneg_right hHH' (by positivity : 0 ≤ G y * (h t * wilsonCutoff a s))
            linarith
          have z1 : (h s + wilsonCutoff a s) * (h t + wilsonCutoff a t) ≤ poleMaj a κ h s * poleMaj a κ h t :=
            mul_le_mul hψs hψt (add_nonneg hht d0) hψs0
          have z2 := mul_le_mul_of_nonneg_left z1 (mul_nonneg (mul_nonneg hH0 hH0) hG)
          linarith
        calc _ ≤ H * H * (G y * (poleMaj a κ h s * poleMaj a κ h t)) / (a * a) :=
              div_le_div₀ (by positivity) hn (by positivity) (mul_le_mul hsa hta ha.le ps.le)
          _ = H * H / (a * a) * (G y * (poleMaj a κ h s * poleMaj a κ h t)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (by positivity)) hW

/-- **[H3.w6a]** [P4.h12.b.d1] is stable under constants. -/
theorem TwoPoleRegular.const_mul {a : ℝ} {μ : Measure Y} {F : Y → ℝ → ℝ → ℂ} (h : TwoPoleRegular a μ F) (c : ℂ) :
    TwoPoleRegular a μ fun y s t => c * F y s t := by
  refine ⟨h.corner.const_mul c, (h.line₁.const_mul c).congr (ae_of_all _ fun q => ?_),
    (h.line₂.const_mul c).congr (ae_of_all _ fun q => ?_), (h.plane.const_mul c).congr (ae_of_all _ fun q => ?_)⟩ <;>
  simp only [twoPoleRem, div_eq_mul_inv] <;> ring

/-- **[H3.w6b]** [P4.h12.b.d1] is stable under finite sums. -/
theorem TwoPoleRegular.sum {a : ℝ} {μ : Measure Y} {ι : Type*} (I : Finset ι) {F : ι → Y → ℝ → ℝ → ℂ}
    (h : ∀ i ∈ I, TwoPoleRegular a μ (F i)) : TwoPoleRegular a μ fun y s t => ∑ i ∈ I, F i y s t := by
  refine ⟨integrable_finsetSum _ fun i hi => (h i hi).corner,
    (integrable_finsetSum _ fun i hi => (h i hi).line₁).congr (ae_of_all _ fun q => ?_),
    (integrable_finsetSum _ fun i hi => (h i hi).line₂).congr (ae_of_all _ fun q => ?_),
    (integrable_finsetSum _ fun i hi => (h i hi).plane).congr (ae_of_all _ fun q => ?_)⟩ <;>
  simp only [twoPoleRem, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]

end OrderTwo

end DISFact
