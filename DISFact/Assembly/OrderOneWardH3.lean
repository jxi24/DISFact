import DISFact.Assembly.WilsonPole
import DISFact.Assembly.PartnerIdentityProjectedDecay

/-! # The three-leg target amplitude on the slice `K⁺ = xP⁺` (order-one Ward step)

From [H3] `decay` and `holder_gluon` at large decay power: joint integrability of the amplitude in
the two momenta, and the Hölder bound at zero gluon plus momentum with an integrable constant. These
are the hypotheses of the pole limit [P4.h8.w17]. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open MeasureTheory Filter Topology Set CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.w.d2]** Variables of the slice: minus and transverse components of the total momentum
`K` and of the gluon momentum `g`. -/
abbrev WardVar : Type := (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2))

/-- **[P4.h8.w.d3]** Difference of two light-cone vectors. -/
def lcSub (K g : LC) : LC := ⟨K.plus - g.plus, K.minus - g.minus, K.perp - g.perp⟩

/-- **[P4.h8.w.d4]** Decay factor [H3.d1] of one leg. -/
noncomputable def legWeight (T : TargetSubgraph nf) (N : ℝ) (k : LC) : ℝ :=
  (1 + (|LC.dot k k| + ‖k.perp‖ ^ 2) / T.m ^ 2) ^ (-N)

/-- **[P4.h8.w.d5]** Contribution of one leg to the distance [H3.d2]. -/
noncomputable def legDist (T : TargetSubgraph nf) (k k' : LC) : ℝ :=
  |k.plus - k'.plus| / T.Pplus + |k.minus - k'.minus| * T.Pplus / T.m ^ 2 +
    ‖k.perp - k'.perp‖ / T.m

/-- **[P4.h8.w.d6]** Leg configurations with one quark of momentum `K` on one side of the cut, and a
quark `K − g` and a gluon `g` on the other. -/
structure WardLegs (T : TargetSubgraph nf) (legs : List (FieldKind nf × Bool))
    (ks : LC → LC → Fin legs.length → LC) : Prop where
  weight : ∀ N K g, T.decayWeight N (ks K g) =
    legWeight T N K * legWeight T N g * legWeight T N (lcSub K g)
  prod : ∀ (e : ℝ) K g, ∏ j, |(ks K g j).plus / T.Pplus| ^ e =
    |K.plus / T.Pplus| ^ e * |g.plus / T.Pplus| ^ e * |(K.plus - g.plus) / T.Pplus| ^ e
  total : ∀ K g, (∑ j with (legs.get j).2 = true, (ks K g j).plus) = K.plus
  mem : ∀ K g, (∃ j, ks K g j = g) ∧ ∃ j, ks K g j = lcSub K g
  dist : ∀ K g K' g', T.collinearDist (ks K g) (ks K' g') =
    legDist T K K' + legDist T g g' + legDist T (lcSub K g) (lcSub K' g')
  endpoint : ∃ i, ∀ δ K g, δ * T.Pplus ≤ K.plus → K.plus ≤ (1 - δ) * T.Pplus → 0 < K.plus →
    |g.plus| ≤ (1 - δ) * T.Pplus → δ * T.Pplus ≤ |K.plus - g.plus| →
    |K.plus - g.plus| ≤ (1 - δ) * T.Pplus → T.GluonEndpointConserving δ legs i (ks K g)

/-- **[P4.h8.w.h6]** Gluon on the left of the cut. -/
theorem wardLegs_left (T : TargetSubgraph nf) (a b : FieldKind nf) :
    WardLegs T [(a, true), (.gluon, true), (b, false)] (fun K g => ![lcSub K g, g, K]) where
  weight N K g := by
    refine (Fin.prod_univ_three _).trans ?_
    change legWeight T N (lcSub K g) * legWeight T N g * legWeight T N K = _
    ring
  prod e K g := by
    refine (Fin.prod_univ_three _).trans ?_
    change |(K.plus - g.plus) / T.Pplus| ^ e * |g.plus / T.Pplus| ^ e *
      |K.plus / T.Pplus| ^ e = _
    ring
  total K g := by simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]
  mem K g := ⟨⟨(1 : Fin 3), rfl⟩, ⟨(0 : Fin 3), rfl⟩⟩
  dist K g K' g' := by
    refine (Fin.sum_univ_three _).trans ?_
    change legDist T (lcSub K g) (lcSub K' g') + legDist T g g' + legDist T K K' = _
    ring
  endpoint := by
    refine ⟨(1 : Fin 3), fun δ K g h1 h2 h3 h4 h5 h6 => ?_⟩
    have hP := T.Pplus_pos
    have hKa : |K.plus| = K.plus := abs_of_pos h3
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]
      rwa [le_div_iff₀ hP]
    · simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]
      rw [div_le_iff₀ hP]; linarith
    · intro j
      fin_cases j
      · exact h6
      · exact h4
      · exact hKa.le.trans h2
    · intro j hj
      fin_cases j
      · exact h5
      · exact absurd rfl hj
      · exact h1.trans hKa.ge
    all_goals simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]

/-- **[P4.h8.w.h7]** Gluon on the right of the cut. -/
theorem wardLegs_right (T : TargetSubgraph nf) (a b : FieldKind nf) :
    WardLegs T [(a, true), (b, false), (.gluon, false)] (fun K g => ![K, lcSub K g, g]) where
  weight N K g := by
    refine (Fin.prod_univ_three _).trans ?_
    change legWeight T N K * legWeight T N (lcSub K g) * legWeight T N g = _
    ring
  prod e K g := by
    refine (Fin.prod_univ_three _).trans ?_
    change |K.plus / T.Pplus| ^ e * |(K.plus - g.plus) / T.Pplus| ^ e *
      |g.plus / T.Pplus| ^ e = _
    ring
  total K g := by simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]
  mem K g := ⟨⟨(2 : Fin 3), rfl⟩, ⟨(1 : Fin 3), rfl⟩⟩
  dist K g K' g' := by
    refine (Fin.sum_univ_three _).trans ?_
    change legDist T K K' + legDist T (lcSub K g) (lcSub K' g') + legDist T g g' = _
    ring
  endpoint := by
    refine ⟨(2 : Fin 3), fun δ K g h1 h2 h3 h4 h5 h6 => ?_⟩
    have hP := T.Pplus_pos
    have hKa : |K.plus| = K.plus := abs_of_pos h3
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]
      rwa [le_div_iff₀ hP]
    · simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]
      rw [div_le_iff₀ hP]; linarith
    · intro j
      fin_cases j
      · exact hKa.le.trans h2
      · exact h6
      · exact h4
    · intro j hj
      fin_cases j
      · exact h1.trans hKa.ge
      · exact h5
      · exact absurd rfl hj
    all_goals simp [Finset.sum_filter, Fin.sum_univ_succ, lcSub]

/-- **[P4.h8.w.d7]** Integrable majorant of one leg in its minus and transverse components, for a leg
with plus component at least `A/2` in absolute value. -/
noncomputable def legMajorant (T : TargetSubgraph nf) (A : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + (A / T.m ^ 2 * p.1) ^ 2)⁻¹ * (1 + ‖T.m⁻¹ • p.2‖ ^ 2) ^ (-(4 : ℝ) / 2)

/-- **[P4.h8.w.h8]** The leg majorant is nonnegative and even. -/
theorem legMajorant_nonneg_even (T : TargetSubgraph nf) (A : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    0 ≤ legMajorant T A p ∧ legMajorant T A (-p) = legMajorant T A p := by
  constructor
  · unfold legMajorant; positivity
  · simp [legMajorant]

/-- **[P4.h8.w.h9]** The leg majorant is integrable. -/
theorem integrable_legMajorant (T : TargetSubgraph nf) {A : ℝ} (hA : 0 < A) :
    Integrable (legMajorant T A) := by
  have hm := T.m_pos
  exact (integrable_inv_one_add_sq.comp_mul_left' (by positivity : A / T.m ^ 2 ≠ 0)).mul_prod
    ((integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (r := 4)
      (by simp; norm_num)).comp_smul (inv_ne_zero hm.ne'))

/-- **[P4.h8.w.h10]** Range of the decay factor of one leg. -/
theorem legWeight_mem (T : TargetSubgraph nf) {N : ℝ} (hN : 0 ≤ N) (k : LC) :
    0 ≤ legWeight T N k ∧ legWeight T N k ≤ 1 := by
  have hm := T.m_pos
  have h1 : 1 ≤ 1 + (|LC.dot k k| + ‖k.perp‖ ^ 2) / T.m ^ 2 := by
    have : 0 ≤ (|LC.dot k k| + ‖k.perp‖ ^ 2) / T.m ^ 2 := by positivity
    linarith
  exact ⟨Real.rpow_nonneg (zero_le_one.trans h1) _,
    Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hN)⟩

/-- **[P4.h8.w.h11]** The decay factor at power `4` is below the majorant. -/
theorem legWeight_le_majorant (T : TargetSubgraph nf) {A : ℝ} (hA : 0 < A) (k : LC)
    (hk : A / 2 ≤ |k.plus|) : legWeight T 4 k ≤ legMajorant T A (k.minus, k.perp) := by
  have hm := T.m_pos
  obtain ⟨B, m, v⟩ := k
  dsimp only at hk ⊢
  have hB : 0 < |B| := lt_of_lt_of_le (by linarith) hk
  have hdot : LC.dot ⟨B, m, v⟩ ⟨B, m, v⟩ = 2 * |B| * (SignType.sign B * m) - ‖v‖ ^ 2 := by
    have : |B| * (SignType.sign B : ℝ) = B := abs_mul_sign B
    simp only [LC.dot, real_inner_self_eq_norm_sq]
    linear_combination (-2 * m) * this
  have h := decay_two_le_prod hB hm.ne' (SignType.sign B * m) v
  have hw : legWeight T 4 ⟨B, m, v⟩ = ((1 + (|2 * |B| * (SignType.sign B * m) - ‖v‖ ^ 2| +
      ‖v‖ ^ 2) / T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    have key : ∀ X : ℝ, 0 ≤ X → X ^ (-(4 : ℝ)) = (X ^ (-(2 : ℝ))) ^ 2 := fun X hX => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
    unfold legWeight
    rw [hdot]
    exact key _ (by positivity)
  rw [hw]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine inv_anti₀ (by positivity) (add_le_add le_rfl ?_)
  have hs : (SignType.sign B : ℝ) ^ 2 = 1 := by
    have : B ≠ 0 := abs_pos.1 hB
    rcases lt_or_gt_of_ne this with h | h <;> simp [h]
  have e1 : (2 * |B| / T.m ^ 2 * (SignType.sign B * m)) ^ 2 = (2 * |B|) ^ 2 * (m / T.m ^ 2) ^ 2 := by
    have : (2 * |B| / T.m ^ 2 * (SignType.sign B * m)) ^ 2 =
        (SignType.sign B : ℝ) ^ 2 * ((2 * |B|) ^ 2 * (m / T.m ^ 2) ^ 2) := by ring
    rw [this, hs, one_mul]
  have e2 : (A / T.m ^ 2 * m) ^ 2 = A ^ 2 * (m / T.m ^ 2) ^ 2 := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le (by linarith) 2) (sq_nonneg _)

/-- **[P4.h8.w.d8]** Small-plus growth [H3] `decay` cut off by the per-leg support. -/
noncomputable def plusGrowth (P e s : ℝ) : ℝ :=
  (Icc (-P) P).indicator (fun s => |s / P| ^ (-e)) s

/-- **[P4.h8.w.h12]** The small-plus growth is nonnegative and integrable for exponent `e < 1`. -/
theorem integrable_plusGrowth {P e : ℝ} (hP : 0 < P) (he : e < 1) :
    (∀ s, 0 ≤ plusGrowth P e s) ∧ Integrable (plusGrowth P e) := by
  refine ⟨fun s => indicator_nonneg (fun _ _ => by positivity) _, ?_⟩
  have h0 : IntegrableOn (fun s : ℝ => |s| ^ (-e)) (Icc (-1) 1) := by
    have hp : IntegrableOn (fun s : ℝ => |s| ^ (-e)) (Ioc 0 1) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (show -1 < -e by linarith)).1
      exact h.congr_fun (fun s hs => by simp only [abs_of_pos hs.1]) measurableSet_Ioc
    have hn : IntegrableOn (fun s : ℝ => |s| ^ (-e)) (Ico (-1) 0) := by
      have h := (integrable_indicator_iff measurableSet_Ioc).2 hp
      have h2 := h.comp_neg
      rw [← integrable_indicator_iff measurableSet_Ico]
      refine h2.congr (ae_of_all _ fun s => ?_)
      have hiff : -s ∈ Ioc (0 : ℝ) 1 ↔ s ∈ Ico (-1 : ℝ) 0 := by
        rw [mem_Ioc, mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      dsimp only
      by_cases hs : s ∈ Ico (-1 : ℝ) 0
      · rw [indicator_of_mem hs, indicator_of_mem (hiff.2 hs), abs_neg]
      · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hiff.1 h))]
    have hu : Icc (-1 : ℝ) 1 = (Ico (-1) 0 ∪ {0}) ∪ Ioc 0 1 := by
      ext s
      simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy s 0 with h | h | h
        · exact Or.inl (Or.inl ⟨h1, h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, h2⟩
      · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hu]
    exact (hn.union (by simp)).union hp
  have h1 := ((integrable_indicator_iff measurableSet_Icc).2 h0).comp_div hP.ne'
  refine h1.congr (ae_of_all _ fun s => ?_)
  have hiff : s / P ∈ Icc (-1 : ℝ) 1 ↔ s ∈ Icc (-P) P := by
    rw [mem_Icc, mem_Icc, le_div_iff₀ hP, div_le_iff₀ hP, neg_one_mul, one_mul]
  unfold plusGrowth
  dsimp only
  by_cases hs : s ∈ Icc (-P) P
  · rw [indicator_of_mem hs, indicator_of_mem (hiff.2 hs)]
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hiff.1 h))]

/-- **[P4.h8.w.d9]** Hypotheses of the parametric pole limit [P4.h8.w17] for a function of the slice
variables and the gluon plus momentum. -/
def PoleRegular (a α : ℝ) (F : WardVar → ℝ → ℂ) : Prop :=
  Integrable (Function.uncurry F) ∧ Integrable (fun y => F y 0) ∧
    ∃ C : WardVar → ℝ, Integrable C ∧ ∀ y t, |t| < a → ‖F y t - F y 0‖ ≤ C y * |t| ^ α

/-- **[P4.h8.w.h13]** Pole-regular functions are closed under finite linear combinations. -/
theorem PoleRegular.sum {ι : Type*} (S : Finset ι) {a α : ℝ} (c : ι → ℂ)
    {F : ι → WardVar → ℝ → ℂ} (hF : ∀ x ∈ S, PoleRegular a α (F x)) :
    PoleRegular a α (fun y s => ∑ x ∈ S, c x * F x y s) := by
  classical
  choose! C hC hC' using fun x hx => (hF x hx).2.2
  refine ⟨integrable_finsetSum S fun x hx => ((hF x hx).1.const_mul (c x)),
    integrable_finsetSum S fun x hx => ((hF x hx).2.1.const_mul (c x)),
    fun y => ∑ x ∈ S, ‖c x‖ * C x y,
    integrable_finsetSum S fun x hx => ((hC x hx).const_mul _), fun y t ht => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC' x hx y t ht) (norm_nonneg _)

section Amplitude

variable {T : TargetSubgraph nf} {legs : List (FieldKind nf × Bool)}
  {ks : LC → LC → Fin legs.length → LC}

/-- **[P4.h8.w.d10]** The three-leg amplitude on the slice `K⁺ = A`. -/
noncomputable def sliceAmp (T : TargetSubgraph nf) (legs : List (FieldKind nf × Bool))
    (ks : LC → LC → Fin legs.length → LC) (A : ℝ)
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) (y : WardVar) (s : ℝ) : ℂ :=
  T.amp legs (ks ⟨A, y.1.1, y.1.2⟩ ⟨s, y.2.1, y.2.2⟩) spins colors

/-- **[P4.h8.w.h14]** The slice amplitude vanishes outside the per-leg support. -/
theorem sliceAmp_eq_zero (hT : T.CollinearScaling) (h : WardLegs T legs ks) (A : ℝ)
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) (y : WardVar) (s : ℝ)
    (hs : T.Pplus < |s| ∨ T.Pplus < |A - s|) : sliceAmp T legs ks A spins colors y s = 0 := by
  by_contra hne
  have hl := hT.leg_support legs _ spins colors hne
  obtain ⟨⟨j, hj⟩, i, hi⟩ := h.mem ⟨A, y.1.1, y.1.2⟩ ⟨s, y.2.1, y.2.2⟩
  have h1 := hl j
  have h2 := hl i
  rw [hj] at h1
  rw [hi] at h2
  rcases hs with hs | hs
  · exact absurd h1 (not_le.2 hs)
  · exact absurd h2 (not_le.2 hs)

/-- **[P4.h8.w.h15]** Continuity of the slice amplitude where the quark `K − g` is off zero plus and
inside the support, zero gluon plus included ([H3] `holder_gluon`). -/
theorem continuousOn_sliceAmp (hT : T.CollinearScaling) (h : WardLegs T legs ks) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    ContinuousOn (Function.uncurry (sliceAmp T legs ks A spins colors))
      {p : WardVar × ℝ | |p.2| < T.Pplus ∧ |A - p.2| < T.Pplus ∧ 0 < |A - p.2|} := by
  have hP := T.Pplus_pos
  obtain ⟨α, hα, -, H⟩ := hT.holder_gluon_single
  obtain ⟨i, hi⟩ := h.endpoint
  rintro p0 ⟨h1, h2, h3⟩
  refine ContinuousAt.continuousWithinAt ?_
  set m := min A (min (T.Pplus - A) (min (T.Pplus - |p0.2|)
    (min |A - p0.2| (T.Pplus - |A - p0.2|)))) with hm
  have hm0 : 0 < m := by simp only [hm, lt_min_iff]; exact ⟨hA, by linarith, by linarith, h3, by linarith⟩
  have m1 : m ≤ A := min_le_left _ _
  have m2 : m ≤ T.Pplus - A := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ T.Pplus - |p0.2| :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have m4 : m ≤ |A - p0.2| :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have m5 : m ≤ T.Pplus - |A - p0.2| :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ : m / (2 * T.Pplus) * T.Pplus = m / 2 := by field_simp
  have hδ' : (1 - m / (2 * T.Pplus)) * T.Pplus = T.Pplus - m / 2 := by rw [sub_mul, hδ, one_mul]
  obtain ⟨C, hC⟩ := H legs spins colors (m / (2 * T.Pplus)) (by positivity) 0
  have hG : ∀ p : WardVar × ℝ, |p.2| < T.Pplus - m / 2 → m / 2 < |A - p.2| →
      |A - p.2| < T.Pplus - m / 2 → T.GluonEndpointConserving (m / (2 * T.Pplus)) legs i
        (ks ⟨A, p.1.1.1, p.1.1.2⟩ ⟨p.2, p.1.2.1, p.1.2.2⟩) := by
    intro p a1 a2 a3
    refine hi _ _ _ ?_ ?_ hA ?_ ?_ ?_ <;> simp only [hδ, hδ'] <;> linarith
  have hev : ∀ᶠ p : WardVar × ℝ in 𝓝 p0, |p.2| < T.Pplus - m / 2 ∧ m / 2 < |A - p.2| ∧
      |A - p.2| < T.Pplus - m / 2 := by
    have c1 : Continuous fun p : WardVar × ℝ => |p.2| := by fun_prop
    have c2 : Continuous fun p : WardVar × ℝ => |A - p.2| := by fun_prop
    exact (c1.continuousAt.eventually (gt_mem_nhds (by linarith))).and
      ((c2.continuousAt.eventually (lt_mem_nhds (by linarith))).and
        (c2.continuousAt.eventually (gt_mem_nhds (by linarith))))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let D : WardVar × ℝ → ℝ := fun p =>
    C * T.collinearDist (ks ⟨A, p.1.1.1, p.1.1.2⟩ ⟨p.2, p.1.2.1, p.1.2.2⟩)
      (ks ⟨A, p0.1.1.1, p0.1.1.2⟩ ⟨p0.2, p0.1.2.1, p0.1.2.2⟩) ^ α * (1 + 1)
  have hD : Continuous D := by
    simp only [D, h.dist, legDist, lcSub]
    refine (continuous_const.mul (Continuous.rpow_const ?_ fun _ => Or.inr hα.le)).mul
      continuous_const
    fun_prop
  have hD0 : D p0 = 0 := by
    simp [D, h.dist, legDist, Real.zero_rpow hα.ne']
  have hlim : Tendsto D (𝓝 p0) (𝓝 0) := by
    have := hD.tendsto p0
    rwa [hD0] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hev] with p hp
  have := hC i _ _ (hG p hp.1 hp.2.1 hp.2.2) (hG p0 (by linarith) (by linarith) (by linarith))
  rwa [T.decayWeight_zero, T.decayWeight_zero] at this

/-- **[P4.h8.w.h16]** Joint measurability of the slice amplitude. -/
theorem aestronglyMeasurable_sliceAmp (hT : T.CollinearScaling) (h : WardLegs T legs ks) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    AEStronglyMeasurable (Function.uncurry (sliceAmp T legs ks A spins colors))
      ((volume : Measure WardVar).prod (volume : Measure ℝ)) := by
  set U := {p : WardVar × ℝ | |p.2| < T.Pplus ∧ |A - p.2| < T.Pplus ∧ 0 < |A - p.2|} with hU
  have c1 : Continuous fun p : WardVar × ℝ => |p.2| := by fun_prop
  have c2 : Continuous fun p : WardVar × ℝ => |A - p.2| := by fun_prop
  have hUo : IsOpen U := (isOpen_lt c1 continuous_const).and
    ((isOpen_lt c2 continuous_const).and (isOpen_lt continuous_const c2))
  have hm : AEStronglyMeasurable (U.indicator (Function.uncurry (sliceAmp T legs ks A spins colors)))
      ((volume : Measure WardVar).prod (volume : Measure ℝ)) :=
    (aestronglyMeasurable_indicator_iff hUo.measurableSet).2
      ((continuousOn_sliceAmp hT h hA hAP spins colors).aestronglyMeasurable hUo.measurableSet)
  refine hm.congr ?_
  have hfin : ({A, T.Pplus, -T.Pplus, A - T.Pplus, A + T.Pplus} : Set ℝ).Finite := by simp
  have hae : ∀ᵐ s : ℝ, s ∉ ({A, T.Pplus, -T.Pplus, A - T.Pplus, A + T.Pplus} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero _)
  have hae2 : ∀ᵐ p : WardVar × ℝ ∂((volume : Measure WardVar).prod (volume : Measure ℝ)),
      p.2 ∉ ({A, T.Pplus, -T.Pplus, A - T.Pplus, A + T.Pplus} : Set ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae hae
  filter_upwards [hae2] with p hp
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  by_cases hpU : p ∈ U
  · rw [indicator_of_mem hpU]
  · rw [indicator_of_notMem hpU]
    refine (sliceAmp_eq_zero hT h A spins colors p.1 p.2 ?_).symm
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    refine hpU ⟨lt_of_le_of_ne hcon.1 fun he => ?_, lt_of_le_of_ne hcon.2 fun he => ?_,
      abs_pos.2 (sub_ne_zero.2 (Ne.symm p1))⟩
    · rcases (abs_eq T.Pplus_pos.le).1 he with he | he
      · exact p2 he
      · exact p3 he
    · rcases (abs_eq T.Pplus_pos.le).1 he with he | he
      · exact p4 (by linarith)
      · exact p5 (by linarith)

/-- **[P4.h8.w.d11]** Integrable majorant in the slice variables. -/
noncomputable def sliceMajorant (T : TargetSubgraph nf) (A : ℝ) (y : WardVar) : ℝ :=
  legMajorant T A y.1 * legMajorant T A (y.1 - y.2) + legMajorant T A y.1 * legMajorant T A y.2

/-- **[P4.h8.w.h17]** The two parts of the slice majorant are integrable. -/
theorem integrable_sliceMajorant (T : TargetSubgraph nf) {A : ℝ} (hA : 0 < A) :
    Integrable (fun y : WardVar => legMajorant T A y.1 * legMajorant T A (y.1 - y.2)) ∧
      Integrable (sliceMajorant T A) := by
  have hV := integrable_legMajorant T hA
  have h2 : Integrable (fun y : WardVar => legMajorant T A y.1 * legMajorant T A y.2) :=
    hV.mul_prod hV
  have h1 : Integrable (fun y : WardVar => legMajorant T A y.1 * legMajorant T A (y.1 - y.2)) := by
    have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddLeftInvariant :=
      inferInstanceAs (((volume : Measure ℝ).prod
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddLeftInvariant)
    have hmp := measurePreserving_prod_neg_add
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))
    refine (hmp.integrable_comp_of_integrable h2).congr (ae_of_all _ fun y => ?_)
    simp only [Function.comp]
    rw [← (legMajorant_nonneg_even T A (y.1 - y.2)).2, neg_sub, sub_eq_neg_add]
  exact ⟨h1, h1.add h2⟩

/-- **[P4.h8.w.h18]** Decay bound of the slice amplitude ([H3] `decay` at power `4`): for `|g⁺| ≤ A/2`
the legs `K`, `K − g` give the decay, otherwise `K` and `g`. -/
theorem exists_sliceAmp_bound (hT : T.CollinearScaling) (h : WardLegs T legs ks) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) :
    ∃ e : ℝ, e < 1 ∧ ∀ (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
      (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx), ∃ C : ℝ, 0 ≤ C ∧
      ∀ y s, s ≠ 0 → s ≠ A → ‖sliceAmp T legs ks A spins colors y s‖ ≤
        sliceMajorant T A y * (C * (plusGrowth T.Pplus e s + plusGrowth T.Pplus e (A - s))) := by
  have hP := T.Pplus_pos
  obtain ⟨η, hη0, hη1, H⟩ := hT.decayMargin.margin
  refine ⟨1 - η, by linarith, fun spins colors => ?_⟩
  obtain ⟨C, -, hC⟩ := H legs spins colors _ (T.margin_pos hAP) 4
  set e := 1 - η with he
  have he0 : 0 ≤ e := by linarith
  set a := |A / T.Pplus| ^ e with ha
  set c := (A / 2 / T.Pplus) ^ e with hc
  have ha0 : 0 < a := Real.rpow_pos_of_pos (abs_pos.2 (div_pos hA hP).ne') _
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max C 0 / (a * c), by positivity, fun y s hs0 hsA => ?_⟩
  have hφ := (integrable_plusGrowth (e := e) hP (by linarith)).1
  have hV := fun p => (legMajorant_nonneg_even T A p).1
  have hrhs : 0 ≤ sliceMajorant T A y * (max C 0 / (a * c) *
      (plusGrowth T.Pplus e s + plusGrowth T.Pplus e (A - s))) := by
    have := hφ s; have := hφ (A - s)
    have := hV y.1; have := hV y.2; have := hV (y.1 - y.2)
    unfold sliceMajorant; positivity
  by_cases hsupp : T.Pplus < |s| ∨ T.Pplus < |A - s|
  · rw [sliceAmp_eq_zero hT h A spins colors y s hsupp, norm_zero]; exact hrhs
  rw [not_or, not_lt, not_lt] at hsupp
  obtain ⟨s1, s2⟩ := hsupp
  have hsA' : A - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsA)
  set K : LC := ⟨A, y.1.1, y.1.2⟩
  set g : LC := ⟨s, y.2.1, y.2.2⟩
  have hb := hC (ks K g) (by rw [h.total, sub_sub_cancel])
  rw [h.prod, h.weight] at hb
  set X := ‖sliceAmp T legs ks A spins colors y s‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  change a * |s / T.Pplus| ^ e * |(A - s) / T.Pplus| ^ e * X ≤ _ at hb
  set b := |s / T.Pplus| ^ e with hbd
  set k := |(A - s) / T.Pplus| ^ e with hkd
  have hb0 : 0 < b := Real.rpow_pos_of_pos (abs_pos.2 (div_ne_zero hs0 hP.ne')) _
  have hk0 : 0 < k := Real.rpow_pos_of_pos (abs_pos.2 (div_ne_zero hsA' hP.ne')) _
  have gs : plusGrowth T.Pplus e s = b⁻¹ := by
    rw [plusGrowth, indicator_of_mem (abs_le.1 s1), Real.rpow_neg (abs_nonneg _)]
  have gk : plusGrowth T.Pplus e (A - s) = k⁻¹ := by
    rw [plusGrowth, indicator_of_mem (abs_le.1 s2), Real.rpow_neg (abs_nonneg _)]
  have big : ∀ u : ℝ, A / 2 ≤ |u| → c ≤ |u / T.Pplus| ^ e := fun u hu => by
    refine Real.rpow_le_rpow (by positivity) ?_ he0
    rw [abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right hu hP.le
  have wK := legWeight_mem T (N := 4) (by norm_num) K
  have wg := legWeight_mem T (N := 4) (by norm_num) g
  have wk := legWeight_mem T (N := 4) (by norm_num) (lcSub K g)
  have bK : legWeight T 4 K ≤ legMajorant T A y.1 :=
    legWeight_le_majorant T hA K (by change A / 2 ≤ |A|; rw [abs_of_pos hA]; linarith)
  have hmax : C * (legWeight T 4 K * legWeight T 4 g * legWeight T 4 (lcSub K g)) ≤
      max C 0 * (legWeight T 4 K * legWeight T 4 g * legWeight T 4 (lcSub K g)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      have := wK.1; have := wg.1; have := wk.1; positivity)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  rw [gs, gk]
  rcases le_or_gt |s| (A / 2) with hs | hs
  · have hk2 : A / 2 ≤ |A - s| := by
      have := abs_le.1 hs
      exact le_trans (by linarith) (le_abs_self _)
    have bk : legWeight T 4 (lcSub K g) ≤ legMajorant T A (y.1 - y.2) :=
      legWeight_le_majorant T hA (lcSub K g) hk2
    have hw : legWeight T 4 K * legWeight T 4 g * legWeight T 4 (lcSub K g) ≤
        sliceMajorant T A y := by
      calc _ ≤ legWeight T 4 K * 1 * legWeight T 4 (lcSub K g) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wg.2 wK.1) wk.1
        _ ≤ legMajorant T A y.1 * legMajorant T A (y.1 - y.2) := by
            rw [mul_one]; exact mul_le_mul bK bk wk.1 (hV _)
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (hV _) (hV _))
    have h1 : a * b * c * X ≤ max C 0 * sliceMajorant T A y := by
      calc a * b * c * X ≤ a * b * k * X := by
            have := big _ hk2
            gcongr
        _ ≤ _ := hb.trans (hmax.trans (mul_le_mul_of_nonneg_left hw hC0))
    have hS : 0 ≤ sliceMajorant T A y := add_nonneg (mul_nonneg (hV _) (hV _))
      (mul_nonneg (hV _) (hV _))
    calc X ≤ sliceMajorant T A y * (max C 0 / (a * c) * b⁻¹) := by
          rw [show sliceMajorant T A y * (max C 0 / (a * c) * b⁻¹) =
            max C 0 * sliceMajorant T A y / (a * b * c) by field_simp, le_div_iff₀ (by positivity)]
          linarith
      _ ≤ _ := by
          have : 0 ≤ k⁻¹ := by positivity
          gcongr
          linarith
  · have bg : legWeight T 4 g ≤ legMajorant T A y.2 := legWeight_le_majorant T hA g hs.le
    have hw : legWeight T 4 K * legWeight T 4 g * legWeight T 4 (lcSub K g) ≤
        sliceMajorant T A y := by
      calc _ ≤ legWeight T 4 K * legWeight T 4 g * 1 :=
            mul_le_mul_of_nonneg_left wk.2 (mul_nonneg wK.1 wg.1)
        _ ≤ legMajorant T A y.1 * legMajorant T A y.2 := by
            rw [mul_one]; exact mul_le_mul bK bg wg.1 (hV _)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (hV _) (hV _))
    have h1 : a * c * k * X ≤ max C 0 * sliceMajorant T A y := by
      calc a * c * k * X ≤ a * b * k * X := by
            have := big _ hs.le
            gcongr
        _ ≤ _ := hb.trans (hmax.trans (mul_le_mul_of_nonneg_left hw hC0))
    have hS : 0 ≤ sliceMajorant T A y := add_nonneg (mul_nonneg (hV _) (hV _))
      (mul_nonneg (hV _) (hV _))
    calc X ≤ sliceMajorant T A y * (max C 0 / (a * c) * k⁻¹) := by
          rw [show sliceMajorant T A y * (max C 0 / (a * c) * k⁻¹) =
            max C 0 * sliceMajorant T A y / (a * c * k) by field_simp, le_div_iff₀ (by positivity)]
          linarith
      _ ≤ _ := by
          have : 0 ≤ b⁻¹ := by positivity
          gcongr
          linarith

/-- **[P4.h8.w.h19]** Joint integrability of the slice amplitude from [H3]. -/
theorem integrable_sliceAmp (hT : T.CollinearScaling) (h : WardLegs T legs ks) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    Integrable (Function.uncurry (sliceAmp T legs ks A spins colors)) := by
  have hP := T.Pplus_pos
  obtain ⟨e, he, H⟩ := exists_sliceAmp_bound hT h hA hAP
  obtain ⟨C, hC0, hC⟩ := H spins colors
  have hφ := (integrable_plusGrowth (e := e) hP he).2
  have hg : Integrable (fun s : ℝ => C * (plusGrowth T.Pplus e s + plusGrowth T.Pplus e (A - s))) :=
    (hφ.add (hφ.comp_sub_left A)).const_mul C
  have hB := (integrable_sliceMajorant T hA).2.mul_prod hg
  refine hB.mono' (aestronglyMeasurable_sliceAmp hT h hA hAP spins colors) ?_
  have hae : ∀ᵐ s : ℝ, s ≠ 0 ∧ s ≠ A := by
    have : ({0, A} : Set ℝ).Finite := by simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (this.measure_zero volume)] with s hs
    simpa [not_or] using hs
  have hae2 : ∀ᵐ p : WardVar × ℝ ∂((volume : Measure WardVar).prod (volume : Measure ℝ)),
      p.2 ≠ 0 ∧ p.2 ≠ A := Measure.quasiMeasurePreserving_snd.ae hae
  filter_upwards [hae2] with p hp
  exact hC p.1 p.2 hp.1 hp.2

/-- **[P4.h8.w.h20] The three-leg amplitude on the slice satisfies the hypotheses of the pole limit
[P4.h8.w17]**, with a margin `a` and exponent `α` independent of the labels ([H3] `decay`,
`holder_gluon` at power `4`). -/
theorem exists_poleRegular_sliceAmp (hT : T.CollinearScaling) (h : WardLegs T legs ks) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) :
    ∃ a α : ℝ, 0 < a ∧ 0 < α ∧ ∀ (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
      (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx),
      PoleRegular a α (sliceAmp T legs ks A spins colors) := by
  have hP := T.Pplus_pos
  obtain ⟨α, hα, -, H⟩ := hT.holder_gluon_single
  obtain ⟨i, hi⟩ := h.endpoint
  set a := min (A / 2) ((T.Pplus - A) / 2) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by linarith)
  have a1 : a ≤ A / 2 := min_le_left _ _
  have a2 : a ≤ (T.Pplus - A) / 2 := min_le_right _ _
  refine ⟨a, α, ha0, hα, fun spins colors => ?_⟩
  have hδ : a / T.Pplus * T.Pplus = a := div_mul_cancel₀ _ hP.ne'
  have hδ' : (1 - a / T.Pplus) * T.Pplus = T.Pplus - a := by rw [sub_mul, hδ, one_mul]
  obtain ⟨C, hC⟩ := H legs spins colors (a / T.Pplus) (by positivity) 4
  have hG : ∀ (y : WardVar) (t : ℝ), |t| < a → T.GluonEndpointConserving (a / T.Pplus) legs i
        (ks ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩) := by
    intro y t ht
    have ht' := abs_lt.1 ht
    refine hi _ _ _ ?_ ?_ hA ?_ ?_ ?_ <;> simp only [hδ, hδ']
    · linarith
    · linarith
    · linarith
    · exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_le]; constructor <;> linarith
  have hV := fun p => (legMajorant_nonneg_even T A p).1
  have hw : ∀ (y : WardVar) (t : ℝ), |t| < a →
      T.decayWeight 4 (ks ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩) ≤
        legMajorant T A y.1 * legMajorant T A (y.1 - y.2) := by
    intro y t ht
    have ht' := abs_lt.1 ht
    rw [h.weight]
    have wK := legWeight_mem T (N := 4) (by norm_num) ⟨A, y.1.1, y.1.2⟩
    have wg := legWeight_mem T (N := 4) (by norm_num) ⟨t, y.2.1, y.2.2⟩
    have wk := legWeight_mem T (N := 4) (by norm_num)
      (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩)
    have bK : legWeight T 4 ⟨A, y.1.1, y.1.2⟩ ≤ legMajorant T A y.1 :=
      legWeight_le_majorant T hA _ (by change A / 2 ≤ |A|; rw [abs_of_pos hA]; linarith)
    have bk : legWeight T 4 (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩) ≤
        legMajorant T A (y.1 - y.2) :=
      legWeight_le_majorant T hA _ (le_trans (by linarith) (le_abs_self (A - t)))
    calc _ ≤ legWeight T 4 ⟨A, y.1.1, y.1.2⟩ * 1 *
          legWeight T 4 (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wg.2 wK.1) wk.1
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul bK bk wk.1 (hV _)
  let Cy : WardVar → ℝ := fun y => max C 0 * (2 / T.Pplus) ^ α * 2 *
    (legMajorant T A y.1 * legMajorant T A (y.1 - y.2))
  have hCy : Integrable Cy := (integrable_sliceMajorant T hA).1.const_mul _
  have hhol : ∀ (y : WardVar) t, |t| < a → ‖sliceAmp T legs ks A spins colors y t -
      sliceAmp T legs ks A spins colors y 0‖ ≤ Cy y * |t| ^ α := by
    intro y t ht
    have h0 : |(0 : ℝ)| < a := by rwa [abs_zero]
    have hb := hC i _ _ (hG y t ht) (hG y 0 h0)
    have hd : T.collinearDist (ks ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩)
        (ks ⟨A, y.1.1, y.1.2⟩ ⟨0, y.2.1, y.2.2⟩) = 2 / T.Pplus * |t| := by
      rw [h.dist]
      simp [legDist, lcSub]
      ring
    rw [hd, Real.mul_rpow (by positivity) (abs_nonneg _)] at hb
    refine hb.trans ?_
    have w1 := hw y t ht
    have w2 := hw y 0 h0
    have hp : 0 ≤ (2 / T.Pplus) ^ α * |t| ^ α := by positivity
    have wn : ∀ g, 0 ≤ T.decayWeight 4 (ks ⟨A, y.1.1, y.1.2⟩ g) := fun g => by
      rw [h.weight]
      exact mul_nonneg (mul_nonneg (legWeight_mem T (by norm_num) _).1
        (legWeight_mem T (by norm_num) _).1) (legWeight_mem T (by norm_num) _).1
    calc _ ≤ max C 0 * ((2 / T.Pplus) ^ α * |t| ^ α) *
          (T.decayWeight 4 (ks ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1, y.2.2⟩) +
            T.decayWeight 4 (ks ⟨A, y.1.1, y.1.2⟩ ⟨0, y.2.1, y.2.2⟩)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
            (add_nonneg (wn _) (wn _))
      _ ≤ max C 0 * ((2 / T.Pplus) ^ α * |t| ^ α) *
          (legMajorant T A y.1 * legMajorant T A (y.1 - y.2) +
            legMajorant T A y.1 * legMajorant T A (y.1 - y.2)) :=
          mul_le_mul_of_nonneg_left (add_le_add w1 w2) (mul_nonneg (le_max_right _ _) hp)
      _ = _ := by simp only [Cy]; ring
  refine ⟨integrable_sliceAmp hT h hA hAP spins colors, ?_, Cy, hCy, hhol⟩
  obtain ⟨e, he, Hb⟩ := exists_sliceAmp_bound hT h hA hAP
  obtain ⟨C', hC0', hC'⟩ := Hb spins colors
  have hc : Continuous fun y : WardVar => sliceAmp T legs ks A spins colors y 0 := by
    have hco := continuousOn_sliceAmp hT h hA hAP spins colors
    refine hco.comp_continuous (f := fun y : WardVar => (y, (0 : ℝ))) (by fun_prop) fun y => ?_
    simp only [mem_ofPred_eq, abs_zero, sub_zero, abs_of_pos hA]
    exact ⟨hP, hAP, hA⟩
  have ht2 : |a / 2| < a := by rw [abs_of_pos (by linarith)]; linarith
  refine (((integrable_sliceMajorant T hA).2.mul_const (C' * (plusGrowth T.Pplus e (a / 2) +
    plusGrowth T.Pplus e (A - a / 2)))).add (hCy.mul_const (|a / 2| ^ α))).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have b1 := hC' y (a / 2) (by linarith) (by linarith)
  have b2 := hhol y (a / 2) ht2
  calc ‖sliceAmp T legs ks A spins colors y 0‖ ≤ ‖sliceAmp T legs ks A spins colors y (a / 2)‖ +
        ‖sliceAmp T legs ks A spins colors y (a / 2) - sliceAmp T legs ks A spins colors y 0‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := add_le_add b1 b2

end Amplitude

end OrderOne

end DISFact
