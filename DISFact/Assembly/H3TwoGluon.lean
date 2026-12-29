import DISFact.Assembly.H3TwoGluonSlice

/-!
# [H3.z1–z9] H3 gives the pole limit of two target gluons

The three placements of two target gluons (both left, both right, one on each side) are slices [H3.y7]. With [H3.y14] and the
finite sums over spin and colour the clause `gluon_zero` of H3 gives `TwoGluonPoleRegular` [P4.h12.b.d14], the statement that
B161 asks for.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne Filter MeasureTheory Set Topology

/-- **[H3.z1]** The distance to the end points bounds the distance of `|s|` and `|A − s|` to `P`. -/
theorem poleDist_abs (P A s : ℝ) : poleDist P A s ≤ |A - s| ∧ poleDist P A s ≤ |(|s| - P)| ∧
    poleDist P A s ≤ |(|A - s| - P)| := by
  obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := poleDist_facts P A s
  refine ⟨by rwa [abs_sub_comm], ?_, ?_⟩
  · rcases abs_choice s with h | h <;> rw [h]
    · exact h2
    · rwa [show -s - P = -(s + P) by ring, abs_neg]
  · rcases abs_choice (A - s) with h | h <;> rw [h]
    · rwa [show A - s - P = -(s - (A - P)) by ring, abs_neg]
    · rwa [show -(A - s) - P = s - (A + P) by ring]

/-- **[H3.z2]** A pole variable off the end points is inside or outside by at least the distance. -/
theorem poleDist_cases {P A s : ℝ} (hs : 0 < poleDist P A s) :
    (|s| ≤ P - poleDist P A s ∧ |A - s| ≤ P - poleDist P A s) ∨ P + poleDist P A s ≤ |s| ∨ P + poleDist P A s ≤ |A - s| := by
  obtain ⟨-, h2, h3⟩ := poleDist_abs P A s
  rcases le_abs.1 h2 with h | h
  · exact Or.inr (Or.inl (by linarith))
  · rcases le_abs.1 h3 with h' | h'
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- **[H3.z3]** The legs `A − s`, `s − t`, `t`, `A` of two gluons on one side. -/
theorem same_near {P A : ℝ} (hP : 0 < P) :
    (∀ s, 0 < poleDist P A s →
      (∀ t, |t| < poleDist P A s / 2 → (|A - s| ≤ P - poleDist P A s / 2 ∧ poleDist P A s / 2 ≤ |A - s|) ∧
        |s - t| ≤ P - poleDist P A s / 2 ∧ |t| ≤ P - poleDist P A s / 2 ∧
        (|A| ≤ P - poleDist P A s / 2 ∧ poleDist P A s / 2 ≤ |A|)) ∨
      ∀ t, |t| < poleDist P A s / 2 → P < |A - s| ∨ P < |s - t|) ∧
    (∀ t, 0 < poleDist P A t →
      (∀ s, |s| < poleDist P A t / 2 → (|A - s| ≤ P - poleDist P A t / 2 ∧ poleDist P A t / 2 ≤ |A - s|) ∧
        |s - t| ≤ P - poleDist P A t / 2 ∧ |t| ≤ P - poleDist P A t / 2 ∧
        (|A| ≤ P - poleDist P A t / 2 ∧ poleDist P A t / 2 ≤ |A|)) ∨
      ∀ s, |s| < poleDist P A t / 2 → P < |t|) := by
  constructor
  · intro s hs
    obtain ⟨a1, a2, -⟩ := poleDist_facts P A s
    obtain ⟨b1, -⟩ := poleDist_abs P A s
    have hA : |A| = A := abs_of_pos (by linarith)
    rcases poleDist_cases hs with ⟨h, h'⟩ | h | h
    · refine Or.inl fun t ht => ⟨⟨by linarith, by linarith⟩, ?_, by linarith, by rw [hA]; constructor <;> linarith⟩
      linarith [abs_sub s t]
    · refine Or.inr fun t ht => Or.inr ?_
      linarith [abs_sub_abs_le_abs_sub s t]
    · exact Or.inr fun t ht => Or.inl (by linarith)
  · intro t ht
    obtain ⟨a1, a2, -⟩ := poleDist_facts P A t
    have hA : |A| = A := abs_of_pos (by linarith)
    obtain ⟨-, b2, -⟩ := poleDist_abs P A t
    rcases le_abs.1 b2 with h | h
    · exact Or.inr fun s hs => by linarith
    · refine Or.inl fun s hs => ⟨⟨?_, ?_⟩, ?_, by linarith, by rw [hA]; constructor <;> linarith⟩
      · linarith [abs_sub A s]
      · linarith [abs_sub_abs_le_abs_sub A s]
      · linarith [abs_sub s t]

/-- **[H3.z4]** The legs `A − s`, `s`, `A − t`, `t` of one gluon on each side. -/
theorem each_near {P A : ℝ} (s : ℝ) (hs : 0 < poleDist P A s) :
    (∀ t, |t| < poleDist P A s / 2 → (|A - s| ≤ P - poleDist P A s / 2 ∧ poleDist P A s / 2 ≤ |A - s|) ∧
      |s| ≤ P - poleDist P A s / 2 ∧ (|A - t| ≤ P - poleDist P A s / 2 ∧ poleDist P A s / 2 ≤ |A - t|) ∧
      |t| ≤ P - poleDist P A s / 2) ∨ P < |A - s| ∨ P < |s| := by
  obtain ⟨a1, a2, -⟩ := poleDist_facts P A s
  obtain ⟨b1, -⟩ := poleDist_abs P A s
  have hA : |A| = A := abs_of_pos (by linarith)
  rcases poleDist_cases hs with ⟨h, h'⟩ | h | h
  · refine Or.inl fun t ht => ⟨⟨by linarith, by linarith⟩, by linarith, ⟨?_, ?_⟩, by linarith⟩
    · linarith [abs_sub A t]
    · linarith [abs_sub_abs_le_abs_sub A t]
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inr (Or.inl (by linarith))

/-- **[H3.z5]** The boundary of the support is a null set of the pole variables. -/
theorem ae_boundary {P A : ℝ} (hA : 0 < A) (hAP : A < P) : ∀ᵐ q : ℝ × ℝ, |A - q.1| ≠ P ∧ |A - q.2| ≠ P ∧ |q.1| ≠ P ∧
    |q.2| ≠ P ∧ |q.1 - q.2| ≠ P := by
  have h := ae_poleDist_pos hA hAP
  have e1 : ∀ᵐ q : ℝ × ℝ, 0 < poleDist P A q.1 := Measure.quasiMeasurePreserving_fst.ae h
  have e2 : ∀ᵐ q : ℝ × ℝ, 0 < poleDist P A q.2 := Measure.quasiMeasurePreserving_snd.ae h
  have e3 : ∀ᵐ q : ℝ × ℝ, 0 < poleDist P A (q.1 - q.2) :=
    (quasiMeasurePreserving_sub (volume : Measure ℝ) (volume : Measure ℝ)).ae h
  have key : ∀ s, 0 < poleDist P A s → |s| ≠ P ∧ |A - s| ≠ P := fun s hs => by
    obtain ⟨-, b2, b3⟩ := poleDist_abs P A s
    constructor <;> intro h0
    · rw [h0, sub_self, abs_zero] at b2; linarith
    · rw [h0, sub_self, abs_zero] at b3; linarith
  filter_upwards [e1, e2, e3] with q h1 h2 h3
  exact ⟨(key _ h1).2, (key _ h2).2, (key _ h1).1, (key _ h2).1, (key _ h3).1⟩

/-- **[H3.z5a]** Far away one of the legs `A − s`, `t` is outside. -/
theorem far_leg {P A s : ℝ} (hA : 0 < A) (hAP : A < P) (hs : 2 * P < |s|) : P < |A - s| := by
  have := abs_sub_abs_le_abs_sub s A
  rw [abs_of_pos hA, abs_sub_comm] at this
  linarith

/-- **[H3.z5b]** The small quark momenta are at least the distances to the end points. -/
theorem quark_le {P A s t u v b : ℝ} (hP : 0 < P) (hA : 0 ≤ A) (hAP : A ≤ P) (hb : 0 ≤ b) (hu : poleDist P A s ≤ |u|)
    (hv : poleDist P A t ≤ |v|) :
    (poleDist P A s / P) ^ b * (poleDist P A t / P) ^ b ≤ |u / P| ^ b * |v / P| ^ b := by
  have h1 := poleDist_nonneg hA hAP s
  have h2 := poleDist_nonneg hA hAP t
  rw [abs_div, abs_div, abs_of_pos hP]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hu hP.le) hb)
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hv hP.le) hb) (by positivity) (by positivity)

variable {nf : ℕ} (T : TargetSubgraph nf)

/-- **[H3.z6]** Distance of two four-leg configurations that differ in the plus momenta only. -/
theorem collinearDist_plus {legs : List (FieldKind nf × Bool)} {k k' : Fin legs.length → LC}
    (hm : ∀ j, (k j).minus = (k' j).minus) (hp : ∀ j, (k j).perp = (k' j).perp) :
    T.collinearDist k k' = ∑ j, |(k j).plus - (k' j).plus| / T.Pplus := by
  unfold TargetSubgraph.collinearDist
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm, hp]
  simp

/-- **[H3.z6a]** The weight of the total momentum in terms of the leg variable. -/
theorem totalWeight_eq {legs : List (FieldKind nf × Bool)} {k : Fin legs.length → LC} {K : LC} (N : ℝ)
    (h1 : ∑ j with (legs.get j).2 = true, (k j).plus = K.plus) (h2 : ∑ j with (legs.get j).2 = true, (k j).minus = K.minus)
    (h3 : ∑ j with (legs.get j).2 = true, (k j).perp = K.perp) : T.totalWeight N k = legZ T.m K ^ (-N) := by
  unfold TargetSubgraph.totalWeight TargetSubgraph.leftMomentum legZ
  rw [h1, h2, h3]

/-- **[H3.z6b]** The gluon minus weight bounds each gluon minus momentum. -/
theorem omega_le_gluonOmega {A : ℝ} (hA : 0 < A) (hAP : A < T.Pplus) (y : TwoVar) :
    1 + 2 * (A / 3) / T.m ^ 2 * |y.2.1.1| ≤ gluonOmega T y ∧ 1 + 2 * (A / 3) / T.m ^ 2 * |y.2.2.1| ≤ gluonOmega T y := by
  have hm := T.m_pos
  have hP := T.Pplus_pos
  have hc : 2 * (A / 3) / T.m ^ 2 ≤ T.Pplus / T.m ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e : gluonOmega T y = 1 + T.Pplus / T.m ^ 2 * (|y.2.1.1| + |y.2.2.1|) := by unfold gluonOmega; ring
  have h0 : 0 ≤ T.Pplus / T.m ^ 2 := by positivity
  rw [e]
  have a1 := abs_nonneg y.2.1.1
  have a2 := abs_nonneg y.2.2.1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hc a1, mul_nonneg h0 a2]
  · nlinarith [mul_le_mul_of_nonneg_right hc a2, mul_nonneg h0 a1]

/-- **[H3.z7a]** Leg momenta for two gluons on the left. -/
def ksLeft (A : ℝ) (y : TwoVar) (s t : ℝ) : Fin 4 → LC :=
  ![lcSub (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨s - t, y.2.1.1, y.2.1.2⟩) ⟨t, y.2.2.1, y.2.2.2⟩, ⟨s - t, y.2.1.1, y.2.1.2⟩,
    ⟨t, y.2.2.1, y.2.2.2⟩, ⟨A, y.1.1, y.1.2⟩]

/-- **[H3.z7b]** Leg momenta for two gluons on the right. -/
def ksRight (A : ℝ) (y : TwoVar) (s t : ℝ) : Fin 4 → LC :=
  ![⟨A, y.1.1, y.1.2⟩, lcSub (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.1.1, y.2.1.2⟩) ⟨s - t, y.2.2.1, y.2.2.2⟩,
    ⟨t, y.2.1.1, y.2.1.2⟩, ⟨s - t, y.2.2.1, y.2.2.2⟩]

/-- **[H3.z7c]** Leg momenta for one gluon on each side. -/
def ksEach (A : ℝ) (y : TwoVar) (s t : ℝ) : Fin 4 → LC :=
  ![lcSub ⟨A, y.1.1, y.1.2⟩ ⟨s, y.2.1.1, y.2.1.2⟩, ⟨s, y.2.1.1, y.2.1.2⟩,
    lcSub ⟨A, y.1.1, y.1.2⟩ ⟨t, y.2.2.1, y.2.2.2⟩, ⟨t, y.2.2.1, y.2.2.2⟩]

/-- **[H3.z7d]** The weights of two gluons on one side, in the order quark leg, gluons, total momentum. -/
theorem weights_same {A : ℝ} (hA : 0 < A) (hAP : A < T.Pplus) {σ : ℝ} (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (y : TwoVar) {a b : ℝ}
    {k : LC} (hk : k = lcSub (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨a, y.2.1.1, y.2.1.2⟩) ⟨b, y.2.2.1, y.2.2.2⟩) :
    legZ T.m k ^ (-30 : ℝ) * legZ T.m ⟨a, y.2.1.1, y.2.1.2⟩ ^ (-30 : ℝ) * legZ T.m ⟨b, y.2.2.1, y.2.2.2⟩ ^ (-30 : ℝ) *
        legZ T.m ⟨A, y.1.1, y.1.2⟩ ^ (-30 : ℝ) * (legZ T.m ⟨A, y.1.1, y.1.2⟩ ^ (-15 : ℝ) * gluonOmega T y ^ (-σ)) ≤
      64 ^ 3 * twoMaj (2 * (A / 3) / T.m ^ 2) T.m σ y := by
  have hm := T.m_pos
  subst hk
  obtain ⟨o₁, o₂⟩ := omega_le_gluonOmega T hA hAP y
  refine weights_le_twoMaj_same (K := y.1) (g₁ := y.2.1) (g₂ := y.2.2) (by positivity) hm hσ hσ2 (one_le_legZ _ _)
    (one_le_legZ _ _) (one_le_legZ _ _) (one_le_legZ _ _) (one_le_legZ _ _) (tau_le_legZ hm ⟨A, y.1.1, y.1.2⟩)
    (tau_le_legZ hm (lcSub (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨a, y.2.1.1, y.2.1.2⟩) ⟨b, y.2.2.1, y.2.2.2⟩))
    (tau_le_legZ hm ⟨a, y.2.1.1, y.2.1.2⟩) (tau_le_legZ hm ⟨b, y.2.2.1, y.2.2.2⟩)
    (omega_le_legZ (k := ⟨A, y.1.1, y.1.2⟩) hm (by simp only [abs_of_pos hA]; linarith)) o₁ o₂ ?_
  by_cases h1 : A / 3 ≤ |A - a - b|
  · exact Or.inl (omega_le_legZ (k := lcSub (lcSub ⟨A, y.1.1, y.1.2⟩ ⟨a, y.2.1.1, y.2.1.2⟩) ⟨b, y.2.2.1, y.2.2.2⟩) hm h1)
  by_cases h2 : A / 3 ≤ |a|
  · exact Or.inr (Or.inl (omega_le_legZ (k := ⟨a, y.2.1.1, y.2.1.2⟩) hm h2))
  by_cases h3 : A / 3 ≤ |b|
  · exact Or.inr (Or.inr (omega_le_legZ (k := ⟨b, y.2.2.1, y.2.2.2⟩) hm h3))
  rw [not_le] at h1 h2 h3
  exact absurd hA (not_lt.2 (by linarith [le_abs_self (A - a - b), le_abs_self a, le_abs_self b]))

/-- **[H3.z7e]** The weights of one gluon on each side. -/
theorem weights_each {A : ℝ} (hA : 0 < A) {σ : ℝ} (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (y : TwoVar) (s t : ℝ) :
    legZ T.m (ksEach A y s t 0) ^ (-30 : ℝ) * legZ T.m (ksEach A y s t 1) ^ (-30 : ℝ) *
        legZ T.m (ksEach A y s t 2) ^ (-30 : ℝ) * legZ T.m (ksEach A y s t 3) ^ (-30 : ℝ) *
        (legZ T.m ⟨A, y.1.1, y.1.2⟩ ^ (-15 : ℝ) * gluonOmega T y ^ (-σ)) ≤
      64 ^ 3 * twoMaj (2 * (A / 3) / T.m ^ 2) T.m σ y := by
  have hm := T.m_pos
  have hr : ∀ a, A / 3 ≤ |A - a| ∨ A / 3 ≤ |a| := fun a => by
    by_contra h
    rw [not_or, not_le, not_le] at h
    linarith [h.1, h.2, le_abs_self (A - a), le_abs_self a]
  exact weights_le_twoMaj_each (K := y.1) (g₁ := y.2.1) (g₂ := y.2.2) (by positivity) hm hσ hσ2 (one_le_legZ _ _)
    (one_le_legZ _ _) (one_le_legZ _ _) (one_le_legZ _ _) (one_le_legZ _ _) (one_le_gluonOmega T y)
    (tau_le_legZ hm ⟨A, y.1.1, y.1.2⟩) (tau_le_legZ hm (ksEach A y s t 0)) (tau_le_legZ hm (ksEach A y s t 1))
    (tau_le_legZ hm (ksEach A y s t 2)) (tau_le_legZ hm (ksEach A y s t 3))
    (omega_le_legZ (k := ⟨A, y.1.1, y.1.2⟩) hm (by simp only [abs_of_pos hA]; linarith))
    ((hr s).imp (fun h => omega_le_legZ (k := ksEach A y s t 0) hm h) fun h => omega_le_legZ (k := ksEach A y s t 1) hm h)
    ((hr t).imp (fun h => omega_le_legZ (k := ksEach A y s t 2) hm h) fun h => omega_le_legZ (k := ksEach A y s t 3) hm h)

variable {T} {A : ℝ}

/-- **[H3.z8a] Two gluons on the left are a slice** [H3.y7]. -/
theorem sliceLegs_left (hA : 0 < A) (hAP : A < T.Pplus) (q q' : FieldKind nf) :
    SliceLegs T A [(q, true), (.gluon, true), (.gluon, true), (q', false)] ({1, 2} : Finset (Fin 4))
      (![fun s _ => A - s, fun s t => s - t, fun _ t => t, fun _ _ => A] : Fin 4 → ℝ → ℝ → ℝ) (ksLeft A) := by
  have hP := T.Pplus_pos
  have hpl : ∀ (y : TwoVar) (s t : ℝ) (j : Fin 4), (ksLeft A y s t j).plus =
      (![fun s _ => A - s, fun s t => s - t, fun _ t => t, fun _ _ => A] : Fin 4 → ℝ → ℝ → ℝ) j s t := by
    intro y s t j
    fin_cases j
    · change A - (s - t) - t = A - s
      ring
    all_goals rfl
  have n0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have m1 : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have m2 : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have n3 : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have hc : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
  obtain ⟨N₁, N₂⟩ := same_near (A := A) hP
  refine
    { S_ne := ⟨(1 : Fin 4), m1⟩
      S_gluon := ?_
      plus_eq := hpl
      total := ?_
      cons := ?_
      cont_plus := ?_
      cont_minus := ?_
      cont_perp := ?_
      null := ?_
      near₁ := ?_
      near₂ := ?_
      far := ?_
      quark := ?_
      dist₁ := ?_
      dist₂ := ?_
      weight_y := ?_
      weight_le := ?_ }
  · intro i hi
    change Fin 4 at i
    fin_cases i <;> first | rfl | exact absurd hi n0 | exact absurd hi n3
  · intro y s t
    (simp [Finset.sum_filter, Fin.sum_univ_four, ksLeft, lcSub] <;> abel)
  · intro y s t
    refine ⟨?_, ?_, ?_⟩ <;> (simp [Finset.sum_filter, Fin.sum_univ_four, ksLeft, lcSub] <;> abel)
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : ℝ × ℝ => A - q.1; fun_prop
    · change Continuous fun q : ℝ × ℝ => q.1 - q.2; fun_prop
    · change Continuous fun q : ℝ × ℝ => q.2; fun_prop
    · change Continuous fun _ : ℝ × ℝ => A; fun_prop
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.1 - q.1.2.1.1 - q.1.2.2.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.1.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.2.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.1; fun_prop
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.2 - q.1.2.1.2 - q.1.2.2.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.1.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.2.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.2; fun_prop
  · filter_upwards [ae_boundary hA hAP] with q ⟨h1, h2, h3, h4, h5⟩ j
    change Fin 4 at j
    fin_cases j
    exacts [h1, h5, h4, by change |A| ≠ T.Pplus; rw [abs_of_pos hA]; exact hAP.ne]
  · intro s hs
    refine (N₁ s hs).imp (fun h t ht => ?_) fun h t ht => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := h t ht
      intro j
      change Fin 4 at j
      fin_cases j
      exacts [⟨h1.1, fun _ => h1.2⟩, ⟨h2, fun h => absurd m1 h⟩, ⟨h3, fun h => absurd m2 h⟩, ⟨h4.1, fun _ => h4.2⟩]
    · exact (h t ht).elim (fun h => ⟨(0 : Fin 4), h⟩) fun h => ⟨(1 : Fin 4), h⟩
  · intro t ht
    refine (N₂ t ht).imp (fun h s hs => ?_) fun h s hs => ⟨(2 : Fin 4), h s hs⟩
    obtain ⟨h1, h2, h3, h4⟩ := h s hs
    intro j
    change Fin 4 at j
    fin_cases j
    exacts [⟨h1.1, fun _ => h1.2⟩, ⟨h2, fun h => absurd m1 h⟩, ⟨h3, fun h => absurd m2 h⟩, ⟨h4.1, fun _ => h4.2⟩]
  · rintro s t (h | h)
    · exact ⟨(0 : Fin 4), far_leg hA hAP h⟩
    · exact ⟨(2 : Fin 4), show T.Pplus < |t| by linarith⟩
  · intro s t b hb
    refine (quark_le (u := A - s) (v := A) hP hA.le hAP.le hb (poleDist_abs _ _ _).1
      ((poleDist_facts _ _ _).1.trans (le_abs_self A))).trans (le_of_eq ?_)
    change _ = ∏ j ∈ ({1, 2} : Finset (Fin 4))ᶜ, _
    rw [hc, Finset.prod_pair (by decide)]
    rfl
  · intro y s t
    rw [collinearDist_plus T (fun j => by change Fin 4 at j; fin_cases j <;> rfl)
      (fun j => by change Fin 4 at j; fin_cases j <;> rfl)]
    refine (Fin.sum_univ_four (M := ℝ) _).le.trans ?_
    simp only [hpl]
    change |A - s - (A - s)| / _ + |s - t - (s - 0)| / _ + |t - 0| / _ + |A - A| / _ ≤ _
    rw [show s - t - (s - 0) = -t by ring, abs_neg]
    simp only [sub_self, abs_zero, zero_div, sub_zero]
    exact le_of_eq (by ring)
  · intro y s t
    rw [collinearDist_plus T (fun j => by change Fin 4 at j; fin_cases j <;> rfl)
      (fun j => by change Fin 4 at j; fin_cases j <;> rfl)]
    refine (Fin.sum_univ_four (M := ℝ) _).le.trans ?_
    simp only [hpl]
    change |A - s - (A - 0)| / _ + |s - t - (0 - t)| / _ + |t - t| / _ + |A - A| / _ ≤ _
    rw [show A - s - (A - 0) = -s by ring, show s - t - (0 - t) = s by ring, abs_neg]
    simp only [sub_self, abs_zero, zero_div]
    exact le_of_eq (by ring)
  · intro ρ y s t
    rw [totalWeight_eq T (K := ⟨A, y.1.1, y.1.2⟩) 30 (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksLeft, lcSub] <;> abel))
      (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksLeft, lcSub] <;> abel))
      (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksLeft, lcSub] <;> abel))]
    congr 1
    unfold TargetSubgraph.gluonMinusWeight gluonOmega
    congr 4
    exact Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)
  · intro σ hσ hσ2 y s t
    refine le_trans (le_of_eq ?_) (weights_same T hA hAP hσ hσ2 y (a := s - t) (b := t) rfl)
    congr 1
    exact Fin.prod_univ_four (M := ℝ) _

/-- **[H3.z8b] Two gluons on the right are a slice** [H3.y7]. -/
theorem sliceLegs_right (hA : 0 < A) (hAP : A < T.Pplus) (q q' : FieldKind nf) :
    SliceLegs T A [(q, true), (q', false), (.gluon, false), (.gluon, false)] ({2, 3} : Finset (Fin 4))
      (![fun _ _ => A, fun s _ => A - s, fun _ t => t, fun s t => s - t] : Fin 4 → ℝ → ℝ → ℝ) (ksRight A) := by
  have hP := T.Pplus_pos
  have hpl : ∀ (y : TwoVar) (s t : ℝ) (j : Fin 4), (ksRight A y s t j).plus =
      (![fun _ _ => A, fun s _ => A - s, fun _ t => t, fun s t => s - t] : Fin 4 → ℝ → ℝ → ℝ) j s t := by
    intro y s t j
    fin_cases j
    · rfl
    · change A - t - (s - t) = A - s
      ring
    all_goals rfl
  have n0 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have n1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have m2 : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
  have m3 : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
  have hc : ({2, 3} : Finset (Fin 4))ᶜ = {1, 0} := by decide
  obtain ⟨N₁, N₂⟩ := same_near (A := A) hP
  refine
    { S_ne := ⟨(2 : Fin 4), m2⟩
      S_gluon := ?_
      plus_eq := hpl
      total := ?_
      cons := ?_
      cont_plus := ?_
      cont_minus := ?_
      cont_perp := ?_
      null := ?_
      near₁ := ?_
      near₂ := ?_
      far := ?_
      quark := ?_
      dist₁ := ?_
      dist₂ := ?_
      weight_y := ?_
      weight_le := ?_ }
  · intro i hi
    change Fin 4 at i
    fin_cases i <;> first | rfl | exact absurd hi n0 | exact absurd hi n1
  · intro y s t
    (simp [Finset.sum_filter, Fin.sum_univ_four, ksRight, lcSub] <;> abel)
  · intro y s t
    refine ⟨?_, ?_, ?_⟩ <;> (simp [Finset.sum_filter, Fin.sum_univ_four, ksRight, lcSub] <;> abel)
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun _ : ℝ × ℝ => A; fun_prop
    · change Continuous fun q : ℝ × ℝ => A - q.1; fun_prop
    · change Continuous fun q : ℝ × ℝ => q.2; fun_prop
    · change Continuous fun q : ℝ × ℝ => q.1 - q.2; fun_prop
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.1 - q.1.2.1.1 - q.1.2.2.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.1.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.2.1; fun_prop
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.2 - q.1.2.1.2 - q.1.2.2.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.1.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.2.2; fun_prop
  · filter_upwards [ae_boundary hA hAP] with q ⟨h1, h2, h3, h4, h5⟩ j
    change Fin 4 at j
    fin_cases j
    exacts [by change |A| ≠ T.Pplus; rw [abs_of_pos hA]; exact hAP.ne, h1, h4, h5]
  · intro s hs
    refine (N₁ s hs).imp (fun h t ht => ?_) fun h t ht => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := h t ht
      intro j
      change Fin 4 at j
      fin_cases j
      exacts [⟨h4.1, fun _ => h4.2⟩, ⟨h1.1, fun _ => h1.2⟩, ⟨h3, fun h => absurd m2 h⟩, ⟨h2, fun h => absurd m3 h⟩]
    · exact (h t ht).elim (fun h => ⟨(1 : Fin 4), h⟩) fun h => ⟨(3 : Fin 4), h⟩
  · intro t ht
    refine (N₂ t ht).imp (fun h s hs => ?_) fun h s hs => ⟨(2 : Fin 4), h s hs⟩
    obtain ⟨h1, h2, h3, h4⟩ := h s hs
    intro j
    change Fin 4 at j
    fin_cases j
    exacts [⟨h4.1, fun _ => h4.2⟩, ⟨h1.1, fun _ => h1.2⟩, ⟨h3, fun h => absurd m2 h⟩, ⟨h2, fun h => absurd m3 h⟩]
  · rintro s t (h | h)
    · exact ⟨(1 : Fin 4), far_leg hA hAP h⟩
    · exact ⟨(2 : Fin 4), show T.Pplus < |t| by linarith⟩
  · intro s t b hb
    refine (quark_le (u := A - s) (v := A) hP hA.le hAP.le hb (poleDist_abs _ _ _).1
      ((poleDist_facts _ _ _).1.trans (le_abs_self A))).trans (le_of_eq ?_)
    change _ = ∏ j ∈ ({2, 3} : Finset (Fin 4))ᶜ, _
    rw [hc, Finset.prod_pair (by decide)]
    rfl
  · intro y s t
    rw [collinearDist_plus T (fun j => by change Fin 4 at j; fin_cases j <;> rfl)
      (fun j => by change Fin 4 at j; fin_cases j <;> rfl)]
    refine (Fin.sum_univ_four (M := ℝ) _).le.trans ?_
    simp only [hpl]
    change |A - A| / _ + |A - s - (A - s)| / _ + |t - 0| / _ + |s - t - (s - 0)| / _ ≤ _
    rw [show s - t - (s - 0) = -t by ring, abs_neg]
    simp only [sub_self, abs_zero, zero_div, sub_zero]
    exact le_of_eq (by ring)
  · intro y s t
    rw [collinearDist_plus T (fun j => by change Fin 4 at j; fin_cases j <;> rfl)
      (fun j => by change Fin 4 at j; fin_cases j <;> rfl)]
    refine (Fin.sum_univ_four (M := ℝ) _).le.trans ?_
    simp only [hpl]
    change |A - A| / _ + |A - s - (A - 0)| / _ + |t - t| / _ + |s - t - (0 - t)| / _ ≤ _
    rw [show A - s - (A - 0) = -s by ring, show s - t - (0 - t) = s by ring, abs_neg]
    simp only [sub_self, abs_zero, zero_div]
    exact le_of_eq (by ring)
  · intro ρ y s t
    rw [totalWeight_eq T (K := ⟨A, y.1.1, y.1.2⟩) 30 (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksRight, lcSub] <;> abel))
      (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksRight, lcSub] <;> abel))
      (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksRight, lcSub] <;> abel))]
    congr 1
    unfold TargetSubgraph.gluonMinusWeight gluonOmega
    congr 4
    exact Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)
  · intro σ hσ hσ2 y s t
    refine le_trans (le_of_eq ?_) (weights_same T hA hAP hσ hσ2 y (a := t) (b := s - t) rfl)
    congr 1
    refine (Fin.prod_univ_four (M := ℝ) _).trans ?_
    change legZ T.m _ ^ (-30 : ℝ) * legZ T.m _ ^ (-30 : ℝ) * legZ T.m _ ^ (-30 : ℝ) * legZ T.m _ ^ (-30 : ℝ) = _
    simp only [ksRight, Matrix.cons_val]
    ring

/-- **[H3.z8c] One gluon on each side is a slice** [H3.y7]. -/
theorem sliceLegs_each (hA : 0 < A) (hAP : A < T.Pplus) (q q' : FieldKind nf) :
    SliceLegs T A [(q, true), (.gluon, true), (q', false), (.gluon, false)] ({1, 3} : Finset (Fin 4))
      (![fun s _ => A - s, fun s _ => s, fun _ t => A - t, fun _ t => t] : Fin 4 → ℝ → ℝ → ℝ) (ksEach A) := by
  have hP := T.Pplus_pos
  have hpl : ∀ (y : TwoVar) (s t : ℝ) (j : Fin 4), (ksEach A y s t j).plus =
      (![fun s _ => A - s, fun s _ => s, fun _ t => A - t, fun _ t => t] : Fin 4 → ℝ → ℝ → ℝ) j s t := by
    intro y s t j
    fin_cases j <;> rfl
  have n0 : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
  have m1 : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
  have n2 : (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
  have m3 : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
  have hc : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
  refine
    { S_ne := ⟨(1 : Fin 4), m1⟩
      S_gluon := ?_
      plus_eq := hpl
      total := ?_
      cons := ?_
      cont_plus := ?_
      cont_minus := ?_
      cont_perp := ?_
      null := ?_
      near₁ := ?_
      near₂ := ?_
      far := ?_
      quark := ?_
      dist₁ := ?_
      dist₂ := ?_
      weight_y := ?_
      weight_le := ?_ }
  · intro i hi
    change Fin 4 at i
    fin_cases i <;> first | rfl | exact absurd hi n0 | exact absurd hi n2
  · intro y s t
    (simp [Finset.sum_filter, Fin.sum_univ_four, ksEach, lcSub] <;> abel)
  · intro y s t
    refine ⟨?_, ?_, ?_⟩ <;> (simp [Finset.sum_filter, Fin.sum_univ_four, ksEach, lcSub] <;> abel)
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : ℝ × ℝ => A - q.1; fun_prop
    · change Continuous fun q : ℝ × ℝ => q.1; fun_prop
    · change Continuous fun q : ℝ × ℝ => A - q.2; fun_prop
    · change Continuous fun q : ℝ × ℝ => q.2; fun_prop
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.1 - q.1.2.1.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.1.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.1 - q.1.2.2.1; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.2.1; fun_prop
  · intro j
    change Fin 4 at j
    fin_cases j
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.2 - q.1.2.1.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.1.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.1.2 - q.1.2.2.2; fun_prop
    · change Continuous fun q : TwoVar × ℝ × ℝ => q.1.2.2.2; fun_prop
  · filter_upwards [ae_boundary hA hAP] with q ⟨h1, h2, h3, h4, h5⟩ j
    change Fin 4 at j
    fin_cases j
    exacts [h1, h3, h2, h4]
  · intro s hs
    refine (each_near s hs).imp (fun h t ht => ?_) fun h t ht => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := h t ht
      intro j
      change Fin 4 at j
      fin_cases j
      exacts [⟨h1.1, fun _ => h1.2⟩, ⟨h2, fun h => absurd m1 h⟩, ⟨h3.1, fun _ => h3.2⟩, ⟨h4, fun h => absurd m3 h⟩]
    · exact h.elim (fun h => ⟨(0 : Fin 4), h⟩) fun h => ⟨(1 : Fin 4), h⟩
  · intro t ht
    refine (each_near t ht).imp (fun h s hs => ?_) fun h s hs => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := h s hs
      intro j
      change Fin 4 at j
      fin_cases j
      exacts [⟨h3.1, fun _ => h3.2⟩, ⟨h4, fun h => absurd m1 h⟩, ⟨h1.1, fun _ => h1.2⟩, ⟨h2, fun h => absurd m3 h⟩]
    · exact h.elim (fun h => ⟨(2 : Fin 4), h⟩) fun h => ⟨(3 : Fin 4), h⟩
  · rintro s t (h | h)
    · exact ⟨(0 : Fin 4), far_leg hA hAP h⟩
    · exact ⟨(2 : Fin 4), far_leg hA hAP h⟩
  · intro s t b hb
    refine (quark_le (u := A - s) (v := A - t) hP hA.le hAP.le hb (poleDist_abs _ _ _).1
      (poleDist_abs _ _ _).1).trans (le_of_eq ?_)
    change _ = ∏ j ∈ ({1, 3} : Finset (Fin 4))ᶜ, _
    rw [hc, Finset.prod_pair (by decide)]
    rfl
  · intro y s t
    rw [collinearDist_plus T (fun j => by change Fin 4 at j; fin_cases j <;> rfl)
      (fun j => by change Fin 4 at j; fin_cases j <;> rfl)]
    refine (Fin.sum_univ_four (M := ℝ) _).le.trans ?_
    simp only [hpl]
    change |A - s - (A - s)| / _ + |s - s| / _ + |A - t - (A - 0)| / _ + |t - 0| / _ ≤ _
    rw [show A - t - (A - 0) = -t by ring, abs_neg]
    simp only [sub_self, abs_zero, zero_div, sub_zero]
    exact le_of_eq (by ring)
  · intro y s t
    rw [collinearDist_plus T (fun j => by change Fin 4 at j; fin_cases j <;> rfl)
      (fun j => by change Fin 4 at j; fin_cases j <;> rfl)]
    refine (Fin.sum_univ_four (M := ℝ) _).le.trans ?_
    simp only [hpl]
    change |A - s - (A - 0)| / _ + |s - 0| / _ + |A - t - (A - t)| / _ + |t - t| / _ ≤ _
    rw [show A - s - (A - 0) = -s by ring, abs_neg]
    simp only [sub_self, abs_zero, zero_div, sub_zero]
    exact le_of_eq (by ring)
  · intro ρ y s t
    rw [totalWeight_eq T (K := ⟨A, y.1.1, y.1.2⟩) 30 (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksEach, lcSub] <;> abel))
      (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksEach, lcSub] <;> abel))
      (by (simp [Finset.sum_filter, Fin.sum_univ_four, ksEach, lcSub] <;> abel))]
    congr 1
    unfold TargetSubgraph.gluonMinusWeight gluonOmega
    congr 4
    exact Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)
  · intro σ hσ hσ2 y s t
    refine le_trans (le_of_eq ?_) (weights_each T hA hσ hσ2 y s t)
    congr 1
    exact Fin.prod_univ_four (M := ℝ) _

/-- **[H3.z9a]** Every component of the four-leg amplitude is regular at the two poles. -/
theorem twoPoleRegular_twoAmp (hT : T.CollinearScaling) (hA : 0 < A) (hAP : A < T.Pplus) (q q' : FieldKind nf)
    (Q : Fin 4 → Fin 3 → q.spinIdx × q.colorIdx) (Q' : Fin 4 → Fin 3 → q'.spinIdx × q'.colorIdx) (c : Option Bool)
    (x : TwoIdx) : TwoPoleRegular (min (min A (T.Pplus - A) / 4) 1) (volume : Measure TwoVar) fun y s t =>
      twoAmp T q q' Q Q' c ⟨A, y.1.1, y.1.2⟩ ⟨(polePlus c s t).1, y.2.1.1, y.2.1.2⟩ ⟨(polePlus c s t).2, y.2.2.1, y.2.2.2⟩ x := by
  rcases c with _ | _ | _
  · exact (sliceLegs_each hA hAP q q').twoPoleRegular hT hA hAP _ _
  · exact (sliceLegs_right hA hAP q q').twoPoleRegular hT hA hAP _ _
  · exact (sliceLegs_left hA hAP q q').twoPoleRegular hT hA hAP _ _

/-- **[H3.z9] H3 gives the pole limit of two target gluons:** the clause `gluon_zero` implies [P4.h12.b.d14], for every flavour,
both flows and the three placements of the gluons (B161, B165). -/
theorem twoGluonPoleRegular_of_collinearScaling (hT : T.CollinearScaling) : TwoGluonPoleRegular T := by
  intro f anti c A hA hAP
  refine ⟨min (min A (T.Pplus - A) / 4) 1, lt_min (div_pos (lt_min hA (by linarith)) (by norm_num)) one_pos, ?_⟩
  have h : ∀ x : TwoIdx, TwoPoleRegular (min (min A (T.Pplus - A) / 4) 1) (volume : Measure TwoVar) fun y s t =>
      twoAmpF T f anti c ⟨A, y.1.1, y.1.2⟩ ⟨(polePlus c s t).1, y.2.1.1, y.2.1.2⟩
        ⟨(polePlus c s t).2, y.2.2.1, y.2.2.2⟩ x := fun x => by
    cases anti
    · exact twoPoleRegular_twoAmp hT hA hAP (.quark f) (.antiquark f) _ _ c x
    · exact twoPoleRegular_twoAmp hT hA hAP (.antiquark f) (.quark f) _ _ c x
  have hs := TwoPoleRegular.sum (Finset.univ : Finset TwoIdx) fun x _ => (h x).const_mul (twoColor anti x *
    (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot x.2.2.2.2) * wardProj anti x.2.1 x.2.2.1 x.2.2.2.1))
  convert hs using 1
  funext y s t
  simp only [twoSlice, twoSum]
  exact Finset.sum_congr rfl fun x _ => by ring

end OrderTwo

end DISFact
