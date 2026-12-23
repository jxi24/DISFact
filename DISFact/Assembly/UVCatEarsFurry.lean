import DISFact.Assembly.UVCatEarsOrdinaryN2
import DISFact.DimReg.SplitNeg

/-!
# [R.15a.3.E.h2m] Furry pairing for the N2 quark triangle: abstract helpers (B67)

The two N2 labellings `Γ` and `Γ.relabel 1 (swap h₀ h₁)` (the target gluon legs `h₀`, `h₁`
exchanged) differ by the orientation of the closed quark loop. Their integrands are opposite at
mirrored loop momentum (charge conjugation: three vector vertices). This file holds the
orientation-free pieces of that argument:
* [h2m1] trace reversal of a closed loop of `vertex · propagator` slash pairs;
* [h2m2] negating every propagator momentum gives `(−1)ⁿ`;
* [h2m3] the Furry identity for a closed loop with `n` vector vertices (both together);
* [h2m4] two integrands that are opposite under a measure-preserving involution of the
  integration variables have opposite integrals;
* [h2m5] the Furry partner `furrySwap Γ = Γ.relabel 1 (swap h₀ h₁)` (target gluon legs exchanged):
  an involution on the labellings of a graph, without fixed points on the N2 families;
* [h2m10] hence a quantity odd under `furrySwap` sums to `0` over the N2 labellings;
* [h2m12] the UV subtraction is odd in its input when its large-`t` limits exist, and [h2m8]
  opposite UV inputs (under measure-preserving changes of variables) give opposite dim-reg UV
  values [R.15a.d1a] (with [h2m11], `radialDimReg` odd, `DimReg/SplitNeg.lean`).
Numeric check of the pairing with the Lean conventions: `scripts/furry_n2_check.py`.
-/

namespace DISFact.CtGraphs

open MeasureTheory

namespace Furry

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[R.15a.3.E.h2m1a]** A product of slash pairs is the product of the flattened slash list. -/
theorem prod_pairs_eq_flatMap (l : List (V × V)) :
    (l.map fun xp => D.γ xp.1 * D.γ xp.2).prod =
      ((l.flatMap fun xp => [xp.1, xp.2]).map D.γ).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, mul_assoc]

/-- **[R.15a.3.E.h2m1b]** The reversed product of swapped slash pairs is the product of the
reversed flattened slash list. -/
theorem prod_pairs_reverse_eq_flatMap (l : List (V × V)) :
    (l.reverse.map fun xp => D.γ xp.2 * D.γ xp.1).prod =
      (((l.flatMap fun xp => [xp.1, xp.2]).reverse).map D.γ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.flatMap_cons,
      List.reverse_append, List.map_append, List.prod_append]
    simp

/-- **[R.15a.3.E.h2m1] Trace reversal of a closed loop of slash pairs**: reading the loop
`x̸₁ p̸₁ x̸₂ p̸₂ ⋯` backwards, `tr(∏ᵢ x̸ᵢ p̸ᵢ) = tr(∏ᵢ (reversed) p̸ᵢ x̸ᵢ)`
([F1.D1] `tr_reverse`). -/
theorem tr_prod_pairs_reverse (l : List (V × V)) :
    D.tr (l.map fun xp => D.γ xp.1 * D.γ xp.2).prod =
      D.tr (l.reverse.map fun xp => D.γ xp.2 * D.γ xp.1).prod := by
  rw [prod_pairs_eq_flatMap, prod_pairs_reverse_eq_flatMap, D.tr_reverse]

/-- **[R.15a.3.E.h2m2] Mirrored propagator momenta**: negating every propagator momentum of a
product of `n` slash pairs multiplies it by `(−1)ⁿ`. -/
theorem prod_pairs_neg (l : List (V × V)) :
    (l.map fun xp => D.γ xp.1 * D.γ (-xp.2)).prod =
      (-1 : ℂ) ^ l.length • (l.map fun xp => D.γ xp.1 * D.γ xp.2).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    simp only [map_neg, mul_neg, neg_mul, mul_smul_comm, List.length_cons, pow_succ]
    module

/-- **[R.15a.3.E.h2m3] Furry identity for a closed fermion loop with `n` vector vertices**:
the loop `∏ᵢ x̸ᵢ (−p)̸ᵢ` at mirrored momenta is `(−1)ⁿ` times the loop read in the opposite
orientation, `∏ᵢ (reversed) p̸ᵢ x̸ᵢ`. For the N2 triangle `n = 3` (the photon vertex and the two
gluon vertices; the propagator scalars `i/(p² + iη)` are even in `p`). -/
theorem tr_loop_furry (l : List (V × V)) :
    D.tr (l.map fun xp => D.γ xp.1 * D.γ (-xp.2)).prod =
      (-1 : ℂ) ^ l.length * D.tr (l.reverse.map fun xp => D.γ xp.2 * D.γ xp.1).prod := by
  rw [prod_pairs_neg, map_smul, tr_prod_pairs_reverse, smul_eq_mul]

end Furry

/-- **[R.15a.3.E.h2m4] Opposite integrands under a measure-preserving change of variables**:
if `g = −f ∘ φ` with `φ` measure preserving (the mirror `ℓ ↦ −ℓ + c` of the triangle loop
momentum), then `∫ g + ∫ f = 0`. -/
theorem Furry.integral_add_eq_zero_of_neg_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α ≃ᵐ α) (hφ : MeasurePreserving φ μ μ) (f g : α → ℂ) (h : ∀ x, g x = -f (φ x)) :
    ∫ x, g x ∂μ + ∫ x, f x ∂μ = 0 := by
  have hg : ∫ x, g x ∂μ = -∫ x, f (φ x) ∂μ := by
    rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall h)
  rw [hg, hφ.integral_comp' f, neg_add_cancel]

section FurrySwap
variable {nf : ℕ}

/-- **[R.15a.3.E.h2m5a] Composition of relabellings** ([GE.E33y]). -/
theorem Furry.relabel_relabel (Γ : CutGraph nf) (a : Equiv.Perm (Fin Γ.g.nV))
    (b : Equiv.Perm (Fin Γ.g.nH)) (c : Equiv.Perm (Fin Γ.g.nV)) (d : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel a b).relabel c d = Γ.relabel (c * a) (d * b) := rfl

/-- **[R.15a.3.E.h2m5b]** The trivial relabelling ([GE.E33y]). -/
theorem Furry.relabel_one_one (Γ : CutGraph nf) : Γ.relabel 1 1 = Γ := rfl

/-- **[R.15a.3.E.h2m5c] The target gluon legs** of a cut graph: the gluon half-edges at a vertex
of kind `target` (for N2 the two legs `h₀`, `h₁` of the quark triangle). -/
def Furry.targetGluons (Γ : CutGraph nf) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h => Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .gluon

/-- **[R.15a.3.E.h2m5d]** The exchange of the two elements of a two-element set (the identity
otherwise). -/
def Furry.swapOf {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  if h : S.card = 2 then
    Equiv.swap (S.min' (Finset.card_pos.mp (by omega))) (S.max' (Finset.card_pos.mp (by omega)))
  else 1

/-- **[R.15a.3.E.h2m5] The Furry partner** `Γ.relabel 1 (swap h₀ h₁)` of a cut graph with two
target gluon legs `h₀`, `h₁` (exchanged; the quark loop between them is read in the opposite
orientation); `Γ` itself otherwise. -/
def Furry.furrySwap (Γ : CutGraph nf) : CutGraph nf :=
  Γ.relabel 1 (Furry.swapOf (Furry.targetGluons Γ))

namespace Furry

/-- **[R.15a.3.E.h2m5n]** Membership in the target gluon legs. -/
theorem mem_targetGluons (Γ : CutGraph nf) (h : Fin Γ.g.nH) :
    h ∈ targetGluons Γ ↔ Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .gluon := by
  simp [targetGluons]

/-- **[R.15a.3.E.h2m5e]** Target gluon legs of a relabelling: `h` is one iff `σH⁻¹ h` is one of
`Γ`. -/
theorem mem_targetGluons_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (h : Fin Γ.g.nH) :
    h ∈ targetGluons (Γ.relabel σV σH) ↔ σH.symm h ∈ targetGluons Γ := by
  refine (mem_targetGluons (Γ.relabel σV σH) h).trans
    (Iff.trans ?_ (mem_targetGluons Γ (σH.symm h)).symm)
  simp [CutGraph.relabel]

/-- **[R.15a.3.E.h2m5o]** The target gluon legs of a relabelling are the relabelled legs. -/
theorem targetGluons_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) :
    targetGluons (Γ.relabel σV σH) = (targetGluons Γ).map σH.toEmbedding :=
  Finset.ext fun (h : Fin Γ.g.nH) =>
    (mem_targetGluons_relabel Γ σV σH h).trans Finset.mem_map_equiv.symm

/-- **[R.15a.3.E.h2m5f]** `swapOf S` maps `S` onto itself. -/
theorem map_swapOf {n : ℕ} (S : Finset (Fin n)) : S.map (swapOf S).toEmbedding = S := by
  unfold swapOf
  split_ifs with h
  · refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_def]
    split_ifs
    · exact Finset.max'_mem _ _
    · exact Finset.min'_mem _ _
    · exact hx
  · ext x; simp only [Finset.mem_map_equiv]; exact Iff.rfl

/-- **[R.15a.3.E.h2m5g]** `swapOf S` is an involution. -/
theorem swapOf_mul_self {n : ℕ} (S : Finset (Fin n)) : swapOf S * swapOf S = 1 := by
  unfold swapOf
  split_ifs
  · exact Equiv.swap_mul_self _ _
  · rfl

/-- **[R.15a.3.E.h2m5h]** The Furry partner has the same target gluon legs. -/
theorem targetGluons_furrySwap (Γ : CutGraph nf) :
    targetGluons (furrySwap Γ) = targetGluons Γ :=
  (targetGluons_relabel Γ 1 _).trans (map_swapOf _)

/-- **[R.15a.3.E.h2m5i] `furrySwap` is an involution.** -/
theorem furrySwap_furrySwap (Γ : CutGraph nf) : furrySwap (furrySwap Γ) = Γ := by
  refine (congrArg ((furrySwap Γ).relabel 1)
    (congrArg swapOf (targetGluons_furrySwap Γ))).trans ?_
  change Γ.relabel (1 * 1) (swapOf (targetGluons Γ) * swapOf (targetGluons Γ)) = Γ
  rw [swapOf_mul_self, mul_one]
  rfl

/-- **[R.15a.3.E.h2m5j]** The Furry partner of a labelling of `Γ₀` is a labelling of `Γ₀`. -/
theorem furrySwap_mem_labellings {Γ₀ Γ : CutGraph nf} (hΓ : Γ ∈ labellings Γ₀) :
    furrySwap Γ ∈ labellings Γ₀ := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  refine Finset.mem_image.mpr ⟨(σ.1,
    (swapOf (targetGluons (Γ₀.relabel σ.1 σ.2)) : Equiv.Perm (Fin Γ₀.g.nH)) * σ.2),
    Finset.mem_univ _, ?_⟩
  change _ = (Γ₀.relabel σ.1 σ.2).relabel 1 _
  exact congrArg (fun a => Γ₀.relabel a
    ((swapOf (targetGluons (Γ₀.relabel σ.1 σ.2)) : Equiv.Perm (Fin Γ₀.g.nH)) * σ.2))
    (one_mul σ.1).symm

/-- **[R.15a.3.E.h2m5k]** The partner of half-edge `n` (as a natural number; `0` off range), a
relabelling-independent shape to compare the `pair` maps of two graphs. -/
def pairNat (G : CutGraph nf) (n : ℕ) : ℕ := if h : n < G.g.nH then G.g.pair ⟨n, h⟩ else 0

/-- **[R.15a.3.E.h2m5p]** `pairNat` on a half-edge is its partner. -/
theorem pairNat_val (G : CutGraph nf) (h : Fin G.g.nH) : pairNat G h = G.g.pair h := by
  simp [pairNat]

/-- **[R.15a.3.E.h2m5l] `furrySwap` has no fixed point** on a graph with two target gluon legs
that do not join each other. -/
theorem furrySwap_ne_of {Γ : CutGraph nf} (hc : (targetGluons Γ).card = 2)
    (hp : ∀ h ∈ targetGluons Γ, Γ.g.pair h ∉ targetGluons Γ) : furrySwap Γ ≠ Γ := by
  have hne : 0 < (targetGluons Γ).card := by omega
  set a := (targetGluons Γ).min' (Finset.card_pos.mp hne)
  set b := (targetGluons Γ).max' (Finset.card_pos.mp hne)
  have ha : a ∈ targetGluons Γ := Finset.min'_mem _ _
  have hb : b ∈ targetGluons Γ := Finset.max'_mem _ _
  have hab : a ≠ b := (Finset.min'_lt_max'_of_card _ (by omega)).ne
  have hsw : swapOf (targetGluons Γ) = Equiv.swap a b := by simp [swapOf, hc, a, b]
  intro heq
  have h1 : ((furrySwap Γ).g.pair a : ℕ) = (Γ.g.pair a : ℕ) :=
    (pairNat_val (furrySwap Γ) a).symm.trans
      ((congrArg (fun G => pairNat G a.1) heq).trans (pairNat_val Γ a))
  change ((swapOf (targetGluons Γ) (Γ.g.pair ((swapOf (targetGluons Γ)).symm a)) : Fin _) : ℕ)
    = _ at h1
  have hpb := hp b hb
  rw [hsw, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (fun h => hpb (by rw [h]; exact ha))
    (fun h => hpb (by rw [h]; exact hb))] at h1
  have := congrArg Γ.g.pair (Fin.ext h1)
  rw [Γ.g.pair_invol, Γ.g.pair_invol] at this
  exact hab this.symm

/-- **[R.15a.3.E.h2m5m] `furrySwap` has no fixed point on the labellings** of a graph `Γ₀` with
two target gluon legs that do not join each other. -/
theorem furrySwap_ne {Γ₀ Γ : CutGraph nf} (hc : (targetGluons Γ₀).card = 2)
    (hp : ∀ h ∈ targetGluons Γ₀, Γ₀.g.pair h ∉ targetGluons Γ₀) (hΓ : Γ ∈ labellings Γ₀) :
    furrySwap Γ ≠ Γ := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  refine furrySwap_ne_of ?_ fun h hh => ?_
  · exact (congrArg Finset.card (targetGluons_relabel Γ₀ σ.1 σ.2)).trans
      ((Finset.card_map _).trans hc)
  · intro hm
    have h1 := (mem_targetGluons_relabel Γ₀ σ.1 σ.2 h).mp hh
    have h2 := (mem_targetGluons_relabel Γ₀ σ.1 σ.2 _).mp hm
    refine hp _ h1 ?_
    simpa [CutGraph.relabel] using h2

/-- **[R.15a.3.E.h2m10] Furry cancellation over the labellings**: if a quantity `F` is odd under
`furrySwap` on the labellings of `Γ₀` (two target gluon legs not joined to each other), its sum
over the labellings vanishes. -/
theorem sum_labellings_eq_zero {M : Type*} [AddCommGroup M] {Γ₀ : CutGraph nf}
    (hc : (targetGluons Γ₀).card = 2)
    (hp : ∀ h ∈ targetGluons Γ₀, Γ₀.g.pair h ∉ targetGluons Γ₀) (F : CutGraph nf → M)
    (hF : ∀ Γ ∈ labellings Γ₀, F (furrySwap Γ) = -F Γ) :
    ∑ Γ ∈ labellings Γ₀, F Γ = 0 :=
  Finset.sum_involution (fun Γ _ => furrySwap Γ) (fun Γ hΓ => by rw [hF Γ hΓ, add_neg_cancel])
    (fun Γ hΓ _ => furrySwap_ne hc hp hΓ) (fun _ hΓ => furrySwap_mem_labellings hΓ)
    (fun Γ _ => furrySwap_furrySwap Γ)

/-- **[R.15a.3.E.h2m5q]** The N2 skeleton (left) has the target gluon legs `0`, `1`. -/
theorem targetGluons_catEarsTriangleLeftFG (f g : Fin nf) :
    targetGluons (catEarsTriangleLeftFG f g) = {0, 1} := by
  ext h; fin_cases h <;> simp [targetGluons]

/-- **[R.15a.3.E.h2m5r]** The N2 skeleton (right) has the target gluon legs `2`, `3`. -/
theorem targetGluons_catEarsTriangleRightFG (f g : Fin nf) :
    targetGluons (catEarsTriangleRightFG f g) = {2, 3} := by
  ext h; fin_cases h <;> simp [targetGluons]

/-- **[R.15a.3.E.h2m10a] Furry cancellation for the left N2 family**: a quantity odd under
`furrySwap` on the labellings of `catEarsTriangleLeftFG f g` sums to `0` over them. -/
theorem sum_labellings_catEarsTriangleLeftFG {M : Type*} [AddCommGroup M] (f g : Fin nf)
    (F : CutGraph nf → M)
    (hF : ∀ Γ ∈ labellings (catEarsTriangleLeftFG f g), F (furrySwap Γ) = -F Γ) :
    ∑ Γ ∈ labellings (catEarsTriangleLeftFG f g), F Γ = 0 := by
  refine sum_labellings_eq_zero ?_ ?_ F hF <;> rw [targetGluons_catEarsTriangleLeftFG]
  · rfl
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp

/-- **[R.15a.3.E.h2m10b] Furry cancellation for the right N2 family** (as [R.15a.3.E.h2m10a]). -/
theorem sum_labellings_catEarsTriangleRightFG {M : Type*} [AddCommGroup M] (f g : Fin nf)
    (F : CutGraph nf → M)
    (hF : ∀ Γ ∈ labellings (catEarsTriangleRightFG f g), F (furrySwap Γ) = -F Γ) :
    ∑ Γ ∈ labellings (catEarsTriangleRightFG f g), F Γ = 0 := by
  refine sum_labellings_eq_zero ?_ ?_ F hF <;> rw [targetGluons_catEarsTriangleRightFG]
  · rfl
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp

end Furry
end FurrySwap

namespace FurryUV

open Filter Topology

variable {th : QCDTheory}

/-- **[R.15a.3.E.h2m12] Large-`t` limits of a UV input** `F` ([G.35s.d8]): for every `ε` the
leading term `uvLead (F ε)` and the log coefficient `uvLogCoeff (F ε)` are genuine limits. -/
def UVLimits (F : ℂ → ℝ → ℂ) : Prop :=
  ∀ ε, (∃ a, Tendsto (F ε) atTop (𝓝 a)) ∧
    ∃ b, Tendsto (fun t : ℝ => (t : ℂ) * (F ε t - uvLead (F ε))) atTop (𝓝 b)

/-- **[R.15a.3.E.h2m12a]** `uvLead` is odd on convergent inputs. -/
theorem uvLead_neg {F : ℝ → ℂ} {a : ℂ} (h : Tendsto F atTop (𝓝 a)) :
    uvLead (fun t => -F t) = -uvLead F := by
  rw [uvLead, uvLead, h.limUnder_eq, h.neg.limUnder_eq]

/-- **[R.15a.3.E.h2m12b]** `uvLogCoeff` is odd when its limits exist. -/
theorem uvLogCoeff_neg {F : ℝ → ℂ} {a b : ℂ} (h : Tendsto F atTop (𝓝 a))
    (hb : Tendsto (fun t : ℝ => (t : ℂ) * (F t - uvLead F)) atTop (𝓝 b)) :
    uvLogCoeff (fun t => -F t) = -uvLogCoeff F := by
  simp only [uvLogCoeff]
  rw [uvLead_neg h]
  have e : (fun t : ℝ => (t : ℂ) * (-F t - -uvLead F)) =
      fun t : ℝ => -((t : ℂ) * (F t - uvLead F)) := funext fun t => by ring
  rw [e, hb.limUnder_eq, hb.neg.limUnder_eq]

/-- **[R.15a.3.E.h2m12c] The UV subtraction is odd** in its input when the large-`t` limits
exist ([R.15a.3.E.h2m12]). -/
theorem uvSubtraction_neg {F : ℂ → ℝ → ℂ} (hF : UVLimits F) (μ : ℝ) (ε : ℂ) (t : ℝ) :
    uvSubtraction (fun ε t => -F ε t) μ ε t = -uvSubtraction F μ ε t := by
  have hlog : (fun ε => uvLogCoeff (fun t => -F ε t)) = -(fun ε => uvLogCoeff (F ε)) :=
    funext fun ε => by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hF ε
      exact uvLogCoeff_neg ha hb
  obtain ⟨⟨a, ha⟩, -⟩ := hF ε
  obtain ⟨⟨a₀, ha₀⟩, b₀, hb₀⟩ := hF 0
  simp only [uvSubtraction, uvCompensator]
  rw [hlog, deriv.neg, uvLead_neg ha, uvLogCoeff_neg ha₀ hb₀]
  ring

/-- **[R.15a.3.E.h2m8] Opposite UV inputs give opposite UV values** ([R.15a.d1a]; step (4) of
the [h2m] plan, B67): if a measurable change `e` of the other loops' variables (preserving the
pinned measures [GE.E31a]) and a measure-preserving change `s` of the hard loop's `l⁺` carry the
UV input [GE.E30a] of `(t', u')` to minus that of `(t, u)`, and the large-`t` limits of the latter
exist, then the dim-reg UV values are opposite. `uvBarInput` enters only through `hF`. -/
theorem uvSubValueD_eq_neg_of {Γ Γ' : CutGraph th.nf} (t : GE.Term Γ) (t' : GE.Term Γ')
    (u : Fin Γ.g.loops) (u' : Fin Γ'.g.loops) (ε : ℂ)
    (e : ({k // k ≠ u'} → LF.Momentum) ≃ᵐ ({k // k ≠ u} → LF.Momentum))
    (he : MeasurePreserving e (GE.pinMeasure fun k : {k // k ≠ u'} => GE.pinPlus t' k.1)
      (GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1))
    (s : ℝ ≃ᵐ ℝ) (hs : MeasurePreserving s) (hμ : t'.kin.μ = t.kin.μ)
    (hF : ∀ b lp, GE.uvBarInput t' u' (GE.withHard u' b lp 0) =
      fun ε tt => -GE.uvBarInput t u (GE.withHard u (e b) (s lp) 0) ε tt)
    (hlim : ∀ b lp, UVLimits (GE.uvBarInput t u (GE.withHard u b lp 0))) :
    uvSubValueD radialDimReg t' u' ε = -uvSubValueD radialDimReg t u ε := by
  set g : ({k // k ≠ u} → LF.Momentum) → ℝ → ℂ := fun b lp =>
    radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ =>
      uvSubtraction (GE.uvBarInput t u (GE.withHard u b lp 0)) t.kin.μ ε (ρ ^ 2)) with hg
  have hpt : ∀ b lp, radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ =>
      uvSubtraction (GE.uvBarInput t' u' (GE.withHard u' b lp 0)) t'.kin.μ ε (ρ ^ 2)) =
        -g (e b) (s lp) := by
    intro b lp
    have e1 : (fun (_ : EuclideanSpace ℝ (Fin 0)) (ρ : ℝ) =>
        uvSubtraction (GE.uvBarInput t' u' (GE.withHard u' b lp 0)) t'.kin.μ ε (ρ ^ 2)) =
        -(fun (_ : EuclideanSpace ℝ (Fin 0)) (ρ : ℝ) =>
          uvSubtraction (GE.uvBarInput t u (GE.withHard u (e b) (s lp) 0)) t.kin.μ ε (ρ ^ 2)) := by
      funext v ρ
      simp only [Pi.neg_apply]
      rw [hF, hμ, uvSubtraction_neg (hlim _ _)]
    rw [e1, DR.radialDimReg_integral_neg]
  have hin : ∀ b, (∫ lp : ℝ, radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ =>
      uvSubtraction (GE.uvBarInput t' u' (GE.withHard u' b lp 0)) t'.kin.μ ε (ρ ^ 2))) =
        -∫ lp : ℝ, g (e b) lp := fun b => by
    simp only [hpt]
    rw [integral_neg, hs.integral_comp' (g (e b))]
  unfold uvSubValueD
  simp only [hin]
  rw [integral_neg, he.integral_comp' (fun b => ∫ lp : ℝ, g b lp)]
  ring

end FurryUV

end DISFact.CtGraphs
