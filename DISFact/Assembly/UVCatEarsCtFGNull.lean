import DISFact.Assembly.UVCatEarsCtFGScale

/-!
# [R.15a.3.E.h2w38]–[R.15a.3.E.h2w44], [R.15a.3.E.h2w6d']–[R.15a.3.E.h2w9d'] Null zero set of the uncut `p²`

Inputs `hsm` and `hnull` of [R.15a.3.E.h2w37] for the `ctQuark` FG skeletons, with the measure
`disExpr` uses for a DIS tree term (`pinMeasure (pinPlus t)`, Lebesgue for `k.pdf = none`). The
skeletons have no cut line, so the hard map is `(ℓ⁺, m, ℓ_T)`, and `s = p²` of the uncut line is
`2p⁺p⁻ − |p_T|²` with `p` linear in the loop momenta and a nonzero loop coefficient: `p⁺ = 0` is a
null hyperplane in `ℓ`, and for `p⁺ ≠ 0` the zero set in `m` is a null hyperplane (B67).
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w38] Affine hyperplanes are Haar-null**: for a nonzero linear functional `φ` on a
finite-dimensional real normed space, `φ x ≠ b` for almost every `x`. -/
theorem ae_linearMap_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (φ : E →ₗ[ℝ] ℝ) {x₀ : E} (hx₀ : φ x₀ ≠ 0) (b : ℝ) : ∀ᵐ x ∂μ, φ x ≠ b := by
  set y : E := (b / φ x₀) • x₀ with hy
  have hφy : φ y = b := by rw [hy, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀]
  have hker : LinearMap.ker φ ≠ ⊤ := fun h => hx₀ (by
    have : x₀ ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
    simpa using this)
  rw [ae_iff]
  have e : {x | ¬ φ x ≠ b} = (fun x => x + -y) ⁻¹' (LinearMap.ker φ : Set E) := by
    ext x; simp [← hφy, add_neg_eq_zero]
  rw [e, measure_preimage_add_right]
  exact Measure.addHaar_submodule μ _ hker

/-- **[R.15a.3.E.h2w39] The squared momentum of a line linear in `(ℓ⁺, m, ℓ_T)`** with a nonzero
loop coefficient is nonzero almost everywhere on Lebesgue `ℓ × m` (`m` indexed injectively). -/
theorem ae_dot_lineMom_ne_zero {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (e : Fin n → J)
    (he : Function.Injective e) (c : Fin n → ℤ) {j₀ : Fin n} (hc : c j₀ ≠ 0) (a : LC) :
    ∀ᵐ z ∂((volume : Measure (Fin n → LF.Momentum)).prod (volume : Measure (J → ℝ))),
      LC.dot (lcAdd (zlin c fun j => ⟨(z.1 j).1, z.2 (e j), (z.1 j).2⟩) a)
        (lcAdd (zlin c fun j => ⟨(z.1 j).1, z.2 (e j), (z.1 j).2⟩) a) ≠ 0 := by
  have hcont : Continuous fun z : (Fin n → LF.Momentum) × (J → ℝ) =>
      LC.dot (lcAdd (zlin c fun j => ⟨(z.1 j).1, z.2 (e j), (z.1 j).2⟩) a)
        (lcAdd (zlin c fun j => ⟨(z.1 j).1, z.2 (e j), (z.1 j).2⟩) a) := by
    simp only [LC.dot, lcAdd, zlin]; fun_prop
  refine (Measure.ae_prod_mem_iff_ae_ae_mem
    (hcont.measurable (measurableSet_singleton 0).compl)).2 ?_
  -- `p⁺ ≠ 0` for a.e. `ℓ`
  let φ₁ : (Fin n → LF.Momentum) →ₗ[ℝ] ℝ :=
    ∑ j, (c j : ℝ) • ((LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp (LinearMap.proj j))
  have hφ₁ : ∀ ℓ, φ₁ ℓ = ∑ j, (c j : ℝ) * (ℓ j).1 := fun ℓ => by simp [φ₁]
  have h1 : φ₁ (Pi.single j₀ (1, 0)) ≠ 0 := by
    rw [hφ₁]; simp [Pi.single_apply, apply_ite Prod.fst, hc]
  have : (volume : Measure LF.Momentum).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (Fin n → LF.Momentum)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ => volume)
  have : (volume : Measure (J → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi J
  filter_upwards [ae_linearMap_ne volume φ₁ h1 (-a.plus)] with ℓ hℓ
  -- `p⁻` linear in `m` with coefficient `2p⁺ c`
  let φ₂ : (J → ℝ) →ₗ[ℝ] ℝ := ∑ j, (c j : ℝ) • LinearMap.proj (e j)
  have hφ₂ : ∀ m, φ₂ m = ∑ j, (c j : ℝ) * m (e j) := fun m => by simp [φ₂]
  have h2 : φ₂ (Pi.single (e j₀) 1) ≠ 0 := by
    rw [hφ₂]; simp [Pi.single_apply, he.eq_iff, hc]
  set P := ∑ j, (c j : ℝ) * (ℓ j).1 + a.plus with hP
  have hP0 : P ≠ 0 := by
    rw [hP, ← hφ₁]; intro h; exact hℓ (by linarith)
  set T := ‖∑ j, (c j : ℝ) • (ℓ j).2 + a.perp‖ ^ 2 with hT
  filter_upwards [ae_linearMap_ne volume φ₂ h2 (T / (2 * P) - a.minus)] with m hm
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
  intro h0
  apply hm
  rw [hφ₂]
  simp only [LC.dot, lcAdd, zlin, real_inner_self_eq_norm_sq] at h0
  rw [← hP, ← hT] at h0
  field_simp
  linarith

/-- **[R.15a.3.E.h2w40] Hard map without cut lines**: if the graph has no cut line and the term no
`hardPlus`, the full loop momenta at `(ℓ, m)` are `(ℓ⁺, m, ℓ_T)`. -/
theorem hardMap_fst_of_nil {Γ : CutGraph nf} (t : Term Γ) (hc : cutReps (Γ := Γ) = [])
    (ht : t.hardPlus = none) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    (hardMap t 0 0 ℓ m).1 = fun j => ⟨(ℓ j).1, m ⟨j, by simp [cutLoop, solveLoops, hc]⟩, (ℓ j).2⟩ := by
  have hcl : ∀ j, cutLoop t j = false := fun j => by simp [cutLoop, solveLoops, hc]
  rw [hardMap_of_none t ht]
  funext j
  simp [assembleD, hcl]

/-- **[R.15a.3.E.h2w41] `hsm` and `hnull` without cut lines**: on a graph without cut lines, for a
term without `hardPlus`, `p²` of a line with loop coefficients `c` (`c j₀ ≠ 0`) and constant part
`a` at the hard map is measurable and nonzero for Lebesgue-a.e. `(ℓ, m)`. -/
theorem dot_hardMap_of_nil {Γ : CutGraph nf} (t : Term Γ) (hc : cutReps (Γ := Γ) = [])
    (ht : t.hardPlus = none) (c : Fin Γ.g.loops → ℤ) {j₀ : Fin Γ.g.loops} (hj : c j₀ ≠ 0) (a : LC) :
    Measurable (fun z : LoopMomenta Γ × (FreeLoop t → ℝ) =>
      LC.dot (lcAdd (zlin c (hardMap t 0 0 z.1 z.2).1) a)
        (lcAdd (zlin c (hardMap t 0 0 z.1 z.2).1) a)) ∧
    ∀ᵐ z ∂((volume : Measure (LoopMomenta Γ)).prod (volume : Measure (FreeLoop t → ℝ))),
      LC.dot (lcAdd (zlin c (hardMap t 0 0 z.1 z.2).1) a)
        (lcAdd (zlin c (hardMap t 0 0 z.1 z.2).1) a) ≠ 0 := by
  have hfree : ∀ j, cutLoop t j = false := fun j => by simp [cutLoop, solveLoops, hc]
  have key := ae_dot_lineMom_ne_zero (n := Γ.g.loops) (J := FreeLoop t) (fun j => ⟨j, hfree j⟩)
    (fun i j h => congrArg Subtype.val h) c hj a
  refine ⟨Continuous.measurable ?_, ?_⟩
  · simp only [hardMap_fst_of_nil t hc ht, LC.dot, lcAdd, zlin]; fun_prop
  · filter_upwards [key] with z hz
    rwa [hardMap_fst_of_nil t hc ht]

/-- **[R.15a.3.E.h2w42]** At `dir = 0`, `lsq = 0` the real part of `sqD` of a base term is the
Minkowski square of the line momentum. -/
theorem sqD_base_re {Γ₀ : CutGraph nf} (k : Kin nf) (R₀ : MomentumRouting Γ₀) (L : FullLoop Γ₀)
    (h : Fin Γ₀.g.nH) :
    (sqD (Term.base k R₀) ⟨0, L, 0, true⟩ h).re =
      LC.dot (lcAdd (zlin (R₀.loopCoeff h) L) (lcZsmul (R₀.qCoeff h) k.q))
        (lcAdd (zlin (R₀.loopCoeff h) L) (lcZsmul (R₀.qCoeff h) k.q)) := by
  simp [sqD, Term.propMom, Term.base, MomSub.id_apply, lineMomentum]

/-- **[R.15a.3.E.h2w43]** `catEarsCtQuarkLeftFG` has no cut line. -/
theorem cutReps_catEarsCtQuarkLeftFG (f g : Fin nf) : cutReps (Γ := catEarsCtQuarkLeftFG f g) = [] := by
  rfl

/-- **[R.15a.3.E.h2w43]** In every routing of `catEarsCtQuarkLeftFG` the uncut line `8` has a nonzero loop
coefficient (conservation at the two-valent vertices; two independent coordinate lines). -/
theorem exists_loopCoeff_ne_zero_catEarsCtQuarkLeftFG (f g : Fin nf)
    (R : MomentumRouting (catEarsCtQuarkLeftFG f g)) : ∃ j, R.loopCoeff 8 j ≠ 0 := by
  by_contra hne
  push Not at hne
  have hL : (catEarsCtQuarkLeftFG f g).g.loops = 2 := by simp [FGraph.loops]
  set i0 : Fin (catEarsCtQuarkLeftFG f g).g.loops := ⟨0, by rw [hL]; norm_num⟩ with hi0
  set i1 : Fin (catEarsCtQuarkLeftFG f g).g.loops := ⟨1, by rw [hL]; norm_num⟩ with hi1
  have hi : i0 ≠ i1 := by simp [hi0, hi1]
  have hA := R.coord_loop i0
  have hB := R.coord_loop i1
  generalize R.coord i0 = a at hA
  generalize R.coord i1 = b at hB
  have hA0 := congrFun hA i0; have hA1 := congrFun hA i1
  have hB0 := congrFun hB i0; have hB1 := congrFun hB i1
  simp only [Pi.single_apply, hi, hi.symm, ite_true, ite_false] at hA0 hA1 hB0 hB1
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkLeftFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkLeftFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  have z0 := hne i0; have z1 := hne i1
  have := p0 i0; have := p0 i1; have := p1 i0; have := p1 i1; have := p2 i0; have := p2 i1
  have := p3 i0; have := p3 i1; have := p4 i0; have := p4 i1; have := p5 i0; have := p5 i1
  have := p6 i0; have := p6 i1; have := p7 i0; have := p7 i1; have := p8 i0; have := p8 i1
  have := p9 i0; have := p9 i1; have := c1 i0; have := c1 i1; have := c2 i0; have := c2 i1
  have := c3 i0; have := c3 i1
  fin_cases a <;> fin_cases b <;> simp at hA0 hA1 hB0 hB1 <;> omega

/-- **[R.15a.3.E.h2w44] `hex0` for `catEarsCtQuarkLeftFG` with the measure of `disExpr`** ([R.15a.3.E.h2w37]
with `hsm`, `hnull` from [R.15a.3.E.h2w41], [R.15a.3.E.h2w43]): for a DIS term the tree integral of
[GE.15] is over `pinMeasure (pinPlus t)` (Lebesgue); if the `η = 0` integrand is integrable, the
`η → 0⁺` limit of the `ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkLeftFG_eta' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH))).prod volume)) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) := by
  have hμ : pinMeasure (pinPlus (Term.base k R)) = volume :=
    pinMeasure_of_none _ (pinPlus_dis _ hk)
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkLeftFG f g R.unrelabel
  obtain ⟨hm, hn⟩ := dot_hardMap_of_nil (Term.base k R)
    (cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkLeftFG f g)) rfl (R.unrelabel.loopCoeff 8) hj₀
    (lcZsmul (R.unrelabel.qCoeff 8) k.q)
  rw [hμ]
  refine tendsto_integral_catEarsCtQuarkLeftFG_eta f g σV σH k hk R volume ?_ ?_ hint
  · convert hm using 1
    funext z
    exact sqD_base_re k R.unrelabel _ 8
  · filter_upwards [hn] with z hz
    exact (sqD_base_re k R.unrelabel _ 8).trans_ne hz
/-- **[R.15a.3.E.h2w43]** `catEarsCtQuarkLeft'FG` has no cut line. -/
theorem cutReps_catEarsCtQuarkLeft'FG (f g : Fin nf) : cutReps (Γ := catEarsCtQuarkLeft'FG f g) = [] := by
  rfl

/-- **[R.15a.3.E.h2w43]** In every routing of `catEarsCtQuarkLeft'FG` the uncut line `4` has a nonzero loop
coefficient (conservation at the two-valent vertices; two independent coordinate lines). -/
theorem exists_loopCoeff_ne_zero_catEarsCtQuarkLeft'FG (f g : Fin nf)
    (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) : ∃ j, R.loopCoeff 4 j ≠ 0 := by
  by_contra hne
  push Not at hne
  have hL : (catEarsCtQuarkLeft'FG f g).g.loops = 2 := by simp [FGraph.loops]
  set i0 : Fin (catEarsCtQuarkLeft'FG f g).g.loops := ⟨0, by rw [hL]; norm_num⟩ with hi0
  set i1 : Fin (catEarsCtQuarkLeft'FG f g).g.loops := ⟨1, by rw [hL]; norm_num⟩ with hi1
  have hi : i0 ≠ i1 := by simp [hi0, hi1]
  have hA := R.coord_loop i0
  have hB := R.coord_loop i1
  generalize R.coord i0 = a at hA
  generalize R.coord i1 = b at hB
  have hA0 := congrFun hA i0; have hA1 := congrFun hA i1
  have hB0 := congrFun hB i0; have hB1 := congrFun hB i1
  simp only [Pi.single_apply, hi, hi.symm, ite_true, ite_false] at hA0 hA1 hB0 hB1
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkLeft'FG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkLeft'FG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  have z0 := hne i0; have z1 := hne i1
  have := p0 i0; have := p0 i1; have := p1 i0; have := p1 i1; have := p2 i0; have := p2 i1
  have := p3 i0; have := p3 i1; have := p4 i0; have := p4 i1; have := p5 i0; have := p5 i1
  have := p6 i0; have := p6 i1; have := p7 i0; have := p7 i1; have := p8 i0; have := p8 i1
  have := p9 i0; have := p9 i1; have := c1 i0; have := c1 i1; have := c2 i0; have := c2 i1
  have := c3 i0; have := c3 i1
  fin_cases a <;> fin_cases b <;> simp at hA0 hA1 hB0 hB1 <;> omega

/-- **[R.15a.3.E.h2w44] `hex0` for `catEarsCtQuarkLeft'FG` with the measure of `disExpr`** ([R.15a.3.E.h2w37]
with `hsm`, `hnull` from [R.15a.3.E.h2w41], [R.15a.3.E.h2w43]): for a DIS term the tree integral of
[GE.15] is over `pinMeasure (pinPlus t)` (Lebesgue); if the `η = 0` integrand is integrable, the
`η → 0⁺` limit of the `ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkLeft'FG_eta' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH))).prod volume)) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) := by
  have hμ : pinMeasure (pinPlus (Term.base k R)) = volume :=
    pinMeasure_of_none _ (pinPlus_dis _ hk)
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkLeft'FG f g R.unrelabel
  obtain ⟨hm, hn⟩ := dot_hardMap_of_nil (Term.base k R)
    (cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkLeft'FG f g)) rfl (R.unrelabel.loopCoeff 4) hj₀
    (lcZsmul (R.unrelabel.qCoeff 4) k.q)
  rw [hμ]
  refine tendsto_integral_catEarsCtQuarkLeft'FG_eta f g σV σH k hk R volume ?_ ?_ hint
  · convert hm using 1
    funext z
    exact sqD_base_re k R.unrelabel _ 4
  · filter_upwards [hn] with z hz
    exact (sqD_base_re k R.unrelabel _ 4).trans_ne hz
/-- **[R.15a.3.E.h2w43]** `catEarsCtQuarkRightFG` has no cut line. -/
theorem cutReps_catEarsCtQuarkRightFG (f g : Fin nf) : cutReps (Γ := catEarsCtQuarkRightFG f g) = [] := by
  rfl

/-- **[R.15a.3.E.h2w43]** In every routing of `catEarsCtQuarkRightFG` the uncut line `8` has a nonzero loop
coefficient (conservation at the two-valent vertices; two independent coordinate lines). -/
theorem exists_loopCoeff_ne_zero_catEarsCtQuarkRightFG (f g : Fin nf)
    (R : MomentumRouting (catEarsCtQuarkRightFG f g)) : ∃ j, R.loopCoeff 8 j ≠ 0 := by
  by_contra hne
  push Not at hne
  have hL : (catEarsCtQuarkRightFG f g).g.loops = 2 := by simp [FGraph.loops]
  set i0 : Fin (catEarsCtQuarkRightFG f g).g.loops := ⟨0, by rw [hL]; norm_num⟩ with hi0
  set i1 : Fin (catEarsCtQuarkRightFG f g).g.loops := ⟨1, by rw [hL]; norm_num⟩ with hi1
  have hi : i0 ≠ i1 := by simp [hi0, hi1]
  have hA := R.coord_loop i0
  have hB := R.coord_loop i1
  generalize R.coord i0 = a at hA
  generalize R.coord i1 = b at hB
  have hA0 := congrFun hA i0; have hA1 := congrFun hA i1
  have hB0 := congrFun hB i0; have hB1 := congrFun hB i1
  simp only [Pi.single_apply, hi, hi.symm, ite_true, ite_false] at hA0 hA1 hB0 hB1
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkRightFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkRightFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  have z0 := hne i0; have z1 := hne i1
  have := p0 i0; have := p0 i1; have := p1 i0; have := p1 i1; have := p2 i0; have := p2 i1
  have := p3 i0; have := p3 i1; have := p4 i0; have := p4 i1; have := p5 i0; have := p5 i1
  have := p6 i0; have := p6 i1; have := p7 i0; have := p7 i1; have := p8 i0; have := p8 i1
  have := p9 i0; have := p9 i1; have := c1 i0; have := c1 i1; have := c2 i0; have := c2 i1
  have := c3 i0; have := c3 i1
  fin_cases a <;> fin_cases b <;> simp at hA0 hA1 hB0 hB1 <;> omega

/-- **[R.15a.3.E.h2w44] `hex0` for `catEarsCtQuarkRightFG` with the measure of `disExpr`** ([R.15a.3.E.h2w37]
with `hsm`, `hnull` from [R.15a.3.E.h2w41], [R.15a.3.E.h2w43]): for a DIS term the tree integral of
[GE.15] is over `pinMeasure (pinPlus t)` (Lebesgue); if the `η = 0` integrand is integrable, the
`η → 0⁺` limit of the `ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkRightFG_eta' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH))).prod volume)) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) := by
  have hμ : pinMeasure (pinPlus (Term.base k R)) = volume :=
    pinMeasure_of_none _ (pinPlus_dis _ hk)
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkRightFG f g R.unrelabel
  obtain ⟨hm, hn⟩ := dot_hardMap_of_nil (Term.base k R)
    (cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkRightFG f g)) rfl (R.unrelabel.loopCoeff 8) hj₀
    (lcZsmul (R.unrelabel.qCoeff 8) k.q)
  rw [hμ]
  refine tendsto_integral_catEarsCtQuarkRightFG_eta f g σV σH k hk R volume ?_ ?_ hint
  · convert hm using 1
    funext z
    exact sqD_base_re k R.unrelabel _ 8
  · filter_upwards [hn] with z hz
    exact (sqD_base_re k R.unrelabel _ 8).trans_ne hz
/-- **[R.15a.3.E.h2w43]** `catEarsCtQuarkRight'FG` has no cut line. -/
theorem cutReps_catEarsCtQuarkRight'FG (f g : Fin nf) : cutReps (Γ := catEarsCtQuarkRight'FG f g) = [] := by
  rfl

/-- **[R.15a.3.E.h2w43]** In every routing of `catEarsCtQuarkRight'FG` the uncut line `6` has a nonzero loop
coefficient (conservation at the two-valent vertices; two independent coordinate lines). -/
theorem exists_loopCoeff_ne_zero_catEarsCtQuarkRight'FG (f g : Fin nf)
    (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) : ∃ j, R.loopCoeff 6 j ≠ 0 := by
  by_contra hne
  push Not at hne
  have hL : (catEarsCtQuarkRight'FG f g).g.loops = 2 := by simp [FGraph.loops]
  set i0 : Fin (catEarsCtQuarkRight'FG f g).g.loops := ⟨0, by rw [hL]; norm_num⟩ with hi0
  set i1 : Fin (catEarsCtQuarkRight'FG f g).g.loops := ⟨1, by rw [hL]; norm_num⟩ with hi1
  have hi : i0 ≠ i1 := by simp [hi0, hi1]
  have hA := R.coord_loop i0
  have hB := R.coord_loop i1
  generalize R.coord i0 = a at hA
  generalize R.coord i1 = b at hB
  have hA0 := congrFun hA i0; have hA1 := congrFun hA i1
  have hB0 := congrFun hB i0; have hB1 := congrFun hB i1
  simp only [Pi.single_apply, hi, hi.symm, ite_true, ite_false] at hA0 hA1 hB0 hB1
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkRight'FG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkRight'FG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  have z0 := hne i0; have z1 := hne i1
  have := p0 i0; have := p0 i1; have := p1 i0; have := p1 i1; have := p2 i0; have := p2 i1
  have := p3 i0; have := p3 i1; have := p4 i0; have := p4 i1; have := p5 i0; have := p5 i1
  have := p6 i0; have := p6 i1; have := p7 i0; have := p7 i1; have := p8 i0; have := p8 i1
  have := p9 i0; have := p9 i1; have := c1 i0; have := c1 i1; have := c2 i0; have := c2 i1
  have := c3 i0; have := c3 i1
  fin_cases a <;> fin_cases b <;> simp at hA0 hA1 hB0 hB1 <;> omega

/-- **[R.15a.3.E.h2w44] `hex0` for `catEarsCtQuarkRight'FG` with the measure of `disExpr`** ([R.15a.3.E.h2w37]
with `hsm`, `hnull` from [R.15a.3.E.h2w41], [R.15a.3.E.h2w43]): for a DIS term the tree integral of
[GE.15] is over `pinMeasure (pinPlus t)` (Lebesgue); if the `η = 0` integrand is integrable, the
`η → 0⁺` limit of the `ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkRight'FG_eta' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH))).prod volume)) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) := by
  have hμ : pinMeasure (pinPlus (Term.base k R)) = volume :=
    pinMeasure_of_none _ (pinPlus_dis _ hk)
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkRight'FG f g R.unrelabel
  obtain ⟨hm, hn⟩ := dot_hardMap_of_nil (Term.base k R)
    (cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkRight'FG f g)) rfl (R.unrelabel.loopCoeff 6) hj₀
    (lcZsmul (R.unrelabel.qCoeff 6) k.q)
  rw [hμ]
  refine tendsto_integral_catEarsCtQuarkRight'FG_eta f g σV σH k hk R volume ?_ ?_ hint
  · convert hm using 1
    funext z
    exact sqD_base_re k R.unrelabel _ 6
  · filter_upwards [hn] with z hz
    exact (sqD_base_re k R.unrelabel _ 6).trans_ne hz

/-- **[R.15a.3.E.h2w6d'] `F1` tree value of `catEarsCtQuarkLeftFG` at `ε`, measure of `disExpr`** ([R.15a.3.E.h2w6d]
with `hex0` from [R.15a.3.E.h2w44]): if the `η = 0` integrand is integrable, the `η → 0⁺` tree
value over `pinMeasure (pinPlus t)` at `ε` is `2/(2 − 2ε)` times the one at `ε = 0`. -/
theorem treeValue_catEarsCtQuarkLeftFG_F1' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH)) (ε : ℂ)
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH))).prod volume)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkLeftFG_F1 f g σV σH k hk hi R _ ε
    ⟨_, tendsto_integral_catEarsCtQuarkLeftFG_eta' f g σV σH k hk R hint⟩

/-- **[R.15a.3.E.h2w7d'] `F1` tree value of `catEarsCtQuarkLeft'FG` at `ε`, measure of `disExpr`** ([R.15a.3.E.h2w7d]
with `hex0` from [R.15a.3.E.h2w44]): if the `η = 0` integrand is integrable, the `η → 0⁺` tree
value over `pinMeasure (pinPlus t)` at `ε` is `2/(2 − 2ε)` times the one at `ε = 0`. -/
theorem treeValue_catEarsCtQuarkLeft'FG_F1' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH)) (ε : ℂ)
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH))).prod volume)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkLeft'FG_F1 f g σV σH k hk hi R _ ε
    ⟨_, tendsto_integral_catEarsCtQuarkLeft'FG_eta' f g σV σH k hk R hint⟩

/-- **[R.15a.3.E.h2w8d'] `F1` tree value of `catEarsCtQuarkRightFG` at `ε`, measure of `disExpr`** ([R.15a.3.E.h2w8d]
with `hex0` from [R.15a.3.E.h2w44]): if the `η = 0` integrand is integrable, the `η → 0⁺` tree
value over `pinMeasure (pinPlus t)` at `ε` is `2/(2 − 2ε)` times the one at `ε = 0`. -/
theorem treeValue_catEarsCtQuarkRightFG_F1' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH)) (ε : ℂ)
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH))).prod volume)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkRightFG_F1 f g σV σH k hk hi R _ ε
    ⟨_, tendsto_integral_catEarsCtQuarkRightFG_eta' f g σV σH k hk R hint⟩

/-- **[R.15a.3.E.h2w9d'] `F1` tree value of `catEarsCtQuarkRight'FG` at `ε`, measure of `disExpr`** ([R.15a.3.E.h2w9d]
with `hex0` from [R.15a.3.E.h2w44]): if the `η = 0` integrand is integrable, the `η → 0⁺` tree
value over `pinMeasure (pinPlus t)` at `ε` is `2/(2 − 2ε)` times the one at `ε = 0`. -/
theorem treeValue_catEarsCtQuarkRight'FG_F1' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH)) (ε : ℂ)
    (hint : Integrable (fun z : LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH))).prod volume)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkRight'FG_F1 f g σV σH k hk hi R _ ε
    ⟨_, tendsto_integral_catEarsCtQuarkRight'FG_eta' f g σV σH k hk R hint⟩

end DISFact.CtGraphs
