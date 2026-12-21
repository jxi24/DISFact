import DISFact.Assembly.UVCancelVertexLeftKH

/-!
# [R.15a.3.p3.A6.1] Step (d)(ii) on `vertexLeft`: the compensator inputs of `t₁`, `t₂` as `twoPoleG`

`GE.uvBarInput_eventually_twoPoleG` instantiated for `t₁ ∈ approxTerm {0, 3} b` (KG wrapper
`vertexLeft_preIntegrandD_T1V_hardMap'`, `γ = 0`) and `t₂ ∈ approxTerm {0, 3} t₀` (KG wrapper
`vertexLeft_preIntegrandD_T0T1V_hardMap'`, `γ` from the `l_reg²`-term of `vertexLeftN2k`), UV loop `1`,
denominator lines `vertexLeftDenLines = ![2, 4]`.
-/

open Filter Topology Polynomial

namespace DISFact

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.1]** On `vertexLeft`, `ltCoeff` of lines `2`, `4` of the factor term of
`t₁ ∈ approxTerm {0, 3} b` at `dir = Pi.single 1 1` squares to `1` (loop `1` runs through both lines
with coefficient `∓1`). -/
theorem vertexLeft_ltCoeff_sq_T1V (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route)
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (j : Fin 2) :
    GE.ltCoeff t₁.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1)
        (vertexLeftDenLines f j) ^ 2 = 1 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f b.route hc0 hc1
  have e : GE.ltCoeff t₁.factorTerm = GE.ltCoeff t₁ := rfl
  rw [e]
  fin_cases j
  · change GE.ltCoeff t₁ _ 2 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 2 (by decide)).2, l2]
    norm_num
  · change GE.ltCoeff t₁ _ 4 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 4 (by decide)).2, l4]
    norm_num

/-- **[R.15a.3.p3.A6.1]** On `vertexLeft`, loop `1` does not run through the target line `0`–`3`
(half-edge `3`): conservation at vertex `3` with the coefficients `−1`, `1` on lines `2`, `4`. -/
theorem vertexLeft_loopCoeff_three_one (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 3 ⟨1, by simp [FGraph.loops]⟩ = 0 := by
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f R hc0 hc1
  have cv := congrFun (R.cons_loop 3) ⟨1, by simp [FGraph.loops]⟩
  simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.sum_univ_zero] at cv
  simp at cv
  omega

/-- **[R.15a.3.p3.A6.1]** `vertexLeft_ltCoeff_sq_T1V` for `t₂ ∈ approxTerm {0, 3} t₀`. -/
theorem vertexLeft_ltCoeff_sq_T0T1V (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route)
    (hb : b.pairProj = []) (hbl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (j : Fin 2) :
    GE.ltCoeff t₂.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1)
        (vertexLeftDenLines f j) ^ 2 = 1 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  obtain ⟨l4, l2⟩ := vertexLeft_loopCoeff_two_four f b.route hc0 hc1
  have l3 := vertexLeft_loopCoeff_three_one f b.route hc0 hc1
  have e : GE.ltCoeff t₂.factorTerm = GE.ltCoeff t₂ := rfl
  rw [e]
  fin_cases j
  · change GE.ltCoeff t₂ _ 2 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 2 (by decide)).1]
    simp [l3, l2]
  · change GE.ltCoeff t₂ _ 4 ^ 2 = 1
    rw [(vertexLeft_ltCoeff_single f hb hbl h₀ h₁ h₂ _ 4 (by decide)).1]
    simp [l3, l4]

/-- **[R.15a.3.p3.A6.1] Step (d)(ii) for `t₁ ∈ approxTerm {0, 3} b`:** for large `tt` the
compensator input [GE.E30a] of `t₁` is `twoPoleG` at `1/tt` with `γ = 0`, `α₀ + β₀ X = J A w N / p₅²`
(`A` the prefactor and σ sum, `w` the Wilson-line factor, `p₅²` the line-`5` denominator, `N` the
numerator `vertexLeftN1k`, all at the hard-cut kinematics `H` at `m = 0`, `l_reg² = 0`). -/
theorem vertexLeft_uvBarInput_T1V_twoPoleG (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₁)]
    (u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ)
    (hc : ∀ j, GE.ltCoeff t₁.factorTerm (Pi.single u 1) (vertexLeftDenLines f j) ^ 2 = 1)
    (H : GE.FullLoop (CtGraphs.vertexLeft f))
    (hH : H = (GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (J : ℂ) (hJ : J = (((GE.hardMap t₁ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ))
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t₁.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
        GE.freeSlope t₁ (vertexLeftDenLines f j) (default : GE.FreeLoop t₁).1)
    (hadef : ∀ j, a j = -(GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A : ℂ) (hA : A = 1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)))
    (w : ℂ) (hw : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.factorTerm.propMom 4 H)) : ℂ)))
    (p5 : ℂ) (hp5 : p5 = GE.sqD t₁.factorTerm ⟨Pi.single u 1, H, 0, false⟩ 5) (hp5ne : p5 ≠ 0)
    (N : ℂ[X]) (hN : N = vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (t₁.factorTerm.propMom 2 H) (t₁.factorTerm.propMom 5 H) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i)) :
    ∀ᶠ tt : ℝ in atTop, GE.uvBarInput t₁ u ℓ ε tt =
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
          (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            (J * (A * (w * p5⁻¹) * N.coeff 0)) (J * (A * (w * p5⁻¹) * N.coeff 1)) (J * 0)
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hr1 := (approxTerm_support_fields _ b t₁ h₁).1
  have hc0' : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr1]; exact hc0
  have hc1' : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr1]; exact hc1
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  have hNdeg : N.natDegree ≤ 1 := by rw [hN]; exact vertexLeftN1k_natDegree_le_one _ _ _ _ _ _ _ _ _
  subst hH hJ hA hw hp5
  refine GE.uvBarInput_eventually_twoPoleG t₁ (GE.vertexLeft_virtFree f t₁ hc0' hc1') u ℓ ε
    (vertexLeft_hardPlus_approx f hR h₁) hi (GE.vertexLeft_hfree f t₁ hc0' hc1')
    (GE.vertexLeft_hlsub f t₁ hc0' hc1'
      (vertexLeft_approxTerm_lsub_minus f b hc0 hc1 t₁ h₁ 7 (by decide) _ _) i)
    (fun tt m => vertexLeft_hardMap_lsq f b t₁ h₁ _ (-tt) _ m) (vertexLeftDenLines f) hc x a
    hxdef hadef hx0 hx1 hx
    (α := fun η => _ * (_ * (Model.SM.feynmanDenom true _ η)⁻¹) * N.coeff 0)
    (β := fun η => _ * (_ * (Model.SM.feynmanDenom true _ η)⁻¹) * N.coeff 1)
    (γ := fun _ => 0)
    ((((GE.tendsto_feynmanDenom_inv true _ hp5ne).const_mul _).const_mul _).mul_const _)
    ((((GE.tendsto_feynmanDenom_inv true _ hp5ne).const_mul _).const_mul _).mul_const _)
    tendsto_const_nhds ?_
  intro tt η _ m
  beta_reduce
  rw [vertexLeft_preIntegrandD_T1V_hardMap' f hR hl hvb hinsb hb hpdf h₀ h₁ h₂ hgn (Pi.single u 1)
    (-tt) (Function.update ℓ u ((ℓ u).1, 0)) false η (4 - 2 * ε) m,
    vertexLeft_hardMap_lsq f b t₁ h₁ (Pi.single u 1) (-tt) (Function.update ℓ u ((ℓ u).1, 0)) 0,
    vertexLeft_sqD_five_lsq f h₁ (Pi.single u 1) _ (-tt) false, ← hN, mul_zero, add_zero,
    ← GE.C_mul_eq_linear N hNdeg]
  simp only [eval_mul, eval_C]
  ring

/-- **[R.15a.3.p3.A6.1]** The `l_reg²`-coefficient of `vertexLeftN2k` at `s₅ = s₇ = 0` (the part of
`vertexLeftN2k` multiplying `lam`; a constant polynomial). -/
noncomputable def vertexLeftN2kLam (q d : ℂ) (P p5 p7 : LC) (ab : ℂ × ℂ) : ℂ[X] :=
  let K : ℂ := Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * Complex.I *
    (Complex.I * q) * Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))
  let nb : LC := ⟨1, 0, 0⟩
  let nP : LC := ⟨0, √2, 0⟩
  let nM : LC := ⟨(√2)⁻¹, 0, 0⟩
  C (-ab.1) * (C (1 / 2 : ℂ) * (C K * (C (2 * (d - 2)) * lcTr4Poly p5 p7 wilsonDir nb 0 0 0 0 +
      C ((d - 2) * (d - 4)) * lcTr4Poly p7 p5 wilsonDir nb 0 0 0 0 -
      C 2 * lcTr6Poly p5 p7 nP nM wilsonDir nb 0 0 0 0 0 0 +
      C 2 * lcTr6Poly nP p7 p5 nM wilsonDir nb 0 0 0 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nP p5 nM wilsonDir nb 0 0 0 0 0 0 -
      C 2 * lcTr6Poly p5 p7 nM nP wilsonDir nb 0 0 0 0 0 0 +
      C 2 * lcTr6Poly nM p7 p5 nP wilsonDir nb 0 0 0 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nM p5 nP wilsonDir nb 0 0 0 0 0 0))) +
  C ab.2 * (C (1 / 2 : ℂ) * (C K * (C 2 * lcTr6Poly P p7 P p5 wilsonDir nb 0 0 0 0 0 0 +
      C (d - 2) * lcTr6Poly P p7 p5 P wilsonDir nb 0 0 0 0 0 0 -
      lcTr8Poly P p7 nP p5 P nM wilsonDir nb 0 0 0 0 0 0 0 0 -
      lcTr8Poly P p7 nM p5 P nP wilsonDir nb 0 0 0 0 0 0 0 0)))

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN2k` is affine in `lam`. -/
theorem vertexLeftN2k_eq_lam (q d lam : ℂ) (k P p2 p5 p7 : LC) (sk s2 : ℝ) (ab : ℂ × ℂ) :
    vertexLeftN2k q d lam k P p2 p5 p7 sk s2 0 0 ab =
      vertexLeftN2k q d 0 k P p2 p5 p7 sk s2 0 0 ab + C lam * vertexLeftN2kLam q d P p5 p7 ab := by
  simp only [vertexLeftN2k, vertexLeftN2kLam, map_mul, zero_mul, map_zero]
  ring

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN2kLam` is a constant polynomial. -/
theorem vertexLeftN2kLam_eq_C (q d : ℂ) (P p5 p7 : LC) (ab : ℂ × ℂ) :
    vertexLeftN2kLam q d P p5 p7 ab = C ((vertexLeftN2kLam q d P p5 p7 ab).coeff 0) := by
  refine Polynomial.eq_C_of_natDegree_le_zero ?_
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 0 → r.natDegree ≤ 0 → (p + r).natDegree ≤ 0 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 0 → r.natDegree ≤ 0 → (p - r).natDegree ≤ 0 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 0 → (C a * p).natDegree ≤ 0 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have h4 : ∀ a b c e : LC, (lcTr4Poly a b c e 0 0 0 0).natDegree ≤ 0 :=
    fun a b c e => (lcTr4Poly_natDegree_wt a b c e 0 0 0 0).trans (by simp)
  have h6 : ∀ a b c e f g : LC, (lcTr6Poly a b c e f g 0 0 0 0 0 0).natDegree ≤ 0 :=
    fun a b c e f g => (lcTr6Poly_natDegree_wt a b c e f g 0 0 0 0 0 0).trans (by simp)
  have h8 : ∀ a b c e f g h i : LC, (lcTr8Poly a b c e f g h i 0 0 0 0 0 0 0 0).natDegree ≤ 0 :=
    fun a b c e f g h i => (lcTr8Poly_natDegree_wt a b c e f g h i 0 0 0 0 0 0 0 0).trans (by simp)
  simp only [vertexLeftN2kLam]
  repeat (first | with_reducible exact h4 .. | with_reducible exact h6 .. |
    with_reducible exact h8 .. | with_reducible refine hC _ _ ?_ |
    with_reducible refine hA _ _ ?_ ?_ | with_reducible refine hS _ _ ?_ ?_)

/-- **[R.15a.3.p3.A6.1] Step (d)(ii) for `t₂ ∈ approxTerm {0, 3} t₀`:** for large `tt` the
compensator input [GE.E30a] of `t₂` is `twoPoleG` at `1/tt` with
`α₀ + β₀ X = J A w N₀ / (2 p₅²)` and `γ₀ = −J A w κ L / (2 p₅²)` (`N₀ = vertexLeftN2k` at `lam = 0`,
`L` the constant `vertexLeftN2kLam`, `κ = c₄ c₂ / (d − 2)` from `lam = l_reg² κ`, `l_reg² = −tt`). -/
theorem vertexLeft_uvBarInput_T0T1V_twoPoleG (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hgn : b.gnum 4 ≠ .kGluon) [Unique (GE.FreeLoop t₂)]
    (u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (ε : ℂ)
    (hc : ∀ j, GE.ltCoeff t₂.factorTerm (Pi.single u 1) (vertexLeftDenLines f j) ^ 2 = 1)
    (H : GE.FullLoop (CtGraphs.vertexLeft f))
    (hH : H = (GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).1)
    (J : ℂ) (hJ : J = (((GE.hardMap t₂ (Pi.single u 1) 0 (Function.update ℓ u ((ℓ u).1, 0)) 0).2 : ℝ) : ℂ))
    (x a : Fin 2 → ℝ)
    (hxdef : ∀ j, x j = (t₂.factorTerm.propMom (vertexLeftDenLines f j) H).plus *
        GE.freeSlope t₂ (vertexLeftDenLines f j) (default : GE.FreeLoop t₂).1)
    (hadef : ∀ j, a j = -(GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ (vertexLeftDenLines f j)).re)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hx : x 0 ≠ x 1)
    (A : ℂ) (hA : A = 1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)))
    (w : ℂ) (hw : w = Chain.sideConj true (-Complex.I) *
        (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.factorTerm.propMom 4 H)) : ℂ)))
    (p5 : ℂ) (hp5 : p5 = GE.sqD t₂.factorTerm ⟨Pi.single u 1, H, 0, false⟩ 5) (hp5ne : p5 ≠ 0)
    (κ : ℂ) (hκ : κ = GE.ltCoeff t₂.factorTerm (Pi.single u 1) 4 *
        GE.ltCoeff t₂.factorTerm (Pi.single u 1) 2 / (4 - 2 * ε - 2))
    (L : ℂ) (hL : L = (vertexLeftN2kLam (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        t₂.factorTerm.kin.projectorP (t₂.factorTerm.propMom 5 H) (t₂.factorTerm.propMom 7 H)
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i)).coeff 0)
    (N : ℂ[X]) (hN : N = vertexLeftN2k (t₂.factorTerm.kin.charge f) (4 - 2 * ε) 0
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (t₂.factorTerm.propMom 2 H) (t₂.factorTerm.propMom 5 H) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1)
        (GE.freeSlope t₂ 2 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i)) :
    ∀ᶠ tt : ℝ in atTop, GE.uvBarInput t₂ u ℓ ε tt =
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeft f).g.loops))⁻¹ *
          (GE.cutJac t₂ (Function.update ℓ u ((ℓ u).1, 0)) : ℂ) *
        ((∏ j, (2 * ((x j : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * Complex.I *
          twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ))
            (J * (A * (w * p5⁻¹) / 2 * N.coeff 0)) (J * (A * (w * p5⁻¹) / 2 * N.coeff 1))
            (J * (A * (w * p5⁻¹) / 2 * -(κ * L)))
            (Finset.univ.filter fun j => x j < 0) (tt : ℂ)⁻¹)) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  have hr2 := (approxTerm_support_fields _ t₀ t₂ h₂).1
  have hR₀ : GE.routing (CtGraphs.vertexLeft f) = some t₀.route := by rw [r0]; exact hR
  have hc0₀ : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r0]; exact hc0
  have hc1₀ : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r0]; exact hc1
  have hc0' : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [hr2]; exact hc0₀
  have hc1' : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [hr2]; exact hc1₀
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx₂ f hR hl h₀ h₂
  have hNdeg : N.natDegree ≤ 1 := by rw [hN]; exact vertexLeftN2k_natDegree_le_one _ _ _ _ _ _ _ _ _ _ _
  have hev : ∀ z, N.eval z = N.coeff 0 + N.coeff 1 * z := fun z => by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hNdeg]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  have hcw := (((GE.tendsto_feynmanDenom_inv true p5 hp5ne).const_mul w).const_mul A).div_const 2
  subst hH hJ hA hw hp5 hκ
  refine GE.uvBarInput_eventually_twoPoleG t₂ (GE.vertexLeft_virtFree f t₂ hc0' hc1') u ℓ ε
    (vertexLeft_hardPlus_approx f hR₀ h₂) hi (GE.vertexLeft_hfree f t₂ hc0' hc1')
    (GE.vertexLeft_hlsub f t₂ hc0' hc1'
      (vertexLeft_approxTerm_lsub_minus f t₀ hc0₀ hc1₀ t₂ h₂ 7 (by decide) _ _) i)
    (fun tt m => vertexLeft_hardMap_lsq f t₀ t₂ h₂ _ (-tt) _ m) (vertexLeftDenLines f) hc x a
    hxdef hadef hx0 hx1 hx
    (α := fun η => _ * (_ * (Model.SM.feynmanDenom true _ η)⁻¹) / 2 * N.coeff 0)
    (β := fun η => _ * (_ * (Model.SM.feynmanDenom true _ η)⁻¹) / 2 * N.coeff 1)
    (γ := fun η => _ * (_ * (Model.SM.feynmanDenom true _ η)⁻¹) / 2 * -(_ * _))
    (hcw.mul_const _) (hcw.mul_const _) (hcw.mul_const _) ?_
  intro tt η _ m
  beta_reduce
  rw [vertexLeft_preIntegrandD_T0T1V_hardMap' f hR hl hvb hinsb hb hpdf h₀ h₁ h₂ hgn (Pi.single u 1)
    (-tt) (Function.update ℓ u ((ℓ u).1, 0)) η (4 - 2 * ε) m,
    vertexLeft_hardMap_lsq f t₀ t₂ h₂ (Pi.single u 1) (-tt) (Function.update ℓ u ((ℓ u).1, 0)) 0,
    vertexLeft_sqD_five_lsq f h₂ (Pi.single u 1) _ (-tt) false, vertexLeftN2k_eq_lam, ← hN,
    vertexLeftN2kLam_eq_C, ← hL]
  simp only [eval_mul, eval_add, eval_C, eval_X, hev]
  push_cast
  ring

/-- **[R.15a.3.p3.A6.5] Step (d)(iv), generic:** if two families of compensator inputs are, for
large `s`, constants times `twoPoleG` at `1/s` (step (ii)), then the three limits of
[R.15a.3.p3.h5k] `hbar` follow from the equality of the values (`twoPoleG_zero`) and of the
derivatives (`hasDerivAt_twoPoleG`) at `0` (the A6.5 comparison). -/
theorem three_limits_twoPoleG {F₁ F₂ : ℂ → ℝ → ℂ} (K₁ K₂ : ℂ → ℂ) (x₁ a₁ x₂ a₂ : ℂ → Fin 2 → ℂ)
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ → ℂ) (S₁ S₂ : ℂ → Finset (Fin 2))
    (hx₁ : ∀ ε, x₁ ε 0 ≠ x₁ ε 1) (hx₂ : ∀ ε, x₂ ε 0 ≠ x₂ ε 1)
    (h₁ : ∀ ε, ∀ᶠ s : ℝ in atTop,
      F₁ ε s = K₁ ε * twoPoleG (x₁ ε) (a₁ ε) (α₁ ε) (β₁ ε) (γ₁ ε) (S₁ ε) ((s : ℂ))⁻¹)
    (h₂ : ∀ ε, ∀ᶠ s : ℝ in atTop,
      F₂ ε s = K₂ ε * twoPoleG (x₂ ε) (a₂ ε) (α₂ ε) (β₂ ε) (γ₂ ε) (S₂ ε) ((s : ℂ))⁻¹)
    (h0 : ∀ ε, K₁ ε * ∑ j ∈ S₁ ε, x₁ ε j.rev * (2 * x₁ ε j * γ₁ ε + β₁ ε) / (x₁ ε j.rev - x₁ ε j) =
      K₂ ε * ∑ j ∈ S₂ ε, x₂ ε j.rev * (2 * x₂ ε j * γ₂ ε + β₂ ε) / (x₂ ε j.rev - x₂ ε j))
    (hd : ∀ ε, K₁ ε * (∑ j ∈ S₁ ε, (x₁ ε j.rev * (2 * x₁ ε j * α₁ ε + β₁ ε * a₁ ε j) *
          (x₁ ε j.rev - x₁ ε j) - x₁ ε j.rev * (2 * x₁ ε j * γ₁ ε + β₁ ε) *
          (a₁ ε j * x₁ ε j.rev - a₁ ε j.rev * x₁ ε j)) / (x₁ ε j.rev - x₁ ε j) ^ 2) =
      K₂ ε * (∑ j ∈ S₂ ε, (x₂ ε j.rev * (2 * x₂ ε j * α₂ ε + β₂ ε * a₂ ε j) *
          (x₂ ε j.rev - x₂ ε j) - x₂ ε j.rev * (2 * x₂ ε j * γ₂ ε + β₂ ε) *
          (a₂ ε j * x₂ ε j.rev - a₂ ε j.rev * x₂ ε j)) / (x₂ ε j.rev - x₂ ε j) ^ 2)) :
    ∃ L A : ℂ → ℂ,
      (∀ ε, Tendsto (F₁ ε) atTop (𝓝 (L ε))) ∧
      (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - L ε)) atTop (𝓝 (A ε))) ∧
      ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (F₁ ε s - F₂ ε s)) atTop (𝓝 0) := by
  refine three_limits_of_comp_inv_deriv
    (fun ε y => K₁ ε * twoPoleG (x₁ ε) (a₁ ε) (α₁ ε) (β₁ ε) (γ₁ ε) (S₁ ε) y)
    (fun ε y => K₂ ε * twoPoleG (x₂ ε) (a₂ ε) (α₂ ε) (β₂ ε) (γ₂ ε) (S₂ ε) y) h₁ h₂
    (fun ε => (differentiableAt_twoPoleG _ _ (hx₁ ε) _ _ _ _).const_mul _)
    (fun ε => (differentiableAt_twoPoleG _ _ (hx₂ ε) _ _ _ _).const_mul _)
    (fun ε => by simpa only [twoPoleG_zero] using h0 ε) (fun ε => ?_)
  rw [((hasDerivAt_twoPoleG _ _ (hx₁ ε) _ _ _ _).const_mul (K₁ ε)).deriv,
    ((hasDerivAt_twoPoleG _ _ (hx₂ ε) _ _ _ _).const_mul (K₂ ε)).deriv]
  exact hd ε

end DISFact
