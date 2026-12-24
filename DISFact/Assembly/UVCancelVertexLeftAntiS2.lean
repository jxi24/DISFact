import DISFact.Assembly.UVCancelVertexLeftS2

/-!
# [R.15a.3.p3] The `T₀T₁V` scalar on the antiquark graph and the Lean `ζ = +1` (B62, route (Q))

`antiVertexLeftS2` ([R.15a.3.p3.h5zz18] on `vertexLeftQ true f`), the anti `F − G` step
([R.15a.3.p3.h5zz19]), and the sign check `ζ = +1`: the `T₁V` and `T₀T₁V` scalars of the antiquark
graph are the vertexLeft dot-product forms `vertexLeftS1Form`, `vertexLeftS2Form` at the anti momenta
`(p₅, p₇, p₂) ↦ (−p₈, p₇, −p₆)`, denominators `(den 8, den 6)` and `l_T` coefficient
`ltCoeff 4 · (−ltCoeff 6)` (the uncut lines flipped, the cut line unchanged; one shape, no sign).
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.q3]** `LC.dot` is symmetric. -/
theorem lcDot_comm (p q : LC) : LC.dot p q = LC.dot q p := by
  simp only [LC.dot, real_inner_comm]; ring

/-- **[R.15a.3.p3.q3]** `LC.dot` is odd in its first vector. -/
theorem lcDot_lcNeg_left (p q : LC) : LC.dot (GE.lcNeg p) q = -LC.dot p q := by
  simp only [LC.dot, GE.lcNeg, inner_neg_left]; ring

/-- **[R.15a.3.p3.q3]** `LC.dot` is odd in its second vector. -/
theorem lcDot_lcNeg_right (p q : LC) : LC.dot p (GE.lcNeg q) = -LC.dot p q := by
  rw [lcDot_comm, lcDot_lcNeg_left, lcDot_comm]

/-- **[R.15a.3.p3.h5zz23] The `T₁V` scalar shape** ([R.15a.3.p3.h5zz23]'s right-hand side with the
data as parameters): charge `q`, denominators `D5`, `D2` of the hard and outer quark lines, gluon
momentum `k`, projector `P`, hard momenta `p5`, `p7`, outer momentum `p2`. -/
noncomputable def vertexLeftS1Form (q : ℝ) (d c D5 D2 : ℂ) (k P p5 p7 p2 : LC) (ab : ℂ × ℂ) : ℂ :=
      c * ((-ab.1) * ((Complex.I * (q : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
            (Complex.I / D5 *
              (Complex.I * (q : ℂ))))) *
          ((1 / 2 : ℂ) * (2 * lcTr4 p5 p7 k ⟨1, 0, 0⟩ -
            2 * lcTr4 k p7 p5 ⟨1, 0, 0⟩ +
            (2 - d) * lcTr4 p7 k p5 ⟨1, 0, 0⟩))) +
        ab.2 * ((Complex.I * (q : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
            (Complex.I / D5 *
              (Complex.I * (q : ℂ))))) *
          ((1 / 2 : ℂ) * lcTr6 P p7 k p5 P
            ⟨1, 0, 0⟩))) *
      (Complex.I / D2 *
        (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir p2 : ℂ))

/-- **[R.15a.3.p3.h5zz26] The `T₀T₁V` scalar shape** ([R.15a.3.p3.h5zz26]'s right-hand side with the
data as parameters; `lsq`, `L` the `l_reg²` and `l_T` coefficients). -/
noncomputable def vertexLeftS2Form (q : ℝ) (d c D5 D2 : ℂ) (lsq : ℝ) (L : ℂ) (k P p5 p7 p2 : LC)
    (ab : ℂ × ℂ) : ℂ :=
  let C2 : ℂ := Complex.I * (q : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (Complex.I / D5) *
    (Complex.I * (q : ℂ)) * (Complex.I / D2) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ));
      c * ((-ab.1) * ((1 / 2 : ℂ) * (C2 * (2 * lcTr6 p5 p7 k p2 wilsonDir ⟨1, 0, 0⟩ -
            2 * lcTr6 k p7 p5 p2 wilsonDir ⟨1, 0, 0⟩ + (2 - d) * lcTr6 p7 k p5 p2 wilsonDir ⟨1, 0, 0⟩) +
          (lsq : ℂ) * (C2 * (L / (d - 2))) * (2 * (d - 2) * lcTr4 p5 p7 wilsonDir ⟨1, 0, 0⟩ +
            (d - 2) * (d - 4) * lcTr4 p7 p5 wilsonDir ⟨1, 0, 0⟩ - 2 * lcTr6 p5 p7 ⟨0, √2, 0⟩ ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ +
            2 * lcTr6 ⟨0, √2, 0⟩ p7 p5 ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ + (d - 2) * lcTr6 p7 ⟨0, √2, 0⟩ p5 ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ -
            2 * lcTr6 p5 p7 ⟨(√2)⁻¹, 0, 0⟩ ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩ + 2 * lcTr6 ⟨(√2)⁻¹, 0, 0⟩ p7 p5 ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩ +
            (d - 2) * lcTr6 p7 ⟨(√2)⁻¹, 0, 0⟩ p5 ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩))) +
        ab.2 * ((1 / 2 : ℂ) * (C2 * lcTr8 P p7 k p5 P p2 wilsonDir ⟨1, 0, 0⟩ +
          (lsq : ℂ) * (C2 * (L / (d - 2))) * (2 * lcTr6 P p7 P p5 wilsonDir ⟨1, 0, 0⟩ +
            (d - 2) * lcTr6 P p7 p5 P wilsonDir ⟨1, 0, 0⟩ - lcTr8 P p7 ⟨0, √2, 0⟩ p5 P ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ -
            lcTr8 P p7 ⟨(√2)⁻¹, 0, 0⟩ p5 P ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩))))

/-- **[R.15a.3.p3.h5zz23]** [R.15a.3.p3.h5zz23] as the shape `vertexLeftS1Form`. -/
theorem vertexLeftS1_eq_form (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) :
    vertexLeftS1 f t H η d c k ab =
      vertexLeftS1Form (t.kin.charge f) d c (Model.SM.feynmanDenom true (GE.sqD t H 5) η)
        (Model.SM.feynmanDenom true (GE.sqD t H 2) η) k t.kin.projectorP (t.propMom 5 H.loops)
        (t.propMom 7 H.loops) (t.propMom 2 H.loops) ab := by
  rw [vertexLeftS1_eq]
  rfl

/-- **[R.15a.3.p3.h5zz23] Lean `ζ = +1`, `T₁V`**: the antiquark `T₁V` scalar ([R.15a.3.p3.h5zz17]
on `vertexLeftQ true f`) is the vertexLeft shape at `(p₅, p₇, p₂) = (−p₈, p₇, −p₆)`,
`(D5, D2) = (den 8, den 6)`, with no sign (the hard traces and `n·p₂` each flip). -/
theorem antiVertexLeftS1_eq_form (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) :
    antiVertexLeftS1 f t H η d c k ab =
      vertexLeftS1Form (t.kin.charge f) d c (Model.SM.feynmanDenom true (GE.sqD t H 8) η)
        (Model.SM.feynmanDenom true (GE.sqD t H 6) η) k t.kin.projectorP
        (GE.lcNeg (t.propMom 8 H.loops)) (t.propMom 7 H.loops) (GE.lcNeg (t.propMom 6 H.loops)) ab := by
  rw [antiVertexLeftS1_eq, vertexLeftS1Form]
  generalize t.propMom 8 H.loops = p8
  generalize t.propMom 7 H.loops = p7
  generalize t.propMom 6 H.loops = p6
  generalize t.kin.projectorP = P
  simp only [lcTr6, lcTr4, lcDot_lcNeg_left, lcDot_lcNeg_right, Complex.ofReal_neg]
  simp only [lcDot_comm P k, lcDot_comm p7 k, lcDot_comm p8 k, lcDot_comm p7 P, lcDot_comm p8 P, lcDot_comm p8 p7]
  ring

/-- **[R.15a.3.p3.h5zz18]** [R.15a.3.p3.h5zz18] on the antiquark graph `vertexLeftQ true f`: the
flat matrices of the reversed chain `[1, 11, 8, 6, 3]`, slice `E[1..7]`. -/
noncomputable def antiVertexLeftS2 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) : ℂ :=
  c * ((-ab.1) * Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
      ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
    ab.2 * Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
      ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))))

/-- **[R.15a.3.p3.h5zz26]** [R.15a.3.p3.h5zz26] as the shape `vertexLeftS2Form`. -/
theorem vertexLeftS2_eq_form (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    vertexLeftS2 f t H η d c k ab =
      vertexLeftS2Form (t.kin.charge f) d c (Model.SM.feynmanDenom true (GE.sqD t H 5) η)
        (Model.SM.feynmanDenom true (GE.sqD t H 2) η) H.lsq
        (GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2) k t.kin.projectorP (t.propMom 5 H.loops)
        (t.propMom 7 H.loops) (t.propMom 2 H.loops) ab := by
  rw [vertexLeftS2_eq f t H hx η d c k ab hins hres h5 h7]
  rfl

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **[R.15a.3.p3.h5zz26] Lean `ζ = +1`, `T₀T₁V`**: the antiquark `T₀T₁V` scalar
([R.15a.3.p3.h5zz18] on `vertexLeftQ true f`, by the antiquark [R.15a.3.p3.h5zt], [R.15a.3.p3.h5zu])
is the vertexLeft shape at `(p₅, p₇, p₂) = (−p₈, p₇, −p₆)`, `(D5, D2) = (den 8, den 6)`,
`L = ltCoeff 4 · (−ltCoeff 6)`, with no sign (traces reversed). -/
theorem antiVertexLeftS2_eq_form (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    antiVertexLeftS2 f t H η d c k ab =
      vertexLeftS2Form (t.kin.charge f) d c (Model.SM.feynmanDenom true (GE.sqD t H 8) η)
        (Model.SM.feynmanDenom true (GE.sqD t H 6) η) H.lsq
        (GE.ltCoeff t H.dir 4 * -GE.ltCoeff t H.dir 6) k t.kin.projectorP
        (GE.lcNeg (t.propMom 8 H.loops)) (t.propMom 7 H.loops) (GE.lcNeg (t.propMom 6 H.loops)) ab := by
  obtain ⟨hP, hM⟩ := FourD.nP_nM_eq_cvec
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  have h4 := fun a b c e => (trace_gamma_four_six a b c e a a).1
  have h6 := fun a b c e f g => (trace_gamma_four_six a b c e f g).2
  rw [antiVertexLeftS2, antiVertexLeft_hard_T0T1V f t H hx η d c k hins hres h8 h7,
    antiVertexLeft_hard_T0T1V_momenta f t H hx η d c k hins hres h8 h7]
  simp only [hP, hM, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, h4, h6, trace_gamma_eight, smul_eq_mul]
  rw [vertexLeftS2Form]
  generalize t.propMom 8 H.loops = p8
  generalize t.propMom 7 H.loops = p7
  generalize t.propMom 6 H.loops = p6
  generalize t.kin.projectorP = P
  generalize wilsonDir = n
  simp only [lcTr8, lcTr6, lcTr4, lcDot_lcNeg_left, lcDot_lcNeg_right, Complex.ofReal_neg]
  simp only [lcDot_comm P k, lcDot_comm p6 k, lcDot_comm p7 k, lcDot_comm p8 k, lcDot_comm n k, lcDot_comm (⟨1, 0, 0⟩ : LC) k, lcDot_comm (⟨0, √2, 0⟩ : LC) k, lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) k, lcDot_comm p6 P, lcDot_comm p7 P, lcDot_comm p8 P, lcDot_comm n P, lcDot_comm (⟨1, 0, 0⟩ : LC) P, lcDot_comm (⟨0, √2, 0⟩ : LC) P, lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) P, lcDot_comm p7 p6, lcDot_comm p8 p6, lcDot_comm n p6, lcDot_comm (⟨1, 0, 0⟩ : LC) p6, lcDot_comm (⟨0, √2, 0⟩ : LC) p6, lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) p6, lcDot_comm p8 p7, lcDot_comm n p7, lcDot_comm (⟨1, 0, 0⟩ : LC) p7, lcDot_comm (⟨0, √2, 0⟩ : LC) p7, lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) p7, lcDot_comm n p8, lcDot_comm (⟨1, 0, 0⟩ : LC) p8, lcDot_comm (⟨0, √2, 0⟩ : LC) p8, lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) p8, lcDot_comm (⟨1, 0, 0⟩ : LC) n, lcDot_comm (⟨0, √2, 0⟩ : LC) n, lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) n, lcDot_comm (⟨0, √2, 0⟩ : LC) (⟨1, 0, 0⟩ : LC), lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) (⟨1, 0, 0⟩ : LC), lcDot_comm (⟨(√2)⁻¹, 0, 0⟩ : LC) (⟨0, √2, 0⟩ : LC)]
  ring

/-- **[R.15a.3.p3.h5zz19]** [R.15a.3.p3.h5zz19] on the antiquark graph `vertexLeftQ true f`
([R.15a.3.p3.h5zz14], [R.15a.3.p3.h5zz16] antiquark forms): `F − G` is
`Σσ colour · target · (S₁ − S₂/2) · γ⁺[σ 0, σ 1]` with `antiVertexLeftS1`, `antiVertexLeftS2`. -/
theorem antiVertexLeft_preIntegrandD_sub (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c₁ c₂ : ℂ)
    (k₁ k₂ : LC) (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins₂ : ∀ h, t₂.ins h = 1) (hres₂ : ∀ e, t₂.res e = none)
    (h8₁ : GE.ltCoeff t₁.factorTerm H.dir 8 = 0) (h7₁ : GE.ltCoeff t₁.factorTerm H.dir 7 = 0)
    (h8₂ : GE.ltCoeff t₂.factorTerm H.dir 8 = 0) (h7₂ : GE.ltCoeff t₂.factorTerm H.dir 7 = 0)
    (hg₁ : GE.gluonTermsD t₁.factorTerm H η 4 = [(c₁, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₁.factorTerm H 4 k₁)))])
    (hg₂ : GE.gluonTermsD t₂.factorTerm H η 4 = [(c₂, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k₂)))]) :
    GE.preIntegrandD t₁ H η d - GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            ((antiVertexLeftS1 f t₁.factorTerm H η d c₁ k₁ (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) -
                antiVertexLeftS2 f t₂.factorTerm H η d c₂ k₂
                  (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) / 2) *
              DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
                (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
                (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) := by
  rw [antiVertexLeft_preIntegrandD_T1V_scalar f hb hpdf h₀ h₁ h₂ H η d c₁ k₁ hins₁ hres₁ h8₁ h7₁ hg₁,
    antiVertexLeft_preIntegrandD_T0T1V_scalar f hb hpdf h₀ h₁ h₂ H hx η d c₂ k₂ hins₁ hres₁ hins₂ hres₂ h8₂ h7₂ hg₂,
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  simp only [antiVertexLeftS1, antiVertexLeftS2, Matrix.smul_apply, smul_eq_mul, hD]
  ring

end DISFact
