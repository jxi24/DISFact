import DISFact.Assembly.UVCancelVertexLeftScalar

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: `S₂` in dot products (B62, A4)

The eight-gamma trace of the `4 × 4` model, the light-cone pair `FourD.nP`, `FourD.nM` as slot vectors
of light-cone vectors, and the `T₀T₁V` scalar [R.15a.3.p3.h5zz18] as a polynomial in light-cone dot
products (both photon modes, including the `l_reg²` part).
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz24] Eight-gamma trace by expansion along the first vector** (assembly step A4,
for the momenta photon mode of [R.15a.3.p3.h5zu]): `tr(a̸ b̸ c̸ e̸ f̸ g̸ h̸ i̸) = Σ ± a·x tr(six)` in any
Dirac trace model (as [R.15a.3.p3.h5zz11], seven anticommutations). -/
theorem DiracTraceRules.tr_eight_expand {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : Type*} [Ring A] [Algebra ℂ A] (D : DiracTraceRules d V A) (a b c e f g h i : V) :
    D.tr (D.γ a * D.γ b * D.γ c * D.γ e * D.γ f * D.γ g * D.γ h * D.γ i) =
      D.g a b * D.tr (D.γ c * D.γ e * D.γ f * D.γ g * D.γ h * D.γ i) -
        D.g a c * D.tr (D.γ b * D.γ e * D.γ f * D.γ g * D.γ h * D.γ i) +
        D.g a e * D.tr (D.γ b * D.γ c * D.γ f * D.γ g * D.γ h * D.γ i) -
        D.g a f * D.tr (D.γ b * D.γ c * D.γ e * D.γ g * D.γ h * D.γ i) +
        D.g a g * D.tr (D.γ b * D.γ c * D.γ e * D.γ f * D.γ h * D.γ i) -
        D.g a h * D.tr (D.γ b * D.γ c * D.γ e * D.γ f * D.γ g * D.γ i) +
        D.g a i * D.tr (D.γ b * D.γ c * D.γ e * D.γ f * D.γ g * D.γ h) := by
  have sw : ∀ x (X : A), D.γ a * (D.γ x * X) = (2 * D.g a x) • X - D.γ x * (D.γ a * X) := by
    intro x X
    rw [← mul_assoc, D.slash_mul_slash, sub_mul, mul_assoc, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have sw1 : D.γ a * D.γ i = (2 * D.g a i) • (1 : A) - D.γ i * D.γ a := by
    rw [D.slash_mul_slash, Algebra.algebraMap_eq_smul_one]
  have key : D.γ a * (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * (D.γ h * D.γ i)))))) =
      (2 * D.g a b) • (D.γ c * (D.γ e * (D.γ f * (D.γ g * (D.γ h * D.γ i))))) -
        (2 * D.g a c) • (D.γ b * (D.γ e * (D.γ f * (D.γ g * (D.γ h * D.γ i))))) +
        (2 * D.g a e) • (D.γ b * (D.γ c * (D.γ f * (D.γ g * (D.γ h * D.γ i))))) -
        (2 * D.g a f) • (D.γ b * (D.γ c * (D.γ e * (D.γ g * (D.γ h * D.γ i))))) +
        (2 * D.g a g) • (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ h * D.γ i))))) -
        (2 * D.g a h) • (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * D.γ i))))) +
        (2 * D.g a i) • (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * D.γ h))))) -
        D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * (D.γ h * (D.γ i * D.γ a)))))) := by
    rw [sw b, sw c, sw e, sw f, sw g, sw h, sw1]
    simp only [mul_sub, mul_smul_comm, mul_one]
    abel
  have hcyc : D.tr (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * (D.γ h * (D.γ i * D.γ a))))))) =
      D.tr (D.γ a * (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * (D.γ h * D.γ i))))))) := by
    rw [D.tr_mul_comm (D.γ a)]
    simp only [mul_assoc]
  have ht := congrArg D.tr key
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hcyc] at ht
  simp only [mul_assoc]
  linear_combination ht / 2

/-- **[R.15a.3.p3.h5zz24]** The eight-gamma trace polynomial: expansion along `a` into six-gamma
traces [R.15a.3.p3.h5zz22]. -/
noncomputable def lcTr8 (a b c e f g h i : LC) : ℂ :=
  (LC.dot a b : ℂ) * lcTr6 c e f g h i - (LC.dot a c : ℂ) * lcTr6 b e f g h i +
    (LC.dot a e : ℂ) * lcTr6 b c f g h i - (LC.dot a f : ℂ) * lcTr6 b c e g h i +
    (LC.dot a g : ℂ) * lcTr6 b c e f h i - (LC.dot a h : ℂ) * lcTr6 b c e f g i +
    (LC.dot a i : ℂ) * lcTr6 b c e f g h

/-- **[R.15a.3.p3.h5zz24] Eight-gamma trace of the `4 × 4` model** in light-cone dot products. -/
theorem trace_gamma_eight (a b c e f g h i : LC) :
    Matrix.trace (DiracModel4.γ (GE.cvec a) * DiracModel4.γ (GE.cvec b) *
        DiracModel4.γ (GE.cvec c) * DiracModel4.γ (GE.cvec e) * DiracModel4.γ (GE.cvec f) *
        DiracModel4.γ (GE.cvec g) * DiracModel4.γ (GE.cvec h) * DiracModel4.γ (GE.cvec i)) =
      lcTr8 a b c e f g h i := by
  have h6 := fun a b c e f g => (trace_gamma_four_six a b c e f g).2
  have ht := DiracTraceRules.tr_eight_expand GE.D4 (GE.cvec a) (GE.cvec b) (GE.cvec c)
    (GE.cvec e) (GE.cvec f) (GE.cvec g) (GE.cvec h) (GE.cvec i)
  simp only [GE.D4, DiracModelD.rules, Matrix.traceLinearMap_apply, GE.g_cvec, h6] at ht
  rw [ht, lcTr8]

/-- **[R.15a.3.p3.h5zz25] The light-cone pair as slot vectors** ([N.D10.aux]): `FourD.nP` is the slot
vector of `(0, √2, 0)` and `FourD.nM` that of `(1/√2, 0, 0)`, so the `l_reg²` words of
[R.15a.3.p3.h5zt]/[R.15a.3.p3.h5zu] are evaluated by the light-cone trace polynomials. -/
theorem FourD.nP_nM_eq_cvec :
    FourD.nP = GE.cvec ⟨0, √2, 0⟩ ∧ FourD.nM = GE.cvec ⟨(√2)⁻¹, 0, 0⟩ := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  have h2' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast h2
  constructor <;> funext μ <;> fin_cases μ <;>
    simp [FourD.nP, FourD.nM, GE.cvec, LC.toMink, DiracModel4.η] <;> push_cast <;>
    field_simp <;> norm_num [h2, h2']

/-- **[R.15a.3.p3.h5zz26] The coupling product of `T₀T₁V`** ([R.15a.3.p3.h5zt]):
`C = (i e_f)(i g)(i/den p₅)(i e_f)(i/den p₂)(i g)` with `g = 4π` (the scalar of the leading words). -/
noncomputable def vertexLeftC2 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) : ℂ :=
  Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η) * (Complex.I * (t.kin.charge f : ℂ)) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))

/-- **[R.15a.3.p3.h5zz26] The `T₀T₁V` scalar in dot products** (assembly step A4, `T₀T₁V` side):
[R.15a.3.p3.h5zz18] with [R.15a.3.p3.h5zt], [R.15a.3.p3.h5zu] and the traces evaluated by
[R.15a.3.p3.h5zz22], [R.15a.3.p3.h5zz24], [R.15a.3.p3.h5zz25] (`n̄ = (1, 0, 0)`, `n = wilsonDir`); the
`l_reg²` part carries `H.lsq · C · ltCoeff 4 · ltCoeff 2 / (d − 2)`. -/
theorem vertexLeftS2_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    vertexLeftS2 f t H η d c k ab =
      c * ((-ab.1) * ((1 / 2 : ℂ) * (vertexLeftC2 f t H η * (2 * lcTr6 (t.propMom 5 H.loops) (t.propMom 7 H.loops) k (t.propMom 2 H.loops) wilsonDir ⟨1, 0, 0⟩ -
            2 * lcTr6 k (t.propMom 7 H.loops) (t.propMom 5 H.loops) (t.propMom 2 H.loops) wilsonDir ⟨1, 0, 0⟩ + (2 - d) * lcTr6 (t.propMom 7 H.loops) k (t.propMom 5 H.loops) (t.propMom 2 H.loops) wilsonDir ⟨1, 0, 0⟩) +
          (H.lsq : ℂ) * (vertexLeftC2 f t H η * (GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2 / (d - 2))) * (2 * (d - 2) * lcTr4 (t.propMom 5 H.loops) (t.propMom 7 H.loops) wilsonDir ⟨1, 0, 0⟩ +
            (d - 2) * (d - 4) * lcTr4 (t.propMom 7 H.loops) (t.propMom 5 H.loops) wilsonDir ⟨1, 0, 0⟩ - 2 * lcTr6 (t.propMom 5 H.loops) (t.propMom 7 H.loops) ⟨0, √2, 0⟩ ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ +
            2 * lcTr6 ⟨0, √2, 0⟩ (t.propMom 7 H.loops) (t.propMom 5 H.loops) ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ + (d - 2) * lcTr6 (t.propMom 7 H.loops) ⟨0, √2, 0⟩ (t.propMom 5 H.loops) ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ -
            2 * lcTr6 (t.propMom 5 H.loops) (t.propMom 7 H.loops) ⟨(√2)⁻¹, 0, 0⟩ ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩ + 2 * lcTr6 ⟨(√2)⁻¹, 0, 0⟩ (t.propMom 7 H.loops) (t.propMom 5 H.loops) ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩ +
            (d - 2) * lcTr6 (t.propMom 7 H.loops) ⟨(√2)⁻¹, 0, 0⟩ (t.propMom 5 H.loops) ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩))) +
        ab.2 * ((1 / 2 : ℂ) * (vertexLeftC2 f t H η * lcTr8 t.kin.projectorP (t.propMom 7 H.loops) k (t.propMom 5 H.loops) t.kin.projectorP (t.propMom 2 H.loops) wilsonDir ⟨1, 0, 0⟩ +
          (H.lsq : ℂ) * (vertexLeftC2 f t H η * (GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2 / (d - 2))) * (2 * lcTr6 t.kin.projectorP (t.propMom 7 H.loops) t.kin.projectorP (t.propMom 5 H.loops) wilsonDir ⟨1, 0, 0⟩ +
            (d - 2) * lcTr6 t.kin.projectorP (t.propMom 7 H.loops) (t.propMom 5 H.loops) t.kin.projectorP wilsonDir ⟨1, 0, 0⟩ - lcTr8 t.kin.projectorP (t.propMom 7 H.loops) ⟨0, √2, 0⟩ (t.propMom 5 H.loops) t.kin.projectorP ⟨(√2)⁻¹, 0, 0⟩ wilsonDir ⟨1, 0, 0⟩ -
            lcTr8 t.kin.projectorP (t.propMom 7 H.loops) ⟨(√2)⁻¹, 0, 0⟩ (t.propMom 5 H.loops) t.kin.projectorP ⟨0, √2, 0⟩ wilsonDir ⟨1, 0, 0⟩)))) := by
  obtain ⟨hP, hM⟩ := FourD.nP_nM_eq_cvec
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  have h4 := fun a b c e => (trace_gamma_four_six a b c e a a).1
  have h6 := fun a b c e f g => (trace_gamma_four_six a b c e f g).2
  rw [vertexLeftS2, vertexLeft_hard_T0T1V f t H hx η d c k hins hres h5 h7,
    vertexLeft_hard_T0T1V_momenta f t H hx η d c k hins hres h5 h7]
  simp only [hP, hM, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, h4, h6, trace_gamma_eight, smul_eq_mul]
  rw [vertexLeftC2]
  ring

/-- **[R.15a.3.p3.h5zz28] Line momenta are affine in the loop minus components** (assembly step A5
prep): shifting the minus components of the loop momenta by `δ` leaves a line's plus and transverse
components unchanged and shifts its minus component by `Σ_j c_j Σ_k (lsub h)_{jk}⁻ δ_k` (the line
substitution [GE.10b] scales each component separately, [GE.10a]). -/
theorem GE.Term.propMom_shift_minus {Γ : CutGraph nf} (t : GE.Term Γ) (h : Fin Γ.g.nH)
    (L : GE.FullLoop Γ) (δ : Fin Γ.g.loops → ℝ) :
    t.propMom h (fun j => ⟨(L j).plus, (L j).minus + δ j, (L j).perp⟩) =
      ⟨(t.propMom h L).plus, (t.propMom h L).minus +
        ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ k, (t.lsub h j k).minus * δ k,
        (t.propMom h L).perp⟩ := by
  simp only [GE.Term.propMom, GE.lineMomentum, GE.MomSub.apply, GE.CompScale.apply, GE.zlin,
    GE.lcAdd, GE.lcZsmul, mul_add, Finset.sum_add_distrib]
  ring_nf

/-- **[R.15a.3.p3.h5zz28]** The squared physical momentum of a line under the shift of
[R.15a.3.p3.h5zz28]: `p'·p' = p·p + 2 p⁺ Δ`, affine in the shift. -/
theorem GE.Term.dot_propMom_shift_minus {Γ : CutGraph nf} (t : GE.Term Γ) (h : Fin Γ.g.nH)
    (L : GE.FullLoop Γ) (δ : Fin Γ.g.loops → ℝ) :
    LC.dot (t.propMom h (fun j => ⟨(L j).plus, (L j).minus + δ j, (L j).perp⟩))
        (t.propMom h (fun j => ⟨(L j).plus, (L j).minus + δ j, (L j).perp⟩)) =
      LC.dot (t.propMom h L) (t.propMom h L) + 2 * (t.propMom h L).plus *
        ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ k, (t.lsub h j k).minus * δ k := by
  rw [GE.Term.propMom_shift_minus, LC.dot, LC.dot]
  ring

end DISFact
