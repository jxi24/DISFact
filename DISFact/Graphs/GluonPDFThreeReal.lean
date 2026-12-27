import DISFact.Graphs.GluonPDFVirtual

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Filter Topology Model.SM

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (g : ℝ)

/-- **[G.38]** Real three-gluon attachment for an external transverse
component. The contact with external (0,1) supplies minus the radiated
plus component. The ordinary cut metric supplies the second minus.
Slots 0, 1 and 2 at the cubic vertex are the cut, linear operator and
target. The derivative phase and scalar propagator are separate. -/
noncomputable def realThreeVertex (a b c d : Adj) (n j e : V)
    (p : Fin 3 → V) (kt : ℂ) : ℂ :=
  (g : ℂ) * SU3.su3.structConst a b c *
    (B n (p 1) * ggg B g 1 ![c,a,d] ![n,j,e] p -
      kt * ggg B g 1 ![c,a,d] ![n,n,e] p)

/-- **[G.38]** For transverse external polarization the linear endpoint's
transverse momentum drops out. Only plus components survive. -/
theorem realThreeVertex_reduce (a b c d : Adj) (n j e : V) (p : Fin 3 → V) (kt : ℂ)
    (nj : B n j = 0) (nn : B n n = 0) (ne : B n e = 0) :
    realThreeVertex B g a b c d n j e p kt =
      SU3.su3.structConst b a c * SU3.su3.structConst d a c *
        (-(g : ℂ)^2 * B n (p 1) * B j e * (B n (p 1) - B n (p 2))) := by
  simp [realThreeVertex, ggg, V_36, GC_10, VVV1, nj, nn, ne]
  rw [SU3.su3.structConst_cyclic c a d, SU3.su3.structConst_swap b a c,
    SU3.su3.structConst_swap d a c]
  ring

/-- **[G.38]** Exact real three-gluon color contraction with both
external color indices open. -/
theorem realThreeVertex_sum (b d : Adj) (n j e : V) (p : Fin 3 → V) (kt : ℂ)
    (nj : B n j = 0) (nn : B n n = 0) (ne : B n e = 0) :
    (∑ a, ∑ c, realThreeVertex B g a b c d n j e p kt) =
      (if b = d then (3 : ℂ) else 0) *
        (-(g : ℂ)^2 * B n (p 1) * B j e * (B n (p 1) - B n (p 2))) := by
  rw [← SU3.casimir_adjoint]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    realThreeVertex_reduce B g a b c d n j e p kt nj nn ne

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Remaining uncut metric propagator and linear derivative
on the same side. The scalar ∓i from each gives −1 on either side.
The input factor includes the reduced vertex and external weights. -/
noncomputable def realThreeKernel (t : Term Γ) (i : Fin Γ.g.nH)
    (factor : HardSplit Γ → ℂ → ℂ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  -(factor H d) / feynmanDenom (Γ.side (Γ.g.vtx i)) (sqD t H i) η

/-- **[G.38]** After fixing plus momentum, a radial-constant numerator
over the one uncut gluon denominator has degree −2. -/
theorem realThree_zero (t : Term Γ) (i : Fin Γ.g.nH)
    (factor : HardSplit Γ → ℂ → ℂ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (w h : Fin Γ.g.nH) (z : ℝ) (ε : ℂ)
    (hi : t.lsub i = MomSub.id Γ) (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ k, (L k).minus = 0 ∧ (L k).perp = 0) (hm : (t.propMom h L).minus = 0)
    (fixed : ∀ lp m ρ d, factor (hardPoint L c lp (ρ^2 * m) ρ) d =
      factor (hardPoint L c lp m 1) d) :
    pdfReal radialDimReg t L c w h (realThreeKernel t i factor) z ε = 0 := by
  apply pdfReal_eq_zero_of_radial
  intro slope lp p0 pp _ _ hs
  apply pdfReal_single_power _ _ _ _ _ _ _ _ hs hm
  let m := slope h / (2 * pp)
  let F := fun ρ η => realThreeKernel t i factor (hardPoint L c lp (ρ^2 * m) ρ) η (4 - 2 * ε)
  refine ⟨F, -2, ?_, ?_⟩
  · intro ρ hρ
    refine Eventually.of_forall fun η => ?_
    unfold F realThreeKernel
    rw [fixed, pdfSqD_scale t L c i lp m ρ hi hq hL, feynmanDenom_ray hρ.ne']
    simp only [one_pow, one_mul, div_eq_mul_inv, mul_inv, zpow_neg, zpow_two]
    ring
  · intro ρ _
    simpa only [F, m, sub_self] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ)))

/-- **[G.38]** Apply the real radial reduction to the generated color
sum. The two relevant vertex plus components can vary with loop plus.
There is no restriction on the transverse momentum function. -/
theorem realThreeVertex_integral (t : Term Γ) (i : Fin Γ.g.nH) (b d : Adj)
    (n j e : V) (p : HardSplit Γ → Fin 3 → V) (kt : HardSplit Γ → ℂ)
    (weight : ℂ → ℂ) (nj : B n j = 0) (nn : B n n = 0) (ne : B n e = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w h : Fin Γ.g.nH) (z : ℝ) (ε : ℂ)
    (hi : t.lsub i = MomSub.id Γ) (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ k, (L k).minus = 0 ∧ (L k).perp = 0) (hm : (t.propMom h L).minus = 0)
    (plus : ∀ lp m ρ (k : Fin 3), B n (p (hardPoint L c lp (ρ^2 * m) ρ) k) =
      B n (p (hardPoint L c lp m 1) k)) :
    pdfReal radialDimReg t L c w h (realThreeKernel t i (fun H D =>
      weight D * ∑ a, ∑ u, realThreeVertex B g a b u d n j e (p H) (kt H))) z ε = 0 := by
  apply realThree_zero t i _ L c w h z ε hi hq hL hm
  intro lp m ρ D
  rw [realThreeVertex_sum B g b d n j e _ _ nj nn ne,
    realThreeVertex_sum B g b d n j e _ _ nj nn ne, plus, plus]

end DISFact.GluonPDF
