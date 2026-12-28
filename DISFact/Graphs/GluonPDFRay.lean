import DISFact.Graphs.GluonPDFWeights

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM Filter Topology MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The metric contraction of a transverse contact with
the cubic vertex depends only on the three Wilson projections. No
momentum-conservation substitution is needed for this comparison. -/
theorem threeContact_congr {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (g : ℝ) (a b c d : Adj) (n j e : V)
    (p q : Fin 3 → V) (nj : B n j = 0) (jn : B j n = 0) (ne : B n e = 0)
    (fixed : ∀ i, B n (p i) = B n (q i)) :
    threeContact B g a b c d n j e p = threeContact B g a b c d n j e q := by
  simp [threeContact, ggg, V_36, VVV1, nj, jn, ne, fixed]

namespace VirtualThree

variable (r : VirtualThree Γ)

/-- **[G.38]** Outgoing momenta in the order established by VirtualThree.rule. -/
noncomputable def routed (t : Term Γ) (H : HardSplit Γ) (i : Fin 3) : Fin 4 → ℂ :=
  cvec (t.vertexMom (![Γ.g.pair r.s.b, Γ.g.pair r.s.c, r.ext] i) H.loops)

/-- **[G.38]** Keep the constrained adjoint assignments through the
virtual contraction. The remaining external weight can depend on the
labels and the continued dimension. -/
noncomputable def labelled (t : Term Γ) (g : ℝ) (j e : LC)
    (weight : (Fin Γ.g.nH → Adj) → ℂ → ℂ) (H : HardSplit Γ) (D : ℂ) : ℂ :=
  graphWeight Γ * ∑ σ ∈ adjointAssignments Γ, weight σ D *
    Chain.sideConj (Γ.side r.v)
      (threeContact DiracModel4.g g (σ r.s.a) (σ r.s.b) (σ r.s.c) (σ r.ext)
        (cvec wilsonDir) (cvec j) (cvec e) (r.routed t H))

/-- **[G.38]** The contact and cubic ends use the same colors on both
uncut lines, before summing against any external density. -/
theorem paired_colors (σ : Fin Γ.g.nH → Adj) (hs : σ ∈ adjointAssignments Γ) :
    ![σ (Γ.g.pair r.s.b), σ (Γ.g.pair r.s.c), σ r.ext] =
      ![σ r.s.b, σ r.s.c, σ r.ext] := by
  classical
  obtain ⟨pair, _⟩ := (Finset.mem_filter.mp hs).2
  rw [pair, pair]

/-- **[G.38]** The routed virtual numerator is invariant under radial
rescaling, including every term of the constrained color sum. -/
theorem labelled_fixed (t : Term Γ) (g : ℝ) (j e : LC)
    (weight : (Fin Γ.g.nH → Adj) → ℂ → ℂ)
    (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ u, (L u).minus = 0 ∧ (L u).perp = 0)
    (lp m ρ : ℝ) :
    r.labelled t g j e weight (hardPoint L c lp (ρ^2*m) ρ) =
      r.labelled t g j e weight (hardPoint L c lp m 1) := by
  have nj : DiracModel4.g (cvec wilsonDir) (cvec j) = 0 := by
    simp [RealThreePorts.wilson_plus, hj]
  have jn : DiracModel4.g (cvec j) (cvec wilsonDir) = 0 := by
    rw [g_cvec]
    simp [wilsonDir, LC.dot, hj]
  have ne : DiracModel4.g (cvec wilsonDir) (cvec e) = 0 := by
    simp [RealThreePorts.wilson_plus, he]
  have fixed (i : Fin 3) :
      DiracModel4.g (cvec wilsonDir) (r.routed t (hardPoint L c lp (ρ^2*m) ρ) i) =
      DiracModel4.g (cvec wilsonDir) (r.routed t (hardPoint L c lp m 1) i) := by
    unfold routed
    rw [RealThreePorts.wilson_plus, RealThreePorts.wilson_plus,
      t.vertexMom_eq_propMom _ (hv _), t.vertexMom_eq_propMom _ (hv _),
      pdfPropMom_radial t L c _ lp _ ρ (hl _) hq hL,
      pdfPropMom_radial t L c _ lp m 1 (hl _) hq hL]
  funext D
  unfold labelled
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [threeContact_congr DiracModel4.g g (σ r.s.a) (σ r.s.b) (σ r.s.c) (σ r.ext)
    _ _ _ _ _ nj jn ne fixed]

/-- **[G.38]** The production line sums with routed momenta vanish
under virtualLoop at a pinned collinear point. The plus momentum of
the target need not be fixed away from the integration ray. -/
theorem labelled_zero (t : Term Γ) (g : ℝ) (j e : LC)
    (weight : (Fin Γ.g.nH → Adj) → ℂ → ℂ)
    (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (outer inner : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (ordinary : ∀ h, t.gnum h = .feynman) :
    virtualLoop radialDimReg t L c (fun H η D =>
      metricLine t H η r.s.b (outer H η D) (metricLine t H η r.s.c (inner H η D)
        (r.labelled t g j e weight H D))) ε = 0 := by
  have hL := pdfExternalPoint_collinear t.route t.kin.q hq l k L pin
  let num := fun (H : HardSplit Γ) (η : ℝ) (D : ℂ) =>
    twoGluonExchange t r.s.b r.s.c (r.labelled t g j e weight H) H η D
  refine Eq.trans (congrArg (fun f => virtualLoop radialDimReg t L c f ε) ?_)
    (show virtualLoop radialDimReg t L c num ε = 0 from ?_)
  · funext H η D
    exact r.line_weights t H η D (r.labelled t g j e weight H) _ _ gauge ordinary
  apply virtualLoop_eq_zero_of_radial
  intro slope lines bps B _ lp _
  apply pdfVirtual_single_power
  refine ⟨fun ρ lm η => num (hardPoint L c lp lm ρ) η (4 - 2 * ε), ?_, ?_⟩
  · intro ρ hρ lm η
    dsimp only [num]
    rw [r.labelled_fixed t g j e weight hj he L c hv hl hq hL lp lm ρ]
    exact twoGluon_scale t _ _ _ _ _ ρ η _ hρ.ne'
      (pdfSqD_scale t L c _ lp lm ρ (hl _) hq hL)
      (pdfSqD_scale t L c _ lp lm ρ (hl _) hq hL)
  · intro ρ _
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ)))

end VirtualThree
end DISFact.GluonPDF
