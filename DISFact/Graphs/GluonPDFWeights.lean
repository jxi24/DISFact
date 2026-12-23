import DISFact.Graphs.GluonPDFPhase

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Sum one production gluon line. The shared metric has
already been contracted in z. Retain the remaining tensor ends until
their scalar coefficients have been evaluated. -/
noncomputable def metricLine (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (other : GEnd → GEnd → ℂ) (z : ℂ) : ℂ :=
  ((gluonTermsD t H η h).map fun (w, a, b) => w * match a, b with
    | .label, .label => z
    | _, _ => other a b).sum

/-- **[G.38]** A same-side ordinary line at ξ = 1 retains the metric
term with its regulated scalar coefficient. -/
theorem metricLine_same (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (other : GEnd → GEnd → ℂ) (z : ℂ)
    (side : Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)))
    (gauge : t.kin.gaugeParam = 1) (l : t.gnum h = .feynman)
    (r : t.gnum (Γ.g.pair h) = .feynman) :
    metricLine t H η h other z =
      Chain.sideConj (Γ.side (Γ.g.vtx h)) (-Complex.I) /
        Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD t H h) η * z := by
  have uncut : Canon.isCut Γ h = false := by simp [Canon.isCut, side]
  simp [metricLine, gluonTermsD, uncut, l, r, gauge]

/-- **[G.38]** Both virtual contact lines give the two-denominator
kernel on the amplitude and its conjugate. No pole is cancelled. -/
theorem VirtualThree.line_weights (r : VirtualThree Γ) (t : Term Γ)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) (f : ℂ → ℂ)
    (outer inner : GEnd → GEnd → ℂ) (gauge : t.kin.gaugeParam = 1)
    (ordinary : ∀ h, t.gnum h = .feynman) :
    metricLine t H η r.s.b outer (metricLine t H η r.s.c inner (f d)) =
      twoGluonExchange t r.s.b r.s.c f H η d := by
  have vb : Γ.g.vtx r.s.b = r.v := by
    have mem : r.s.b ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
    change r.s.b ∈ Γ.g.halfEdgesAt r.v at mem
    simpa [FGraph.halfEdgesAt] using mem
  have sb : Γ.side (Γ.g.vtx r.s.b) = Γ.side (Γ.g.vtx (Γ.g.pair r.s.b)) := by
    rw [vb, r.first, r.same]
  have sc : Γ.side (Γ.g.vtx r.s.c) = Γ.side (Γ.g.vtx (Γ.g.pair r.s.c)) := by
    rw [r.s.free.1, r.second, r.same]
  rw [metricLine_same t H η r.s.b outer _ sb gauge (ordinary _) (ordinary _),
    metricLine_same t H η r.s.c inner _ sc gauge (ordinary _) (ordinary _)]
  unfold twoGluonExchange
  rw [vb, r.s.free.1]
  have phase : Chain.sideConj (Γ.side r.v) (-Complex.I) ^ 2 = -1 := by
    cases Γ.side r.v <;> simp [Chain.sideConj, Complex.I_sq]
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (f d *
    (Model.SM.feynmanDenom (Γ.side r.v) (sqD t H r.s.b) η)⁻¹ *
    (Model.SM.feynmanDenom (Γ.side r.v) (sqD t H r.s.c) η)⁻¹) * phase

/-- **[G.38]** For one exposed transverse index the longitudinal
terms of the shared metric cancel those of the target density.
The remaining color delta and spin average are those of G.37.E15. -/
theorem density_component (d : ℂ) (a b : Model.SM.Adj)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (fallback : GEnd → ℂ) :
    contractTerms (densityVectors fallback F) F (gluonDensity d a b) =
      if a = b then (8 * (d - 2))⁻¹ * F 0 1 0 1 else 0 := by
  have proj : targetTransverse F = F 0 1 0 1 := by
    unfold targetTransverse unmarkedCut
    ring
  rw [density_contract d a b F (densityVectors fallback F) (by
    simp [densityVectors, densityPlus_end, wilsonDir, momentum]) (by
    simp [densityVectors, densityPlus_end, wilsonDir, momentum]), proj]

/-- **[G.38]** Apply the target projection before the constrained
assignment sum. Only the transverse component must match the physical
vertex. The other components need no collinear approximation. -/
theorem RealThreePorts.density_factor (r : RealThreePorts Γ) (t : Term Γ)
    (g : ℝ) (j e : LC) (H : HardSplit Γ) (d : ℂ)
    (F : (Fin Γ.g.nH → Model.SM.Adj) → ℂ → ℂ → ℂ → ℂ → ℂ)
    (fallback : GEnd → ℂ)
    (transverse : ∀ σ ∈ adjointAssignments Γ, F σ 0 1 0 1 =
      r.vertex g σ j e (r.momenta t H)) :
    graphWeight Γ * (∑ σ ∈ adjointAssignments Γ,
      contractTerms (densityVectors fallback (F σ)) (F σ)
        (gluonDensity d (σ r.s.b) (σ r.ext))) = r.factor t g j e H d := by
  unfold factor
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  refine Finset.sum_congr rfl fun σ hs => ?_
  rw [density_component, transverse σ hs]

/-- **[G.38]** Insert the two production lines directly into the
regulated virtual integral. The weight may depend on dimension. -/
theorem VirtualThree.weighted_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : VirtualThree Γ) (t : Term Γ) (B : LinearMap.BilinForm ℂ V)
    (g : ℝ) (a b : Model.SM.Adj) (n j e : V) (p : HardSplit Γ → Fin 3 → V)
    (weight : ℂ → ℂ) (P : ℂ)
    (nj : B n j = 0) (jn : B j n = 0) (ne : B n e = 0)
    (flow : ∀ H, B n (p H 0) + B n (p H 1) + B n (p H 2) = 0)
    (external : ∀ H, B n (p H 2) = P)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (hi : t.lsub r.s.b = MomSub.id Γ) (hj : t.lsub r.s.c = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ k, (L k).minus = 0 ∧ (L k).perp = 0)
    (outer inner : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (ordinary : ∀ h, t.gnum h = .feynman) :
    virtualLoop radialDimReg t L c (fun H η d =>
      metricLine t H η r.s.b (outer H η d) (metricLine t H η r.s.c (inner H η d)
        (weight d * Chain.sideConj (Γ.side r.v)
          (∑ i, ∑ k, threeContact B g a i k b n j e (p H))))) ε = 0 := by
  have eq := threeLoop_zero t r B g a b n j e p weight P nj jn ne flow external
    L c ε hi hj hq hL
  refine Eq.trans (congrArg (fun f => virtualLoop radialDimReg t L c f ε) ?_) eq
  funext H η d
  exact r.line_weights t H η d (fun D => weight D * Chain.sideConj (Γ.side r.v)
    (∑ i, ∑ k, threeContact B g a i k b n j e (p H))) _ _ gauge ordinary

/-- **[G.38]** Feed the projected target sum and ordinary internal
line into pdfReal, which supplies the cut Jacobian and hard measure. -/
theorem RealThreePorts.weighted_zero (r : RealThreePorts Γ) (t : Term Γ)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (z : ℝ) (ε : ℂ) (gauge : t.kin.gaugeParam = 1)
    (left : t.gnum r.i = .feynman) (right : t.gnum (Γ.g.pair r.i) = .feynman)
    (F : HardSplit Γ → (Fin Γ.g.nH → Model.SM.Adj) → ℂ → ℂ → ℂ → ℂ → ℂ)
    (fallback : GEnd → ℂ) (other : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (transverse : ∀ H, ∀ σ ∈ adjointAssignments Γ, F H σ 0 1 0 1 =
      r.vertex g σ j e (r.momenta t H)) :
    let h := if Γ.side r.v then r.s.c else Γ.g.pair r.s.c
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    pdfReal radialDimReg t L c w h (fun H η d =>
      metricLine t H η r.i (other H η d) (Chain.sideConj (Γ.side (Γ.g.vtx r.i)) (-Complex.I) *
        (graphWeight Γ * ∑ σ ∈ adjointAssignments Γ,
          contractTerms (densityVectors fallback (F H σ)) (F H σ)
            (gluonDensity d (σ r.s.b) (σ r.ext))))) z ε = 0 := by
  intro h w
  have eq := r.integral_zero t g j e hj he L c hv hl hq l k pin z ε
  refine Eq.trans (congrArg (fun f => pdfReal radialDimReg t L c w h f z ε) ?_) eq
  funext H η d
  rw [r.density_factor t g j e H d (F H) fallback (transverse H)]
  exact r.line_weight t g j e H η d (other H η d) gauge left right

end DISFact.GluonPDF
