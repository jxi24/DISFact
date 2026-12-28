import DISFact.Graphs.GluonPDFRay

namespace DISFact.GluonPDF.RealThreePorts

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf} (r : RealThreePorts Γ)

/-- **[G.38]** Read the cubic rule through GE.E6c with the exposed
cut, internal and target polarizations assigned by half-edge label. -/
noncomputable def readVertex (t : Term Γ) (g : ℝ) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (x y z : Fin 4 → ℂ) : ℂ :=
  let u := Γ.g.vtx r.i
  let pol := fun h => if h = r.ext then z else if h = r.i then y else x
  (bosonRule DiracModel4.g g 1 (Γ.side u) (Γ.g.kind u)
    (cubicRead (Γ := Γ) u σ) (cubicRead (Γ := Γ) u pol)
    (cubicRead (Γ := Γ) u (fun h => cvec (t.vertexMom h H.loops)))).getD 0

/-- **[G.38]** Lookup supplies the correct simultaneous ordering of
polarizations, colors and routed outgoing momenta. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem readVertex_eq (ok : Γ.IsGluonPDF) (t : Term Γ) (g : ℝ) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (x y z : Fin 4 → ℂ) :
    r.readVertex t g H σ x y z =
      (if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) *
        ggg DiracModel4.g g 1 (fun i => σ (r.slot i)) ![x,y,z] (r.momenta t H) := by
  have sym (a b) : DiracModel4.g a b = DiracModel4.g b a := by
    simp [DiracModel4.g]
    ring
  have ci : Γ.g.pair r.s.c ≠ r.i := by
    intro eq
    apply r.internal
    rw [← eq]
    have cut := r.physical
    unfold CutGraph.IsCut
    rw [Γ.g.pair_invol]
    exact ⟨cut.2.1, cut.1, Ne.symm cut.2.2⟩
  have ce : Γ.g.pair r.s.c ≠ r.ext := by
    intro eq
    have h := r.target'
    rw [← eq, Γ.g.pair_invol] at h
    exact r.physical.1 h
  have ie : r.i ≠ r.ext := by
    intro eq
    have h := r.target'
    rw [← eq, r.linear] at h
    contradiction
  dsimp only [readVertex]
  rw [r.rule DiracModel4.g g sym ok]
  simp [cubicAt, ci, ce, ie, ggg, V_36, VVV1, slot, momenta]

/-- **[G.38]** Contract the two terms of the linear field strength at
the operator opposite the contact, with its derivative phase factored out. -/
noncomputable def derivative (t : Term Γ) (g : ℝ) (j : LC) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (x z : Fin 4 → ℂ) : ℂ :=
  let n := cvec wilsonDir
  let k := r.momenta t H 1
  DiracModel4.g n k * r.readVertex t g H σ x (cvec j) z -
    (-DiracModel4.g (cvec j) k) * r.readVertex t g H σ x n z

/-- **[G.38]** Expose the plus and transverse components of both
target legs. The ordinary cut contracts the contact's plus slot with
the Wilson direction and its transverse slot with the negative metric
component. The cut propagator supplies the overall minus sign. -/
noncomputable def projected (t : Term Γ) (g : ℝ) (j e : LC) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (p u q v : ℂ) : ℂ :=
  let z := q • cvec (momentum 1) + v • cvec e;
  -(r.s.openCut g σ p u 1 0 * r.derivative t g j H σ (cvec wilsonDir) z -
    r.s.openCut g σ p u 0 1 * r.derivative t g j H σ (cvec j) z)

/-- **[G.38]** On a cut with no K mark, the production metric gives
the sign in projected independently of the regulator and of any
unshared tensor-end evaluation. -/
theorem projected_cut (t : Term Γ) (g : ℝ) (j e : LC) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (p u q v : ℂ) (η : ℝ) (other : GEnd → GEnd → ℂ)
    (left : t.gnum r.s.c ≠ .kGluon) (right : t.gnum (Γ.g.pair r.s.c) ≠ .kGluon) :
    let z := q • cvec (momentum 1) + v • cvec e
    metricLine t H η r.s.c other
      (r.s.openCut g σ p u 1 0 * r.derivative t g j H σ (cvec wilsonDir) z -
       r.s.openCut g σ p u 0 1 * r.derivative t g j H σ (cvec j) z) =
      r.projected t g j e H σ p u q v := by
  have cut : Canon.isCut Γ r.s.c = true := by
    simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using r.physical
  simp [metricLine, ordinary_terms t H η r.s.c cut left right, projected]

/-- **[G.38]** The target projection selects precisely the routed real
vertex for either position of the contact, before summing colors. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem projected_eq (ok : Γ.IsGluonPDF) (t : Term Γ) (g : ℝ) (j e : LC)
    (H : HardSplit Γ) (σ : Fin Γ.g.nH → Adj) :
    r.projected t g j e H σ 0 1 0 1 =
      (if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) * r.vertex g σ j e (r.momenta t H) := by
  have cut : r.s.openCut g σ 0 1 1 0 =
      -((g : ℂ) * SU3.su3.structConst (σ r.s.a) (σ r.s.b) (σ r.s.c)) := by
    unfold ContactSlots.openCut
    rw [show GluonPDF.contact g (σ r.s.a) (σ r.s.b) (σ r.s.c) 0 1 1 0 =
      -((g : ℂ) * SU3.su3.structConst (σ r.s.a) (σ r.s.b) (σ r.s.c)) by
        simp [GluonPDF.contact]]
    cases h : Γ.side r.v
    · simp only [Bool.false_eq_true, ite_false, star_neg, star_mul, star_structConst]
      simp [mul_comm]
    · rfl
  have zero : r.s.openCut g σ 0 1 0 1 = 0 := by
    simp [ContactSlots.openCut, GluonPDF.contact]
  simp only [projected, zero_smul, one_smul, zero_add, cut, zero, zero_mul, sub_zero,
    neg_mul, neg_neg, derivative, r.readVertex_eq ok, vertex]
  ring

/-- **[G.38]** The projected density contraction is the routed real numerator with the sign of the
cubic vertex right of the cut (B148 (A)). -/
theorem projected_density (ok : Γ.IsGluonPDF) (t : Term Γ) (g : ℝ) (j e : LC)
    (H : HardSplit Γ) (d : ℂ) (fallback : GEnd → ℂ) :
    graphWeight Γ * (∑ σ ∈ adjointAssignments Γ,
      contractTerms (densityVectors fallback (r.projected t g j e H σ))
        (r.projected t g j e H σ) (gluonDensity d (σ r.s.b) (σ r.ext))) =
      (if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) * r.factor t g j e H d := by
  unfold factor
  rw [mul_left_comm (if Γ.side (Γ.g.vtx r.i) then (1 : ℂ) else -1)]
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [density_component, r.projected_eq ok, mul_ite, mul_zero]
  exact if_congr Iff.rfl (mul_left_comm _ _ _) rfl

/-- **[G.38]** The uncut line at `ξ = 1` turns any cut-side numerator into the real kernel. -/
theorem line_kernel (t : Term Γ) (F : HardSplit Γ → ℂ → ℂ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (other : GEnd → GEnd → ℂ) (gauge : t.kin.gaugeParam = 1)
    (left : t.gnum r.i = .feynman) (right : t.gnum (Γ.g.pair r.i) = .feynman) :
    metricLine t H η r.i other (Chain.sideConj (Γ.side (Γ.g.vtx r.i)) (-Complex.I) * F H d) =
      realThreeKernel t r.i F H η d := by
  have uncut : Canon.isCut Γ r.i = false := by
    cases h : Canon.isCut Γ r.i
    · rfl
    · exact (r.internal (by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using h)).elim
  simp [metricLine, gluonTermsD, uncut, left, right, gauge, realThreeKernel, cubic_phase]

/-- **[G.38]** Real integral with the target tensor built from the
contact, derivative and cubic rule, with no transverse matching premise. -/
theorem projected_zero (ok : Γ.IsGluonPDF) (t : Term Γ)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (z : ℝ) (ε : ℂ) (gauge : t.kin.gaugeParam = 1)
    (left : t.gnum r.i = .feynman) (right : t.gnum (Γ.g.pair r.i) = .feynman)
    (fallback : GEnd → ℂ) (other : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ) :
    let h := if Γ.side r.v then r.s.c else Γ.g.pair r.s.c
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    pdfReal radialDimReg t L c w h (fun H η d =>
      metricLine t H η r.i (other H η d) (Chain.sideConj (Γ.side (Γ.g.vtx r.i)) (-Complex.I) *
        (graphWeight Γ * ∑ σ ∈ adjointAssignments Γ,
          contractTerms (densityVectors fallback (r.projected t g j e H σ))
            (r.projected t g j e H σ) (gluonDensity d (σ r.s.b) (σ r.ext))))) z ε = 0 := by
  have hL := pdfExternalPoint_collinear t.route t.kin.q hq l k L pin
  intro h w
  have eq := realThree_zero t r.i
    (fun H D => (if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) * r.factor t g j e H D)
    L c w h z ε (hl _) hq hL (pdfPropMom_minus_zero t L h (hl h) hq hL)
    (fun lp m ρ D => congrArg _ (r.factor_fixed t g j e hj he L c hv hl hq hL lp m ρ D))
  refine Eq.trans (congrArg (fun f => pdfReal radialDimReg t L c w h f z ε) ?_) eq
  funext H η d
  rw [r.projected_density ok]
  exact r.line_kernel t
    (fun H D => (if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) * r.factor t g j e H D)
    H η d (other H η d) gauge left right

end DISFact.GluonPDF.RealThreePorts
