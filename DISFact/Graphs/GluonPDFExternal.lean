import DISFact.Graphs.GluonPDFTrace

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The linear gluon operator cancels the tree measurement
Jacobian separately for every unit transverse polarization. -/
theorem gluon_born_weight {m : ℕ} (P : ℝ) (hP : P ≠ 0)
    (e : EuclideanSpace ℝ (Fin m)) (he : inner ℝ e e = 1) :
    (gluonOperatorLinear P P P 0 0 0 0 e e : ℂ) / P = 1 := by
  rw [gluonOperatorLinear_born P e hP he]
  exact div_self (by exact_mod_cast hP)

/-- **[G.38]** The two external gluon residues give one negative
gluon counterterm on the normalized labelled Born delta. This uses
the linear tree predicate of G.37.E9. -/
theorem gluon_tree_residue (ct : CounterTerms nf) (ε : ℂ) (P : ℝ) (hP : P ≠ 0)
    (pdf : Γ.IsPDF .gluon) (legs : partonicTreeLegs Γ .gluon) :
    treeResidue ct .gluon ε (PartonicEval.pdfTree .gluon .gluon Γ P) =
      (⟨-ct (.ctGluon 1) ε * graphWeight Γ, 0, 0⟩ : CoeffFn) := by
  have nz : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  have tree : (Parton.gluon : Parton nf) = .gluon ∧ Γ.IsPDF .gluon ∧ partonicTreeLegs Γ .gluon :=
    ⟨rfl, pdf, legs⟩
  unfold PartonicEval.pdfTree
  rw [ite_eq_left tree, div_self nz]
  simp only [treeResidue, externalFieldFactor, partonicTreeDelta, graphWeight]
  congr 1
  ring

/-- **[G.38]** Insert the continued transverse trace in the real
projected tensor. The two colors here are the actual target ends. -/
noncomputable def RealThreePorts.traced (r : RealThreePorts Γ) (t : Term Γ)
    (g : ℝ) (j e : LC) (other : GEnd → GEnd → ℂ) (H : HardSplit Γ) (D : ℂ) : ℂ :=
  graphWeight Γ * ∑ σ ∈ adjointAssignments Γ,
    densityTrace D (σ (Γ.g.pair r.s.b)) (σ (Γ.g.pair r.ext)) other *
      r.projected t g j e H σ 0 1 0 1

/-- **[G.38]** The trace multiplies the one-component numerator once.
This identity is valid at all dimensions, including D = 2. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem RealThreePorts.traced_eq (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (t : Term Γ) (g : ℝ) (j e : LC) (other : GEnd → GEnd → ℂ)
    (H : HardSplit Γ) (D : ℂ) :
    r.traced t g j e other H D = transverseTrace D *
      ((if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) * r.factor t g j e H D) := by
  classical
  unfold traced factor
  rw [mul_left_comm (if Γ.side (Γ.g.vtx r.i) then (1 : ℂ) else -1),
    mul_left_comm (transverseTrace D)]
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hs => ?_
  obtain ⟨pair, _⟩ := (Finset.mem_filter.mp hs).2
  rw [pair, pair, densityTrace_eq, r.projected_eq ok]
  split_ifs <;> ring

/-- **[G.38]** The target trace and the measurement Jacobian are
included in the real integral. The trace depends on D alone. -/
theorem RealThreePorts.traced_zero (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (t : Term Γ) (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (other : GEnd → GEnd → ℂ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (z : ℝ) (ε : ℂ) :
    let h := if Γ.side r.v then r.s.c else Γ.g.pair r.s.c
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    pdfReal radialDimReg t L c w h (realThreeKernel t r.i (r.traced t g j e other)) z ε = 0 := by
  have hL := pdfExternalPoint_collinear t.route t.kin.q hq l k L pin
  intro h w
  refine realThree_zero t r.i _ L c w h z ε (hl _) hq hL
    (pdfPropMom_minus_zero t L h (hl h) hq hL) ?_
  intro lp m ρ D
  rw [r.traced_eq ok, r.traced_eq ok, r.factor_fixed t g j e hj he L c hv hl hq hL]

/-- **[G.38]** Insert the target density on the virtual target legs
and the external bare coupling factor once outside virtualLoop. -/
theorem VirtualThree.traced_zero (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1)
    (t : Term Γ) (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (μ : ℝ) (ε : ℂ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (outer inner : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (other : GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (ordinary : ∀ h, t.gnum h = .feynman) :
    ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      FR.couplingSqFactor μ ε * virtualLoop radialDimReg t L c (fun H η D =>
        metricLine t H η r.s.b (outer H η D) (metricLine t H η r.s.c (inner H η D)
          (r.contracted t g j e (fun σ d => densityTrace d (σ a) (σ (Γ.g.pair r.ext)) other)
            H D))) ε = 0 := by
  obtain ⟨a, ta, va, _⟩ := r.target_color ok legs order count
  refine ⟨a, ta, va, ?_⟩
  rw [r.contracted_zero ok t g j e _ hj he L c ε hv hl hq l k pin outer inner gauge ordinary,
    mul_zero]

end DISFact.GluonPDF
