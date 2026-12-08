import DISFact.Graphs.PartonicValues
import DISFact.Graphs.PartonicRealZ
import DISFact.Graphs.PartonicLabellings
import DISFact.Graphs.PartonicPhaseSpace

/-! # Graph-to-kernel obligations for the partonic agreement checks -/

namespace DISFact.PartonicEval

open Set Complex MeasureTheory _root_.DISFact.GE

/-- **[G.37.R14.check.k1]** The order-two DIS graphs with two cut lines. -/
noncomputable abbrev twoBodyDISGraphs (nf : ℕ) :=
  (disGraphs nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2)

/-- **[G.37.R14.check.k2]** A labelled real-emission product. -/
abbrev realEmissionLabelling {nf : ℕ} (f : Fin nf)
    (i : Bool × Bool) (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) :=
  (realEmissionRep f i.1 i.2).relabel σ.1 σ.2

/-- **[G.37.G9.check.k2]** A labelled fusion product, indexed also by its produced flavour. -/
abbrev gluonFusionLabelling {nf : ℕ} (i : Fin nf × (Bool × Bool))
    (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) :=
  (gluonFusionRep i.1 i.2.1 i.2.2).relabel σ.1 σ.2

/-- **[G.37.R14.check.k3]** (TODO) Classify the support of the quark two-particle
evaluator. A surviving open chain visits the two currents and the two quark–gluon
vertices, with one gluon vertex on each side and the cut crossing the chain once. -/
theorem realEmission_labellings (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) :
    let C := fun Γ => partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε
    Function.Injective (fun x : (Bool × Bool) × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
      realEmissionLabelling f x.1 x.2) ∧
    (∀ Γ ∈ twoBodyDISGraphs th.nf, C Γ ≠ 0 → ∃ i σ, realEmissionLabelling f i σ = Γ) := by
  sorry

/-- **[G.37.G9.check.k3]** (TODO) Classify the support of the gluon two-particle
evaluator. A surviving fermion cycle has one current and one target-gluon
attachment on each side, with two crossings and a common flavour. -/
theorem gluonFusion_labellings (th : QCDTheory) (ct : CounterTerms th.nf)
    (Q μ : ℝ) (ε : ℂ) :
    let C := fun Γ => partonicDISValue th radialDimReg ct .gluon Γ .F2 Q μ ε
    Function.Injective
      (fun x : (Fin th.nf × (Bool × Bool)) × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
        gluonFusionLabelling x.1 x.2) ∧
    (∀ Γ ∈ twoBodyDISGraphs th.nf, C Γ ≠ 0 → ∃ i σ, gluonFusionLabelling i σ = Γ) := by
  sorry

/-- **[G.37.R14.check.k4]** (TODO) Transport the real-emission routed chain. If the
first cut changes, apply [G.37.R14.check.ps2] after matching the on-shell momenta. -/
theorem realEmission_relabel_value (th : QCDTheory) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (i : Bool × Bool) (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12))
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    partonicDISValue th radialDimReg ct (.quark f) (realEmissionLabelling f i σ) .F2 Q μ ε =
      partonicDISValue th radialDimReg ct (.quark f) (realEmissionRep f i.1 i.2) .F2 Q μ ε := by
  sorry

/-- **[G.37.G9.check.k4]** (TODO) Transport the fusion trace and both positive-energy
slashes, using cyclicity of the trace and the two-body reflection if needed. -/
theorem gluonFusion_relabel_value (th : QCDTheory) (ct : CounterTerms th.nf)
    (i : Fin th.nf × (Bool × Bool)) (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12))
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    partonicDISValue th radialDimReg ct .gluon (gluonFusionLabelling i σ) .F2 Q μ ε =
      partonicDISValue th radialDimReg ct .gluon (gluonFusionRep i.1 i.2.1 i.2.2) .F2 Q μ ε := by
  sorry

/-- **[G.37.R14.check.k5]** (TODO) The real-emission products have integrable
profiles and compatible endpoint continuations in the convergence strip. -/
theorem realEmission_rep_integrable (th : QCDTheory) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (i : Bool × Bool) (Q μ : ℝ) (ε : ℂ)
    (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    let C := partonicDISValue th radialDimReg ct (.quark f) (realEmissionRep f i.1 i.2) .F2 Q μ ε
    IntervalIntegrable C.plus volume 0 1 ∧
      C.delta = (∫ z in (0 : ℝ)..1, C.plus z) ∧ C.reg = 0 := by
  sorry

/-- **[G.37.G9.check.k5]** (TODO) The fusion products' profiles are integrable in
the convergence strip, using the transverse gluon density before taking their sum. -/
theorem gluonFusion_rep_integrable (th : QCDTheory) (ct : CounterTerms th.nf)
    (i : Fin th.nf × (Bool × Bool)) (Q μ : ℝ) (ε : ℂ)
    (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    IntervalIntegrable
      (partonicDISValue th radialDimReg ct .gluon (gluonFusionRep i.1 i.2.1 i.2.2) .F2 Q μ ε).reg
      volume 0 1 := by
  sorry

/-- **[G.37.R14.check.k6]** (TODO) Reduce the four routed Dirac words and their
colour contractions to the quark kernels [G.37.R6a,b]. -/
theorem realEmission_rep_kernel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
      (∑ i : Bool × Bool, (partonicDISValue th radialDimReg ct (.quark f)
        (realEmissionRep f i.1 i.2) .F2 Q μ ε).plus z) =
      (th.charge f : ℂ) ^ 2 * ((z : ℂ) * PartonicR.realC2 μ (Q ^ 2) ε z) := by
  sorry

/-- **[G.37.G9.check.k6]** (TODO) Reduce the four fusion trace products at fixed
flavour to the fusion kernels [G.37.G5a,b]. After summing the four products the
longitudinal pieces of the external polarization sum cancel. -/
theorem gluonFusion_rep_kernel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
      (∑ i : Bool × Bool, (partonicDISValue th radialDimReg ct .gluon
        (gluonFusionRep f i.1 i.2) .F2 Q μ ε).reg z) =
      (th.charge f : ℂ) ^ 2 * ((z : ℂ) * PartonicR.gluonC2 μ (Q ^ 2) ε z) := by
  sorry

/-- **[G.37.V6.check.k1]** The chosen triangle graph, with the quark-target legs
kept in quark-left, antiquark-right order on either cut. -/
abbrev vertexInterference {nf : ℕ} (f : Fin nf) (left : Bool) : CutGraph nf :=
  let base := vertexCorrLeft f
  if left then base else
    ⟨{ base.g with field := fun h => (base.g.field h).dual }, fun v => v == 0 || !base.side v⟩

/-- **[G.37.V6.check.k0]** Both triangle orientations are admissible DIS graphs
with the prescribed quark-target pair. -/
theorem vertexInterference_admissible {nf : ℕ} (f : Fin nf) (left : Bool) :
    (vertexInterference f left).IsDIS ∧ partonicTreeLegs (vertexInterference f left) (.quark f) := by
  cases left
  · dsimp only [vertexInterference, Bool.false_eq_true, ite_false]
    have H := vertexCorrLeft_isDIS f
    constructor
    · refine ⟨⟨H.wf.no_external, ?_, H.wf.no_target_selfloop, ?_, H.wf.ct_pos, H.wf.connected⟩,
        H.one_target, ?_, H.no_eikonal, H.no_pdfOp, ?_, ?_, ?_, H.photon_reach⟩
      · intro i
        fin_cases i <;> rfl
      · intro v sig hs
        fin_cases v <;> cases hs <;> apply Or.inl
        all_goals
          first
          | change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
            exact Multiset.cons_swap _ _ _
          | change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
            exact Multiset.cons_swap _ _ _
      · refine ⟨f, f, (2 : Fin 5), (1 : Fin 5), ?_, rfl, rfl, rfl, rfl, ?_⟩
        · intro h; cases h
        · intro v f' hv
          fin_cases v <;> simp_all
      · intro h _
        fin_cases h <;> trivial
      · intro v hv
        fin_cases v <;> simp_all
      · intro v hv s
        fin_cases v <;> simp at hv
        cases s <;> first
        | exact ⟨(4 : Fin 12), rfl, rfl⟩
        | exact ⟨(2 : Fin 12), rfl, rfl⟩
    · change ({(.antiquark f, false), (.quark f, true)} : Multiset (FieldKind nf × Bool)) = _
      exact Multiset.cons_swap _ _ _
  · exact ⟨vertexCorrLeft_isDIS f, rfl⟩

/-- **[G.37.V6.check.k2]** (TODO) The triangle survives amputation and pinning.
Use the canonical `q` path avoiding the region union and determine its hard direction. -/
theorem vertexInterference_route (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (left : Bool) (Q μ : ℝ) (hQ : 0 < Q) :
    let Γ := vertexInterference f left
    ∃ (R : MomentumRouting Γ) (hL hR : Fin Γ.g.nH) (L : FullLoop Γ)
        (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ),
      let t := disTerm th ct R .F2 Q μ 1 hQ one_pos
      routing Γ = some R ∧
        (externalInsertion R || onShellInsertion t) = false ∧
        externalPoint R t.kin.q = some (hL, hR, L) ∧ hardShape R = .one j c := by
  sorry

/-- **[G.37.V6.check.k3]** (TODO) Evaluate the pinned vertex integrand.
Match its finite-regulator pole slopes and numerator to [LF.20], then match the
radial integrand after taking the boundary value to [G.37.V2]. -/
theorem vertexInterference_kernel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (left : Bool) (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ)
    (hGauge : th.gaugeParam = 1) (hε : ε ≠ 0) (hNorm : ‖ε‖ < 1 / 2)
    (R : MomentumRouting (vertexInterference f left)) (L : FullLoop (vertexInterference f left))
    (hL hR : Fin (vertexInterference f left).g.nH)
    (j : Fin (vertexInterference f left).g.loops)
    (c : Fin (vertexInterference f left).g.loops → ℤ)
    (hroute : routing (vertexInterference f left) = some R)
    (hshape : hardShape R = .one j c)
    (hpoint : externalPoint R (disTerm th ct R .F2 Q μ 1 hQ one_pos).kin.q = some (hL, hR, L)) :
    let Γ := vertexInterference f left
    let t := disTerm th ct R .F2 Q μ 1 hQ one_pos
    let F := fun e => PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) e
    (disEndpoint radialDimReg t L ε).delta =
      (partonicTreeDelta Γ
        ((th.charge f : ℂ) ^ 2 * (if left then F ε else star (F (star ε))))).delta := by
  sorry

end DISFact.PartonicEval
