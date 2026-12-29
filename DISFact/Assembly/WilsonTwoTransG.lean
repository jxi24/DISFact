import DISFact.Assembly.WilsonTwoTransD
import DISFact.Assembly.WilsonTwoLines

/-!
# [P4.h12.b] Region terms with two target K gluons: the class sums

[P4.h12.b.u1]: the pre-integrand of `wilG` transports along every relabelling (model: [P4.h8.r2.h4]). With the transport of the DIS
graph [P4.h12.b.t1] the class sums of [P4.h12.b.k7] follow: `regionWClass_of_poleRegular`.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne CutGraph

variable {nf : ℕ}

/-- **[P4.h12.b.u.h18]** The pre-integrand [GE.E26a] of a PDF term with a one-line chain on each side and gluon legs at the target. -/
theorem preIntegrandD_of_singles {G : CutGraph nf} (t : Term G) (H : HardSplit G) (η : ℝ) (d : ℂ) {qA qB : Fin G.g.nH} {vT : Fin G.g.nV}
    (hk : t.kin.pdf.isSome = true) (hft : t.factorTerm = t) (hc : pdfChain t = some ([qA], [qB], 1))
    (ht : ((List.finRange G.g.nV).find? fun v => G.g.kind v == .target) = some vT) (hl : pdfGluonLegTarget (Γ := G) vT = true)
    (h0 : closedFermionLoops (Γ := G) = 0) :
    preIntegrandD t H η d = 1 / ((Nat.factorial G.g.nV : ℂ) * (Nat.factorial G.g.nH : ℂ)) * GE.eikLinesD t H η *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign G => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor t σ H.loops vT * pdfTargetMatD t H η d [qA] [qB] 1 (fun h => spin4 (G.g.field h) (σ h).1)
          (spin4 (G.g.field (G.g.pair qB)) (σ (G.g.pair qB)).1) (spin4 (G.g.field qA) (σ qA).1) := by
  unfold preIntegrandD
  rw [ite_eq_left hk]
  unfold pdfPreIntegrandD
  rw [hc, ht]
  simp only [List.head?_cons, List.getLast?_singleton, hft, hl, ite_true, h0, pow_zero, mul_one]

section Graph

variable (f : Fin nf) (anti : Bool) (c : Option Bool)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.u1] The pre-integrand of the PDF graph transports along every relabelling.** -/
theorem transportsG : TransportsG f anti c := by
  intro σV σH k ξ hk R L η d
  let Γ := wilG f anti c
  have W := wilsonData_wilG f anti c
  have hP : Γ.IsPDF (ladderParton f anti) :=
    ((Set.Finite.mem_toFinset _).mp (PdfTwo.PdfTwoShape.graph_mem_pdfGraphs f anti (.wilson c))).1
  have hft : ∀ {G : CutGraph nf} (Q : MomentumRouting G), (Term.base k Q).factorTerm = Term.base k Q := fun Q => by
    unfold Term.factorTerm; simp [Term.base]
  have hcR := pdfChain_wilG_relabel (σV := σV) (σH := σH) f anti c (Term.base k R) hk rfl
  have hc₀ := pdfChain_wilG f anti c (Term.base k R.unrelabel) hk rfl
  have htR : ((List.finRange (Γ.relabel σV σH).g.nV).find? fun v => (Γ.relabel σV σH).g.kind v == .target) = some (σV (0 : Fin 5)) :=
    findTarget_relabel (Γ := Γ) (vT := (0 : Fin 5)) (fun v => by change Fin 5 at v; fin_cases v <;> simp [Γ])
  have ht₀ : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some (0 : Fin 5) := rfl
  have hl₀ : pdfGluonLegTarget (Γ := Γ) (0 : Fin 5) = true := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have hlR : pdfGluonLegTarget (Γ := Γ.relabel σV σH) (σV (0 : Fin 5)) = true := (pdfGluonLegTarget_relabel _).trans hl₀
  have heik := W.eikLinesD (σV := σV) (σH := σH) (Term.base k R.unrelabel) (Term.base k R)
    (fun h L => propMom_base_unrelabel k R h L) ⟨0, L, 0, true⟩ η
  refine (preIntegrandD_of_singles (Term.base k R) ⟨0, L, 0, true⟩ η d (by simp [Term.base, hk]) (hft R) hcR htR hlR
    (closedFermionLoops_wilG_relabel f anti c)).trans (Eq.trans ?_ (preIntegrandD_of_singles (Term.base k R.unrelabel) ⟨0, L, 0, true⟩
      η d (by simp [Term.base, hk]) (hft R.unrelabel) hc₀ ht₀ hl₀ (closedFermionLoops_wilG f anti c)).symm)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl heik) ?_
  rw [sum_assign_unrelabel]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have key : ∀ (h x : Fin 14), x = h → spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field h) (σ h).1 := by
    rintro h _ rfl
    rfl
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact colorFactorD_wilG_relabel f anti c (Term.base k R.unrelabel) (Term.base k R) σ
  · exact targetFactor_unrelabel_of_isPDF σV σH k R σ L hP (vT := (0 : Fin 5)) rfl
      (by simp (config := {decide := true}) [Γ, hList, List.finRange_succ])
  · have hpr : (Γ.relabel σV σH).g.pair (σH (wilEnds anti).2) = σH (Γ.g.pair (wilEnds anti).2) := relP _
    have hm := pdfTargetMatD_wilG_relabel f anti c (σV := σV) (σH := σH) k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η d
      (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1) (fun h => spin4 (Γ.g.field h) (σ h).1)
      (fun h => key _ _ (σH.symm_apply_apply h))
    refine (congrFun (congrFun hm _) _).trans ?_
    erw [hpr]
    exact congrArg₂ _ (key _ _ (σH.symm_apply_apply _)) (key _ _ (σH.symm_apply_apply _))

end Graph

/-! ### The class sums -/

/-- **[P4.h12.b] Region terms with two target K gluons, summed over all labellings:** `weight(x)` times Born times the PDF class with two
gluons on the Wilson line, for the three placements of the gluons and both flows. The hypothesis on the target is the pole regularity
[P4.h12.b.d14], to be derived from H3 (B161). -/
theorem regionWClass_of_poleRegular {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : TwoGluonPoleRegular T) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (μ : ℝ) (f : Fin th.nf) (anti : Bool)
    (c : Option Bool) : FiniteEps.RegionWClass ct T i x Q μ f anti c :=
  regionWClass_of_transports ct T hT i hx hx1 hQ μ f anti c (transportsD f anti c) (transportsG f anti c)

end OrderTwo

end DISFact
