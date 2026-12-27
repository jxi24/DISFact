import DISFact.Graphs.GluonPDFTadpoleSum

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM Classical

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The ordered cubic rule at the routed hard point, summed
over the admissible gluon colours. The remaining contractions and the
polarizations may depend on the regulator and continued dimension. -/
noncomputable def cubicLoopNumerator (u : Fin Γ.g.nV) (g : ℝ)
    (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  graphWeight Γ * ∑ σ ∈ adjointAssignments Γ, weight t H η d σ *
    (bosonRule DiracModel4.g g 1 (Γ.side u) (Γ.g.kind u)
      (cubicRead (Γ := Γ) u σ) (cubicRead (Γ := Γ) u (pol t H η d σ))
      (cubicRead (Γ := Γ) u (fun h => cvec (t.vertexMom h H.loops)))).getD 0

/-- **[G.38]** The self-loop cancels before either regulator limit.
No exchange of the colour sum with an integral is required. -/
theorem cubicLoopNumerator_zero (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (g : ℝ) (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    cubicLoopNumerator (Γ := Γ) u g weight pol t H η d = 0 :=
  (cubicFactor.of_bosonRule (Γ := Γ) DiracModel4.g g u hu (weight t H η d)
    (pol t H η d) (fun _ h => cvec (t.vertexMom h H.loops))).zero ok hu loop

/-- **[G.38]** Every successful real or virtual evaluation of the
routed tadpole numerator gives zero. Failed routing stays observable. -/
theorem cubicLoop_integrals (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (g : ℝ) (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (kin : Kin nf) (μ z : ℝ) (ε : ℂ) :
    let num := cubicLoopNumerator (Γ := Γ) u g weight pol
    (∀ a, virtualEndpoint kin num μ ε = some a → a = 0) ∧
    (∀ b, realBaseIntegral kin num z ε = some b → b = 0) := by
  intro num
  have zero := cubicLoopNumerator_zero ok u hu loop g weight pol
  have virt (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) :
      virtualLoop radialDimReg t L c (num t) ε = 0 :=
    virtual_zero t L c (num t) ε (zero t)
  have real (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w h : Fin Γ.g.nH) :
      pdfReal radialDimReg t L c w h (num t) z ε = 0 :=
    real_zero t L c w h (num t) z ε (zero t)
  constructor
  · intro a ha
    unfold virtualEndpoint at ha
    split at ha <;> try contradiction
    split at ha <;> try contradiction
    split at ha
    · unfold virtualBaseIntegral at ha
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      simpa only [virt, mul_zero] using (Option.some.inj ha).symm
    · exact (Option.some.inj ha).symm
  · intro b hb
    unfold realBaseIntegral at hb
    split at hb <;> try contradiction
    split at hb <;> try contradiction
    exact (Option.some.inj hb).symm.trans (real _ _ _ _ _)

/-- **[G.38]** Remove the whole one-contact cubic class when each
tadpole remainder is supplied by its successful virtual or real integral.
The two branches can use different weights and polarization assignments. -/
theorem sum_oneContactCubic_integrals (kin : Kin nf) (hx : kin.x = 0)
    (gauge : kin.gaugeParam = 1) (g : ℝ) (p e : LC) (hp : p.plus = 0)
    (he : e.plus = 0) (z μ : ℝ) (ε : ℂ) (rest failure : CutGraph nf → ℂ × ℂ)
    (evaluated : ∀ G ∈ gluonPDFGraphs nf 2, oneContactCubic G →
      ∀ u, G.g.kind u = .ggg → (∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u) →
        ∃ weight pol,
          let num := cubicLoopNumerator (Γ := G) u g weight pol
          (virtualEndpoint kin num μ ε = some (rest G).1 ∧ (rest G).2 = 0) ∨
          ((rest G).1 = 0 ∧ realBaseIntegral kin num z ε = some (rest G).2)) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (cubicComponents G kin g p e z μ ε (rest G)).getD (failure G)) =
      ∑ G ∈ (gluonPDFGraphs nf 2).filter (fun G => ¬ oneContactCubic G), rest G := by
  apply sum_oneContactCubic_of_zero kin hx gauge g p e hp he z μ ε rest failure
  intro G member all u hu loop
  obtain ⟨weight, pol, branch⟩ := evaluated G member all u hu loop
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
  obtain ⟨virt, real⟩ := cubicLoop_integrals member.1 u hu loop g weight pol kin μ z ε
  rcases branch with ⟨accepted, off⟩ | ⟨off, accepted⟩
  · exact Prod.ext (virt _ accepted) off
  · exact Prod.ext off (real _ accepted)

end DISFact.GluonPDF
