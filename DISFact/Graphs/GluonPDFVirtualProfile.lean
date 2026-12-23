import DISFact.Graphs.GluonPDFVirtualRouting

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Virtual base integral before applying the endpoint
measurement. Unsupported routing or cut data return none. -/
noncomputable def virtualBaseIntegral (kin : Kin nf)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (μ : ℝ) (ε : ℂ) : Option ℂ :=
  match routing Γ, pdfCutLine Γ, cutReps (Γ := Γ) with
  | some R, some _, [] =>
    match externalPoint R kin.q, hardShape R with
    | some (_, _, L), .one _ c =>
      let t := Term.base kin R
      some (FR.couplingSqFactor μ ε * virtualLoop radialDimReg t L c (num t) ε)
    | _, _ => none
  | _, _, _ => none

namespace VirtualThree

variable (r : VirtualThree Γ)

/-- **[G.38]** The target trace can use the colours at the contact
and the cubic vertex throughout the constrained sum. -/
theorem contracted_density (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (t : Term Γ) (g : ℝ) (p e : LC) (other : GEnd → GEnd → ℂ) :
    ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      r.contracted t g p e (fun σ d => densityTrace d (σ a) (σ (Γ.g.pair r.ext)) other) =
      r.contracted t g p e (fun σ d => densityTrace d (σ r.s.a) (σ r.ext) other) := by
  obtain ⟨a, ta, va, colors⟩ := r.target_color ok legs order count
  refine ⟨a, ta, va, ?_⟩
  funext H D
  unfold contracted
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  refine Finset.sum_congr rfl fun σ hs => ?_
  dsimp only
  rw [(colors σ hs).1, (colors σ hs).2]

/-- **[G.38]** Virtual contact numerator with both uncut metric line
sums and the transverse trace of the target density. -/
noncomputable def numerator (g : ℝ) (p e : LC) (t : Term Γ)
    (H : HardSplit Γ) (η : ℝ) (D : ℂ) : ℂ :=
  metricLine t H η r.s.b 0 (metricLine t H η r.s.c 0
    (r.contracted t g p e (fun σ d => densityTrace d (σ r.s.a) (σ r.ext) 0) H D))

/-- **[G.38]** Every one-contact virtual cubic attachment with gluon
target legs reaches the virtual integral and vanishes before measurement. -/
theorem profile_zero (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (μ : ℝ) (ε : ℂ) :
    virtualBaseIntegral kin (r.numerator g p e) μ ε = some 0 := by
  obtain ⟨wire, cuts⟩ := r.select ok legs order count
  obtain ⟨R, l, k, L, j, hr, pin, shape⟩ := r.pinned_shape ok legs order count kin.q
  simp only [virtualBaseIntegral, hr, wire, cuts, pin, shape]
  have zero := r.contracted_zero ok (Term.base kin R) g p e
    (fun σ d => densityTrace d (σ r.s.a) (σ r.ext) 0) hp he L (Pi.single j 1) ε
    (fun _ => rfl) (fun _ => rfl) (pdfBase_q_collinear kin R hx) l k pin 0 0 gauge (fun _ => rfl)
  have value : virtualLoop radialDimReg (Term.base kin R) L (Pi.single j 1)
      (r.numerator g p e (Term.base kin R)) ε = 0 := zero
  rw [value, mul_zero]

end VirtualThree
end DISFact.GluonPDF
