import DISFact.Graphs.GluonPDFTadpoleRouting

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM Classical

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Routed cubic tadpole contributions to the endpoint and real
profile. Use the hard direction directly for the real integral so its
zero-slope guard is evaluated even when the Jacobian is singular. -/
noncomputable def cubicLoopComponents (kin : Kin nf) (u : Fin Γ.g.nV) (g : ℝ)
    (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (z μ : ℝ) (ε : ℂ) : Option (ℂ × ℂ) :=
  let num := cubicLoopNumerator (Γ := Γ) u g weight pol
  match cutReps (Γ := Γ) with
  | [] => (virtualEndpoint kin num μ ε).map fun x => (x, 0)
  | [k] =>
    match routing Γ, pdfCutLine Γ with
    | some R, some w =>
      match externalPoint R kin.q, hardShape R with
      | some (_, _, L), .one _ c =>
        let t := Term.base kin R
        some (0, pdfReal radialDimReg t L c w k (num t) z ε)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- **[G.38]** All cubic tadpole cuts have a defined pair of components.
The result is independent of the other contractions and polarizations. -/
theorem cubicLoopComponents_zero (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (kin : Kin nf) (g : ℝ)
    (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (z μ : ℝ) (ε : ℂ) :
    cubicLoopComponents (Γ := Γ) kin u g weight pol z μ ε = some 0 := by
  obtain ⟨h, vh, vp⟩ := loop
  obtain ⟨s⟩ := contactSlots_exist hv
  obtain ⟨_, _, j, vj, jh, jp⟩ := cubic_spare ok u hu h (Γ.g.pair h)
  rcases cubicLoop_cuts ok u hu h vh vp legs order count v hv s j vj jh jp with
    ⟨_, cuts⟩ | ⟨cut, cuts⟩
  · have virt := cubicLoop_virtual_endpoint ok u hu h vh vp legs order count v hv s
      cuts kin g weight pol μ ε
    simp only [cubicLoopComponents, cuts, virt, Option.map_some]
    rfl
  obtain ⟨R, l, k, L, i, hr, pin, shape⟩ :=
    cubicLoop_pinned_shape ok u hu h vh vp legs order count v hv s kin.q
  have measure := cubic_measure ok order count u v hu hv s
  have real := (cubicLoop_cut_evaluation ok u hu h vh vp j vj jh jp cut kin
    (cubicLoopNumerator (Γ := Γ) u g weight pol) z ε).2
  have orientation : (if Γ.side u then j else Γ.g.pair j) = j ∨
      (if Γ.side u then j else Γ.g.pair j) = Γ.g.pair j := by split <;> simp
  have zero := real (Term.base kin R) L (Pi.single i 1)
    (if Γ.side v then s.a else Γ.g.pair s.a) _ orientation
  simp only [cubicLoopComponents, cuts, hr, measure, pin, shape, zero]
  rfl

/-- **[G.38]** Evaluate all one-contact cubic graphs, including the
self-loop case. Graphs outside the class retain their supplied value. -/
noncomputable def oneContactComponents (G : CutGraph nf) (kin : Kin nf) (g : ℝ)
    (p e : LC) (z μ : ℝ) (ε : ℂ)
    (weight : Term G → HardSplit G → ℝ → ℂ → (Fin G.g.nH → Adj) → ℂ)
    (pol : Term G → HardSplit G → ℝ → ℂ → (Fin G.g.nH → Adj) → Fin G.g.nH → Fin 4 → ℂ)
    (rest : ℂ × ℂ) : Option (ℂ × ℂ) :=
  if t : oneContactCubic G ∧ ∃ u, G.g.kind u = .ggg ∧
      ∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u then
    cubicLoopComponents (Γ := G) kin t.2.choose g weight pol z μ ε
  else cubicComponents G kin g p e z μ ε rest

/-- **[G.38]** Every labelled one-contact cubic graph evaluates
successfully and contributes zero to both components. -/
theorem oneContactComponents_eq (member : Γ ∈ gluonPDFGraphs nf 2)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (weight : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → ℂ)
    (pol : Term Γ → HardSplit Γ → ℝ → ℂ → (Fin Γ.g.nH → Adj) → Fin Γ.g.nH → Fin 4 → ℂ)
    (rest : ℂ × ℂ) :
    oneContactComponents Γ kin g p e z μ ε weight pol rest =
      some (if oneContactCubic Γ then 0 else rest) := by
  unfold oneContactComponents
  split
  · rename_i t
    rw [ite_eq_left t.1]
    obtain ⟨legs, count, _, v, _, hv⟩ := t.1
    simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
    exact cubicLoopComponents_zero member.1 legs member.2 count _ v t.2.choose_spec.1 hv
      t.2.choose_spec.2 kin g weight pol z μ ε
  rename_i absent
  rw [cubicComponents_eq member kin hx gauge g p e hp he]
  have iffSector : (realCubicSector Γ ∨ virtualCubicSector Γ) ↔ oneContactCubic Γ := by
    constructor
    · rintro (⟨legs, count, u, v, hu, hv, _⟩ | ⟨legs, count, u, v, hu, hv, _⟩) <;>
        exact ⟨legs, count, u, v, hu, hv⟩
    intro all
    obtain ⟨legs, count, u, v, hu, hv⟩ := all
    have free : ¬ ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u :=
      fun loop => absent ⟨⟨legs, count, u, v, hu, hv⟩, u, hu, loop⟩
    by_cases same : Γ.side u = Γ.side v
    · exact .inr ⟨legs, count, u, v, hu, hv, same, free⟩
    · exact .inl ⟨legs, count, u, v, hu, hv, same, free⟩
  simp only [iffSector]

/-- **[G.38]** The full labelled one-contact cubic sum drops out
independently of the fallback chosen for failed evaluations. -/
theorem sum_oneContactComponents (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (weight : ∀ G : CutGraph nf, Term G → HardSplit G → ℝ → ℂ → (Fin G.g.nH → Adj) → ℂ)
    (pol : ∀ G : CutGraph nf, Term G → HardSplit G → ℝ → ℂ →
      (Fin G.g.nH → Adj) → Fin G.g.nH → Fin 4 → ℂ)
    (rest failure : CutGraph nf → ℂ × ℂ) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (oneContactComponents G kin g p e z μ ε (weight G) (pol G) (rest G)).getD (failure G)) =
      ∑ G ∈ (gluonPDFGraphs nf 2).filter (fun G => ¬ oneContactCubic G), rest G := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G member => ?_
  rw [oneContactComponents_eq member kin hx gauge g p e hp he]
  by_cases h : oneContactCubic G <;> simp [h]

end DISFact.GluonPDF
