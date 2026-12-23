import DISFact.Graphs.GluonPDFLines

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** For an enumerated one-contact cubic graph, recover the
contact label and select a vanishing kernel using the production cuts.
Self-loops vanish at the vertex before the cut integration. The real
branch uses the actual left-oriented cut labels, and the virtual branch
uses the target leg on the linear side. -/
theorem cubic_selected (member : Γ ∈ gluonPDFGraphs nf 2)
    (legs : partonicTreeLegs Γ .gluon) (count : Γ.g.gluonContacts.card = 1)
    (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (t : Term Γ) (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (μ z : ℝ) (ε : ℂ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (outer inner : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (other : GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (ordinary : ∀ h, t.gnum h = .feynman) :
    ( (∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u) ∧
      ∀ (weight : (Fin Γ.g.nH → Adj) → ℂ)
        (pol mom : (Fin Γ.g.nH → Adj) → Fin 3 → Fin 4 → ℂ),
      ∃ slot : Fin 3 → Fin Γ.g.nH,
        (∀ i : Fin 3, slotHE Γ u [.gluon,.gluon,.gluon] i.val = some (slot i)) ∧
        graphWeight Γ * (∑ σ ∈ adjointAssignments Γ, weight σ *
          ggg DiracModel4.g g 1 (fun i => σ (slot i)) (pol σ) (mom σ)) = 0) ∨
    (∃ r : RealThreePorts Γ, ∃ w h, Γ.g.vtx r.ext = u ∧
      pdfCutLine Γ = some w ∧ cutReps (Γ := Γ) = [h] ∧
      pdfReal radialDimReg t L c w h (r.lines t g j e other outer inner) z ε = 0) ∨
    (∃ r : VirtualThree Γ, ∃ w a, r.u = u ∧
      pdfCutLine Γ = some w ∧ cutReps (Γ := Γ) = [] ∧
      Γ.g.kind (Γ.g.vtx a) = .target ∧ Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      FR.couplingSqFactor μ ε * virtualLoop radialDimReg t L c (fun H η D =>
        metricLine t H η r.s.b (outer H η D) (metricLine t H η r.s.c (inner H η D)
          (r.contracted t g j e (fun σ d => densityTrace d (σ a) (σ (Γ.g.pair r.ext)) other)
            H D))) ε = 0) := by
  classical
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
  obtain ⟨ok, order⟩ := member
  obtain ⟨v, eq⟩ := Finset.card_eq_one.mp count
  have contact : Γ.g.IsGluonContact v := by
    have mem : v ∈ Γ.g.gluonContacts := by rw [eq]; simp
    exact (Finset.mem_filter.mp mem).2
  rcases cubic_classify ok legs order count u v hu contact with loop | real | virt
  · exact .inl ⟨loop, cubic_loop_lookup DiracModel4.g g ok u hu loop⟩
  · obtain ⟨_, r, ru, _⟩ := real
    obtain ⟨wire, physical⟩ := r.select ok legs order count
    refine .inr (.inl ⟨r, _, _, ru, wire, physical, ?_⟩)
    rw [r.lines_eq t g j e other outer inner gauge ordinary]
    exact r.traced_zero ok t g j e hj he other L c hv hl hq l k pin z ε
  · obtain ⟨_, r, ru, _⟩ := virt
    obtain ⟨wire, physical⟩ := r.select ok legs order count
    obtain ⟨a, ta, va, zero⟩ := r.traced_zero ok legs order count t g j e hj he L c μ ε
      hv hl hq l k pin outer inner other gauge ordinary
    exact .inr (.inr ⟨r, _, a, ru, wire, physical, ta, va, zero⟩)

end DISFact.GluonPDF
