import DISFact.Graphs.GluonPDFThreeReal

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Real contact opposite a three-gluon vertex. Its outgoing
slots are the paired cut end, the line to the linear operator and the
target leg. The Wilson cut links the two operator vertices. -/
structure RealThreePorts (Γ : CutGraph nf) where
  v : Fin Γ.g.nV
  contact : Γ.g.IsGluonContact v
  s : ContactSlots Γ v
  i : Fin Γ.g.nH
  ext : Fin Γ.g.nH
  cubic : Γ.g.kind (Γ.g.vtx i) = .ggg
  first : Γ.g.vtx (Γ.g.pair s.c) = Γ.g.vtx i
  third : Γ.g.vtx ext = Γ.g.vtx i
  target : Γ.g.kind (Γ.g.vtx (Γ.g.pair s.b)) = .target
  target' : Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target
  linear : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) = .pdfOp .gluon
  single : ¬ Γ.g.IsGluonContact (Γ.g.vtx (Γ.g.pair i))
  wire : Γ.g.vtx (Γ.g.pair i) = Γ.g.vtx (Γ.g.pair s.a)
  physical : Γ.IsCut s.c
  measured : Γ.IsCutEikonal s.a
  internal : ¬ Γ.IsCut i

namespace RealThreePorts

variable (p : RealThreePorts Γ)

/-- **[G.38]** Outgoing half-edge labels in the generated slot order. -/
def slot (k : Fin 3) : Fin Γ.g.nH := ![Γ.g.pair p.s.c, p.i, p.ext] k

/-- **[G.38]** Identify the two internal colors in the production graph
assignment without assuming an independent color enumeration. -/
theorem colors (σ : Fin Γ.g.nH → Model.SM.Adj) (hσ : σ ∈ adjointAssignments Γ) :
    σ (p.slot 0) = σ p.s.c ∧ σ (p.slot 1) = σ p.s.a ∧ σ (p.slot 2) = σ p.ext := by
  classical
  obtain ⟨pair, op⟩ := (Finset.mem_filter.mp hσ).2
  refine ⟨pair _, ?_, rfl⟩
  exact (pair p.i).symm.trans ((op _ _ p.wire p.linear p.single).trans (pair p.s.a))

/-- **[G.38]** The actual cubic vertex in slot order, including the
linear endpoint's transverse derivative. -/
noncomputable def vertex (g : ℝ) (σ : Fin Γ.g.nH → Model.SM.Adj) (j e : LC)
    (k : Fin 3 → Fin 4 → ℂ) : ℂ :=
  let B := DiracModel4.g
  let n := cvec wilsonDir
  let col := fun a => σ (p.slot a)
  (g : ℂ) * SU3.su3.structConst (σ p.s.a) (σ p.s.b) (σ p.s.c) *
    (B n (k 1) * Model.SM.ggg B g 1 col ![n, cvec j, cvec e] k -
      (-B (cvec j) (k 1)) * Model.SM.ggg B g 1 col ![n, n, cvec e] k)

/-- **[G.38]** The contact and cubic colors agree on the cut and through
the linear operator, for each admissible assignment. -/
theorem vertex_eq (g : ℝ) (σ : Fin Γ.g.nH → Model.SM.Adj) (hσ : σ ∈ adjointAssignments Γ)
    (j e : LC) (k : Fin 3 → Fin 4 → ℂ) :
    p.vertex g σ j e k =
      realThreeVertex DiracModel4.g g (σ p.s.a) (σ p.s.b) (σ p.s.c) (σ p.ext)
        (cvec wilsonDir) (cvec j) (cvec e) k (-DiracModel4.g (cvec j) (k 1)) := by
  obtain ⟨h0, h1, h2⟩ := p.colors σ hσ
  have eq : (fun a => σ (p.slot a)) = ![σ p.s.c, σ p.s.a, σ p.ext] := by
    funext a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  dsimp only [vertex, realThreeVertex]
  rw [eq]

/-- **[G.38]** Route each outgoing cubic momentum through the vertex
substitution in [GE.12b]. -/
noncomputable def momenta (t : Term Γ) (H : HardSplit Γ) (k : Fin 3) : Fin 4 → ℂ :=
  cvec (t.vertexMom (p.slot k) H.loops)

/-- **[G.38]** Projection onto the Wilson direction reads precisely plus. -/
theorem wilson_plus (k : LC) : DiracModel4.g (cvec wilsonDir) (cvec k) = (k.plus : ℂ) := by
  rw [g_cvec]
  simp [wilsonDir, LC.dot]

/-- **[G.38]** All three Wilson projections are constant along the PDF
ray for unsubstituted vertices and propagators. -/
theorem plus_fixed (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ u, (L u).minus = 0 ∧ (L u).perp = 0)
    (lp m ρ : ℝ) (k : Fin 3) :
    DiracModel4.g (cvec wilsonDir) (p.momenta t (hardPoint L c lp (ρ^2*m) ρ) k) =
      DiracModel4.g (cvec wilsonDir) (p.momenta t (hardPoint L c lp m 1) k) := by
  unfold momenta
  rw [wilson_plus, wilson_plus, t.vertexMom_eq_propMom _ (hv _),
    t.vertexMom_eq_propMom _ (hv _),
    pdfPropMom_radial t L c _ lp _ ρ (hl _) hq hL,
    pdfPropMom_radial t L c _ lp m 1 (hl _) hq hL]

/-- **[G.38]** Labelled real three-gluon numerator at fixed transverse
polarizations. The target color delta and spin average are applied once. -/
noncomputable def factor (t : Term Γ) (g : ℝ) (j e : LC) (H : HardSplit Γ) (D : ℂ) : ℂ :=
  graphWeight Γ * ∑ σ ∈ adjointAssignments Γ,
    if σ p.s.b = σ p.ext then (8 * (D - 2))⁻¹ * p.vertex g σ j e (p.momenta t H)
    else 0

/-- **[G.38]** The complete constrained color sum is constant along a
radial ray. Each term reduces before summation, so no change of order
between the regulated integral and the color sum is needed. -/
theorem factor_fixed (t : Term Γ) (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ u, (L u).minus = 0 ∧ (L u).perp = 0)
    (lp m ρ : ℝ) (D : ℂ) :
    p.factor t g j e (hardPoint L c lp (ρ^2*m) ρ) D =
      p.factor t g j e (hardPoint L c lp m 1) D := by
  have nj : DiracModel4.g (cvec wilsonDir) (cvec j) = 0 := by simp [wilson_plus, hj]
  have nn : DiracModel4.g (cvec wilsonDir) (cvec wilsonDir) = 0 := by
    rw [wilson_plus]
    simp [wilsonDir]
  have ne : DiracModel4.g (cvec wilsonDir) (cvec e) = 0 := by simp [wilson_plus, he]
  unfold factor
  apply congrArg (fun x : ℂ => graphWeight Γ * x)
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have reduce (k : Fin 3 → Fin 4 → ℂ) (kt : ℂ) :=
    realThreeVertex_reduce DiracModel4.g g (σ p.s.a) (σ p.s.b) (σ p.s.c) (σ p.ext)
      (cvec wilsonDir) (cvec j) (cvec e) k kt nj nn ne
  simp only [p.vertex_eq g σ hσ, reduce,
    p.plus_fixed t L c hv hl hq hL lp m ρ]

/-- **[G.38]** The real Feynman metric kernel with the physical cut
oriented left to right. The pinned external point supplies collinearity
and the vanishing cut minus component. -/
theorem integral_zero (t : Term Γ) (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l r : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, r, L))
    (z : ℝ) (ε : ℂ) :
    let h := if Γ.side p.v then p.s.c else Γ.g.pair p.s.c
    let w := if Γ.side p.v then p.s.a else Γ.g.pair p.s.a
    pdfReal radialDimReg t L c w h (realThreeKernel t p.i (p.factor t g j e)) z ε = 0 := by
  have hL := pdfExternalPoint_collinear t.route t.kin.q hq l r L pin
  intro h w
  exact realThree_zero t p.i _ L c w h z ε (hl _) hq hL
    (pdfPropMom_minus_zero t L h (hl h) hq hL) (p.factor_fixed t g j e hj he L c hv hl hq hL)

end RealThreePorts

/-- **[G.21]** Real cubic attachment with target pairs 0–2 and 1–9,
physical cut 3–7, Wilson cut 4–6 and internal gluon 5–8. -/
abbrev realCubic : CutGraph 0 where
  g :=
    { nV := 4
      nH := 10
      kind := ![.target, .pdfOp .gluon, .pdfOp .gluon, .ggg]
      vtx := ![0, 0, 1, 1, 1, 2, 2, 3, 3, 3]
      pair := ![2, 9, 0, 7, 6, 8, 4, 3, 5, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, .gluon, .gluon, .eikonal, .gluon,
        .eikonal, .gluon, .gluon, .gluon] }
  side := ![true, true, false, false]

/-- **[G.7]** Only the left endpoint is nonlinear. -/
theorem realCubic_slots : ∀ v, realCubic.g.IsGluonContact v ↔ v = 1 := by
  unfold FGraph.IsGluonContact
  decide

/-- **[G.21]** The right operator reaches the target via the cubic vertex. -/
theorem realCubic_valid : realCubic.IsGluonPDF := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_, by decide,
    by decide, ?_, by decide, ?_, ?_,
    CutGraph.noTargetLegCorrection_of_two_lines _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK, realCubic] at hv
      exact ⟨7, 8, by decide, rfl, rfl, by simp [CutGraph.LegVertexOK]⟩⟩
  · intro v s hs
    by_cases hv : v = 1
    · exact Or.inl ((realCubic_slots v).mpr hv)
    have h : ∀ u, u ≠ 0 → u ≠ 1 → (realCubic.g.kind u).signature =
        some ((realCubic.g.halfEdgesAt u).val.map realCubic.g.field) := by decide
    by_cases hz : v = 0
    · subst v
      change none = some s at hs
      contradiction
    exact Or.inr (Or.inl (Option.some.inj ((h v hz hv).symm.trans hs)))
  · intro v j hj
    have hn : ∀ u, (realCubic.g.kind u).ctOrder = none := by decide
    rw [hn] at hj
    contradiction
  · intro v w
    let E := fun a b => ∃ h, realCubic.g.vtx h = a ∧ realCubic.g.vtx (realCubic.g.pair h) = b
    have h : ∀ a b, E a b ∨ ∃ k, E a k ∧ E k b := by unfold E; decide
    rcases h v w with h | ⟨k, h, h'⟩
    · exact .single h
    · exact .tail (.single h) h'
  · unfold CutGraph.verticesOfKind
    decide
  · exact ⟨1, 2, by decide, rfl, rfl, rfl, rfl, by decide⟩
  · intro h _
    cases realCubic.g.field h <;> simp [CutGraph.cutSpeciesOK]
  · intro v t ht
    have target : ∀ u, realCubic.g.kind u = .target → u = 0 := by decide
    have ht0 := target t ht
    subst t
    have casesV : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
    rcases casesV v with rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single ⟨2, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
    · exact .tail (b := 3)
        (.single ⟨5, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩)
        ⟨9, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
    · exact .single ⟨9, rfl, rfl, by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
  · intro h hh
    have e : ∀ i, realCubic.g.field i = .eikonal → i = 4 ∨ i = 6 := by decide
    rcases e h hh with rfl | rfl
    · exact ⟨4, 4, 4, rfl, rfl, .refl, Or.inl rfl, .refl,
        by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩
    · exact ⟨6, 6, 6, rfl, rfl, .refl, Or.inl rfl, .refl,
        by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide⟩

/-- **[G.26]** The contact and cubic vertex each contribute one coupling. -/
theorem realCubic_order_two : realCubic ∈ gluonPDFGraphs 0 2 := by
  have hc : realCubic.g.gluonContacts = {1} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact realCubic_slots v
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨realCubic_valid, ?_⟩
  rw [FGraph.gluonPower, hc, Finset.card_singleton]
  decide

/-- **[G.38]** The outgoing cubic legs are 7, 8 and 9 in that order. -/
def realCubicPorts : RealThreePorts realCubic where
  v := 1
  contact := (realCubic_slots 1).mpr rfl
  s := ⟨2, 3, 4, by decide, rfl, rfl, rfl⟩
  i := 8
  ext := 9
  cubic := rfl
  first := rfl
  third := rfl
  target := rfl
  target' := rfl
  linear := rfl
  single := by unfold FGraph.IsGluonContact; decide
  wire := rfl
  physical := by unfold CutGraph.IsCut; decide
  measured := by unfold CutGraph.IsCutEikonal CutGraph.IsCut; decide
  internal := by unfold CutGraph.IsCut; decide

end DISFact.GluonPDF
