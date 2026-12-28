import DISFact.Graphs.GluonPDFProjected

namespace DISFact.GluonPDF.VirtualThree

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf} (r : VirtualThree Γ)

/-- **[G.38]** Read the two contact partners and the target through
the evaluator's sorted slots at the virtual cubic vertex. -/
noncomputable def readVertex (t : Term Γ) (g : ℝ) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (x y z : Fin 4 → ℂ) : ℂ :=
  let pol := fun h => if h = r.ext then z else if h = Γ.g.pair r.s.c then y else x
  (bosonRule DiracModel4.g g 1 (Γ.side r.u) (Γ.g.kind r.u)
    (cubicRead (Γ := Γ) r.u σ) (cubicRead (Γ := Γ) r.u pol)
    (cubicRead (Γ := Γ) r.u (fun h => cvec (t.vertexMom h H.loops)))).getD 0

/-- **[G.38]** The paired colors and outgoing momenta of the sorted
rule agree with the order in the virtual contact numerator. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem readVertex_eq (ok : Γ.IsGluonPDF) (t : Term Γ) (g : ℝ) (H : HardSplit Γ)
    (σ : Fin Γ.g.nH → Adj) (hs : σ ∈ adjointAssignments Γ) (x y z : Fin 4 → ℂ) :
    r.readVertex t g H σ x y z =
      (if Γ.side r.u then 1 else -1 : ℂ) *
        ggg DiracModel4.g g 1 ![σ r.s.b, σ r.s.c, σ r.ext] ![x,y,z] (r.routed t H) := by
  have sym (a b) : DiracModel4.g a b = DiracModel4.g b a := by
    simp [DiracModel4.g]
    ring
  have vb : Γ.g.vtx r.s.b = r.v := by
    have mem : r.s.b ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
    change r.s.b ∈ Γ.g.halfEdgesAt r.v at mem
    simpa [FGraph.halfEdgesAt] using mem
  have bc : Γ.g.pair r.s.b ≠ Γ.g.pair r.s.c := by
    intro eq
    exact r.s.free.2 (by rw [← Γ.g.pair_invol r.s.c, ← eq, Γ.g.pair_invol])
  have be : Γ.g.pair r.s.b ≠ r.ext := by
    intro eq
    have h := r.target
    rw [← eq, Γ.g.pair_invol, vb, r.contact.1] at h
    contradiction
  have ce : Γ.g.pair r.s.c ≠ r.ext := by
    intro eq
    have h := r.target
    rw [← eq, Γ.g.pair_invol, r.s.free.1, r.contact.1] at h
    contradiction
  dsimp only [readVertex]
  rw [r.rule DiracModel4.g g sym ok]
  unfold cubicAt
  rw [r.paired_colors σ hs]
  simp [bc, be, ce, ggg, V_36, VVV1, routed]

/-- **[G.38]** Contract the two metric lines with the antisymmetric
field strength, using both assignments of the transverse index. -/
noncomputable def contracted (t : Term Γ) (g : ℝ) (j e : LC)
    (weight : (Fin Γ.g.nH → Adj) → ℂ → ℂ) (H : HardSplit Γ) (D : ℂ) : ℂ :=
  graphWeight Γ * ∑ σ ∈ adjointAssignments Γ, weight σ D *
    Chain.sideConj (Γ.side r.v)
      (GluonPDF.contact g (σ r.s.a) (σ r.s.b) (σ r.s.c) 1 0 0 1 *
          r.readVertex t g H σ (cvec wilsonDir) (cvec j) (cvec e) +
       GluonPDF.contact g (σ r.s.a) (σ r.s.b) (σ r.s.c) 0 1 1 0 *
          r.readVertex t g H σ (cvec j) (cvec wilsonDir) (cvec e))

/-- **[G.38]** The sign of [N.R3] right of the cut is real, so it passes the conjugation. -/
theorem sideConj_sign (l s : Bool) (z : ℂ) :
    Chain.sideConj l ((if s then 1 else -1 : ℂ) * z) =
      (if s then 1 else -1 : ℂ) * Chain.sideConj l z := by
  cases l <;> cases s <;> simp [Chain.sideConj]

/-- **[G.38]** The same for a weighted sum of two terms with the sign on one factor of each. -/
theorem sideConj_sign_sum (l s : Bool) (w a b x y z : ℂ) (h : a * x + b * y = z) :
    w * Chain.sideConj l (a * ((if s then 1 else -1 : ℂ) * x) +
      b * ((if s then 1 else -1 : ℂ) * y)) =
      (if s then 1 else -1 : ℂ) * w * Chain.sideConj l z := by
  rw [mul_left_comm a, mul_left_comm b, ← mul_add, h, sideConj_sign]
  ring

/-- **[G.38]** Match the ordered contraction before taking any limit
or moving a finite sum through the regulator. Old → new: the external weight carries the factor `−1`
of [N.R3] when the cubic vertex is right of the cut (B148 (A), project lead 2026-12-27). -/
theorem contracted_eq (ok : Γ.IsGluonPDF) (t : Term Γ) (g : ℝ) (j e : LC)
    (weight : (Fin Γ.g.nH → Adj) → ℂ → ℂ) :
    r.contracted t g j e weight =
      r.labelled t g j e (fun σ D => (if Γ.side r.u then 1 else -1 : ℂ) * weight σ D) := by
  funext H D
  unfold contracted labelled
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  refine Finset.sum_congr rfl fun σ hs => ?_
  rw [r.readVertex_eq ok t g H σ hs, r.readVertex_eq ok t g H σ hs]
  beta_reduce
  refine sideConj_sign_sum _ _ _ _ _ _ _ _ ?_
  simp [GluonPDF.contact, threeContact, mul_add, sub_eq_add_neg]

/-- **[G.38]** The virtual integral vanishes with the generated
cubic rule and the contact evaluated at their actual graph labels. -/
theorem contracted_zero (ok : Γ.IsGluonPDF) (t : Term Γ) (g : ℝ) (j e : LC)
    (weight : (Fin Γ.g.nH → Adj) → ℂ → ℂ)
    (hj : j.plus = 0) (he : e.plus = 0)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (hv : ∀ h, t.vsub (Γ.g.vtx h) = t.lsub h)
    (hl : ∀ h, t.lsub h = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (l k : Fin Γ.g.nH) (pin : externalPoint t.route t.kin.q = some (l, k, L))
    (outer inner : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (ordinary : ∀ h, t.gnum h = .feynman) :
    virtualLoop radialDimReg t L c (fun H η D =>
      metricLine t H η r.s.b (outer H η D) (metricLine t H η r.s.c (inner H η D)
        (r.contracted t g j e weight H D))) ε = 0 := by
  rw [r.contracted_eq ok]
  exact r.labelled_zero t g j e _ hj he L c ε hv hl hq l k pin outer inner gauge ordinary

end DISFact.GluonPDF.VirtualThree
