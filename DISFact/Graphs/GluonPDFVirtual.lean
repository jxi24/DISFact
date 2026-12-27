import DISFact.Graphs.GluonPDFVertices

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Filter Topology MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** An uncut gluon joins the contact to the Wilson emission
on the same side. The contact's Wilson slot starts the outward step. -/
structure VirtualWilson (Γ : CutGraph nf) where
  v : Fin Γ.g.nV
  contact : Γ.g.IsGluonContact v
  s : ContactSlots Γ v
  far : Fin Γ.g.nH
  step : Γ.WilsonStep s.a far
  stop : Γ.IsCutEikonal far
  emission : Γ.g.vtx (Γ.g.pair s.c) = Γ.g.vtx far
  internal : Canon.isCut Γ s.c = false

/-- **[G.38]** Wilson exchange with the actual PDF eikonal factors.
Non-metric line ends use the supplied longitudinal contraction. -/
noncomputable def wilsonExchange (t : Term Γ) (p : VirtualWilson Γ) (g : ℝ)
    (color : Fin Γ.g.nH → Model.SM.Adj) (plus transverse : ℂ)
    (other : HardSplit Γ → GEnd → GEnd → ℂ) (H : HardSplit Γ) (η : ℝ) : ℂ :=
  eikLinesD t H η * contractTerms (other H)
    (p.s.mixedTensor g color p.s.a p.far plus transverse) (gluonTermsD t H η p.s.c)

/-- **[G.38]** For an unmarked Feynman-gauge exchange the longitudinal
coefficient vanishes. The shared metric pairs the Wilson plus with a
missing minus component at the contact. -/
theorem wilsonExchange_zero (t : Term Γ) (p : VirtualWilson Γ) (g : ℝ)
    (color : Fin Γ.g.nH → Model.SM.Adj) (plus transverse : ℂ)
    (other : HardSplit Γ → GEnd → GEnd → ℂ) (H : HardSplit Γ) (η : ℝ)
    (gauge : t.kin.gaugeParam = 1) (l : t.gnum p.s.c = .feynman)
    (r : t.gnum (Γ.g.pair p.s.c) = .feynman) :
    wilsonExchange t p g color plus transverse other H η = 0 := by
  simp [wilsonExchange, gluonTermsD, p.internal, l, r, gauge, contractTerms,
    mixedTensor_zero]

/-- **[G.38]** Virtual Wilson exchange remains zero with all scalar
weights and the opposite endpoint included, before removing the regulator. -/
theorem wilsonLoop_zero (t : Term Γ) (p : VirtualWilson Γ) (g : ℝ)
    (color : Fin Γ.g.nH → Model.SM.Adj) (plus transverse : ℂ)
    (other : HardSplit Γ → GEnd → GEnd → ℂ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (weight : HardSplit Γ → ℝ → ℂ → ℂ)
    (gauge : t.kin.gaugeParam = 1) (l : t.gnum p.s.c = .feynman)
    (r : t.gnum (Γ.g.pair p.s.c) = .feynman) :
    virtualLoop radialDimReg t L c (fun H η d =>
      weight H η d * wilsonExchange t p g color plus transverse other H η) ε = 0 := by
  apply virtual_zero
  intro H η d
  rw [wilsonExchange_zero t p g color plus transverse other H η gauge l r, mul_zero]

/-- **[G.38]** Two uncut Feynman-gauge gluons after the three-gluon
contact reduction. The two factors of ∓i give −1 on either side.
The local numerator depends on external data and dimension only. -/
noncomputable def twoGluonExchange (t : Term Γ) (i j : Fin Γ.g.nH)
    (localFactor : ℂ → ℂ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  -(localFactor d) /
    (Model.SM.feynmanDenom (Γ.side (Γ.g.vtx i)) (sqD t H i) η *
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx j)) (sqD t H j) η)

/-- **[G.38]** The two regulated denominators give exact radial degree
−4. This proof does not cancel any possibly singular line denominator. -/
theorem twoGluon_scale (t : Term Γ) (i j : Fin Γ.g.nH) (localFactor : ℂ → ℂ)
    (H K : HardSplit Γ) (ρ η : ℝ) (d : ℂ) (hr : ρ ≠ 0)
    (hi : sqD t H i = (ρ : ℂ)^2 * sqD t K i)
    (hj : sqD t H j = (ρ : ℂ)^2 * sqD t K j) :
    twoGluonExchange t i j localFactor H η d =
      (ρ : ℂ)^(-4 : ℤ) * twoGluonExchange t i j localFactor K ((ρ^2)⁻¹ * η) d := by
  unfold twoGluonExchange
  rw [hi, hj, feynmanDenom_ray hr, feynmanDenom_ray hr]
  simp only [div_eq_mul_inv, mul_inv, zpow_neg, zpow_ofNat]
  ring

/-- **[G.38]** Radial continuation kills the virtual three-gluon exchange
at a pinned collinear point with unsubstituted internal momenta. -/
theorem twoGluonLoop_zero (t : Term Γ) (i j : Fin Γ.g.nH) (localFactor : ℂ → ℂ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (hi : t.lsub i = MomSub.id Γ) (hj : t.lsub j = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ k, (L k).minus = 0 ∧ (L k).perp = 0) :
    virtualLoop radialDimReg t L c (twoGluonExchange t i j localFactor) ε = 0 := by
  apply virtualLoop_eq_zero_of_radial
  intro slope lines bps B _ lp _
  apply pdfVirtual_single_power
  refine ⟨fun ρ lm η => twoGluonExchange t i j localFactor
    (hardPoint L c lp lm ρ) η (4 - 2 * ε), ?_, ?_⟩
  · intro ρ hρ lm η
    exact twoGluon_scale t i j localFactor _ _ ρ η _ hρ.ne'
      (pdfSqD_scale t L c i lp lm ρ hi hq hL) (pdfSqD_scale t L c j lp lm ρ hj hq hL)
  · intro ρ _
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ)))

/-- **[G.38]** The virtual three-gluon topology has both contact gluons
running to the same cubic vertex, with the remaining leg on the target. -/
structure VirtualThree (Γ : CutGraph nf) where
  v : Fin Γ.g.nV
  contact : Γ.g.IsGluonContact v
  s : ContactSlots Γ v
  u : Fin Γ.g.nV
  cubic : Γ.g.kind u = .ggg
  same : Γ.side u = Γ.side v
  first : Γ.g.vtx (Γ.g.pair s.b) = u
  second : Γ.g.vtx (Γ.g.pair s.c) = u
  ext : Fin Γ.g.nH
  incident : Γ.g.vtx ext = u
  target : Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target

/-- **[G.38]** The full local three-gluon color sum with Feynman metric
propagators, on either side. The incoming data supply the all-outgoing
momenta in slot order and any remaining external factors. -/
noncomputable def threeExchange {V : Type*} [AddCommGroup V] [Module ℂ V]
    (t : Term Γ) (ports : VirtualThree Γ) (B : LinearMap.BilinForm ℂ V)
    (g : ℝ) (a b : Model.SM.Adj) (n j e : V) (p : HardSplit Γ → Fin 3 → V)
    (weight : ℂ → ℂ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  twoGluonExchange t ports.s.b ports.s.c (fun D => weight D *
    Chain.sideConj (Γ.side ports.v)
      (∑ i, ∑ k, threeContact B g a i k b n j e (p H))) H η d

/-- **[G.38]** For conserved plus momentum and a fixed external leg the
three-gluon vertex reduces before integration, leaving only the two
propagators to scale. This is the Feynman metric contribution. -/
theorem threeLoop_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (t : Term Γ) (ports : VirtualThree Γ) (B : LinearMap.BilinForm ℂ V)
    (g : ℝ) (a b : Model.SM.Adj) (n j e : V) (p : HardSplit Γ → Fin 3 → V)
    (weight : ℂ → ℂ) (P : ℂ)
    (nj : B n j = 0) (jn : B j n = 0) (ne : B n e = 0)
    (flow : ∀ H, B n (p H 0) + B n (p H 1) + B n (p H 2) = 0)
    (external : ∀ H, B n (p H 2) = P)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (ε : ℂ)
    (hi : t.lsub ports.s.b = MomSub.id Γ) (hj : t.lsub ports.s.c = MomSub.id Γ)
    (hq : t.kin.q.minus = 0 ∧ t.kin.q.perp = 0)
    (hL : ∀ k, (L k).minus = 0 ∧ (L k).perp = 0) :
    virtualLoop radialDimReg t L c (threeExchange t ports B g a b n j e p weight) ε = 0 := by
  let f := fun D => weight D * Chain.sideConj (Γ.side ports.v)
    ((if a = b then (3 : ℂ) else 0) * (3 * (g : ℂ)^2 * B j e * P))
  have he : threeExchange t ports B g a b n j e p weight =
      twoGluonExchange t ports.s.b ports.s.c f := by
    funext H η d
    unfold threeExchange
    rw [threeContact_sum B g a b n j e (p H) nj jn ne (flow H), external]
  rw [he]
  exact twoGluonLoop_zero t _ _ f L c ε hi hj hq hL

/-- **[G.38]** Close the two color slots of the production quark vertex
inside the virtual integral. Only the common weight is pulled through the
internal color sum. It can still depend on the gluon color and loop point. -/
theorem quarkRuleLoop_zero (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (th : QCDTheory) (f : Fin th.nf) (left : Bool) (a : ℕ → Model.SM.Adj)
    (weight : HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ) :
    let zero : ℕ → Fin 4 → ℂ := fun _ => 0
    match Model.SM.lineRule th (4 * Real.pi) 1 0 left (.qqg f) zero zero 0 with
    | some (_, col) => virtualLoop radialDimReg t L c (fun H η d =>
        ∑ i, ∑ j, weight H η d * col a i j * (if i = j then (1 : ℂ) else 0)) ε = 0
    | none => False := by
  dsimp only [Model.SM.lineRule]
  apply virtual_zero
  intro H η d
  exact close_quark_rule th f left a (weight H η d)

/-- **[G.38]** The paired ghost vertex from the generated model vanishes
inside the virtual integral even for color-dependent scalar weights. -/
theorem ghostLoop_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (B : LinearMap.BilinForm ℂ V) (g : ℝ) (a : Model.SM.Adj)
    (x p : HardSplit Γ → Fin 3 → V)
    (weight : Model.SM.Adj → HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ) :
    virtualLoop radialDimReg t L c (fun H η d => ∑ b,
      weight b H η d * Model.SM.ghost B g 1 ![b,b,a] (x H) (p H)) ε = 0 := by
  apply virtual_zero
  intro H η d
  simp only [close_ghost_vertex, mul_zero]
  simp

end DISFact.GluonPDF
