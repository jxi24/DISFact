import DISFact.Assembly.WilsonTwoPole
import DISFact.Assembly.WilsonTwoMatch
import DISFact.Assembly.OrderOneWardSlice

/-!
# [P4.h12.b] The target amplitude with two gluons on the pole slices

The four-leg target amplitude of the graphs with two target K gluons and of their PDF partners `wilG`, contracted with `n` on both
gluon legs, `γ⁺/2` on the quark legs and the colour matrices along the quark flow. At fixed total plus momentum `A` it is a function
of the two pole variables. `TwoGluonPoleRegular` is the property of the target that the η → 0⁺ limit needs and that H3 has to give
(B161); the limits below have it as an explicit hypothesis.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h12.b.d7]** Labels of the four target legs: colours of the left and the right quark leg and of the gluons `1`, `2`; Dirac
labels of the quark legs, Lorentz labels of the gluons. Gluon `1` is the one that follows the left current on the quark line of the
DIS graph (vertex `x`), gluon `2` the other one (`y`). -/
abbrev TwoIdx : Type := (Fin 3 × Fin 3 × Fin 8 × Fin 8) × (Fin 4 × Fin 4 × Fin 4 × Fin 4)

/-- **[P4.h12.b.d8]** The four-leg target amplitude in the slot order of [GE.E11], for the gluon placement `c` (`some b`: both on side
`b`; `none`: gluon `1` left, gluon `2` right). `K` is the total momentum on each side of the cut, `g₁`, `g₂` the gluon momenta. -/
noncomputable def twoAmp (T : TargetSubgraph nf) (q q' : FieldKind nf) (Q : Fin 4 → Fin 3 → q.spinIdx × q.colorIdx)
    (Q' : Fin 4 → Fin 3 → q'.spinIdx × q'.colorIdx) : Option Bool → LC → LC → LC → TwoIdx → ℂ
  | some true, K, g₁, g₂, x => T.amp [(q, true), (.gluon, true), (.gluon, true), (q', false)]
      ![lcSub (lcSub K g₁) g₂, g₁, g₂, K]
      (Fin.cons (Q x.2.1 x.1.1).1 (Fin.cons x.2.2.2.1 (Fin.cons x.2.2.2.2 (Fin.cons (Q' x.2.2.1 x.1.2.1).1 finZeroElim))))
      (Fin.cons (Q x.2.1 x.1.1).2 (Fin.cons x.1.2.2.1 (Fin.cons x.1.2.2.2 (Fin.cons (Q' x.2.2.1 x.1.2.1).2 finZeroElim))))
  | some false, K, g₁, g₂, x => T.amp [(q, true), (q', false), (.gluon, false), (.gluon, false)]
      ![K, lcSub (lcSub K g₁) g₂, g₁, g₂]
      (Fin.cons (Q x.2.1 x.1.1).1 (Fin.cons (Q' x.2.2.1 x.1.2.1).1 (Fin.cons x.2.2.2.1 (Fin.cons x.2.2.2.2 finZeroElim))))
      (Fin.cons (Q x.2.1 x.1.1).2 (Fin.cons (Q' x.2.2.1 x.1.2.1).2 (Fin.cons x.1.2.2.1 (Fin.cons x.1.2.2.2 finZeroElim))))
  | none, K, g₁, g₂, x => T.amp [(q, true), (.gluon, true), (q', false), (.gluon, false)]
      ![lcSub K g₁, g₁, lcSub K g₂, g₂]
      (Fin.cons (Q x.2.1 x.1.1).1 (Fin.cons x.2.2.2.1 (Fin.cons (Q' x.2.2.1 x.1.2.1).1 (Fin.cons x.2.2.2.2 finZeroElim))))
      (Fin.cons (Q x.2.1 x.1.1).2 (Fin.cons x.1.2.2.1 (Fin.cons (Q' x.2.2.1 x.1.2.1).2 (Fin.cons x.1.2.2.2 finZeroElim))))

/-- **[P4.h12.b.d8a]** [P4.h12.b.d8] for the quark (`anti = false`) and the antiquark target line of flavour `f`. -/
noncomputable def twoAmpF (T : TargetSubgraph nf) (f : Fin nf) (anti : Bool) (c : Option Bool) (K g₁ g₂ : LC) (x : TwoIdx) : ℂ :=
  if anti then twoAmp T (.antiquark f) (.quark f) (fun s a => (s, a)) (fun s a => (s, a)) c K g₁ g₂ x
  else twoAmp T (.quark f) (.antiquark f) (fun s a => (s, a)) (fun s a => (s, a)) c K g₁ g₂ x

/-- **[P4.h12.b.d9]** Colour matrix element `T^{a₂} T^{a₁}` along the quark flow; for an antiquark target line the flow starts at the
right leg and passes gluon `2` first. -/
noncomputable def twoColor (anti : Bool) (x : TwoIdx) : ℂ :=
  let T₁ := Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.1)
  let T₂ := Model.SM.eikonalColor (adjOf (nf := 0) .gluon x.1.2.2.2)
  if anti then ∑ c, T₁ x.1.1 c * T₂ c x.1.2.1 else ∑ c, T₂ x.1.2.1 c * T₁ c x.1.1

/-- **[P4.h12.b.d10]** Contracted four-leg amplitude: `n·A` for both gluons, `γ⁺/2` between the quark legs. -/
noncomputable def twoSum (T : TargetSubgraph nf) (f : Fin nf) (anti : Bool) (c : Option Bool) (K g₁ g₂ : LC) : ℂ :=
  ∑ x : TwoIdx, twoColor anti x * twoAmpF T f anti c K g₁ g₂ x *
    (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot x.2.2.2.2) * wardProj anti x.2.1 x.2.2.1 x.2.2.2.1)

/-- **[P4.h12.b.d11]** Minus and transverse components of `K`, `g₁`, `g₂`. -/
abbrev TwoVar : Type := (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2))

/-- **[P4.h12.b.d12]** Plus momenta `(g₁⁺, g₂⁺)` from the pole variables `(s, t)`: `s` is the plus momentum of both gluons and `t` that
of the gluon next to the cut for two gluons on one side; `s = g₁⁺`, `t = g₂⁺` for one gluon on each side. -/
def polePlus : Option Bool → ℝ → ℝ → ℝ × ℝ
  | some true, s, t => (s - t, t)
  | some false, s, t => (t, s - t)
  | none, s, t => (s, t)

/-- **[P4.h12.b.d13]** [P4.h12.b.d10] on the slice `K⁺ = A` as a function of the pole variables. -/
noncomputable def twoSlice (T : TargetSubgraph nf) (f : Fin nf) (anti : Bool) (c : Option Bool) (A : ℝ) (y : TwoVar) (s t : ℝ) : ℂ :=
  twoSum T f anti c ⟨A, y.1.1, y.1.2⟩ ⟨(polePlus c s t).1, y.2.1.1, y.2.1.2⟩ ⟨(polePlus c s t).2, y.2.2.1, y.2.2.2⟩

/-- **[P4.h12.b.d14] What the pole limit needs from the target** (B161): for every total plus momentum `A` inside the support, every
flavour, both flows and the three placements of the gluons, the contracted amplitude is regular at the two poles [P4.h12.b.d1]. -/
def TwoGluonPoleRegular (T : TargetSubgraph nf) : Prop :=
  ∀ (f : Fin nf) (anti : Bool) (c : Option Bool) (A : ℝ), 0 < A → A < T.Pplus →
    ∃ a : ℝ, 0 < a ∧ TwoPoleRegular a (volume : Measure TwoVar) (twoSlice T f anti c A)

/-- **[P4.h12.b.9]** The poles [P4.h12.b.d5] in the pole variables: `s` on side `c.getD true`, `t` on side `c.getD false`. -/
theorem twoPoles_eq (c : Option Bool) (η s t : ℝ) :
    twoPoles c η (if c = none then (polePlus c s t).1 else (polePlus c s t).1 + (polePlus c s t).2)
        (if c = some true then (polePlus c s t).2 else (polePlus c s t).1)
        (if c = none then (polePlus c s t).2 else (polePlus c s t).1 + (polePlus c s t).2) =
      wardKernel (c.getD true) η s * wardKernel (c.getD false) η t := by
  rcases c with _ | _ | _
  · simp [twoPoles, polePlus]
  · simp [twoPoles, polePlus, mul_comm]
  · simp [twoPoles, polePlus]

/-- **[P4.h12.b.10] The pole limit of the region term is the constant times the pole limit of the PDF graph**, for a target with
[P4.h12.b.d14]: `V η` is the DIS side, with the poles at `η/r`, `r = 2q̂⁻`; the right side has the poles of the Wilson line at `η`. -/
theorem limUnder_twoSlice {T : TargetSubgraph nf} (hT : TwoGluonPoleRegular T) (f : Fin nf) (anti : Bool) (c : Option Bool) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) (C : ℂ) {r : ℝ} (hr : 0 < r) {V : ℝ → ℂ}
    (hV : ∀ η : ℝ, 0 < η → V η = C * ∫ q : TwoVar × ℝ × ℝ, wardKernel (c.getD true) (η / r) q.2.1 *
      wardKernel (c.getD false) (η / r) q.2.2 * twoSlice T f anti c A q.1 q.2.1 q.2.2) :
    limUnder (𝓝[>] (0 : ℝ)) V = C * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => ∫ q : TwoVar × ℝ × ℝ,
      wardKernel (c.getD true) η q.2.1 * wardKernel (c.getD false) η q.2.2 * twoSlice T f anti c A q.1 q.2.1 q.2.2 := by
  obtain ⟨a, ha, h⟩ := hT f anti c A hA hAP
  exact limUnder_twoPole ha h _ _ C hr hV

end OrderTwo

end DISFact
