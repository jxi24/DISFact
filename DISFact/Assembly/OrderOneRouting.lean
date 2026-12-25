import DISFact.Assembly.OrderOneRelabelWilson

/-! # Loop variables of the order-one representatives

Measure-preserving changes of two loop variables, the flows of a two-loop graph, and routing
independence of the one-emission Wilson integral at the pinned loop [P4.h8.r2.h5]. -/

namespace DISFact

namespace OrderOne

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

/-! ### Measure-preserving changes of two variables -/

section Shear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **[P4.h8.m.h1]** A sign and a shift preserve a Haar measure. -/
theorem measurePreserving_sign_shift (ν : Measure E) [ν.IsAddRightInvariant] [ν.IsNegInvariant]
    (u : ℝ) (hu : u = 1 ∨ u = -1) (c : E) :
    MeasurePreserving (fun z : E => u • z + c) ν ν := by
  rcases hu with rfl | rfl
  · simpa using measurePreserving_add_right ν c
  · have e : (fun z : E => (-1 : ℝ) • z + c) = (fun z => z + c) ∘ Neg.neg := by
      funext z; simp
    rw [e]
    exact (measurePreserving_add_right ν c).comp (Measure.measurePreserving_neg ν)

/-- **[P4.h8.m.d4]** Shear of a pair of loop variables: the second one gets a sign and a shift that
depends on the first. -/
def shear (u : ℝ) (hu : u = 1 ∨ u = -1) (c : E → E) (hc : Continuous c) : (E × E) ≃ₜ (E × E) where
  toFun p := (p.1, u • p.2 + c p.1)
  invFun p := (p.1, u • (p.2 - c p.1))
  left_inv p := by rcases hu with rfl | rfl <;> simp
  right_inv p := by rcases hu with rfl | rfl <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **[P4.h8.m.h2]** The shear preserves `μ ⊗ ν`, so it can be removed from an integral of any
function. -/
theorem integral_shear (μ ν : Measure E) [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    [ν.IsNegInvariant] (u : ℝ) (hu : u = 1 ∨ u = -1) (c : E → E) (hc : Continuous c)
    (F : E → E → ℂ) :
    ∫ p : E × E, F p.1 (u • p.2 + c p.1) ∂(μ.prod ν) = ∫ p : E × E, F p.1 p.2 ∂(μ.prod ν) := by
  have hm : MeasurePreserving (shear u hu c hc) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun a z => u • z + c a)
      (by fun_prop) (ae_of_all _ fun a => (measurePreserving_sign_shift ν u hu (c a)).map_eq)
  exact hm.integral_comp (shear u hu c hc).measurableEmbedding fun p => F p.1 p.2

end Shear

/-- **[P4.h8.m.h3]** Two loop variables, each with its measure, as a pair with a chosen one first. -/
theorem integral_two_loops {E : Type*} [MeasurableSpace E] (μ : Fin 2 → Measure E)
    [∀ i, SigmaFinite (μ i)] (j : Fin 2) (F : E → E → ℂ) :
    ∫ ℓ : Fin 2 → E, F (ℓ j) (ℓ (1 - j)) ∂(Measure.pi μ) =
      ∫ p : E × E, F p.1 p.2 ∂((μ j).prod (μ (1 - j))) := by
  have h := measurePreserving_piFinTwo (α := fun _ => E) μ
  have h0 := fun G : E × E → ℂ =>
    h.integral_comp (MeasurableEquiv.piFinTwo fun _ => E).measurableEmbedding G
  fin_cases j
  · exact h0 fun p => F p.1 p.2
  · refine (h0 fun p => F p.2 p.1).trans ?_
    exact integral_prod_swap (μ := μ 1) (ν := μ 0) (fun p : E × E => F p.1 p.2)

/-- **[P4.h8.m.h2a]** Lebesgue measure on `(ℓ⁺, ℓ_T)` is invariant under translations and sign. -/
theorem momentum_volume_invariant : (volume : Measure LF.Momentum).IsAddRightInvariant ∧
    (volume : Measure LF.Momentum).IsNegInvariant := by
  constructor
  · have h : ((volume : Measure ℝ).prod
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddRightInvariant := inferInstance
    exact h
  · exact ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))).map_eq⟩

/-- **[P4.h8.m.d5]** Full loop momenta from light-front variables and minus components. -/
def loopLC {N : ℕ} (ℓ : Fin N → LF.Momentum) (x : Fin N → ℝ) : Fin N → LC :=
  fun i => ⟨(ℓ i).1, x i, (ℓ i).2⟩

/-- **[P4.h8.m.h5]** Two integrands on two-loop spaces that agree when the first loops agree and the
second ones differ by a sign and a multiple of the first have the same integral, for any measure on
the first loop. -/
theorem integral_pinned_change (m m' : Fin 2 → Measure LF.Momentum) [∀ i, SigmaFinite (m i)]
    [∀ i, SigmaFinite (m' i)] (j j' : Fin 2) (h1 : m j = m' j') (h2 : m (1 - j) = volume)
    (h2' : m' (1 - j') = volume) (v u : ℝ) (hu : u = 1 ∨ u = -1) (Ψ Ψ' : (Fin 2 → LC) → ℂ)
    (h : ∀ L L' : Fin 2 → LC, L' j' = L j →
      L' (1 - j') = ⟨u * (L (1 - j)).plus + v * (L j).plus,
        u * (L (1 - j)).minus + v * (L j).minus, u • (L (1 - j)).perp + v • (L j).perp⟩ →
      Ψ L = Ψ' L') :
    ∫ ℓ, (∫ x : Fin 2 → ℝ, Ψ (loopLC ℓ x)) ∂(Measure.pi m) =
      ∫ ℓ, (∫ x : Fin 2 → ℝ, Ψ' (loopLC ℓ x)) ∂(Measure.pi m') := by
  classical
  let G : LF.Momentum → LF.Momentum → ℝ → ℝ → ℂ := fun K z a b =>
    Ψ' fun i => if i = j' then ⟨K.1, a, K.2⟩ else ⟨z.1, b, z.2⟩
  let H : LF.Momentum → LF.Momentum → ℂ := fun K z =>
    ∫ p : ℝ × ℝ, G K z p.1 p.2 ∂((volume : Measure ℝ).prod volume)
  have hne : ∀ i : Fin 2, 1 - i ≠ i := by intro i; fin_cases i <;> simp
  have hcov : ∀ i k : Fin 2, k = i ∨ k = 1 - i := by
    intro i k; fin_cases i <;> fin_cases k <;> simp
  have hvol : (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) = volume := rfl
  have e1 : ∀ ℓ : Fin 2 → LF.Momentum, ∫ x : Fin 2 → ℝ, Ψ' (loopLC ℓ x) = H (ℓ j') (ℓ (1 - j')) := by
    intro ℓ
    refine Eq.trans ?_ (integral_two_loops (fun _ => (volume : Measure ℝ)) j'
      (G (ℓ j') (ℓ (1 - j'))))
    rw [hvol]
    refine integral_congr_ae (ae_of_all _ fun x => congrArg Ψ' (funext fun i => ?_))
    rcases hcov j' i with rfl | rfl
    · simp [loopLC]
    · simp [loopLC, hne]
  have e2 : ∀ ℓ : Fin 2 → LF.Momentum, ∫ x : Fin 2 → ℝ, Ψ (loopLC ℓ x) =
      H (ℓ j) (u • ℓ (1 - j) + v • ℓ j) := by
    intro ℓ
    have s1 : ∫ x : Fin 2 → ℝ, Ψ (loopLC ℓ x) =
        ∫ x : Fin 2 → ℝ, G (ℓ j) (u • ℓ (1 - j) + v • ℓ j) (x j) (u • x (1 - j) + v • x j)
          ∂(Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) := by
      rw [hvol]
      refine integral_congr_ae (ae_of_all _ fun x => h _ _ ?_ ?_)
      · simp [loopLC]
      · simp [loopLC, hne]
    refine s1.trans ?_
    refine (integral_two_loops (fun _ => (volume : Measure ℝ)) j
      (fun a b => G (ℓ j) (u • ℓ (1 - j) + v • ℓ j) a (u • b + v • a))).trans ?_
    exact integral_shear volume volume u hu (fun a => v • a) (by fun_prop)
      (G (ℓ j) (u • ℓ (1 - j) + v • ℓ j))
  simp only [e1, e2]
  refine (integral_two_loops m j (fun K z => H K (u • z + v • K))).trans
    (Eq.trans ?_ (integral_two_loops m' j' H).symm)
  rw [h2, h2', h1]
  obtain ⟨i1, i2⟩ := momentum_volume_invariant
  exact integral_shear (E := LF.Momentum) (m' j') (volume : Measure LF.Momentum) u hu
    (fun K => v • K) (by fun_prop) H

/-- **[P4.h8.m.h5a]** [P4.h8.m.h5] with the number of loops known to be two and the second loops
named. -/
theorem integral_pinned_change' {N : ℕ} (hN : N = 2) (m m' : Fin N → Measure LF.Momentum)
    [∀ i, SigmaFinite (m i)] [∀ i, SigmaFinite (m' i)] (j i j' i' : Fin N) (hij : i ≠ j)
    (hij' : i' ≠ j') (h1 : m j = m' j') (h2 : m i = volume) (h2' : m' i' = volume) (v u : ℝ)
    (hu : u = 1 ∨ u = -1) (Ψ Ψ' : (Fin N → LC) → ℂ)
    (h : ∀ L L' : Fin N → LC, L' j' = L j →
      L' i' = ⟨u * (L i).plus + v * (L j).plus, u * (L i).minus + v * (L j).minus,
        u • (L i).perp + v • (L j).perp⟩ → Ψ L = Ψ' L') :
    ∫ ℓ, (∫ x : Fin N → ℝ, Ψ (loopLC ℓ x)) ∂(Measure.pi m) =
      ∫ ℓ, (∫ x : Fin N → ℝ, Ψ' (loopLC ℓ x)) ∂(Measure.pi m') := by
  subst hN
  have hcov : ∀ a b : Fin 2, b ≠ a → b = 1 - a := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  obtain rfl := hcov j i hij
  obtain rfl := hcov j' i' hij'
  exact integral_pinned_change m m' j j' h1 h2 h2' v u hu Ψ Ψ' h

/-! ### Flows of a two-loop graph -/

variable {nf : ℕ}

/-- **[P4.h8.m.d6]** Conserved integer flow without sources. -/
def IsFlow (Γ : CutGraph nf) (S : Fin Γ.g.nH → ℤ) : Prop :=
  (∀ e, S (Γ.g.pair e) = -S e) ∧ ∀ v, ∑ e ∈ Γ.g.halfEdgesAt v, S e = 0

/-- **[P4.h8.m.h6]** Flows are closed under integer combinations. -/
theorem IsFlow.comb {Γ : CutGraph nf} {S T : Fin Γ.g.nH → ℤ} (hS : IsFlow Γ S) (hT : IsFlow Γ T)
    (x y : ℤ) : IsFlow Γ (fun e => x * S e + y * T e) := by
  refine ⟨fun e => by simp only [hS.1, hT.1]; ring, fun v => ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS.2, hT.2]
  ring

/-- **[P4.h8.m.h7]** Each loop of a routing is a flow. -/
theorem isFlow_loop {Γ : CutGraph nf} (R : MomentumRouting Γ) (j : Fin Γ.g.loops) :
    IsFlow Γ (fun e => R.loopCoeff e j) := by
  refine ⟨fun e => congrFun (R.pair_loop e) j, fun v => ?_⟩
  have h := congrFun (R.cons_loop v) j
  rwa [Finset.sum_apply] at h

/-- **[P4.h8.m.h8]** If flows are fixed by two half-edges `a`, `b`, a flow is the combination of two
flows dual to `c₀`, `c₁` with its values there. -/
theorem flow_basis {Γ : CutGraph nf} {a b : Fin Γ.g.nH}
    (hdet : ∀ S, IsFlow Γ S → S a = 0 → S b = 0 → ∀ e, S e = 0) {C₀ C₁ : Fin Γ.g.nH → ℤ}
    (h₀ : IsFlow Γ C₀) (h₁ : IsFlow Γ C₁) {c₀ c₁ : Fin Γ.g.nH} (h00 : C₀ c₀ = 1) (h01 : C₀ c₁ = 0)
    (h10 : C₁ c₀ = 0) (h11 : C₁ c₁ = 1) {S : Fin Γ.g.nH → ℤ} (hS : IsFlow Γ S) (e : Fin Γ.g.nH) :
    S e = S c₀ * C₀ e + S c₁ * C₁ e := by
  let T : Fin Γ.g.nH → ℤ := fun e => 1 * S e + (-1) * (S c₀ * C₀ e + S c₁ * C₁ e)
  have hT : IsFlow Γ T := hS.comb (h₀.comb h₁ _ _) 1 (-1)
  have t0 : T c₀ = 0 := by simp only [T, h00, h10]; ring
  have t1 : T c₁ = 0 := by simp only [T, h01, h11]; ring
  let D : ℤ := C₀ a * C₁ b - C₁ a * C₀ b
  let p : ℤ := T a * C₁ b - C₁ a * T b
  let q : ℤ := C₀ a * T b - T a * C₀ b
  have hU := hdet _ (hT.comb (h₀.comb h₁ p q) D (-1)) (by simp only [D, p, q]; ring)
    (by simp only [D, p, q]; ring)
  have hp : p = 0 := by
    have := hU c₀
    simp only [t0, h00, h10] at this
    linarith
  have hq : q = 0 := by
    have := hU c₁
    simp only [t1, h01, h11] at this
    linarith
  have hD : D ≠ 0 := by
    intro hD
    have hD' : C₀ a * C₁ b - C₁ a * C₀ b = 0 := hD
    have hV := hdet _ (h₀.comb h₁ (C₁ b) (-(C₀ b))) (by linarith) (by ring)
    have hW := hdet _ (h₀.comb h₁ (C₁ a) (-(C₀ a))) (by ring) (by linarith)
    have v1 := hV c₁
    have w1 := hW c₁
    simp only [h01, h11] at v1 w1
    have := hdet _ h₀ (by linarith) (by linarith) c₀
    rw [h00] at this
    exact one_ne_zero this
  have hTe : T e = 0 := by
    have := hU e
    simp only [hp, hq] at this
    have h' : D * T e = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left hD
  simp only [T] at hTe
  linarith

/-- **[P4.h8.m.h9]** Flows of the Wilson graph [P4.h8.d2] are fixed by the legs `0` and `2`. -/
theorem flow_det_wilson (f : Fin nf) (left anti : Bool) (S : Fin 10 → ℤ)
    (hS : IsFlow (orderOneWilsonGraph f left anti) S) (h0 : S 0 = 0) (h2 : S 2 = 0) (e : Fin 10) :
    S e = 0 := by
  obtain ⟨hp, hv⟩ := hS
  have p0 : S 3 = -S 0 := hp (0 : Fin 10)
  have p1 : S 5 = -S 1 := hp (1 : Fin 10)
  have p2 : S 9 = -S 2 := hp (2 : Fin 10)
  have p3 : S 7 = -S 4 := hp (4 : Fin 10)
  have p4 : S 8 = -S 6 := hp (6 : Fin 10)
  have s0 : (orderOneWilsonGraph f left anti).g.halfEdgesAt (0 : Fin 4) =
      ({0, 1, 2} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s1 : (orderOneWilsonGraph f left anti).g.halfEdgesAt (1 : Fin 4) =
      ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (orderOneWilsonGraph f left anti).g.halfEdgesAt (2 : Fin 4) =
      ({5, 6} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v0 := hv (0 : Fin 4)
  have v1 := hv (1 : Fin 4)
  have v2 := hv (2 : Fin 4)
  rw [s0, Finset.sum_insert (show (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10)) by decide),
    Finset.sum_pair (show (1 : Fin 10) ≠ 2 by decide)] at v0
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s2, Finset.sum_pair (show (5 : Fin 10) ≠ 6 by decide)] at v2
  have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by
    fin_cases e <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-! ### The Wilson integral at the pinned loop -/

/-- **[P4.h8.r2.h2]** Left half-edge of the cut Wilson line of [P4.h8.d2]. -/
def wilsonCutEnd (left : Bool) : Fin 10 := if left then 8 else 4

/-- **[P4.h8.r2.h3]** It is on the cut Wilson line, left of the cut. -/
theorem wilsonCutEnd_cut (f : Fin nf) (left anti : Bool) :
    Canon.cutWilson (orderOneWilsonGraph f left anti) (wilsonCutEnd left) = true ∧
      (orderOneWilsonGraph f left anti).side
        ((orderOneWilsonGraph f left anti).g.vtx (wilsonCutEnd left)) = true := by
  cases left <;> cases anti <;> exact ⟨rfl, rfl⟩

/-- **[P4.h8.r2.h44]** [GE.E29] of a term without cut lines, without `hardPlus` and with every loop
through the target: the Lebesgue integral over all minus components. -/
theorem termEvalDAt_of_noCut {Γ : CutGraph nf} (t : Term Γ) (hc : cutReps (Γ := Γ) = [])
    (hp : t.hardPlus = none) (hv : ∀ j, tgtLoop t j = true) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt t false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      ∫ x : Fin Γ.g.loops → ℝ,
        preIntegrandD t ⟨0, fun j => ⟨(ℓ j).1, x j, (ℓ j).2⟩, 0, true⟩ η (4 - 2 * ε) := by
  have hs : solveLoops t = [] := solveLoops_of_noCut t hc
  have hcl : ∀ j, cutLoop t j = false := fun j => by simp [cutLoop, hs]
  rw [termEvalDAt_of_virtFree t false 0 0 ℓ η ε (fun j => by simp [virtFree, hv]),
    cutJac_orderOneWilson t ℓ hc]
  simp only [Bool.false_eq_true, ite_false, mul_one, Complex.ofReal_one, hardMap_of_none t hp,
    one_mul]
  refine congrArg _ ?_
  let e : Fin Γ.g.loops ≃ FreeLoop t := (Equiv.subtypeUnivEquiv hcl).symm
  have hm := volume_measurePreserving_piCongrLeft (fun _ : FreeLoop t => ℝ) e
  refine (hm.integral_comp' (fun m : FreeLoop t → ℝ =>
    preIntegrandD t ⟨0, assembleD t 0 0 ℓ m, 0, true⟩ η (4 - 2 * ε))).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  refine congrArg (fun L => preIntegrandD t ⟨0, L, 0, true⟩ η (4 - 2 * ε)) (funext fun j => ?_)
  unfold assembleD
  have h1 : (MeasurableEquiv.piCongrLeft (fun _ : FreeLoop t => ℝ) e x) (e j) = x j :=
    Equiv.piCongrLeft_apply_apply (fun _ : FreeLoop t => ℝ) e x j
  simp only [hcl j, Bool.false_eq_true, dite_false]
  exact congrArg (fun y => LC.mk (ℓ j).1 y (ℓ j).2) h1

/-- **[P4.h8.r2.h48]** If the target legs span the loops, every loop passes the target. -/
theorem tgtLoop_of_spans {Γ : CutGraph nf} (t : Term Γ) (h : TargetSpans t.route)
    (j : Fin Γ.g.loops) : tgtLoop t j = true := by
  by_contra hx
  have h0 := h (Pi.single j 1) (fun e he => by
    have : t.route.loopCoeff e j = 0 := by
      by_contra hne
      exact hx (List.any_eq_true.2 ⟨e, List.mem_finRange _, by simp [he, hne]⟩)
    simp [Pi.single_apply, this])
  simpa using congrFun h0 j

/-- **[P4.h8.r2.h45]** The Wilson pre-integrand depends on the routing through the line momenta. -/
theorem preIntegrandD_wilson_congr (f : Fin nf) (left anti : Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (R R' : MomentumRouting (orderOneWilsonGraph f left anti))
    (L L' : FullLoop (orderOneWilsonGraph f left anti))
    (h : ∀ e, lineMomentum R k.q e L = lineMomentum R' k.q e L') (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η d := by
  have h1 := pdfPreIntegrandD_wilson_relabel_eq (σV := Equiv.refl _) (σH := Equiv.refl _)
    f left anti k hk R L η d
  have h2 := pdfPreIntegrandD_wilson_relabel_eq (σV := Equiv.refl _) (σH := Equiv.refl _)
    f left anti k hk R' L' η d
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hv : ∀ e, (Term.base k R).vertexMom e L = (Term.base k R').vertexMom e L' := by
    intro e
    simpa [Term.vertexMom, Term.base, MomSub.id_apply] using h e
  have ht : ∀ (σ : Assign (orderOneWilsonGraph f left anti)),
      targetFactor (Term.base k R) σ L (0 : Fin 4) =
        targetFactor (Term.base k R') σ L' (0 : Fin 4) := by
    intro σ
    have he : targetFactorEdges (Term.base k R) (0 : Fin 4) =
        targetFactorEdges (Term.base k R') (0 : Fin 4) := rfl
    unfold targetFactor
    rw [fermionOrderSign_congr he, he]
    refine congrArg (_ * ·) ?_
    unfold targetFactorOn
    simp only [hv]
    rfl
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) (Finset.sum_congr rfl fun σ _ =>
    congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (ht σ)) rfl)
  exact congrArg (fun p : LC => Model.SM.eikonalProp left p.plus η) (h (wilsonPropEnd left))

/-- **[P4.h8.r2.h46]** Line momenta of two routings of a two-loop graph without `q`, for loop
momenta matched on a common coordinate half-edge. The second return value is the unit. -/
theorem lineMomentum_change {Γ : CutGraph nf} (hL : Γ.g.loops = 2) {a b : Fin Γ.g.nH}
    (hdet : ∀ S, IsFlow Γ S → S a = 0 → S b = 0 → ∀ e, S e = 0) (R R' : MomentumRouting Γ)
    (hq : ∀ h, R.qCoeff h = 0) (hq' : ∀ h, R'.qCoeff h = 0) (j i j' i' : Fin Γ.g.loops)
    (hji : i ≠ j) (hji' : i' ≠ j') (hc : R.coord j = R'.coord j') :
    ∃ v u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ (q : LC) (L L' : FullLoop Γ), L' j' = L j →
      L' i' = ⟨u * (L i).plus + v * (L j).plus, u * (L i).minus + v * (L j).minus,
        (u : ℝ) • (L i).perp + (v : ℝ) • (L j).perp⟩ →
      ∀ e, lineMomentum R q e L = lineMomentum R' q e L' := by
  have hsum : ∀ (x y : Fin Γ.g.loops), y ≠ x → ∀ {M : Type} [AddCommMonoid M]
      (g : Fin Γ.g.loops → M), ∑ k, g k = g x + g y := by
    intro x y hxy M _ g
    have hu : (Finset.univ : Finset (Fin Γ.g.loops)) = {x, y} := by
      symm
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair hxy.symm, Fintype.card_fin, hL]
    rw [hu, Finset.sum_pair hxy.symm]
  have cc : ∀ (Q : MomentumRouting Γ) (x y : Fin Γ.g.loops), Q.loopCoeff (Q.coord x) y =
      if y = x then 1 else 0 := by
    intro Q x y
    rw [Q.coord_loop, Pi.single_apply]
  have key := fun x : Fin Γ.g.loops => flow_basis hdet (isFlow_loop R' j') (isFlow_loop R' i')
    (c₀ := R'.coord j') (c₁ := R'.coord i') (by rw [cc]; simp) (by rw [cc]; simp [hji'.symm])
    (by rw [cc]; simp [hji']) (by rw [cc]; simp) (isFlow_loop R x)
  have kj : ∀ e, R.loopCoeff e j =
      R'.loopCoeff e j' + R.loopCoeff (R'.coord i') j * R'.loopCoeff e i' := by
    intro e
    have := key j e
    rw [← hc, cc, ite_eq_left rfl, one_mul] at this
    exact this
  have ki : ∀ e, R.loopCoeff e i = R.loopCoeff (R'.coord i') i * R'.loopCoeff e i' := by
    intro e
    have := key i e
    rw [← hc, cc, ite_eq_right hji, zero_mul, zero_add] at this
    exact this
  refine ⟨R.loopCoeff (R'.coord i') j, R.loopCoeff (R'.coord i') i, ?_, ?_⟩
  · have h1 := ki (R.coord i)
    rw [cc, ite_eq_left rfl] at h1
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1.symm)
  · intro q L L' h1 h2 e
    have z : ∀ (Q : MomentumRouting Γ) (x y : Fin Γ.g.loops), y ≠ x → Q.qCoeff e = 0 →
        ∀ M : FullLoop Γ, lineMomentum Q q e M =
          ⟨Q.loopCoeff e x * (M x).plus + Q.loopCoeff e y * (M y).plus,
            Q.loopCoeff e x * (M x).minus + Q.loopCoeff e y * (M y).minus,
            (Q.loopCoeff e x : ℝ) • (M x).perp + (Q.loopCoeff e y : ℝ) • (M y).perp⟩ := by
      intro Q x y hxy hQ M
      simp only [lineMomentum, lcAdd, zlin, lcZsmul, hQ, Int.cast_zero, zero_mul, zero_smul,
        add_zero, hsum x y hxy]
    rw [z R j i hji (hq e) L, z R' j' i' hji' (hq' e) L', h1, h2, kj e, ki e]
    simp only [LC.mk.injEq]
    push_cast
    refine ⟨by ring, by ring, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    module

/-- **[P4.h8.r2.h47d]** The pinned plus component [GE.E31] by the coordinate test. -/
theorem pinPlus_of_eikCoord {Γ : CutGraph nf} (k : Kin nf) {a : Parton nf} {ξ : ℝ}
    (hk : k.pdf = some (a, ξ)) (R : MomentumRouting Γ) (j : Fin Γ.g.loops) :
    (eikCoord R j = true → Γ.side (Γ.g.vtx (R.coord j)) = true → R.qCoeff (R.coord j) = 0 →
        pinPlus (Term.base k R) j = some (ξ * k.T.Pplus)) ∧
      (eikCoord R j = false → pinPlus (Term.base k R) j = none) := by
  constructor
  · intro h1 h2 h3
    unfold pinPlus
    simp only [Term.base, hk, h1, h2, h3, ite_true, Int.cast_zero, zero_mul, sub_zero]
  · intro h1
    unfold pinPlus
    simp only [Term.base, hk, h1, Bool.false_eq_true, ite_false]

/-- **[P4.h8.r2.h47]** Pinned plus components [GE.E31] of the Wilson graph for a routing with the cut
Wilson half-edge as coordinate `j` and no `q`. -/
theorem pinPlus_wilson (f : Fin nf) (left anti : Bool) (k : Kin nf) {a : Parton nf} {ξ : ℝ}
    (hk : k.pdf = some (a, ξ)) (R : MomentumRouting (orderOneWilsonGraph f left anti))
    (hq : ∀ h, R.qCoeff h = 0) (j i : Fin (orderOneWilsonGraph f left anti).g.loops) (hij : i ≠ j)
    (hc : R.coord j = wilsonCutEnd left) :
    pinPlus (Term.base k R) j = some (ξ * k.T.Pplus) ∧ pinPlus (Term.base k R) i = none := by
  have hcut : eikCoord R j = true := by
    unfold eikCoord
    rw [hc]
    cases left <;> cases anti <;> rfl
  have hside : (orderOneWilsonGraph f left anti).side
      ((orderOneWilsonGraph f left anti).g.vtx (R.coord j)) = true := by
    rw [hc]
    exact (wilsonCutEnd_cut f left anti).2
  have hi : eikCoord R i = false := by
    rw [Bool.eq_false_iff]
    intro h
    unfold eikCoord at h
    have hcl : R.coord i = wilsonCutEnd left ∨
        R.coord i = (orderOneWilsonGraph f left anti).g.pair (wilsonCutEnd left) := by
      revert h
      generalize R.coord i = e
      revert e
      cases left <;> cases anti <;> intro e <;> fin_cases e <;>
        simp (config := {decide := true}) [wilsonCutEnd, FieldKind.dual, Canon.isCut]
    have h1 : R.loopCoeff (R.coord i) i = 1 := by rw [R.coord_loop]; simp
    have h2 : R.loopCoeff (wilsonCutEnd left) i = 0 := by
      rw [← hc, R.coord_loop]; simp [Pi.single_apply, hij]
    rcases hcl with h | h
    · rw [h, h2] at h1; exact zero_ne_one h1
    · rw [h, R.pair_loop, Pi.neg_apply, h2] at h1
      simp at h1
  exact ⟨(pinPlus_of_eikCoord k hk R j).1 hcut hside (hq _), (pinPlus_of_eikCoord k hk R i).2 hi⟩

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.r2.h5] Routing independence of the Wilson graph at the pinned loop.** For two
routings with the cut Wilson half-edge as a coordinate and no `q`, the pinned integrals agree at
fixed `η`: the other coordinates differ by a sign and a multiple of the pinned loop. -/
theorem integral_termEvalDAt_wilson_routing (f : Fin nf) (left anti : Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (R R' : MomentumRouting (orderOneWilsonGraph f left anti))
    (hc : ∃ j, R.coord j = wilsonCutEnd left) (hc' : ∃ j, R'.coord j = wilsonCutEnd left)
    (hq : ∀ h, R.qCoeff h = 0) (hq' : ∀ h, R'.qCoeff h = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R')) := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨j', hj'⟩ := hc'
  have hL : (orderOneWilsonGraph f left anti).g.loops = 2 := by simp [FGraph.loops]
  have hex : ∀ j : Fin (orderOneWilsonGraph f left anti).g.loops, ∃ i, i ≠ j := by
    rw [hL]
    intro j
    exact exists_ne j
  obtain ⟨i, hi⟩ := hex j
  obtain ⟨i', hi'⟩ := hex j'
  obtain ⟨v, u, hu, hmom⟩ := lineMomentum_change hL (a := (0 : Fin 10)) (b := (2 : Fin 10))
    (fun S hS h0 h2 e => flow_det_wilson f left anti S hS h0 h2 e) R R' hq hq' j
    i j' i' hi hi' (hj.trans hj'.symm)
  have hcr := (orderOneWard_cutReps f left anti).2
  have htl : ∀ (Q : MomentumRouting (orderOneWilsonGraph f left anti)) x,
      tgtLoop (Term.base k Q) x = true := fun Q x =>
    tgtLoop_of_spans (Term.base k Q) (targetSpans_wilson f left anti Q) x
  have hval : ∀ (Q : MomentumRouting (orderOneWilsonGraph f left anti)) ℓ,
      termEvalDAt (Term.base k Q) false 0 0 ℓ η ε = _ := fun Q ℓ =>
    termEvalDAt_of_noCut (Term.base k Q) hcr rfl (htl Q) ℓ η ε
  simp only [hval, integral_const_mul]
  refine congrArg _ ?_
  obtain ⟨p1, p2⟩ := pinPlus_wilson f left anti k hk R hq j i hi hj
  obtain ⟨p1', p2'⟩ := pinPlus_wilson f left anti k hk R' hq' j' i' hi'
    hj'
  let M : Option ℝ → Measure LF.Momentum := fun o => match o with
    | some x => (Measure.dirac x).prod volume
    | none => volume
  haveI hM : ∀ o, SigmaFinite (M o) := by
    intro o; cases o <;> dsimp only [M] <;> infer_instance
  have hu' : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by rcases hu with h | h <;> simp [h]
  exact integral_pinned_change' hL (fun i => M (pinPlus (Term.base k R) i))
    (fun i => M (pinPlus (Term.base k R') i)) j i j' i' hi hi' (congrArg M (p1.trans p1'.symm))
    (congrArg M p2) (congrArg M p2') (v : ℝ) (u : ℝ) hu'
    (fun L => preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (fun L => preIntegrandD (Term.base k R') ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    fun L L' h1 h2 => preIntegrandD_wilson_congr f left anti k hk R R' L L' (hmom k.q L L' h1 h2) η _

end OrderOne

end DISFact
