import DISFact.Assembly.UVCatEarsCtFGEta
import DISFact.Assembly.UVCatEarsCtFGHintChain
import DISFact.Assembly.UVCatEarsCtFGHintLegs
import DISFact.Assembly.UVCatEarsRelabelFG
import DISFact.Assembly.UVCancelCatEarsFamilies
import DISFact.Assembly.OrderOneWard

/-!
# [R.15a.3.E.h2w81]–[R.15a.3.E.h2w86] S8 for the `ctCurrent` skeletons at `F2` (B67)

For `F2` the `d`-dependence of a counterterm tree is `−a(d) M + b(d) N` with two independent
functions of `d`. With `r = Pq/Pt2` and the `F1` tree of the same graph,
`T^{F2}(d) = T^{F2}(4) + r (2/(d − 2) − 1) T^{F1}(4)` pointwise in the loop momenta. On the two
`ctCurrent` skeletons every line ends on the target, so the pre-integrand is a finite sum of target
factors with constant coefficients, integrable by [R.15a.3.E.h2w77] (H3), and the identity passes to
the tree values. No gluon line, no gauge parameter.
-/

open MeasureTheory Filter Topology DISFact.GE

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w81]** The metric and momenta values `(M, N)` of [R.15a.3.E.h2t2], explicitly. -/
noncomputable def chainValues4 {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV) : ℂ × ℂ :=
  (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor t σ H.loops vT * (chainParts4 t H η hss σ).1,
    1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor t σ H.loops vT * (chainParts4 t H η hss σ).2)

/-- **[R.15a.3.E.h2w81]** The pre-integrand of a gluon-free base term at `dir = 0` through
[R.15a.3.E.h2w81] `chainValues4`. -/
theorem preIntegrandD_eq_chainValues4 {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (hdir : H.dir = 0) (η : ℝ) (d : ℂ) (hk : k.pdf = none)
    (hg : ∀ h, Γ.g.field h ≠ .gluon) (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV)
    (hoc : openChain (Term.base k R) = none) (hch : openChains (Term.base k R) = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false) :
    preIntegrandD (Term.base k R) H η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * (chainValues4 (Term.base k R) H η hss vT).1 +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * (chainValues4 (Term.base k R) H η hss vT).2 := by
  have hf := Term.factorTerm_base k R
  rw [preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) hoc]
  unfold preIntegrandMCD
  rw [hch, hT]
  simp only [hf]
  rw [Finset.sum_congr rfl fun σ _ => by
    rw [multiChainAmpD_eq_chainParts4 (Term.base k R) H η d hss σ
      (chainMatMD_eq_four_of_dir_zero _ hdir η d hg hss hp)]]
  exact sum_mul_split_aux _ _ _ _ _ _ _

/-- **[R.15a.3.E.h2w81]** `(M, N)` does not depend on the structure function. -/
theorem chainValues4_congr_i {Γ : CutGraph nf} (k : Kin nf) (i j : StructFn) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (η : ℝ) (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV) :
    chainValues4 (Term.base { k with i := i } R) H η hss vT =
      chainValues4 (Term.base { k with i := j } R) H η hss vT := rfl

/-- **[R.15a.3.E.h2w82] The ratio `r = Pq/Pt2`** of the `F2` to the `F1` projector ([R.15a.3.E.h2n8]). -/
noncomputable def f2Ratio (k : Kin nf) : ℂ :=
  (LC.dot k.projectorP k.q : ℂ) / ((LC.dot k.projectorP k.projectorP : ℂ) +
    (LC.dot k.projectorP k.q : ℂ) ^ 2 / (k.Q : ℂ) ^ 2)

/-- **[R.15a.3.E.h2w82] Projector algebra:** with `d`-independent `M`, `N`, the `F2` value at `d ≠ 2` is
its value at `4` plus `r (2/(d − 2) − 1)` times the `F1` value at `4`. -/
theorem photonSplit_F2_value_eq (P q : LC) (Q : ℝ) (M N : ℂ) {d : ℂ} (hd : d ≠ 2) :
    -(photonSplit d P q Q .F2).1 * M + (photonSplit d P q Q .F2).2 * N =
      (LC.dot P q : ℂ) / ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2) *
        (2 / (d - 2) - 1) *
          (-(photonSplit 4 P q Q .F1).1 * M + (photonSplit 4 P q Q .F1).2 * N) +
        (-(photonSplit 4 P q Q .F2).1 * M + (photonSplit 4 P q Q .F2).2 * N) := by
  simp only [photonSplit]
  generalize (LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2 = S
  have h : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  by_cases hS : S = 0
  · subst hS; simp
  · field_simp
    ring

/-- **[R.15a.3.E.h2w82] `F2` pre-integrand through `d = 4`** for a gluon-free skeleton. -/
theorem preIntegrandD_F2_eq {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (hdir : H.dir = 0) (η : ℝ) {d : ℂ} (hd : d ≠ 2) (hk : k.pdf = none)
    (hg : ∀ h, Γ.g.field h ≠ .gluon) (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV)
    (hoc : ∀ i, openChain (Term.base { k with i := i } R) = none)
    (hch : ∀ i, openChains (Term.base { k with i := i } R) = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false) :
    preIntegrandD (Term.base { k with i := .F2 } R) H η d =
      f2Ratio k * (2 / (d - 2) - 1) * preIntegrandD (Term.base { k with i := .F1 } R) H η 4 +
        preIntegrandD (Term.base { k with i := .F2 } R) H η 4 := by
  rw [preIntegrandD_eq_chainValues4 { k with i := .F2 } R H hdir η d hk hg hss vT (hoc _) (hch _) hT hp,
    preIntegrandD_eq_chainValues4 { k with i := .F1 } R H hdir η 4 hk hg hss vT (hoc .F1) (hch _) hT hp,
    preIntegrandD_eq_chainValues4 { k with i := .F2 } R H hdir η 4 hk hg hss vT (hoc .F2) (hch _) hT hp,
    chainValues4_congr_i k .F2 .F1]
  exact photonSplit_F2_value_eq _ _ _ _ _ hd

/-- **[R.15a.3.E.h2w83] Target-only pre-integrands are sums of target factors:** if every line ends on
the target and there is no gluon and no `ctQuark` vertex, the pre-integrand at `η = 0` is
`Σ_σ K σ · targetFactor σ L` with `K` independent of the loop momenta. -/
theorem preIntegrandD_eq_sum_targetFactor_of_tgtAdj {Γ : CutGraph nf} (k : Kin nf)
    (R : MomentumRouting Γ) (d : ℂ) (hk : k.pdf = none) (hg : ∀ h, Γ.g.field h ≠ .gluon)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hq : ∀ v a b, Γ.g.kind v ≠ .ctQuark a b) (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV)
    (hoc : openChain (Term.base k R) = none) (hch : openChains (Term.base k R) = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false) :
    ∃ K : Assign Γ → ℂ, ∀ L, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        K σ * targetFactor (Term.base k R) σ L vT := by
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor (Term.base k R) 0 0 true d hss vT
    (by simpa [Term.base] using hk) hoc hch hT (Term.factorTerm_base k R) hp ∅
    (fun L _ L' _ hs _ pm μT ρ hc => by
      have h1 : ∀ h, quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 h =
          quarkLineD (Term.base k R) ⟨0, L', 0, true⟩ 0 h := fun h =>
        quarkLineD_congr_of_tgt _ _ _ 0 h (htgt h)
      have h2 : ∀ h, ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm h =
          ctVertexLineD (Term.base k R) ⟨0, L', 0, true⟩ pm h := fun h =>
        ctVertexLineD_congr _ _ _ pm h fun a b => hq _ a b
      have h3 : chainElemsD (Term.base k R) ⟨0, L, 0, true⟩ 0 pm hs [] =
          chainElemsD (Term.base k R) ⟨0, L', 0, true⟩ 0 pm hs [] := by
        cases hs with
        | nil => rfl
        | cons a l => simp only [chainElemsD, h1, h2]
      rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc,
        chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc, h3])
  exact ⟨K, fun L => hK L (Set.notMem_empty L)⟩

/-- **[R.15a.3.E.h2w40] Hard map without cut lines**: if the graph has no cut line and the term no
`hardPlus`, the full loop momenta at `(ℓ, m)` are `(ℓ⁺, m, ℓ_T)`. -/
theorem hardMap_fst_of_nil {Γ : CutGraph nf} (t : Term Γ) (hc : cutReps (Γ := Γ) = [])
    (ht : t.hardPlus = none) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    (hardMap t 0 0 ℓ m).1 = fun j => ⟨(ℓ j).1, m ⟨j, by simp [cutLoop, solveLoops_of_noCut _ hc]⟩, (ℓ j).2⟩ := by
  have hcl : ∀ j, cutLoop t j = false := fun j => by simp [cutLoop, solveLoops_of_noCut _ hc]
  rw [hardMap_of_none t ht]
  funext j
  simp [assembleD, hcl]

/-- **[R.15a.3.E.h2w79]** For `0 < x < 1`: `q⁺ ≠ 0` and the total left plus momentum `−q⁺ = x_N P⁺`
is not `P⁺` (`x_N ≤ x`). -/
theorem kin_q_plus_ne (k : Kin nf) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    k.q.plus ≠ 0 ∧ -k.q.plus ≠ k.T.Pplus := by
  have hP := k.T.Pplus_pos
  set M : ℝ := if k.leadingPower then 0 else k.T.m with hM
  have hs : 1 ≤ Real.sqrt (1 + 4 * k.x ^ 2 * M ^ 2 / k.Q ^ 2) := by
    have h0 : 0 ≤ 4 * k.x ^ 2 * M ^ 2 / k.Q ^ 2 := by positivity
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * k.x ^ 2 * M ^ 2 / k.Q ^ 2 by linarith)
    simpa using h
  have hxN0 : 0 < xNachtmann M k.x k.Q := by unfold xNachtmann; positivity
  have hxN1 : xNachtmann M k.x k.Q < 1 := by
    unfold xNachtmann
    rw [div_lt_one (by positivity)]
    linarith
  have hq : k.q.plus = -(xNachtmann M k.x k.Q * k.T.Pplus) := rfl
  rw [hq]
  refine ⟨by nlinarith, fun h => ?_⟩
  nlinarith

/-- **[R.15a.3.E.h2w84] Tree value without cut lines:** without cut lines and virtual free loops,
[GE.E29] of a base term at `η = 0` is the integral of its pre-integrand over the minus components. -/
theorem termEvalDAt_base_of_nil {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (hc : cutReps (Γ := Γ) = []) (hv : ∀ j, virtFree (Term.base k R) j = false)
    (ℓ : LoopMomenta Γ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ 0 ε = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      ∫ m : FreeLoop (Term.base k R) → ℝ, preIntegrandD (Term.base k R)
        ⟨0, fun j => ⟨(ℓ j).1, m ⟨j, by simp [cutLoop, solveLoops_of_noCut _ hc]⟩, (ℓ j).2⟩, 0, true⟩ 0
          (4 - 2 * ε) := by
  rw [termEvalDAt_of_virtFree _ false 0 0 ℓ 0 ε hv, cutJac_orderOneWilson _ _ hc]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Complex.ofReal_one]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  have h2 : (hardMap (Term.base k R) 0 0 ℓ m).2 = 1 := by rw [hardMap_of_none _ rfl]
  have h1 := hardMap_fst_of_nil (Term.base k R) hc rfl ℓ m
  simp only [h2, h1, Complex.ofReal_one, one_mul]

/-- **[R.15a.3.E.h2w84]** Linearity of an iterated integral with integrable parts. -/
theorem integral_iterated_linear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {F G : α × β → ℂ}
    (hF : Integrable F (μ.prod ν)) (hG : Integrable G (μ.prod ν)) (C c : ℂ) :
    ∫ a, C * ∫ b, (c * F (a, b) + G (a, b)) ∂ν ∂μ =
      c * ∫ a, C * ∫ b, F (a, b) ∂ν ∂μ + ∫ a, C * ∫ b, G (a, b) ∂ν ∂μ := by
  have h : ∀ᵐ a ∂μ, C * ∫ b, (c * F (a, b) + G (a, b)) ∂ν =
      c * (C * ∫ b, F (a, b) ∂ν) + C * ∫ b, G (a, b) ∂ν := by
    filter_upwards [hF.prod_right_ae, hG.prod_right_ae] with a h1 h2
    rw [integral_add (h1.const_mul c) h2, integral_const_mul]
    ring
  rw [integral_congr_ae h, integral_add ((hF.integral_prod_left.const_mul C).const_mul c)
    (hG.integral_prod_left.const_mul C), integral_const_mul]

/-- **[R.15a.3.E.h2w85]** The open chains of `catEarsCtCurrentLeftFG` are `[[0, 4], [2, 6]]`. -/
theorem openChains_catEarsCtCurrentLeftFG (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) :
    openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
    findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]

/-- **[R.15a.3.E.h2w85]** Leg structure of every routing of `catEarsCtCurrentLeftFG` ([R.15a.3.E.h2w78] for the
`ctCurrent` skeleton): target legs `0, 1` on one chain, `2, 3` on the other. -/
theorem legRouting_catEarsCtCurrentLeftFG (f g : Fin nf) (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧ R.qCoeff 3 = 1 - R.qCoeff 2 ∧
    ∀ h, R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
      R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  have P : ∀ h i, R.loopCoeff ((catEarsCtCurrentLeftFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtCurrentLeftFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3
  have c1 := C 1; have c2 := C 2
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3
  have d1 := D 1; have d2 := D 2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
    VertexKind.photonFlavor] at p0 p1 p2 p3 c1 c2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 d1 d2
  have E : ∀ i, R.loopCoeff 1 i = -R.loopCoeff 0 i ∧ R.loopCoeff 3 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 4 i = R.loopCoeff 0 i ∧ R.loopCoeff 5 i = -R.loopCoeff 0 i ∧
      R.loopCoeff 6 i = R.loopCoeff 2 i ∧ R.loopCoeff 7 i = -R.loopCoeff 2 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := c1 i; have := c2 i
    omega
  have e1 : R.loopCoeff 1 = -R.loopCoeff 0 := funext fun i => (E i).1
  have e3 : R.loopCoeff 3 = -R.loopCoeff 2 := funext fun i => (E i).2.1
  have e4 : R.loopCoeff 4 = R.loopCoeff 0 := funext fun i => (E i).2.2.1
  have e5 : R.loopCoeff 5 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.1
  have e6 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.1
  have e7 : R.loopCoeff 7 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2
  refine ⟨e1, e3, by omega, by omega, fun h => ?_⟩
  fin_cases h <;> simp [e1, e3, e4, e5, e6, e7]

/-- **[R.15a.3.E.h2w85] Integrability for `catEarsCtCurrentLeftFG`:** for a target with [H3] collinear
scaling and `0 < x < 1`, the `d = 4` pre-integrand of every labelling (any structure function) is
integrable over the loop momenta. -/
theorem integrable_preIntegrandD_catEarsCtCurrentLeftFG (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (hc : cutReps (Γ := (catEarsCtCurrentLeftFG f g).relabel σV σH) = [])
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    Integrable (fun z : LoopMomenta ((catEarsCtCurrentLeftFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => preIntegrandD (Term.base k R)
        ⟨0, fun j => ⟨(z.1 j).1, z.2 ⟨j, by simp [cutLoop, solveLoops_of_noCut _ hc]⟩, (z.1 j).2⟩, 0, true⟩ 0 4)
      ((volume : Measure (LoopMomenta ((catEarsCtCurrentLeftFG f g).relabel σV σH))).prod volume) := by
  have hfree : ∀ j, cutLoop (Term.base k R) j = false := fun j => by
    simp [cutLoop, solveLoops_of_noCut _ hc]
  have hL : (catEarsCtCurrentLeftFG f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨hg, hvT, hR⟩ := catEarsCtCurrentLeftFG_ctInputs f g k hk
  have hch := openChains_catEarsCtCurrentLeftFG f g k hk R.unrelabel
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor_of_tgtAdj k R.unrelabel 4 hk hg
    (fun h => by fin_cases h <;> simp) (fun v a b => by fin_cases v <;> simp) _ 0
    (hR R.unrelabel).1 hch hvT (by simpa [hch] using (hR R.unrelabel).2)
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtCurrentLeftFG f g R.unrelabel
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL _ _ fun i => by
    rw [← R.unrelabel.coord_loop i]; exact hall _
  have hh : hList (catEarsCtCurrentLeftFG f g) 0 = [0, 1, 2, 3] := rfl
  have hperm : (targetFactorEdges (Term.base k R.unrelabel) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hI : ∀ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtCurrentLeftFG f g) => tgtSpinOnly σ),
      Integrable (fun z : LoopMomenta ((catEarsCtCurrentLeftFG f g).relabel σV σH) ×
        (FreeLoop (Term.base k R) → ℝ) => K σ * targetFactor (Term.base k R.unrelabel) σ
          (fun j => ⟨(z.1 j).1, z.2 ((Equiv.subtypeUnivEquiv hfree).symm j), (z.1 j).2⟩) 0)
        ((volume : Measure (LoopMomenta ((catEarsCtCurrentLeftFG f g).relabel σV σH))).prod volume) :=
    fun σ _ => (integrable_targetFactor_twoChain k R.unrelabel hT (kin_q_plus_ne k hx0 hx1).1
      (kin_q_plus_ne k hx0 hx1).2 hL (Equiv.subtypeUnivEquiv hfree).symm 0 0 1 2 3 hperm (by simp)
      rfl rfl rfl rfl hab s s' hs hs' hc0 (by rw [e1, hc0]) hc2 (by rw [e3, hc2]) n1 n3 σ).const_mul
        (K σ)
  refine (integrable_finsetSum _ hI).congr (Eventually.of_forall fun z => ?_)
  exact ((preIntegrandD_catEarsCtCurrentLeftFG_unrelabel f g σV σH k hk R _ 0 4).trans (hK _)).symm

/-- **[R.15a.3.E.h2w86] `F2` tree value of `catEarsCtCurrentLeftFG` at `ε`** (B67, S8): for every labelling, a
target with [H3] collinear scaling, `0 < x < 1` and `ε ≠ 1`, the `η → 0⁺` `F2` tree value is the one at
`ε = 0` plus `r (2/(d − 2) − 1)` times the `F1` value at `ε = 0` (`d = 4 − 2ε`, `r = f2Ratio k`); its
`ε`-slope at `0` is `r T^{F1}(0)`, as in [R.15a.3.E.h2n10]. -/
theorem treeValue_catEarsCtCurrentLeftFG_F2 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) {ε : ℂ} (hε : ε ≠ 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base { k with i := .F2 } R)
        false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base { k with i := .F2 } R))) =
      f2Ratio k * (2 / ((4 - 2 * ε) - 2) - 1) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base { k with i := .F1 } R)
          false 0 0 ℓ η 0 ∂pinMeasure (pinPlus (Term.base { k with i := .F1 } R))) +
      limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base { k with i := .F2 } R)
        false 0 0 ℓ η 0 ∂pinMeasure (pinPlus (Term.base { k with i := .F2 } R))) := by
  have hc : cutReps (Γ := (catEarsCtCurrentLeftFG f g).relabel σV σH) = [] := cutReps_relabel_nil _ σV σH rfl
  have hμ : ∀ i, pinMeasure (pinPlus (Term.base { k with i := i } R)) = volume := fun i =>
    pinMeasure_of_none _ (pinPlus_dis _ hk)
  have hadj := tgtAdj_relabel (Γ := catEarsCtCurrentLeftFG f g)
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) σV σH
  have hlim : ∀ i (e : ℂ), limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt
      (Term.base { k with i := i } R) false 0 0 ℓ η e) =
        ∫ ℓ, termEvalDAt (Term.base { k with i := i } R) false 0 0 ℓ 0 e := fun i e =>
    (tendsto_integral_termEvalDAt_of_tgtAdj (Term.base { k with i := i } R) hk hadj.1 hadj.2
      volume e).limUnder_eq
  have hv : ∀ i j, virtFree (Term.base { k with i := i } R) j = false := fun i j =>
    virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsCtCurrentLeftFG f g) σV σH) _ R j
  have hd : (4 : ℂ) - 2 * ε ≠ 2 := fun h => hε (by linear_combination (-1 / 2 : ℂ) * h)
  have hpre : ∀ L, preIntegrandD (Term.base { k with i := .F2 } R) ⟨0, L, 0, true⟩ 0 (4 - 2 * ε) =
      f2Ratio k * (2 / ((4 - 2 * ε) - 2) - 1) *
        preIntegrandD (Term.base { k with i := .F1 } R) ⟨0, L, 0, true⟩ 0 4 +
      preIntegrandD (Term.base { k with i := .F2 } R) ⟨0, L, 0, true⟩ 0 4 := fun L => by
    obtain ⟨hg, hvT, hR⟩ := catEarsCtCurrentLeftFG_ctInputs f g k hk
    have hch := openChains_catEarsCtCurrentLeftFG f g k hk R.unrelabel
    rw [preIntegrandD_catEarsCtCurrentLeftFG_unrelabel f g σV σH { k with i := .F2 } hk R L 0 _,
      preIntegrandD_catEarsCtCurrentLeftFG_unrelabel f g σV σH { k with i := .F1 } hk R L 0 4,
      preIntegrandD_catEarsCtCurrentLeftFG_unrelabel f g σV σH { k with i := .F2 } hk R L 0 4]
    exact preIntegrandD_F2_eq k R.unrelabel _ rfl 0 hd hk hg _ 0
      (fun i => ((catEarsCtCurrentLeftFG_ctInputs f g { k with i := i } hk).2.2 R.unrelabel).1)
      (fun i => openChains_catEarsCtCurrentLeftFG f g { k with i := i } hk R.unrelabel) hvT
      (by simpa [hch] using (hR R.unrelabel).2)
  have h1 := integrable_preIntegrandD_catEarsCtCurrentLeftFG f g σV σH { k with i := .F1 } hk R hc hT hx0 hx1
  have h2 := integrable_preIntegrandD_catEarsCtCurrentLeftFG f g σV σH { k with i := .F2 } hk R hc hT hx0 hx1
  simp only [hμ, hlim, termEvalDAt_base_of_nil _ R hc (hv _), hpre, mul_zero, sub_zero]
  exact integral_iterated_linear h1 h2 _ _

/-- **[R.15a.3.E.h2w85]** The open chains of `catEarsCtCurrentRightFG` are `[[0, 4], [2, 6]]`. -/
theorem openChains_catEarsCtCurrentRightFG (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtCurrentRightFG f g)) :
    openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
    findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]

/-- **[R.15a.3.E.h2w85]** Leg structure of every routing of `catEarsCtCurrentRightFG` ([R.15a.3.E.h2w78] for the
`ctCurrent` skeleton): target legs `0, 1` on one chain, `2, 3` on the other. -/
theorem legRouting_catEarsCtCurrentRightFG (f g : Fin nf) (R : MomentumRouting (catEarsCtCurrentRightFG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧ R.qCoeff 3 = 1 - R.qCoeff 2 ∧
    ∀ h, R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
      R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  have P : ∀ h i, R.loopCoeff ((catEarsCtCurrentRightFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtCurrentRightFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3
  have c1 := C 1; have c2 := C 2
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3
  have d1 := D 1; have d2 := D 2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
    VertexKind.photonFlavor] at p0 p1 p2 p3 c1 c2
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 d1 d2
  have E : ∀ i, R.loopCoeff 1 i = -R.loopCoeff 0 i ∧ R.loopCoeff 3 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 4 i = R.loopCoeff 0 i ∧ R.loopCoeff 5 i = -R.loopCoeff 0 i ∧
      R.loopCoeff 6 i = R.loopCoeff 2 i ∧ R.loopCoeff 7 i = -R.loopCoeff 2 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := c1 i; have := c2 i
    omega
  have e1 : R.loopCoeff 1 = -R.loopCoeff 0 := funext fun i => (E i).1
  have e3 : R.loopCoeff 3 = -R.loopCoeff 2 := funext fun i => (E i).2.1
  have e4 : R.loopCoeff 4 = R.loopCoeff 0 := funext fun i => (E i).2.2.1
  have e5 : R.loopCoeff 5 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.1
  have e6 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.1
  have e7 : R.loopCoeff 7 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2
  refine ⟨e1, e3, by omega, by omega, fun h => ?_⟩
  fin_cases h <;> simp [e1, e3, e4, e5, e6, e7]

/-- **[R.15a.3.E.h2w85] Integrability for `catEarsCtCurrentRightFG`:** for a target with [H3] collinear
scaling and `0 < x < 1`, the `d = 4` pre-integrand of every labelling (any structure function) is
integrable over the loop momenta. -/
theorem integrable_preIntegrandD_catEarsCtCurrentRightFG (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (hc : cutReps (Γ := (catEarsCtCurrentRightFG f g).relabel σV σH) = [])
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    Integrable (fun z : LoopMomenta ((catEarsCtCurrentRightFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => preIntegrandD (Term.base k R)
        ⟨0, fun j => ⟨(z.1 j).1, z.2 ⟨j, by simp [cutLoop, solveLoops_of_noCut _ hc]⟩, (z.1 j).2⟩, 0, true⟩ 0 4)
      ((volume : Measure (LoopMomenta ((catEarsCtCurrentRightFG f g).relabel σV σH))).prod volume) := by
  have hfree : ∀ j, cutLoop (Term.base k R) j = false := fun j => by
    simp [cutLoop, solveLoops_of_noCut _ hc]
  have hL : (catEarsCtCurrentRightFG f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨hg, hvT, hR⟩ := catEarsCtCurrentRightFG_ctInputs f g k hk
  have hch := openChains_catEarsCtCurrentRightFG f g k hk R.unrelabel
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor_of_tgtAdj k R.unrelabel 4 hk hg
    (fun h => by fin_cases h <;> simp) (fun v a b => by fin_cases v <;> simp) _ 0
    (hR R.unrelabel).1 hch hvT (by simpa [hch] using (hR R.unrelabel).2)
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtCurrentRightFG f g R.unrelabel
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL _ _ fun i => by
    rw [← R.unrelabel.coord_loop i]; exact hall _
  have hh : hList (catEarsCtCurrentRightFG f g) 0 = [0, 1, 2, 3] := rfl
  have hperm : (targetFactorEdges (Term.base k R.unrelabel) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hI : ∀ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtCurrentRightFG f g) => tgtSpinOnly σ),
      Integrable (fun z : LoopMomenta ((catEarsCtCurrentRightFG f g).relabel σV σH) ×
        (FreeLoop (Term.base k R) → ℝ) => K σ * targetFactor (Term.base k R.unrelabel) σ
          (fun j => ⟨(z.1 j).1, z.2 ((Equiv.subtypeUnivEquiv hfree).symm j), (z.1 j).2⟩) 0)
        ((volume : Measure (LoopMomenta ((catEarsCtCurrentRightFG f g).relabel σV σH))).prod volume) :=
    fun σ _ => (integrable_targetFactor_twoChain k R.unrelabel hT (kin_q_plus_ne k hx0 hx1).1
      (kin_q_plus_ne k hx0 hx1).2 hL (Equiv.subtypeUnivEquiv hfree).symm 0 0 1 2 3 hperm (by simp)
      rfl rfl rfl rfl hab s s' hs hs' hc0 (by rw [e1, hc0]) hc2 (by rw [e3, hc2]) n1 n3 σ).const_mul
        (K σ)
  refine (integrable_finsetSum _ hI).congr (Eventually.of_forall fun z => ?_)
  exact ((preIntegrandD_catEarsCtCurrentRightFG_unrelabel f g σV σH k hk R _ 0 4).trans (hK _)).symm

/-- **[R.15a.3.E.h2w86] `F2` tree value of `catEarsCtCurrentRightFG` at `ε`** (B67, S8): for every labelling, a
target with [H3] collinear scaling, `0 < x < 1` and `ε ≠ 1`, the `η → 0⁺` `F2` tree value is the one at
`ε = 0` plus `r (2/(d − 2) − 1)` times the `F1` value at `ε = 0` (`d = 4 − 2ε`, `r = f2Ratio k`); its
`ε`-slope at `0` is `r T^{F1}(0)`, as in [R.15a.3.E.h2n10]. -/
theorem treeValue_catEarsCtCurrentRightFG_F2 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) {ε : ℂ} (hε : ε ≠ 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base { k with i := .F2 } R)
        false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base { k with i := .F2 } R))) =
      f2Ratio k * (2 / ((4 - 2 * ε) - 2) - 1) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base { k with i := .F1 } R)
          false 0 0 ℓ η 0 ∂pinMeasure (pinPlus (Term.base { k with i := .F1 } R))) +
      limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base { k with i := .F2 } R)
        false 0 0 ℓ η 0 ∂pinMeasure (pinPlus (Term.base { k with i := .F2 } R))) := by
  have hc : cutReps (Γ := (catEarsCtCurrentRightFG f g).relabel σV σH) = [] := cutReps_relabel_nil _ σV σH rfl
  have hμ : ∀ i, pinMeasure (pinPlus (Term.base { k with i := i } R)) = volume := fun i =>
    pinMeasure_of_none _ (pinPlus_dis _ hk)
  have hadj := tgtAdj_relabel (Γ := catEarsCtCurrentRightFG f g)
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) σV σH
  have hlim : ∀ i (e : ℂ), limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt
      (Term.base { k with i := i } R) false 0 0 ℓ η e) =
        ∫ ℓ, termEvalDAt (Term.base { k with i := i } R) false 0 0 ℓ 0 e := fun i e =>
    (tendsto_integral_termEvalDAt_of_tgtAdj (Term.base { k with i := i } R) hk hadj.1 hadj.2
      volume e).limUnder_eq
  have hv : ∀ i j, virtFree (Term.base { k with i := i } R) j = false := fun i j =>
    virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsCtCurrentRightFG f g) σV σH) _ R j
  have hd : (4 : ℂ) - 2 * ε ≠ 2 := fun h => hε (by linear_combination (-1 / 2 : ℂ) * h)
  have hpre : ∀ L, preIntegrandD (Term.base { k with i := .F2 } R) ⟨0, L, 0, true⟩ 0 (4 - 2 * ε) =
      f2Ratio k * (2 / ((4 - 2 * ε) - 2) - 1) *
        preIntegrandD (Term.base { k with i := .F1 } R) ⟨0, L, 0, true⟩ 0 4 +
      preIntegrandD (Term.base { k with i := .F2 } R) ⟨0, L, 0, true⟩ 0 4 := fun L => by
    obtain ⟨hg, hvT, hR⟩ := catEarsCtCurrentRightFG_ctInputs f g k hk
    have hch := openChains_catEarsCtCurrentRightFG f g k hk R.unrelabel
    rw [preIntegrandD_catEarsCtCurrentRightFG_unrelabel f g σV σH { k with i := .F2 } hk R L 0 _,
      preIntegrandD_catEarsCtCurrentRightFG_unrelabel f g σV σH { k with i := .F1 } hk R L 0 4,
      preIntegrandD_catEarsCtCurrentRightFG_unrelabel f g σV σH { k with i := .F2 } hk R L 0 4]
    exact preIntegrandD_F2_eq k R.unrelabel _ rfl 0 hd hk hg _ 0
      (fun i => ((catEarsCtCurrentRightFG_ctInputs f g { k with i := i } hk).2.2 R.unrelabel).1)
      (fun i => openChains_catEarsCtCurrentRightFG f g { k with i := i } hk R.unrelabel) hvT
      (by simpa [hch] using (hR R.unrelabel).2)
  have h1 := integrable_preIntegrandD_catEarsCtCurrentRightFG f g σV σH { k with i := .F1 } hk R hc hT hx0 hx1
  have h2 := integrable_preIntegrandD_catEarsCtCurrentRightFG f g σV σH { k with i := .F2 } hk R hc hT hx0 hx1
  simp only [hμ, hlim, termEvalDAt_base_of_nil _ R hc (hv _), hpre, mul_zero, sub_zero]
  exact integral_iterated_linear h1 h2 _ _

end DISFact.CtGraphs
