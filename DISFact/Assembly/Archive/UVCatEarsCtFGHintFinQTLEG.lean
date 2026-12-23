-- superseded by Q-TLEG (#211), not built
-- Moved verbatim (imports adjusted): `ctQuark` FG skeletons only (input `hint` and the final hex0 step): these graphs violate `no_target_leg`.
import DISFact.Assembly.Archive.UVCatEarsCtFGHintChainQTLEG
import DISFact.Assembly.UVCatEarsCtFGHintLegs
import DISFact.Assembly.UVCatEarsCtFGHintChain
import DISFact.Assembly.UVCatEarsRelabelFG
import DISFact.Assembly.OrderOneWard

/-!
# [R.15a.3.E.h2w78]–[R.15a.3.E.h2w80] `hint` for the four `ctQuark` FG cat's-ears skeletons

Step (ii)(a)+(e) and step (iii) of the `hint` input of [R.15a.3.E.h2w44] (B67): per skeleton,
every routing has the two-chain leg structure of [R.15a.3.E.h2w77] ([R.15a.3.E.h2w78]); the
`η = 0` integrand is a.e. a finite sum of target factors ([R.15a.3.E.h2w63], [R.15a.3.E.h2w41]),
hence integrable for a target with [H3] collinear scaling and `0 < x < 1` ([R.15a.3.E.h2w79]);
`''` versions of [R.15a.3.E.h2w44] and [R.15a.3.E.h2w6d']–[R.15a.3.E.h2w9d'] without `hint`
([R.15a.3.E.h2w80]).
-/

open MeasureTheory Filter Topology DISFact.GE

namespace DISFact.CtGraphs

variable {nf : ℕ}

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

/-- **[R.15a.3.E.h2w78]** Leg structure of every routing of `catEarsCtQuarkLeftFG`: target legs `0, 1` on one
chain, `2, 3` on the other, every line `±c₀` or `±c₂` (conservation, `pair`). -/
theorem legRouting_catEarsCtQuarkLeftFG (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧ R.qCoeff 3 = 1 - R.qCoeff 2 ∧
    ∀ h, R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
      R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkLeftFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkLeftFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3; have q4 := Q 4
  have q5 := Q 5; have q6 := Q 6; have q7 := Q 7; have q8 := Q 8; have q9 := Q 9
  have d1 := D 1; have d2 := D 2; have d3 := D 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 d1 d2 d3
  have E : ∀ i, R.loopCoeff 1 i = -R.loopCoeff 0 i ∧ R.loopCoeff 3 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 4 i = R.loopCoeff 0 i ∧ R.loopCoeff 5 i = -R.loopCoeff 0 i ∧
      R.loopCoeff 6 i = R.loopCoeff 2 i ∧ R.loopCoeff 7 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 8 i = R.loopCoeff 0 i ∧ R.loopCoeff 9 i = -R.loopCoeff 0 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := p4 i; have := p5 i
    have := p6 i; have := p7 i; have := p8 i; have := p9 i; have := c1 i; have := c2 i
    have := c3 i
    omega
  have e1 : R.loopCoeff 1 = -R.loopCoeff 0 := funext fun i => (E i).1
  have e3 : R.loopCoeff 3 = -R.loopCoeff 2 := funext fun i => (E i).2.1
  have e4 : R.loopCoeff 4 = R.loopCoeff 0 := funext fun i => (E i).2.2.1
  have e5 : R.loopCoeff 5 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.1
  have e6 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.1
  have e7 : R.loopCoeff 7 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.1
  have e8 : R.loopCoeff 8 = R.loopCoeff 0 := funext fun i => (E i).2.2.2.2.2.2.1
  have e9 : R.loopCoeff 9 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.2.2.2.2
  refine ⟨e1, e3, by omega, by omega, fun h => ?_⟩
  fin_cases h <;> simp [e1, e3, e4, e5, e6, e7, e8, e9]

/-- **[R.15a.3.E.h2w79] `hint` for `catEarsCtQuarkLeftFG`**: for a target with [H3] collinear scaling, `q⁺ ≠ 0`
and `−q⁺ ≠ P⁺`, the `η = 0` integrand of [R.15a.3.E.h2w44] is integrable. -/
theorem hint_catEarsCtQuarkLeftFG (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus) :
    Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH))).prod volume) := by
  have hc := cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkLeftFG f g)
  have hfree : ∀ j, cutLoop (Term.base k R) j = false := fun j => by
    simp [cutLoop, solveLoops, hc]
  have hL : (catEarsCtQuarkLeftFG f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨K, hK⟩ := preIntegrandD_catEarsCtQuarkLeftFG_propFree f g k hk R.unrelabel 4
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkLeftFG f g R.unrelabel
  obtain ⟨-, hn⟩ := dot_hardMap_of_nil (Term.base k R) hc rfl (R.unrelabel.loopCoeff 8) hj₀
    (lcZsmul (R.unrelabel.qCoeff 8) k.q)
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtQuarkLeftFG f g R.unrelabel
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL _ _ fun i => by
    rw [← R.unrelabel.coord_loop i]; exact hall _
  have hh : hList (catEarsCtQuarkLeftFG f g) 0 = [0, 1, 2, 3] := rfl
  have hperm : (targetFactorEdges (Term.base k R.unrelabel) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hI : ∀ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkLeftFG f g) => tgtSpinOnly σ),
      Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH) ×
        (FreeLoop (Term.base k R) → ℝ) => K σ * targetFactor (Term.base k R.unrelabel) σ
          (fun j => ⟨(z.1 j).1, z.2 ((Equiv.subtypeUnivEquiv hfree).symm j), (z.1 j).2⟩) 0)
        ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH))).prod volume) :=
    fun σ _ => (integrable_targetFactor_twoChain k R.unrelabel hT hq htot hL
      (Equiv.subtypeUnivEquiv hfree).symm 0 0 1 2 3 hperm (by simp) rfl rfl rfl rfl hab s s' hs
      hs' hc0 (by rw [e1, hc0]) hc2 (by rw [e3, hc2]) n1 n3 σ).const_mul (K σ)
  refine (integrable_finsetSum _ hI).congr ?_
  filter_upwards [hn] with z hz
  have hsq : sqD (Term.base k R.unrelabel) ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩
      8 ≠ 0 := fun h => ((sqD_base_re k R.unrelabel _ 8).trans_ne hz) (by rw [h]; rfl)
  have h2 : (hardMap (Term.base k R) 0 0 z.1 z.2).2 = 1 := by rw [hardMap_of_none _ rfl]
  rw [cutJac_orderOneWilson _ _ hc, h2, preIntegrandD_catEarsCtQuarkLeftFG_unrelabel f g σV σH k hk R
    (hardMap (Term.base k R) 0 0 z.1 z.2).1 0 4,
    hK _ hsq, hardMap_fst_of_nil _ hc rfl]
  simp only [Complex.ofReal_one, one_mul]
  rfl

/-- **[R.15a.3.E.h2w80] `hex0` for `catEarsCtQuarkLeftFG` without `hint`** ([R.15a.3.E.h2w44] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem tendsto_integral_catEarsCtQuarkLeftFG_eta'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) :=
  tendsto_integral_catEarsCtQuarkLeftFG_eta' f g σV σH k hk R
    (hint_catEarsCtQuarkLeftFG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w80] `F1` tree value of `catEarsCtQuarkLeftFG` without `hint`** ([R.15a.3.E.h2w6d'] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem treeValue_catEarsCtQuarkLeftFG_F1'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH)) (ε : ℂ)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkLeftFG_F1' f g σV σH k hk hi R ε
    (hint_catEarsCtQuarkLeftFG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w78]** Leg structure of every routing of `catEarsCtQuarkLeft'FG`: target legs `0, 1` on one
chain, `2, 3` on the other, every line `±c₀` or `±c₂` (conservation, `pair`). -/
theorem legRouting_catEarsCtQuarkLeft'FG (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧ R.qCoeff 3 = 1 - R.qCoeff 2 ∧
    ∀ h, R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
      R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkLeft'FG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkLeft'FG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3; have q4 := Q 4
  have q5 := Q 5; have q6 := Q 6; have q7 := Q 7; have q8 := Q 8; have q9 := Q 9
  have d1 := D 1; have d2 := D 2; have d3 := D 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 d1 d2 d3
  have E : ∀ i, R.loopCoeff 1 i = -R.loopCoeff 0 i ∧ R.loopCoeff 3 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 4 i = R.loopCoeff 0 i ∧ R.loopCoeff 5 i = -R.loopCoeff 0 i ∧
      R.loopCoeff 6 i = R.loopCoeff 2 i ∧ R.loopCoeff 7 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 8 i = R.loopCoeff 0 i ∧ R.loopCoeff 9 i = -R.loopCoeff 0 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := p4 i; have := p5 i
    have := p6 i; have := p7 i; have := p8 i; have := p9 i; have := c1 i; have := c2 i
    have := c3 i
    omega
  have e1 : R.loopCoeff 1 = -R.loopCoeff 0 := funext fun i => (E i).1
  have e3 : R.loopCoeff 3 = -R.loopCoeff 2 := funext fun i => (E i).2.1
  have e4 : R.loopCoeff 4 = R.loopCoeff 0 := funext fun i => (E i).2.2.1
  have e5 : R.loopCoeff 5 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.1
  have e6 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.1
  have e7 : R.loopCoeff 7 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.1
  have e8 : R.loopCoeff 8 = R.loopCoeff 0 := funext fun i => (E i).2.2.2.2.2.2.1
  have e9 : R.loopCoeff 9 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.2.2.2.2
  refine ⟨e1, e3, by omega, by omega, fun h => ?_⟩
  fin_cases h <;> simp [e1, e3, e4, e5, e6, e7, e8, e9]

/-- **[R.15a.3.E.h2w79] `hint` for `catEarsCtQuarkLeft'FG`**: for a target with [H3] collinear scaling, `q⁺ ≠ 0`
and `−q⁺ ≠ P⁺`, the `η = 0` integrand of [R.15a.3.E.h2w44] is integrable. -/
theorem hint_catEarsCtQuarkLeft'FG (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus) :
    Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH))).prod volume) := by
  have hc := cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkLeft'FG f g)
  have hfree : ∀ j, cutLoop (Term.base k R) j = false := fun j => by
    simp [cutLoop, solveLoops, hc]
  have hL : (catEarsCtQuarkLeft'FG f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨K, hK⟩ := preIntegrandD_catEarsCtQuarkLeft'FG_propFree f g k hk R.unrelabel 4
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkLeft'FG f g R.unrelabel
  obtain ⟨-, hn⟩ := dot_hardMap_of_nil (Term.base k R) hc rfl (R.unrelabel.loopCoeff 4) hj₀
    (lcZsmul (R.unrelabel.qCoeff 4) k.q)
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtQuarkLeft'FG f g R.unrelabel
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL _ _ fun i => by
    rw [← R.unrelabel.coord_loop i]; exact hall _
  have hh : hList (catEarsCtQuarkLeft'FG f g) 0 = [0, 1, 2, 3] := rfl
  have hperm : (targetFactorEdges (Term.base k R.unrelabel) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hI : ∀ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkLeft'FG f g) => tgtSpinOnly σ),
      Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH) ×
        (FreeLoop (Term.base k R) → ℝ) => K σ * targetFactor (Term.base k R.unrelabel) σ
          (fun j => ⟨(z.1 j).1, z.2 ((Equiv.subtypeUnivEquiv hfree).symm j), (z.1 j).2⟩) 0)
        ((volume : Measure (LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH))).prod volume) :=
    fun σ _ => (integrable_targetFactor_twoChain k R.unrelabel hT hq htot hL
      (Equiv.subtypeUnivEquiv hfree).symm 0 0 1 2 3 hperm (by simp) rfl rfl rfl rfl hab s s' hs
      hs' hc0 (by rw [e1, hc0]) hc2 (by rw [e3, hc2]) n1 n3 σ).const_mul (K σ)
  refine (integrable_finsetSum _ hI).congr ?_
  filter_upwards [hn] with z hz
  have hsq : sqD (Term.base k R.unrelabel) ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩
      4 ≠ 0 := fun h => ((sqD_base_re k R.unrelabel _ 4).trans_ne hz) (by rw [h]; rfl)
  have h2 : (hardMap (Term.base k R) 0 0 z.1 z.2).2 = 1 := by rw [hardMap_of_none _ rfl]
  rw [cutJac_orderOneWilson _ _ hc, h2, preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel f g σV σH k hk R
    (hardMap (Term.base k R) 0 0 z.1 z.2).1 0 4,
    hK _ hsq, hardMap_fst_of_nil _ hc rfl]
  simp only [Complex.ofReal_one, one_mul]
  rfl

/-- **[R.15a.3.E.h2w80] `hex0` for `catEarsCtQuarkLeft'FG` without `hint`** ([R.15a.3.E.h2w44] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem tendsto_integral_catEarsCtQuarkLeft'FG_eta'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) :=
  tendsto_integral_catEarsCtQuarkLeft'FG_eta' f g σV σH k hk R
    (hint_catEarsCtQuarkLeft'FG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w80] `F1` tree value of `catEarsCtQuarkLeft'FG` without `hint`** ([R.15a.3.E.h2w7d'] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem treeValue_catEarsCtQuarkLeft'FG_F1'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH)) (ε : ℂ)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkLeft'FG_F1' f g σV σH k hk hi R ε
    (hint_catEarsCtQuarkLeft'FG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w78]** Leg structure of every routing of `catEarsCtQuarkRightFG`: target legs `0, 1` on one
chain, `2, 3` on the other, every line `±c₀` or `±c₂` (conservation, `pair`). -/
theorem legRouting_catEarsCtQuarkRightFG (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkRightFG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧ R.qCoeff 3 = 1 - R.qCoeff 2 ∧
    ∀ h, R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
      R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkRightFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkRightFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3; have q4 := Q 4
  have q5 := Q 5; have q6 := Q 6; have q7 := Q 7; have q8 := Q 8; have q9 := Q 9
  have d1 := D 1; have d2 := D 2; have d3 := D 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 d1 d2 d3
  have E : ∀ i, R.loopCoeff 1 i = -R.loopCoeff 0 i ∧ R.loopCoeff 3 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 4 i = R.loopCoeff 0 i ∧ R.loopCoeff 5 i = -R.loopCoeff 0 i ∧
      R.loopCoeff 6 i = R.loopCoeff 2 i ∧ R.loopCoeff 7 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 8 i = R.loopCoeff 2 i ∧ R.loopCoeff 9 i = -R.loopCoeff 2 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := p4 i; have := p5 i
    have := p6 i; have := p7 i; have := p8 i; have := p9 i; have := c1 i; have := c2 i
    have := c3 i
    omega
  have e1 : R.loopCoeff 1 = -R.loopCoeff 0 := funext fun i => (E i).1
  have e3 : R.loopCoeff 3 = -R.loopCoeff 2 := funext fun i => (E i).2.1
  have e4 : R.loopCoeff 4 = R.loopCoeff 0 := funext fun i => (E i).2.2.1
  have e5 : R.loopCoeff 5 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.1
  have e6 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.1
  have e7 : R.loopCoeff 7 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.1
  have e8 : R.loopCoeff 8 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.2.1
  have e9 : R.loopCoeff 9 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.2.2
  refine ⟨e1, e3, by omega, by omega, fun h => ?_⟩
  fin_cases h <;> simp [e1, e3, e4, e5, e6, e7, e8, e9]

/-- **[R.15a.3.E.h2w79] `hint` for `catEarsCtQuarkRightFG`**: for a target with [H3] collinear scaling, `q⁺ ≠ 0`
and `−q⁺ ≠ P⁺`, the `η = 0` integrand of [R.15a.3.E.h2w44] is integrable. -/
theorem hint_catEarsCtQuarkRightFG (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus) :
    Integrable (fun z : LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH))).prod volume) := by
  have hc := cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkRightFG f g)
  have hfree : ∀ j, cutLoop (Term.base k R) j = false := fun j => by
    simp [cutLoop, solveLoops, hc]
  have hL : (catEarsCtQuarkRightFG f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨K, hK⟩ := preIntegrandD_catEarsCtQuarkRightFG_propFree f g k hk R.unrelabel 4
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkRightFG f g R.unrelabel
  obtain ⟨-, hn⟩ := dot_hardMap_of_nil (Term.base k R) hc rfl (R.unrelabel.loopCoeff 8) hj₀
    (lcZsmul (R.unrelabel.qCoeff 8) k.q)
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtQuarkRightFG f g R.unrelabel
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL _ _ fun i => by
    rw [← R.unrelabel.coord_loop i]; exact hall _
  have hh : hList (catEarsCtQuarkRightFG f g) 0 = [0, 1, 2, 3] := rfl
  have hperm : (targetFactorEdges (Term.base k R.unrelabel) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hI : ∀ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkRightFG f g) => tgtSpinOnly σ),
      Integrable (fun z : LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH) ×
        (FreeLoop (Term.base k R) → ℝ) => K σ * targetFactor (Term.base k R.unrelabel) σ
          (fun j => ⟨(z.1 j).1, z.2 ((Equiv.subtypeUnivEquiv hfree).symm j), (z.1 j).2⟩) 0)
        ((volume : Measure (LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH))).prod volume) :=
    fun σ _ => (integrable_targetFactor_twoChain k R.unrelabel hT hq htot hL
      (Equiv.subtypeUnivEquiv hfree).symm 0 0 1 2 3 hperm (by simp) rfl rfl rfl rfl hab s s' hs
      hs' hc0 (by rw [e1, hc0]) hc2 (by rw [e3, hc2]) n1 n3 σ).const_mul (K σ)
  refine (integrable_finsetSum _ hI).congr ?_
  filter_upwards [hn] with z hz
  have hsq : sqD (Term.base k R.unrelabel) ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩
      8 ≠ 0 := fun h => ((sqD_base_re k R.unrelabel _ 8).trans_ne hz) (by rw [h]; rfl)
  have h2 : (hardMap (Term.base k R) 0 0 z.1 z.2).2 = 1 := by rw [hardMap_of_none _ rfl]
  rw [cutJac_orderOneWilson _ _ hc, h2, preIntegrandD_catEarsCtQuarkRightFG_unrelabel f g σV σH k hk R
    (hardMap (Term.base k R) 0 0 z.1 z.2).1 0 4,
    hK _ hsq, hardMap_fst_of_nil _ hc rfl]
  simp only [Complex.ofReal_one, one_mul]
  rfl

/-- **[R.15a.3.E.h2w80] `hex0` for `catEarsCtQuarkRightFG` without `hint`** ([R.15a.3.E.h2w44] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem tendsto_integral_catEarsCtQuarkRightFG_eta'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) :=
  tendsto_integral_catEarsCtQuarkRightFG_eta' f g σV σH k hk R
    (hint_catEarsCtQuarkRightFG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w80] `F1` tree value of `catEarsCtQuarkRightFG` without `hint`** ([R.15a.3.E.h2w8d'] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem treeValue_catEarsCtQuarkRightFG_F1'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH)) (ε : ℂ)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkRightFG_F1' f g σV σH k hk hi R ε
    (hint_catEarsCtQuarkRightFG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w78]** Leg structure of every routing of `catEarsCtQuarkRight'FG`: target legs `0, 1` on one
chain, `2, 3` on the other, every line `±c₀` or `±c₂` (conservation, `pair`). -/
theorem legRouting_catEarsCtQuarkRight'FG (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧ R.qCoeff 3 = 1 - R.qCoeff 2 ∧
    ∀ h, R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
      R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  have P : ∀ h i, R.loopCoeff ((catEarsCtQuarkRight'FG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsCtQuarkRight'FG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4
  have p5 := P 5; have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9
  have c1 := C 1; have c2 := C 2; have c3 := C 3
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3; have q4 := Q 4
  have q5 := Q 5; have q6 := Q 6; have q7 := Q 7; have q8 := Q 8; have q9 := Q 9
  have d1 := D 1; have d2 := D 2; have d3 := D 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 d1 d2 d3
  have E : ∀ i, R.loopCoeff 1 i = -R.loopCoeff 0 i ∧ R.loopCoeff 3 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 4 i = R.loopCoeff 0 i ∧ R.loopCoeff 5 i = -R.loopCoeff 0 i ∧
      R.loopCoeff 6 i = R.loopCoeff 2 i ∧ R.loopCoeff 7 i = -R.loopCoeff 2 i ∧
      R.loopCoeff 8 i = R.loopCoeff 2 i ∧ R.loopCoeff 9 i = -R.loopCoeff 2 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := p4 i; have := p5 i
    have := p6 i; have := p7 i; have := p8 i; have := p9 i; have := c1 i; have := c2 i
    have := c3 i
    omega
  have e1 : R.loopCoeff 1 = -R.loopCoeff 0 := funext fun i => (E i).1
  have e3 : R.loopCoeff 3 = -R.loopCoeff 2 := funext fun i => (E i).2.1
  have e4 : R.loopCoeff 4 = R.loopCoeff 0 := funext fun i => (E i).2.2.1
  have e5 : R.loopCoeff 5 = -R.loopCoeff 0 := funext fun i => (E i).2.2.2.1
  have e6 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.1
  have e7 : R.loopCoeff 7 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.1
  have e8 : R.loopCoeff 8 = R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.2.1
  have e9 : R.loopCoeff 9 = -R.loopCoeff 2 := funext fun i => (E i).2.2.2.2.2.2.2
  refine ⟨e1, e3, by omega, by omega, fun h => ?_⟩
  fin_cases h <;> simp [e1, e3, e4, e5, e6, e7, e8, e9]

/-- **[R.15a.3.E.h2w79] `hint` for `catEarsCtQuarkRight'FG`**: for a target with [H3] collinear scaling, `q⁺ ≠ 0`
and `−q⁺ ≠ P⁺`, the `η = 0` integrand of [R.15a.3.E.h2w44] is integrable. -/
theorem hint_catEarsCtQuarkRight'FG (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus) :
    Integrable (fun z : LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      ((volume : Measure (LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH))).prod volume) := by
  have hc := cutReps_relabel_nil _ σV σH (cutReps_catEarsCtQuarkRight'FG f g)
  have hfree : ∀ j, cutLoop (Term.base k R) j = false := fun j => by
    simp [cutLoop, solveLoops, hc]
  have hL : (catEarsCtQuarkRight'FG f g).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨K, hK⟩ := preIntegrandD_catEarsCtQuarkRight'FG_propFree f g k hk R.unrelabel 4
  obtain ⟨j₀, hj₀⟩ := exists_loopCoeff_ne_zero_catEarsCtQuarkRight'FG f g R.unrelabel
  obtain ⟨-, hn⟩ := dot_hardMap_of_nil (Term.base k R) hc rfl (R.unrelabel.loopCoeff 6) hj₀
    (lcZsmul (R.unrelabel.qCoeff 6) k.q)
  obtain ⟨e1, e3, n1, n3, hall⟩ := legRouting_catEarsCtQuarkRight'FG f g R.unrelabel
  obtain ⟨a, b, hab, s, s', hs, hs', hc0, hc2⟩ := twoChain_coeffs hL _ _ fun i => by
    rw [← R.unrelabel.coord_loop i]; exact hall _
  have hh : hList (catEarsCtQuarkRight'FG f g) 0 = [0, 1, 2, 3] := rfl
  have hperm : (targetFactorEdges (Term.base k R.unrelabel) 0).Perm [0, 1, 2, 3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hI : ∀ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkRight'FG f g) => tgtSpinOnly σ),
      Integrable (fun z : LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH) ×
        (FreeLoop (Term.base k R) → ℝ) => K σ * targetFactor (Term.base k R.unrelabel) σ
          (fun j => ⟨(z.1 j).1, z.2 ((Equiv.subtypeUnivEquiv hfree).symm j), (z.1 j).2⟩) 0)
        ((volume : Measure (LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH))).prod volume) :=
    fun σ _ => (integrable_targetFactor_twoChain k R.unrelabel hT hq htot hL
      (Equiv.subtypeUnivEquiv hfree).symm 0 0 1 2 3 hperm (by simp) rfl rfl rfl rfl hab s s' hs
      hs' hc0 (by rw [e1, hc0]) hc2 (by rw [e3, hc2]) n1 n3 σ).const_mul (K σ)
  refine (integrable_finsetSum _ hI).congr ?_
  filter_upwards [hn] with z hz
  have hsq : sqD (Term.base k R.unrelabel) ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩
      6 ≠ 0 := fun h => ((sqD_base_re k R.unrelabel _ 6).trans_ne hz) (by rw [h]; rfl)
  have h2 : (hardMap (Term.base k R) 0 0 z.1 z.2).2 = 1 := by rw [hardMap_of_none _ rfl]
  rw [cutJac_orderOneWilson _ _ hc, h2, preIntegrandD_catEarsCtQuarkRight'FG_unrelabel f g σV σH k hk R
    (hardMap (Term.base k R) 0 0 z.1 z.2).1 0 4,
    hK _ hsq, hardMap_fst_of_nil _ hc rfl]
  simp only [Complex.ofReal_one, one_mul]
  rfl

/-- **[R.15a.3.E.h2w80] `hex0` for `catEarsCtQuarkRight'FG` without `hint`** ([R.15a.3.E.h2w44] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem tendsto_integral_catEarsCtQuarkRight'FG_eta'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
        ∂pinMeasure (pinPlus (Term.base k R)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂pinMeasure (pinPlus (Term.base k R)))) :=
  tendsto_integral_catEarsCtQuarkRight'FG_eta' f g σV σH k hk R
    (hint_catEarsCtQuarkRight'FG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

/-- **[R.15a.3.E.h2w80] `F1` tree value of `catEarsCtQuarkRight'FG` without `hint`** ([R.15a.3.E.h2w9d'] with
[R.15a.3.E.h2w79]): for a target with [H3] collinear scaling and `0 < x < 1`. -/
theorem treeValue_catEarsCtQuarkRight'FG_F1'' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH)) (ε : ℂ)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0
          ∂pinMeasure (pinPlus (Term.base k R))) :=
  treeValue_catEarsCtQuarkRight'FG_F1' f g σV σH k hk hi R ε
    (hint_catEarsCtQuarkRight'FG f g σV σH k hk R hT (kin_q_plus_ne k hx0 hx1).1 (kin_q_plus_ne k hx0 hx1).2)

end DISFact.CtGraphs
