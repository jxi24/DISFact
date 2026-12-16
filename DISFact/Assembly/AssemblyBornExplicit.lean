import DISFact.Assembly.AssemblyBornEval

/-!
# Born handbag region terms in explicit form ([P4.h7.h60]–)

Kinematic inputs for evaluating the Born trace of the closed Collins forms [P4.h7.h56], [P4.h7.h59]
on `disKin` by [P4.h7.h13]: the cut momentum `(0, q⁻, 0)` and the leading-power photon and projector.
-/

namespace DISFact

variable {nf : ℕ}

open GE CtGraphs MeasureTheory Filter Topology

/-- **[P4.h7.h60]** In a one-loop routing, a line carrying `q` once and the loop with
coefficient `±1`, evaluated at the loop momentum `(−q⁺ c, 0, 0)`, carries `(0, q⁻, 0)` when
`q_T = 0`. -/
theorem lineMomentum_bornCut {Γ : CutGraph nf} (R : MomentumRouting Γ) (hL : Γ.g.loops = 1)
    (h : Fin Γ.g.nH) (hq : R.qCoeff h = 1)
    (hc : ∀ j, R.loopCoeff h j = 1 ∨ R.loopCoeff h j = -1) (q : LC) (hq0 : q.perp = 0) :
    lineMomentum R q h (fun j => ⟨-q.plus * R.loopCoeff h j, 0, 0⟩) = ⟨0, q.minus, 0⟩ := by
  have hj := loop_eq_of_loops_one hL
  set j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  rcases hc j0 with h1 | h1 <;>
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq, h1, hq0]

/-- **[P4.h7.h61]** On `disKin`, the leading-power photon is `(−xP⁺, Q²/(2xP⁺), 0)` and the
projector vector is `(P⁺, 0, 0)` ([GE.11b], [GE.11b.h1], B68 (A)). -/
theorem factorKin_disKin_q_projectorP {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    (factorKin (disKin th ct T i x Q μr)).q = ⟨-(x * T.Pplus), Q ^ 2 / (2 * x * T.Pplus), 0⟩ ∧
      (factorKin (disKin th ct T i x Q μr)).projectorP = ⟨T.Pplus, 0, 0⟩ := by
  have hzero : xNachtmann 0 x Q = x := by norm_num [xNachtmann]
  exact ⟨by simp [disKin, Kin.q, photonMom, hzero], by simp [disKin, Kin.projectorP]⟩

/-- **[P4.h7.h62.h1]** The Born hard trace and cut weight, with the factorial for
a single labelling, reduce to the weighted endpoint coefficient. -/
private theorem bornCut_weight_withLabelling (Pplus x Q : ℝ) (i : StructFn) (d e : ℂ)
    (hP : Pplus ≠ 0) (hx : x ≠ 0) (hQ : Q ≠ 0) (hd : d ≠ 2) :
    let qm := Q ^ 2 / (2 * x * Pplus)
    let P := cvec ⟨Pplus, 0, 0⟩
    let v := cvec ⟨0, qm, 0⟩
    let ab := photonSplit d ⟨Pplus, 0, 0⟩ ⟨-(x * Pplus), qm, 0⟩ Q i
    let X := CtGraphs.photonChainMat d P v .metric
    let Y := CtGraphs.photonChainMat d P v .momenta
    let N := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
    let labels : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))
    ((Real.pi / qm : ℝ) : ℂ) * (labels * (1 / (4 * Real.pi : ℂ)) *
      Matrix.trace (((-ab.1) • (e ^ 2 • X) + ab.2 • (e ^ 2 • Y)) * N)) =
      labels * ((i.weight x : ℂ) * (e ^ 2 * (if i = .F1 then 1 / 2 else 1))) := by
  intro qm P v ab X Y N labels
  have htrace :
      Matrix.trace (((-ab.1) • (e ^ 2 • X) + ab.2 • (e ^ 2 • Y)) * N) =
      Matrix.trace ((e ^ 2 • ((-ab.1) • X + ab.2 • Y)) * N) := by
    rw [smul_add, smul_comm (e ^ 2) (-ab.1), smul_comm (e ^ 2) ab.2]
  calc
    _ = labels * ((Real.pi : ℂ) / qm * (1 / (4 * Real.pi : ℂ)) *
        Matrix.trace ((e ^ 2 • ((-ab.1) • X + ab.2 • Y)) * N)) := by
      rw [htrace, Complex.ofReal_div]
      ac_rfl
    _ = _ := congrArg (fun z : ℂ => labels * z) (show
      (Real.pi : ℂ) / qm * (1 / (4 * Real.pi : ℂ)) *
        Matrix.trace ((e ^ 2 • ((-ab.1) • X + ab.2 • Y)) * N) =
      (i.weight x : ℂ) * (e ^ 2 * (if i = .F1 then 1 / 2 else 1)) from
      bornHardMatrix_cut_weight Pplus x Q i d e hP hx hQ hd)

set_option maxHeartbeats 1000000 in
-- Specializing the cut routing and elaborating the projected DIS expression need extra reduction.
/-- **[P4.h7.h62]** Explicit `T_{0}Γ` of the Born quark handbag on `disKin` ([P4.h7.h56],
[P4.h7.h60], [P4.h7.h61], [P4.h7.h13]): for `0 < x < 1`, `Q ≠ 0`, `d ≠ 2` and [H3], the coupling
factor times `(2π)^{−4} / (3! · 6!) · i.weight x · e_f² · (½ for F₁, 1 for F₂)` times the Collins
tree integral of the quark density at `k⁺ = xP⁺`. -/
theorem evalD_target_bornHandbag_explicit (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μr : ℝ) (ε : ℂ) (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0)
    (hε : (4 - 2 * ε : ℂ) ≠ 2)
    {R : MomentumRouting (handbag f)} (hR : routing (handbag f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (handbag f) i x Q μr)) ε =
      FR.couplingFactor μr ε (handbag f).g.gPower *
        (((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))) *
          ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)))) *
          ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
            T.treeQuarkDensity f ⟨x * T.Pplus, m, kT⟩ := by
  obtain ⟨hA, hAP⟩ := factorKin_neg_q_plus_mem (disKin th ct T i x Q μr) hx hx1
  have h := evalD_target_bornHandbag D ct T f i x Q μr ε hR hT
    (by simp [disKin, Kin.q, photonMom]) hA hAP
  obtain ⟨hfq, hfP⟩ := factorKin_disKin_q_projectorP ct T i x Q μr
  obtain ⟨-, -, C3, -⟩ := coeff_bornHandbag f R
  have hv := lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_bornHandbag f R hR)
    (fun j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornHandbag f R j)
      rwa [C3] at this)
    (factorKin (disKin th ct T i x Q μr)).q (by rw [hfq])
  let k := disKin th ct T i x Q μr
  let d : ℂ := 4 - 2 * ε
  let fk := factorKin k
  let ab := photonSplit d fk.projectorP fk.q Q i
  let v := lineMomentum R fk.q 2 (fun j => ⟨-fk.q.plus * R.loopCoeff 2 j, 0, 0⟩)
  let M := (-ab.1) • ((th.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec fk.projectorP) (cvec v) .metric) +
    ab.2 • ((th.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec fk.projectorP) (cvec v) .momenta)
  let labels : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))
  have hqm : 0 < Q ^ 2 / (2 * x * T.Pplus) :=
    div_pos (lt_of_le_of_ne (sq_nonneg Q) (Ne.symm (pow_ne_zero 2 hQ)))
      (mul_pos (mul_pos (by norm_num) hx) T.Pplus_pos)
  have hcoef :
      ((Real.pi * (if 0 < fk.q.minus then 1 else 0) / |fk.q.minus| : ℝ) : ℂ) *
        (labels * (1 / (4 * Real.pi : ℂ)) *
          Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) =
      labels * ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) := by
    dsimp only [fk, k, M, ab, v]
    rw [hv, hfq, hfP]
    simpa only [ite_eq_left hqm, abs_of_pos hqm, mul_one] using
      bornCut_weight_withLabelling T.Pplus x Q i d (th.charge f) T.Pplus_pos.ne' hx.ne' hQ hε
  have hplus : -fk.q.plus = x * T.Pplus :=
    (congrArg (fun q : LC => -q.plus) hfq).trans (neg_neg _)
  let c := FR.couplingFactor μr ε (handbag f).g.gPower
  let pref : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹
  let w : ℂ := (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))
  let I (p : ℝ) : ℂ := ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
    T.treeQuarkDensity f ⟨p, m, kT⟩
  calc
    _ = c * (pref * (labels * w) * I (x * T.Pplus)) :=
      h.trans (congrArg₂ (fun z J : ℂ => c * (pref * z * J)) hcoef (congrArg I hplus))
    _ = (c * (pref * labels * w)) * I (x * T.Pplus) := by
      simp only [mul_assoc]

set_option maxHeartbeats 1000000 in
-- Specializing the cut routing and elaborating the projected DIS expression need extra reduction.
/-- **[P4.h7.h63]** Explicit `T_{0}Γ` of the Born antiquark handbag on `disKin`.
The cut and hard trace give the same coefficient as [P4.h7.h62], with the Collins
tree integral of the antiquark density at `k⁺ = xP⁺`. -/
theorem evalD_target_bornAntiHandbag_explicit (D : DimReg) {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μr : ℝ) (ε : ℂ) (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0)
    (hε : (4 - 2 * ε : ℂ) ≠ 2)
    {R : MomentumRouting (antiHandbagB f)} (hR : routing (antiHandbagB f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiHandbagB f) i x Q μr)) ε =
      FR.couplingFactor μr ε (antiHandbagB f).g.gPower *
        (((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))) *
          ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)))) *
          ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
            T.treeAntiquarkDensity f ⟨x * T.Pplus, m, kT⟩ := by
  obtain ⟨hA, hAP⟩ := factorKin_neg_q_plus_mem (disKin th ct T i x Q μr) hx hx1
  have h := evalD_target_bornAntiHandbag D ct T f i x Q μr ε hR hT
    (by simp [disKin, Kin.q, photonMom]) hA hAP
  obtain ⟨hfq, hfP⟩ := factorKin_disKin_q_projectorP ct T i x Q μr
  obtain ⟨-, -, C3, -⟩ := coeff_bornAntiHandbag f R
  have hv := lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_bornAntiHandbag f R hR)
    (fun j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
      rwa [C3] at this)
    (factorKin (disKin th ct T i x Q μr)).q (by rw [hfq])
  let k := disKin th ct T i x Q μr
  let d : ℂ := 4 - 2 * ε
  let fk := factorKin k
  let ab := photonSplit d fk.projectorP fk.q Q i
  let v := lineMomentum R fk.q 2 (fun j => ⟨-fk.q.plus * R.loopCoeff 2 j, 0, 0⟩)
  let M := (-ab.1) • ((th.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec fk.projectorP) (cvec v) .metric) +
    ab.2 • ((th.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec fk.projectorP) (cvec v) .momenta)
  let labels : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))
  have hqm : 0 < Q ^ 2 / (2 * x * T.Pplus) :=
    div_pos (lt_of_le_of_ne (sq_nonneg Q) (Ne.symm (pow_ne_zero 2 hQ)))
      (mul_pos (mul_pos (by norm_num) hx) T.Pplus_pos)
  have hcoef :
      ((Real.pi * (if 0 < fk.q.minus then 1 else 0) / |fk.q.minus| : ℝ) : ℂ) *
        (labels * (1 / (4 * Real.pi : ℂ)) *
          Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) =
      labels * ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) := by
    dsimp only [fk, k, M, ab, v]
    rw [hv, hfq, hfP]
    simpa only [ite_eq_left hqm, abs_of_pos hqm, mul_one] using
      bornCut_weight_withLabelling T.Pplus x Q i d (th.charge f) T.Pplus_pos.ne' hx.ne' hQ hε
  have hplus : -fk.q.plus = x * T.Pplus :=
    (congrArg (fun q : LC => -q.plus) hfq).trans (neg_neg _)
  let c := FR.couplingFactor μr ε (antiHandbagB f).g.gPower
  let pref : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹
  let w : ℂ := (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))
  let I (p : ℝ) : ℂ := ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
    T.treeAntiquarkDensity f ⟨p, m, kT⟩
  calc
    _ = c * (pref * (labels * w) * I (x * T.Pplus)) :=
      h.trans (congrArg₂ (fun z J : ℂ => c * (pref * z * J)) hcoef (congrArg I hplus))
    _ = (c * (pref * labels * w)) * I (x * T.Pplus) := by
      simp only [mul_assoc]

end DISFact
