import DISFact.Assembly.UVCancelVertexLeftFourA0
import DISFact.Assembly.UVCancelVertexCross
import DISFact.Assembly.LinePolesLone

/-!
# `A₀` of `b` and `T_{0} b` on `vertexLeft` in closed form, and the tree values (B62 V9.3 a)

The two terms in the form of N1c-tt [R.15a.3.E.h2y34c], the tree values `B`, `T_{0} B`, and the combination of N1e on
the numerator. The `l⁻` integrals on `vertexLeft` (V9.3 c) are not proved here.
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter GE
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v109a]** A line of the loop on the circle, with the sign `s = ±1` of the loop taken out. -/
theorem circle_line {s : ℝ} (hs : s * s = 1) (p m M R κ : ℝ) (k v : (EuclideanSpace ℝ (Fin 2))) (h : p * m = M * R) :
    2 * p * m - ‖κ • k‖ ^ 2 + inner ℝ (-(2 * s) • κ • k) v - 1 * ‖v‖ ^ 2 =
      2 * M * R - ((v 0 + s * κ * k 0) ^ 2 + (v 1 + s * κ * k 1) ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  linear_combination 2 * h + (κ ^ 2 * (k 0 ^ 2 + k 1 ^ 2)) * hs

/-- **[R.15a.3.p2.v109b]** The cut line `7` in the frame does not see `ℓ_u`. -/
theorem vertexLeft_cut_mom (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u) {g : LC → LC}
    (hl7 : ∀ L, (t.lsub 7).apply L o = g (L o)) {ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)}
    (hℓ : ℓ' o = ℓ o) (v : (EuclideanSpace ℝ (Fin 2))) (P y : ℝ) :
    t.propMom 7 (GE.frameLoops o u ℓ' v P y) = t.propMom 7 (GE.frameLoops o u ℓ 0 P 0) := by
  have hcu : t.route.loopCoeff 7 u = 0 := hC.cu
  have hL : GE.frameLoops o u ℓ' v P y o = GE.frameLoops o u ℓ 0 P 0 o := by simp [GE.frameLoops, hℓ]
  simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl7, hL, hcu, Int.cast_zero, zero_mul,
    zero_smul, add_zero]

/-- **[R.15a.3.p2.v109c]** The bilinear numerator `m_{μν}` of a term with the numerator matrix [R.15a.3.p2.v95g], read
by `φ`, with the constant `F`. -/
noncomputable def vertexLeftBil (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) (F : ℂ)
    (φ : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] ℂ) (p : LC) (μ ν : Fin 4) : ℂ :=
  -(1 / 2) * (F * (vertexLeftKappa f t * φ (crossBil
    (GE.photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i) (DiracModel4.γ (cvec t.kin.projectorP)) (DiracModel4.γ (cvec p))
      (lcBasis μ) (lcBasis ν))))

/-- **[R.15a.3.p2.v109d] The numerator of `b`, `T_{0} b` in the form of N1c-tt.** -/
theorem vertexLeft_num_quad (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) (F : ℂ) (φ : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] ℂ)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (L : ℝ → GE.FullLoop (CtGraphs.vertexLeft f)) (p : LC)
    {s r5 r2 m5 m2 : ℝ} (hs : s * s = 1) (k v : (EuclideanSpace ℝ (Fin 2))) (h7 : ∀ y, t.propMom 7 (L y) = p)
    (h5 : ∀ y, t.propMom 5 (L y) = ⟨s * (r5 + y), s * m5, s • (v + k)⟩)
    (h2 : ∀ y, t.propMom 2 (L y) = ⟨s * (r2 + y), s * m2, s • (v + k)⟩) {N : ℂ[X]}
    (hN : ∀ y : ℝ, N.eval (y : ℂ) = F * (vertexLeftKappa f t * φ (vertexLeftNumMat f t ⟨dir, L y, 0, true⟩
      (4 - 2 * 0)))) :
    N = LF.numPoly (LF.quadCoeff (fun μ ν => -2 * vertexLeftBil f t F φ p μ ν)
      (LF.lineVec r5 m5 fun i => v i + k i) (LF.lineVec r2 m2 fun i => v i + k i)) := by
  have hv : ∀ (r m y : ℝ) (μ : Fin 4), (LF.lineVec (r + y) m (fun i => (v + k) i) μ : ℂ) =
      (LF.lineVec r m (fun i => v i + k i) μ : ℂ) + if μ = 0 then (y : ℂ) else 0 := by
    intro r m y μ
    fin_cases μ <;> simp [LF.lineVec]
  refine LF.eq_of_eval_real fun y => ?_
  rw [hN, vertexLeftNumMat_four, h7, h5, h2, crossBil_basis _ _ _ _ hs, LF.eval_quadCoeff, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hv, hv, vertexLeftBil]
  ring

/-- **[R.15a.3.p2.v238]** The two limits behind [R.15a.3.p2.v109]: the shell values of `b` (`θ = 1`) and `T_{0} b` (`θ = 0`) tend to a
constant, and the rest times `tt` tends to `A₀`. -/
theorem vertexLeft_tendsto_cross (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7) (θ : ℝ)
    (hl4 : ∀ L, (t.factorTerm.lsub 4).apply L u = L u) (hl2 : ∀ L, (t.factorTerm.lsub 2).apply L u = L u)
    (hl2o : ∀ L, (t.factorTerm.lsub 2).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (hl5 : ∀ L, (t.factorTerm.lsub 5).apply L u = L u)
    (hl5o : ∀ L, (t.factorTerm.lsub 5).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {P D e : ℝ} {p : LC} {F : ℂ} {φ : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] ℂ}
    (h7 : ∀ v y, t.factorTerm.propMom 7 (GE.frameLoops o u ℓ v P y) = p)
    (hD : D = θ * vertexLeftDelta f t o u (ℓ o).1) (he : e = vertexLeftE f t u)
    {B : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : GE.ShellForm t u ℓ 1 ![2 * (ℓ u).1, 2 * ((ℓ u).1 + D + e), 2 * ((ℓ u).1 + D)] B ![1, 1, 1] w N)
    (hB : LF.circleB B ![1, 1, 1] w = fun v j => GE.lineB t.factorTerm o u ℓ v P 0 (vertexLeftLines j))
    (hN : ∀ v (y : ℝ), (N v).eval (y : ℂ) = F * (vertexLeftKappa f t.factorTerm * φ
      (vertexLeftNumMat f t.factorTerm ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, 0, true⟩ (4 - 2 * 0)))) :
    ∃ G₀, Tendsto (LF.shellSum 1 ![2 * (ℓ u).1, 2 * ((ℓ u).1 + D + e), 2 * ((ℓ u).1 + D)] (LF.circleB B ![1, 1, 1] w) N) atTop (𝓝 G₀) ∧
      Tendsto (fun tt : ℝ => (tt : ℂ) * (LF.shellSum 1 ![2 * (ℓ u).1, 2 * ((ℓ u).1 + D + e), 2 * ((ℓ u).1 + D)]
        (LF.circleB B ![1, 1, 1] w) N tt - G₀)) atTop (𝓝 (LF.loopA0 (fun n => (ℓ u).1 + ![D + e, D, 0] n)
      ![t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * P + t.route.qCoeff 7 * t.factorTerm.kin.q.plus),
        t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * P), 0]
      ![fun i => t.route.loopCoeff 2 u * (θ * t.route.loopCoeff 7 o) * (ℓ o).2 i,
        fun i => t.route.loopCoeff 2 u * (θ * t.route.loopCoeff 7 o) * (ℓ o).2 i, 0]
      (vertexLeftBil f t.factorTerm F φ p))) := by
  obtain ⟨-, m2, m5⟩ := vertexLeft_frame_moms f t.factorTerm hC hq2 hq4 hq5 θ hl4 hl2 hl2o ℓ P
  replace m5 := m5 hl5 hl5o
  obtain ⟨-, eb⟩ := vertexLeft_cross_denoms f t.factorTerm hC hq2 hq4 hq5 θ hl4 hl2 hl2o hl5 hl5o ℓ P
  have hs : (t.route.loopCoeff 2 u : ℝ) * t.route.loopCoeff 2 u = 1 := by
    have : t.route.loopCoeff 2 u = 1 ∨ t.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> rw [h] <;> norm_num
  rw [eb] at hB
  unfold vertexLeftDelta at hD
  unfold vertexLeftE at he
  rw [show t.factorTerm.route = t.route from rfl] at m2 m5 hB
  set s : ℝ := ((t.route.loopCoeff 2 u : ℤ) : ℝ)
  set x : ℝ := ((t.route.loopCoeff 7 o : ℤ) : ℝ)
  set r : ℝ := ((t.route.qCoeff 7 : ℤ) : ℝ)
  set qp := t.factorTerm.kin.q.plus
  set qm := t.factorTerm.kin.q.minus
  set l := (ℓ u).1
  have hy : ∀ n, l + ![D + e, D, 0] n ≠ 0 := by
    intro n
    fin_cases n
    · have := h.slope 1; simp at this; simpa [add_assoc] using this
    · have := h.slope 2; simp at this; simpa using this
    · have := h.slope 0; simp at this; simpa using this
  have hk : ∀ (v : (EuclideanSpace ℝ (Fin 2))), (θ * x) • (ℓ o).2 + s • v = s • (v + (s * (θ * x)) • (ℓ o).2) := fun v => by
    rw [smul_add, smul_smul, ← mul_assoc s s, hs, one_mul, add_comm]
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hBB : ∀ v n, LF.circleB B ![1, 1, 1] w v (finRotate 3 n) = 2 * (l + ![D + e, D, 0] n) *
      ![s * (x * P + r * qp), s * (x * P), 0] n -
        ((v 0 + (![fun i => s * (θ * x) * (ℓ o).2 i, fun i => s * (θ * x) * (ℓ o).2 i, 0] : Fin 3 → Fin 2 → ℝ) n 0) ^ 2 +
          (v 1 + (![fun i => s * (θ * x) * (ℓ o).2 i, fun i => s * (θ * x) * (ℓ o).2 i, 0] : Fin 3 → Fin 2 → ℝ) n 1) ^ 2) := by
    intro v n
    rw [hB]
    fin_cases n
    · refine Eq.trans ?_ (circle_line hs (x * P + r * qp) (θ * (x * (ℓ o).1) + s * l + r * qm) (l + (D + e))
        (s * (x * P + r * qp)) (θ * x) (ℓ o).2 v ?_)
      · simp [LF.circleB, r0, r1, r2]
      · rw [hD, he]; linear_combination (-(x * P + r * qp) * (θ * (x * (ℓ o).1) + r * qm)) * hs
    · refine Eq.trans ?_ (circle_line hs (x * P) (θ * (x * (ℓ o).1) + s * l) (l + D)
        (s * (x * P)) (θ * x) (ℓ o).2 v ?_)
      · simp [LF.circleB, r0, r1, r2]
      · rw [hD]; linear_combination (-(x * P) * (θ * (x * (ℓ o).1))) * hs
    · simp [LF.circleB, r0, r1, r2, EuclideanSpace.norm_sq_eq]
  have hNN : ∀ v, N v = LF.numPoly (LF.quadCoeff (fun μ ν => -2 * vertexLeftBil f t.factorTerm F φ p μ ν)
      (LF.lineVec (s * (x * P + r * qp)) (l + (D + e)) fun i => v i + s * (θ * x) * (ℓ o).2 i)
      (LF.lineVec (s * (x * P)) (l + D) fun i => v i + s * (θ * x) * (ℓ o).2 i)) := by
    intro v
    have hq := vertexLeft_num_quad f t.factorTerm F φ (Pi.single u 1) (fun y => GE.frameLoops o u ℓ v P y) p
      (r5 := s * (x * P + r * qp)) (r2 := s * (x * P)) (m5 := l + (D + e)) (m2 := l + D) hs
      ((s * (θ * x)) • (ℓ o).2) v (h7 v)
      (fun y => (m5 v y).trans (by
        rw [hk]
        simp only [LC.mk.injEq, and_true]
        rw [hD, he]
        constructor
        · linear_combination (-(x * P + r * qp)) * hs
        · linear_combination (-(θ * (x * (ℓ o).1) + r * qm)) * hs))
      (fun y => (m2 v y).trans (by
        rw [hk]
        simp only [LC.mk.injEq, and_true]
        rw [hD]
        constructor
        · linear_combination (-(x * P)) * hs
        · linear_combination (-(θ * (x * (ℓ o).1))) * hs)) (hN v)
    simpa only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] using hq
  obtain ⟨G, h0, h1⟩ := LF.tendsto_shellSum_quad (Or.inl rfl) hy
    ![s * (x * P + r * qp), s * (x * P), 0]
    ![fun i => s * (θ * x) * (ℓ o).2 i, fun i => s * (θ * x) * (ℓ o).2 i, 0]
    (vertexLeftBil f t.factorTerm F φ p) (a := ![2 * l, 2 * (l + D + e), 2 * (l + D)]) (B := B) (c := ![1, 1, 1])
    (w := w) (N := N) (finRotate 3) (fun n => by fin_cases n <;> simp [r0, r1, r2] <;> ring) hBB hNN h.apart
  rw [Complex.ofReal_one, one_mul] at h1
  exact ⟨G, h0, h1⟩

/-- **[R.15a.3.p2.v109] V9.3 a: `A₀` of `b` (`θ = 1`) and of `T_{0} b` (`θ = 0`)** at a point `l⁻` where no minus
component vanishes: the closed form [R.15a.3.E.h2y31f] with the lines in the order `5`, `2`, `4`. -/
theorem vertexLeft_uvLogCoeff_cross (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7) (θ : ℝ)
    (hl4 : ∀ L, (t.factorTerm.lsub 4).apply L u = L u) (hl2 : ∀ L, (t.factorTerm.lsub 2).apply L u = L u)
    (hl2o : ∀ L, (t.factorTerm.lsub 2).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (hl5 : ∀ L, (t.factorTerm.lsub 5).apply L u = L u)
    (hl5o : ∀ L, (t.factorTerm.lsub 5).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {P D e : ℝ} {p : LC} {F : ℂ} {φ : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] ℂ}
    (h7 : ∀ v y, t.factorTerm.propMom 7 (GE.frameLoops o u ℓ v P y) = p)
    (hD : D = θ * vertexLeftDelta f t o u (ℓ o).1) (he : e = vertexLeftE f t u)
    {B : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : GE.ShellForm t u ℓ 1 ![2 * (ℓ u).1, 2 * ((ℓ u).1 + D + e), 2 * ((ℓ u).1 + D)] B ![1, 1, 1] w N)
    (hB : LF.circleB B ![1, 1, 1] w = fun v j => GE.lineB t.factorTerm o u ℓ v P 0 (vertexLeftLines j))
    (hN : ∀ v (y : ℝ), (N v).eval (y : ℂ) = F * (vertexLeftKappa f t.factorTerm * φ
      (vertexLeftNumMat f t.factorTerm ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, 0, true⟩ (4 - 2 * 0)))) :
    uvLogCoeff (GE.uvBarInput t u ℓ 0) = LF.loopA0 (fun n => (ℓ u).1 + ![D + e, D, 0] n)
      ![t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * P + t.route.qCoeff 7 * t.factorTerm.kin.q.plus),
        t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * P), 0]
      ![fun i => t.route.loopCoeff 2 u * (θ * t.route.loopCoeff 7 o) * (ℓ o).2 i,
        fun i => t.route.loopCoeff 2 u * (θ * t.route.loopCoeff 7 o) * (ℓ o).2 i, 0]
      (vertexLeftBil f t.factorTerm F φ p) := by
  obtain ⟨_, h0, h1⟩ := vertexLeft_tendsto_cross f t hC hq2 hq4 hq5 θ hl4 hl2 hl2o hl5 hl5o ℓ h7 hD he h hB hN
  exact uvLogCoeff_uvBarInput_zero t u ℓ h.shell h0 h1

/-- **[R.15a.3.p2.v109e]** The functionals do not see `ℓ_u`. -/
theorem vertexLeft_weight_congr (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hv : t.vsub 0 = GE.MomSub.id _) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    {ℓ ℓ' : LoopMomenta (CtGraphs.vertexLeft f)} (hℓ : ℓ' o = ℓ o) (P : ℝ) :
    vertexLeftEntry f t o u ℓ' P = vertexLeftEntry f t o u ℓ P ∧
      vertexLeftTrace f t o u ℓ' P = vertexLeftTrace f t o u ℓ P := by
  have hF : ∀ x, (CtGraphs.vertexLeftQFrame false f).β x = 0 → t.route.loopCoeff x u = 0 := by
    intro x hx
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved u) x
    simpa [hC.cu, hx] using this
  have h := funext fun σ => vertexLeft_targetFactor_frame f t hv (hF 0 rfl) (hF 1 rfl) hC.all hℓ 0 P 0 σ
  constructor
  · unfold vertexLeftEntry
    simp only [fun σ => congrFun h σ]
  · unfold vertexLeftTrace
    simp only [fun σ => congrFun h σ]

/-- **[R.15a.3.p2.v109f]** The constant `c = iπ κ` of the four values, `κ` [R.15a.3.p2.v98e]; equal for the four terms. -/
noncomputable def vertexLeftC (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f)) : ℂ :=
  Real.pi * Complex.I * vertexLeftKappa f b.factorTerm

/-- **[R.15a.3.p2.v109f]** The tree matrix [R.15a.3.p2.v108e] at the momentum of the cut line. -/
noncomputable def vertexLeftTreeMat (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P : ℝ) : (Matrix (Fin 4) (Fin 4) ℂ) :=
  crossBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)
    (DiracModel4.γ (cvec t.factorTerm.kin.projectorP)) (DiracModel4.γ (cvec (t.factorTerm.propMom 7 (GE.frameLoops o u ℓ 0 P 0))))

/-- **[R.15a.3.p2.v109f] The tree value `B`** at the outer point `ℓ_o`: measure and cut factor of `b`, colour and target
factor, and the tree matrix in the place of the crossed line. -/
noncomputable def vertexLeftTree (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) : ℂ :=
  GE.exactFactor b 7 o ℓ * vertexLeftEntry f b o u ℓ (GE.exactPlus b 7 o ℓ)
    (vertexLeftTreeMat f b o u ℓ (GE.exactPlus b 7 o ℓ))

/-- **[R.15a.3.p2.v109f] The tree value `T_{0} B`:** hard kinematics and the trace of the target pair projection; `t` is
the term `T_{0} b`. -/
noncomputable def vertexLeftTreeHard (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) : ℂ :=
  let P : ℝ := -(t.route.loopCoeff 7 o * (t.route.qCoeff 7 * t.factorTerm.kin.q.plus))
  vertexLeftHardFactor f t * vertexLeftTrace f t o u ℓ P (vertexLeftTreeMat f t o u ℓ P)

/-- **[R.15a.3.p2.v110b]** The combination of N1e for the numerator [R.15a.3.p2.v109c] is the tree matrix. -/
theorem vertexLeftBil_contract (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) (F : ℂ) (φ : (Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ] ℂ)
    (p : LC) : -(vertexLeftBil f t F φ p 0 1 + vertexLeftBil f t F φ p 1 0) / 2 +
        (vertexLeftBil f t F φ p 2 2 + vertexLeftBil f t F φ p 3 3) / 2 =
      vertexLeftKappa f t * (F * φ (crossBorn (GE.photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i)
        (DiracModel4.γ (cvec t.kin.projectorP)) (DiracModel4.γ (cvec p)))) := by
  unfold vertexLeftBil
  generalize vertexLeftKappa f t = κ
  generalize GE.photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i = ab
  rw [← crossBil_contract]
  simp only [map_sub, map_smul, map_add, smul_eq_mul]
  generalize φ (crossBil ab _ _ (lcBasis 0) (lcBasis 1)) = a
  generalize φ (crossBil ab _ _ (lcBasis 1) (lcBasis 0)) = b
  generalize φ (crossBil ab _ _ (lcBasis 2) (lcBasis 2)) = c
  generalize φ (crossBil ab _ _ (lcBasis 3) (lcBasis 3)) = d
  ring

end DISFact
