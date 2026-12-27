import DISFact.Assembly.UVCancelVertexLeftFourReg
import DISFact.Assembly.UVCatEarsN1EtaPoint
import DISFact.Assembly.UVCancelVertexLeftChain
import DISFact.Assembly.RouteClass
import DISFact.Assembly.RouteGluonChord

/-!
# Shell average and `A₀` on `vertexLeft` (B62 V9.2 b, V9.2 c, V9.3 b)

First any graph: a term whose pointwise UV input has the value form [R.15a.3.p2.v100b] has the shell limit
[R.15a.3.p2.v100e]. Then the four terms `b`, `T_{0} b`, `T_{0,3} b`, `T_{0} (T_{0,3} b)` of `vertexLeft`. The first
part and the two pole lemmas [R.15a.3.p2.v102c], [R.15a.3.p2.v102d] do not mention `vertexLeft`, for reuse on the
right side and for the antiquark.
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter
open scoped Topology

variable {nf : ℕ} {th : QCDTheory}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v102a] V9.2 c, any graph:** `η → 0⁺` of the shell average [GE.E30c] at `σ = 0`, for a term in the
value form with poles apart on large circles. -/
theorem tendsto_uvBarShell_of_lineForm {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {ε : ℂ} {σ : ℝ}
    {a B c : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : LF.LineForm σ (uvBarPoint t u ℓ ε 0) a (LF.circleB B c w) N) (ha : ∀ j, a j ≠ 0)
    (hP : LF.PolesApart a B c w) :
    ∀ᶠ tt in atTop, Tendsto (fun η => uvBarShell t u ℓ ε tt η 0) (𝓝[>] 0)
      (𝓝 (LF.shellSum σ a (LF.circleB B c w) N tt)) := by
  filter_upwards [hP.eventually, eventually_ge_atTop 0] with tt h1 h2
  refine (LF.tendsto_circle_average h ha (LF.continuous_circleB B c w) h2 h1).congr fun η => ?_
  simp only [uvBarShell, LF.circlePt, mul_zero, neg_zero]

/-- **[R.15a.3.p2.v102a]** So [GE.E30a] at `ε = 0` is the shell value for large `tt`. -/
theorem uvBarInput_zero_of_lineForm {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {σ : ℝ}
    {a B c : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : LF.LineForm σ (uvBarPoint t u ℓ 0 0) a (LF.circleB B c w) N) (ha : ∀ j, a j ≠ 0)
    (hP : LF.PolesApart a B c w) :
    ∀ᶠ tt in atTop, uvBarInput t u ℓ 0 tt = LF.shellSum σ a (LF.circleB B c w) N tt := by
  filter_upwards [tendsto_uvBarShell_of_lineForm h ha hP] with tt h1
  rw [uvBarInput_zero, h1.limUnder_eq]

/-- **[R.15a.3.p2.v102a]** And `A₀` is read off the shell value. -/
theorem uvLogCoeff_of_lineForm {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {σ : ℝ}
    {a B c : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : LF.LineForm σ (uvBarPoint t u ℓ 0 0) a (LF.circleB B c w) N) (ha : ∀ j, a j ≠ 0)
    (hP : LF.PolesApart a B c w) {A : ℂ}
    (hA : Tendsto (fun tt : ℝ => (tt : ℂ) * LF.shellSum σ a (LF.circleB B c w) N tt) atTop (𝓝 A)) :
    uvLogCoeff (uvBarInput t u ℓ 0) = A :=
  uvLogCoeff_uvBarInput_zero t u ℓ (tendsto_uvBarShell_of_lineForm h ha hP) (LF.tendsto_zero_of_mul hA)
    (by simpa only [sub_zero] using hA)

/-- **[R.15a.3.p2.v102b]** The linear denominator of a line from its momentum in the frame, at `l_reg² = 0`. -/
theorem line_of_propMom {t : Term Γ} {h : Fin Γ.g.nH} {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) {ℓ : LoopMomenta Γ} {P p s m c : ℝ} {k : (EuclideanSpace ℝ (Fin 2))}
    (hp : ∀ v y, t.propMom h (frameLoops o u ℓ v P y) = ⟨p + s * y, m, k + c • v⟩) (v : (EuclideanSpace ℝ (Fin 2))) :
    lineA t o u ℓ v P h = 2 * s * m ∧ lineB t o u ℓ v P 0 h =
      (2 * p * m - ‖k‖ ^ 2) + inner ℝ (-(2 * c) • k) v - c ^ 2 * ‖v‖ ^ 2 := by
  have hs : plusSlope t u h = s := by
    have e := (propMom_frameLoops t h hne ℓ v P 1).resolve_right
      (fun ⟨j, h1, h2⟩ => (hall j).elim h1 h2)
    rw [hp, hp] at e
    have := congrArg LC.plus e
    simp only at this
    linarith
  constructor
  · rw [lineA, hs, hp]
  · simp only [lineB, sqD, hp, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re, LC.dot,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

end GE

namespace LF

/-- **[R.15a.3.p2.v102c] V9.2 b for `b` and `T_{0} b`:** slopes `l`, `l + δ + e`, `l + δ`, all lines with `|v|²`. For
`δ = 0` (`T_{0} b`) the two lines with the same slope have poles that differ by a constant. -/
theorem polesApart_three {l δ e : ℝ} {B : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} (h1 : e ≠ 0) (h2 : δ + e ≠ 0)
    (h3 : l ≠ 0) (h : δ ≠ 0 ∨ (δ = 0 ∧ w 0 = w 2 ∧ B 0 ≠ B 2)) :
    PolesApart ![2 * l, 2 * (l + δ + e), 2 * (l + δ)] B ![1, 1, 1] w := by
  have h02 : (2 * l * 1 ≠ 2 * (l + δ) * 1) ∨ (2 * l * 1 = 2 * (l + δ) * 1 ∧
      (2 * l) • w 2 = (2 * (l + δ)) • w 0 ∧ 2 * l * B 2 ≠ 2 * (l + δ) * B 0) := by
    rcases h with h | ⟨rfl, hw, hB⟩
    · exact Or.inl fun h' => h (by linarith)
    · refine Or.inr ⟨by ring, by rw [hw, add_zero], fun h' => hB ?_⟩
      rw [add_zero] at h'
      exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero h3) h').symm
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl fun h' => h2 (by simp at h'; linarith)
  · exact h02
  · exact Or.inl fun h' => h2 (by simp at h'; linarith)
  · exact absurd rfl hij
  · exact Or.inl fun h' => h1 (by simp at h'; linarith)
  · rcases h02 with h' | ⟨h', h'', h'''⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨h'.symm, h''.symm, h'''.symm⟩
  · exact Or.inl fun h' => h1 (by simp at h'; linarith)
  · exact absurd rfl hij

/-- **[R.15a.3.p2.v102d] V9.2 b for `T_{0,3} b` and `T_{0} (T_{0,3} b)`:** the line `1` has slope `e` and does not see
`v`. -/
theorem polesApart_pair {l δ e : ℝ} {B : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} (h1 : e ≠ 0) (h3 : l ≠ 0)
    (h : δ ≠ 0 ∨ (δ = 0 ∧ w 0 = w 2 ∧ B 0 ≠ B 2)) :
    PolesApart ![2 * l, 2 * e, 2 * (l + δ)] B ![1, 0, 1] w := by
  have h02 : (2 * l * 1 ≠ 2 * (l + δ) * 1) ∨ (2 * l * 1 = 2 * (l + δ) * 1 ∧
      (2 * l) • w 2 = (2 * (l + δ)) • w 0 ∧ 2 * l * B 2 ≠ 2 * (l + δ) * B 0) := by
    rcases h with h | ⟨rfl, hw, hB⟩
    · exact Or.inl fun h' => h (by linarith)
    · refine Or.inr ⟨by ring, by rw [hw, add_zero], fun h' => hB ?_⟩
      rw [add_zero] at h'
      exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero h3) h').symm
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl fun h' => h1 (by simp at h'; linarith)
  · exact h02
  · exact Or.inl fun h' => h1 (by simp at h'; linarith)
  · exact absurd rfl hij
  · exact Or.inl fun h' => h1 (by simp at h'; linarith)
  · rcases h02 with h' | ⟨h', h'', h'''⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨h'.symm, h''.symm, h'''.symm⟩
  · exact Or.inl fun h' => h1 (by simp at h'; linarith)
  · exact absurd rfl hij

/-- **[R.15a.3.p2.v102d]** For `δ ≠ 0` all scaled poles are distinct. -/
theorem pair_scaled_ne {l δ e : ℝ} (h1 : e ≠ 0) (h : δ ≠ 0) : ∀ i j : Fin 3, i ≠ j →
    (![2 * l, 2 * e, 2 * (l + δ)] : Fin 3 → ℝ) i * (![1, 0, 1] : Fin 3 → ℝ) j ≠
      (![2 * l, 2 * e, 2 * (l + δ)] : Fin 3 → ℝ) j * (![1, 0, 1] : Fin 3 → ℝ) i := by
  intro i j hij h'
  fin_cases i <;> fin_cases j <;> simp at h' hij <;>
    first | exact h1 h' | exact h1 h'.symm | exact h h' | exact h (by linarith)

end LF

/-! ### `vertexLeft` -/

/-- **[R.15a.3.p2.v102e] The `q` coefficients of `vertexLeft`** if `q` avoids `{0, 3}` ([GE.7r]): `q` runs `1`–`4`–`2`. -/
theorem vertexLeft_qCoeff_of_avoids (f : Fin nf) (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (h : R.QAvoids ({0, 3} : Finset (Fin 5))) :
    R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ R.qCoeff 5 = R.qCoeff 7 ∧ R.qCoeff 7 = 1 := by
  have q1 : R.qCoeff (1 : Fin 12) = 0 := h (1 : Fin 12) (by simp)
  have q2 : R.qCoeff (2 : Fin 12) = 0 := h (2 : Fin 12) (by simp)
  have q4 : R.qCoeff (4 : Fin 12) = 0 := h (4 : Fin 12) (by simp)
  have p1 : R.qCoeff (10 : Fin 12) = -R.qCoeff (1 : Fin 12) := R.pair_q (1 : Fin 12)
  have p4 : R.qCoeff (9 : Fin 12) = -R.qCoeff (4 : Fin 12) := R.pair_q (4 : Fin 12)
  have p5 : R.qCoeff (8 : Fin 12) = -R.qCoeff (5 : Fin 12) := R.pair_q (5 : Fin 12)
  have p7 : R.qCoeff (11 : Fin 12) = -R.qCoeff (7 : Fin 12) := R.pair_q (7 : Fin 12)
  have e4 : ({7, 8, 9} : Finset (Fin 12)).sum R.qCoeff = 0 := by
    have := R.cons_q (4 : Fin 5)
    rw [show (CtGraphs.vertexLeft f).g.halfEdgesAt (4 : Fin 5) = ({7, 8, 9} : Finset (Fin 12)) from by
      ext x; fin_cases x <;> simp [FGraph.halfEdgesAt]] at this
    simpa [GE.qSource, VertexKind.photonFlavor] using this
  have e2 : ({10, 11} : Finset (Fin 12)).sum R.qCoeff = -1 := by
    have := R.cons_q (2 : Fin 5)
    rw [show (CtGraphs.vertexLeft f).g.halfEdgesAt (2 : Fin 5) = ({10, 11} : Finset (Fin 12)) from by
      ext x; fin_cases x <;> simp [FGraph.halfEdgesAt]] at this
    simpa [GE.qSource, VertexKind.photonFlavor] using this
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at e4
  rw [Finset.sum_pair (by decide)] at e2
  exact ⟨q2, q4, by omega, by omega⟩

/-- **[R.15a.3.p2.v102f] The routing facts in every labelling:** for the routing [GE.7] of a relabelled `vertexLeft`
(avoiding all collinear subgraphs) there is a shell centre `κ = 1`, and the `q` coefficients are as in
[R.15a.3.p2.v102e]. So the routing hypotheses of [R.15a.3.p2.v99] hold. -/
theorem vertexLeft_routing_facts (f : Fin nf)
    {σV : Equiv.Perm (Fin (CtGraphs.vertexLeft f).g.nV)} {σH : Equiv.Perm (Fin (CtGraphs.vertexLeft f).g.nH)}
    {R' : GE.MomentumRouting ((CtGraphs.vertexLeft f).relabel σV σH)}
    (hR : GE.canonicalRoutingAvoiding ((CtGraphs.vertexLeft f).relabel σV σH)
      ((CtGraphs.vertexLeft f).relabel σV σH).regionUnion = some R') :
    (∃ o u, GE.Centre (CtGraphs.vertexLeftQFrame false f) R'.unrelabel 1 o u) ∧
      R'.unrelabel.qCoeff 2 = 0 ∧ R'.unrelabel.qCoeff 4 = 0 ∧
      R'.unrelabel.qCoeff 5 = R'.unrelabel.qCoeff 7 ∧ R'.unrelabel.qCoeff 7 = 1 := by
  refine ⟨vertexLeftQ_centre_one false f hR, vertexLeft_qCoeff_of_avoids f _ fun h hh => ?_⟩
  refine GE.canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH h) ?_
  have h1 : (CtGraphs.vertexLeft f).g.vtx h ∈ (CtGraphs.vertexLeft f).regionUnion :=
    CutGraph.A_subset_regionUnion (Γ := CtGraphs.vertexLeft f)
      (⟨({0, 3} : Finset (Fin 5)), vertexLeft_isRegion_pair f⟩ : Region (CtGraphs.vertexLeft f)) hh
  rw [GE.relabel_vtx]
  exact (GE.mem_regionUnion_relabel _).mpr h1

/-- **[R.15a.3.p2.v103a] The momenta of the lines `4`, `2`, `5` of `vertexLeft` in the frame.** `θ = 1` if the line sees
`ℓ_o`, `θ = 0` if it sees only `ℓ_o⁺`. -/
theorem vertexLeft_frame_moms (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7) (θ : ℝ)
    (hl4 : ∀ L, (t.lsub 4).apply L u = L u) (hl2 : ∀ L, (t.lsub 2).apply L u = L u)
    (hl2o : ∀ L, (t.lsub 2).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P : ℝ) :
    let s : ℝ := t.route.loopCoeff 2 u
    let x : ℝ := t.route.loopCoeff 7 o
    let r : ℝ := t.route.qCoeff 7
    (∀ v y, t.propMom 4 (GE.frameLoops o u ℓ v P y) = ⟨0 + -s * y, -s * (ℓ u).1, 0 + -s • v⟩) ∧
      (∀ v y, t.propMom 2 (GE.frameLoops o u ℓ v P y) =
        ⟨x * P + s * y, θ * (x * (ℓ o).1) + s * (ℓ u).1, (θ * x) • (ℓ o).2 + s • v⟩) ∧
      ((∀ L, (t.lsub 5).apply L u = L u) →
        (∀ L, (t.lsub 5).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩) →
        ∀ v y, t.propMom 5 (GE.frameLoops o u ℓ v P y) =
          ⟨x * P + r * t.kin.q.plus + s * y, θ * (x * (ℓ o).1) + s * (ℓ u).1 + r * t.kin.q.minus,
            (θ * x) • (ℓ o).2 + s • v⟩) := by
  intro s x r
  have hcu : t.route.loopCoeff 7 u = 0 := hC.cu
  have hto : t.route.loopCoeff 2 o = t.route.loopCoeff 7 o := by
    have := hC.tout; rw [one_mul] at this; exact this
  have e5 : ∀ j, t.route.loopCoeff 5 j = t.route.loopCoeff 2 j := fun j => by
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved j) 5
    have h2 : t.route.loopCoeff 5 j = 0 * t.route.loopCoeff 7 j + 1 * t.route.loopCoeff 2 j := this
    rw [h2]; ring
  have e4 : ∀ j, t.route.loopCoeff 4 j = t.route.loopCoeff 7 j - t.route.loopCoeff 2 j := fun j => by
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved j) 4
    have h2 : t.route.loopCoeff 4 j = 1 * t.route.loopCoeff 7 j + -1 * t.route.loopCoeff 2 j := this
    rw [h2]; ring
  have e4o : t.route.loopCoeff 4 o = 0 := by rw [e4, hto, sub_self]
  have e4u : t.route.loopCoeff 4 u = -t.route.loopCoeff 2 u := by rw [e4, hcu, zero_sub]
  have Lo : ∀ v y, GE.frameLoops o u ℓ v P y o = ⟨P, (ℓ o).1, (ℓ o).2⟩ := fun v y => by
    simp [GE.frameLoops]
  have Lu : ∀ v y, GE.frameLoops o u ℓ v P y u = ⟨y, (ℓ u).1, v⟩ := fun v y => by
    simp [GE.frameLoops, hC.ne.symm]
  refine ⟨fun v y => ?_, fun v y => ?_, fun h5 h5o v y => ?_⟩
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl4, e4o, e4u, hq4, Lu,
      GE.Kin.q_perp]
    simp [s]
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, hl2, hl2o, hto, hq2, Lo, Lu,
      GE.Kin.q_perp]
    simp only [s, x, LC.mk.injEq]
    refine ⟨by simp, by push_cast; ring, by simp only [smul_smul, smul_zero, add_zero, mul_comm θ]⟩
  · simp only [GE.Term.propMom, GE.lineMomentum_two _ _ _ hC.ne hC.all, h5, h5o, e5, hto, hq5, Lo, Lu,
      GE.Kin.q_perp]
    simp only [s, x, r, LC.mk.injEq]
    refine ⟨by ring, by ring, by simp only [smul_smul, smul_zero, add_zero, mul_comm θ]⟩

/-- **[R.15a.3.p2.v103b] The denominators of `b` (`θ = 1`) and `T_{0} b` (`θ = 0`)** in the form of
[R.15a.3.p2.v102c], `δ = θ s x ℓ_o⁻`, `e = s r q⁻`. -/
theorem vertexLeft_cross_denoms (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7) (θ : ℝ)
    (hl4 : ∀ L, (t.lsub 4).apply L u = L u) (hl2 : ∀ L, (t.lsub 2).apply L u = L u)
    (hl2o : ∀ L, (t.lsub 2).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (hl5 : ∀ L, (t.lsub 5).apply L u = L u)
    (hl5o : ∀ L, (t.lsub 5).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P : ℝ) :
    let s : ℝ := t.route.loopCoeff 2 u
    let x : ℝ := t.route.loopCoeff 7 o
    let r : ℝ := t.route.qCoeff 7
    (fun j => GE.lineA t o u ℓ 0 P (vertexLeftLines j)) =
        ![2 * (ℓ u).1, 2 * ((ℓ u).1 + θ * (s * (x * (ℓ o).1)) + s * (r * t.kin.q.minus)),
          2 * ((ℓ u).1 + θ * (s * (x * (ℓ o).1)))] ∧
      (fun v j => GE.lineB t o u ℓ v P 0 (vertexLeftLines j)) =
        LF.circleB ![0, 2 * (x * P + r * t.kin.q.plus) * (θ * (x * (ℓ o).1) + s * (ℓ u).1 + r * t.kin.q.minus) -
          ‖(θ * x) • (ℓ o).2‖ ^ 2, 2 * (x * P) * (θ * (x * (ℓ o).1) + s * (ℓ u).1) - ‖(θ * x) • (ℓ o).2‖ ^ 2]
          ![1, 1, 1] ![0, -(2 * s) • (θ * x) • (ℓ o).2, -(2 * s) • (θ * x) • (ℓ o).2] := by
  intro s x r
  obtain ⟨m4, m2, m5⟩ := vertexLeft_frame_moms f t hC hq2 hq4 hq5 θ hl4 hl2 hl2o ℓ P
  have h4 := GE.line_of_propMom hC.ne hC.all m4
  have h2 := GE.line_of_propMom hC.ne hC.all m2
  have h5 := GE.line_of_propMom hC.ne hC.all (m5 hl5 hl5o)
  have hs : s * s = 1 := by
    have : t.route.loopCoeff 2 u = 1 ∨ t.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> simp only [s, h] <;> norm_num
  refine ⟨?_, ?_⟩
  rotate_left 1
  · funext v j
    fin_cases j
    · refine (h4 v).2.trans ?_
      simp only [LF.circleB, Fin.zero_eta, Matrix.cons_val_zero, smul_zero, inner_zero_left, norm_zero]
      linear_combination (-‖v‖ ^ 2) * hs
    · refine (h5 v).2.trans ?_
      simp only [LF.circleB, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [sq s, hs]
    · refine (h2 v).2.trans ?_
      simp only [LF.circleB, Fin.reduceFinMk, Matrix.cons_val]
      rw [sq s, hs]
  · funext j
    fin_cases j
    · refine (h4 0).1.trans ?_
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination (2 * (ℓ u).1) * hs
    · refine (h5 0).1.trans ?_
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (2 * (ℓ u).1) * hs
    · refine (h2 0).1.trans ?_
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination (2 * (ℓ u).1) * hs

/-- **[R.15a.3.p2.v103c] The denominators of `T_{0,3} b` (`θ = 1`) and `T_{0} T_{0,3} b` (`θ = 0`)** in the form of
[R.15a.3.p2.v102d]. -/
theorem vertexLeft_pair_denoms (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u)
    (hq2 : t.route.qCoeff 2 = 0) (hq4 : t.route.qCoeff 4 = 0)
    (hq5 : t.route.qCoeff 5 = t.route.qCoeff 7) (θ : ℝ)
    (hl4 : ∀ L, (t.lsub 4).apply L u = L u) (hl2 : ∀ L, (t.lsub 2).apply L u = L u)
    (hl2o : ∀ L, (t.lsub 2).apply L o = ⟨(L o).plus, θ * (L o).minus, θ • (L o).perp⟩)
    (hl7 : ∀ L, (t.lsub 7).apply L o = ⟨(L o).plus, 0, 0⟩)
    (hl5 : ∀ L j, (t.lsub 5).apply L j = ⟨(L j).plus, 0, 0⟩)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    let s : ℝ := t.route.loopCoeff 2 u
    let x : ℝ := t.route.loopCoeff 7 o
    let r : ℝ := t.route.qCoeff 7
    let P : ℝ := -(x * (r * t.kin.q.plus))
    (fun j => GE.lineA t o u ℓ 0 P (vertexLeftLines j)) =
        ![2 * (ℓ u).1, 2 * (s * (r * t.kin.q.minus)), 2 * ((ℓ u).1 + θ * (s * (x * (ℓ o).1)))] ∧
      (fun v j => GE.lineB t o u ℓ v P 0 (vertexLeftLines j)) =
        LF.circleB ![0, 0, 2 * (x * P) * (θ * (x * (ℓ o).1) + s * (ℓ u).1) - ‖(θ * x) • (ℓ o).2‖ ^ 2]
          ![1, 0, 1] ![0, 0, -(2 * s) • (θ * x) • (ℓ o).2] := by
  intro s x r P
  obtain ⟨m4, m2, -⟩ := vertexLeft_frame_moms f t hC hq2 hq4 hq5 θ hl4 hl2 hl2o ℓ P
  have h4 := GE.line_of_propMom hC.ne hC.all m4
  have h2 := GE.line_of_propMom hC.ne hC.all m2
  have hl2p : ∀ L j, ((t.lsub 2).apply L j).plus = (L j).plus := fun L j => by
    rcases hC.all j with rfl | rfl
    · rw [hl2o]
    · rw [hl2]
  have m5 : ∀ v y, t.propMom 5 (GE.frameLoops o u ℓ v P y) =
      ⟨0 + s * y, r * t.kin.q.minus, 0 + (0 : ℝ) • v⟩ := fun v y => by
    refine (vertexLeft_pair_moms f t hC hq2 hq4 hq5 hl7 hl5 hl4 hl2p ℓ v y).2.1.trans ?_
    simp [s, r]
  have h5 := GE.line_of_propMom hC.ne hC.all m5
  have hs : s * s = 1 := by
    have : t.route.loopCoeff 2 u = 1 ∨ t.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> simp only [s, h] <;> norm_num
  constructor
  · funext j
    fin_cases j
    · refine (h4 0).1.trans ?_
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linear_combination (2 * (ℓ u).1) * hs
    · refine (h5 0).1.trans ?_
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · refine (h2 0).1.trans ?_
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination (2 * (ℓ u).1) * hs
  · funext v j
    fin_cases j
    · refine (h4 v).2.trans ?_
      simp only [LF.circleB, Fin.zero_eta, Matrix.cons_val_zero, smul_zero, inner_zero_left, norm_zero]
      linear_combination (-‖v‖ ^ 2) * hs
    · refine (h5 v).2.trans ?_
      simp [LF.circleB]
    · refine (h2 v).2.trans ?_
      simp only [LF.circleB, Fin.reduceFinMk, Matrix.cons_val]
      rw [sq s, hs]

end DISFact
