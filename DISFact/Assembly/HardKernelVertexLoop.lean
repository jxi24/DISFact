import DISFact.Assembly.HardKernelVertexValue

/-!
# The virtual vertex left of the cut: `disOneLoop` equals the form factor (P4.h13, [G.37.V6.check] for `vertexG`)

`disOneLoop_vertexG`: for `ξ = 1`, `0 < ‖ε‖ < 1`, [G.37.E33] on `vertexG` (`T x c y | c' T`, gluon `x y`) is the endpoint term
`e_f² F_V/(5! 12!)`, `F_V` the phase-C form factor [G.37.V6]. It holds for every routing of `vertexG`.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-- **[P4.h13.u16]** `vertexG` is the representative `outer true true`, hence a DIS graph. -/
theorem vertexG_isDIS (f : Fin nf) : (vertexG f).IsDIS := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) false =
      ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] := by
    funext h; fin_cases h <;> rfl
  have e : (OrderTwoShape.outer true true).graph f f false = vertexG f :=
    congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]
          pair_invol := by decide
          field := F }
      side := ![true, true, false, true, true] } : CutGraph nf)) hF
  have h := ((Set.Finite.mem_toFinset _).1
    ((OrderTwoShape.outer true true).graph_mem_disGraphs f f false)).1
  rw [e] at h
  exact h

/-- **[P4.h13.u17]** Routing table of `vertexG`. -/
theorem route_vertex {f : Fin nf} (R : MomentumRouting (vertexG f)) :
    RealRoute f R 2 ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] := by
  refine ⟨by decide, fun h j => ?_⟩
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
  have p0 := pr 0
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p5 := pr 5
  have p8 := pr 8
  simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4
  fin_cases h <;> simp <;> omega

/-- **[P4.h13.u18]** No insertion when every uncut internal line carries the hard loop and no target leg or cut line
does. -/
theorem insertions_of_loop {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    {R : MomentumRouting (realG f p hp sx sy)} {e : Fin 12} {tab : Fin 12 → ℤ × ℤ} (h : RealRoute f R e tab)
    (hun : ∀ u : Fin 12, u ≠ 0 → u ≠ 1 → p u ≠ 0 → p u ≠ 1 → Canon.isCut (realG f p hp sx sy) u = false →
      (tab u).2 ≠ 0)
    (hT : (tab 0).2 = 0 ∧ (tab 1).2 = 0)
    (hcut : ∀ u : Fin 12, Canon.isCut (realG f p hp sx sy) u = true → (tab u).2 = 0) :
    externalInsertion R = false ∧
      ∀ t : Term (realG f p hp sx sy), t.route = R → onShellInsertion t = false := by
  have tgt : ∀ h : Fin 12, (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) = .target →
      h = 0 ∨ h = 1 := by intro h; fin_cases h <;> simp
  have ntgt : ∀ h : Fin 12, (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) ≠ .target →
      h ≠ 0 ∧ h ≠ 1 := by intro h; fin_cases h <;> simp
  have pl : ∀ (h : Fin 12) j, R.loopCoeff (p h) j = -R.loopCoeff h j := fun h j => (flow_loop f R j).pair h
  have key : ∀ (u k : Fin 12) (s : ℤ), (tab u).2 ≠ 0 → (tab k).2 = 0 →
      (∀ j, R.loopCoeff u j = s * R.loopCoeff k j) → False := by
    intro u k s hu hk hs
    have h0 := hs i0
    have h1 := hs i1
    rw [h.eq u, h.eq k, hk] at h0 h1
    have hz : (tab u).2 * (R.loopCoeff (0 : Fin 12) i0 * R.loopCoeff e i1 -
        R.loopCoeff (0 : Fin 12) i1 * R.loopCoeff e i0) = 0 := by
      linear_combination R.loopCoeff (0 : Fin 12) i0 * h1 - R.loopCoeff (0 : Fin 12) i1 * h0
    rcases h.det.1 with d | d <;> rw [d] at hz <;> omega
  constructor
  · rw [Bool.eq_false_iff]
    intro H
    simp only [externalInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, beq_iff_eq, List.all_eq_true, forall_const,
      Bool.or_eq_true] at H
    obtain ⟨u, ⟨⟨⟨⟨u1, u2⟩, u3⟩, -⟩, k, ⟨kT, -⟩, hsame⟩⟩ := H
    have hu := hun u (ntgt u u1).1 (ntgt u u1).2 (ntgt _ u2).1 (ntgt _ u2).2 u3
    have hk : (tab k).2 = 0 := by rcases tgt k kT with rfl | rfl; exacts [hT.1, hT.2]
    rcases hsame with ⟨-, y⟩ | ⟨-, y⟩
    · exact key u k 1 hu hk fun j => by rw [y j, one_mul]
    · exact key u k (-1) hu hk fun j => by rw [y j]; exact (pl k j).trans (by ring)
  · rintro t rfl
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne, List.all_eq_true, forall_const, Bool.or_eq_true] at H
    obtain ⟨u, ⟨⟨⟨⟨u3, u1⟩, u2⟩, -⟩, k, ⟨kc, -⟩, hsame⟩⟩ := H
    have hu := hun u (ntgt u u1).1 (ntgt u u1).2 (ntgt _ u2).1 (ntgt _ u2).2 u3
    rcases hsame with ⟨y, -⟩ | ⟨y, -⟩
    · exact key u k 1 hu (hcut k kc) fun j => by rw [y j, one_mul]
    · exact key u k (-1) hu (hcut k kc) fun j => by rw [y j]; exact (pl k j).trans (by ring)

/-- **[P4.h13.u19]** The `l⁻` integral of a function of `k₀ − σ l⁻`, `σ = ±1`. -/
theorem integral_shift {g : ℝ → ℂ} (k0 : ℝ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (∫ lm : ℝ, g (k0 - (σ : ℝ) * lm)) = ∫ lm : ℝ, g lm := by
  rcases hσ with rfl | rfl
  · simpa using integral_sub_left_eq_self g volume k0
  · simpa using integral_add_left_eq_self g k0

/-- **[P4.h13.u20]** The momenta of `vertexG` at `z = 1` from the loop quark's. -/
theorem vertexKin_of {Q X m ρ : ℝ} (l : LC) (h1 : l.plus = X) (h2 : l.minus = m) (h3 : ‖l.perp‖ ^ 2 = ρ ^ 2) :
    VertexKin Q m (X * Q ^ 2 / 2) (2 * X * m - ρ ^ 2) l (lcAdd (momentum 1) (lcZsmul (-1) l))
      (lcAdd (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q))) (lcZsmul (-1) l))
      (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q))) := by
  have hn : inner ℝ l.perp l.perp = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, h3]
  rw [photonMom_eq]
  constructor <;>
    simp only [LC.dot, momentum, lcAdd, lcZsmul, smul_zero, add_zero, zero_add, inner_zero_left, inner_zero_right,
      inner_smul_left, inner_smul_right, hn, h1, h2, Int.cast_neg, Int.cast_one, one_mul, conj_trivial] <;>
    push_cast <;> ring

/-- **[P4.h13.u20a]** Linear relations between the momenta. -/
theorem lc_eight (p q v : LC) : lcAdd (lcAdd (lcZsmul 1 p) (lcZsmul (-1) v)) (lcZsmul 1 q) =
    lcAdd (lcAdd p (lcZsmul 1 q)) (lcZsmul (-1) v) := by
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u20a]** -/
theorem lc_six (p q v : LC) : lcAdd (lcAdd (lcZsmul 0 p) (lcZsmul 1 v)) (lcZsmul (-1) q) =
    lcAdd p (lcZsmul (-1) (lcAdd (lcAdd p (lcZsmul 1 q)) (lcZsmul (-1) v))) := by
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u20a]** -/
theorem lc_two (p q v : LC) : v = lcAdd (lcAdd p (lcZsmul 1 q))
    (lcZsmul (-1) (lcAdd (lcAdd p (lcZsmul 1 q)) (lcZsmul (-1) v))) := by
  obtain ⟨a, b, w⟩ := v
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u20a]** -/
theorem lc_nine (p q v : LC) : lcAdd (lcAdd (lcZsmul 1 p) (lcZsmul 0 v)) (lcZsmul 1 q) =
    lcAdd p (lcZsmul 1 q) := by
  simp only [lcAdd, lcZsmul, LC.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by module⟩

/-- **[P4.h13.u20b]** The numerator [P4.h13.u6] in the variables of [P4.h13.u7]. -/
theorem numerator_eq_vertexMinus (Q X m ρ η : ℝ) (ε p a : ℂ) :
    p * (I * a * (8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * m + 2 * Q ^ 2 * (X * Q ^ 2 / 2 : ℝ) +
        ε * Q ^ 2 * (2 * X * m - ρ ^ 2 : ℝ) - 4 * m * (X * Q ^ 2 / 2 : ℝ))) /
      (Model.SM.feynmanDenom true ((2 * X * m - ρ ^ 2 : ℝ) : ℂ) η *
        Model.SM.feynmanDenom true ((2 * X * m - ρ ^ 2 - 2 * m : ℝ) : ℂ) η *
        Model.SM.feynmanDenom true ((2 * X * m - ρ ^ 2 - 2 * (X * Q ^ 2 / 2) : ℝ) : ℂ) η)) =
      p * (I * a) * vertexMinus Q X (ρ ^ 2) ε η m := by
  rw [vertexMinus, show 2 * X * m - ρ ^ 2 - 2 * (X * Q ^ 2 / 2) = 2 * X * m - ρ ^ 2 - X * Q ^ 2 by ring]
  generalize Model.SM.feynmanDenom true ((2 * X * m - ρ ^ 2 : ℝ) : ℂ) η = D1
  generalize Model.SM.feynmanDenom true ((2 * X * m - ρ ^ 2 - 2 * m : ℝ) : ℂ) η = D2
  generalize Model.SM.feynmanDenom true ((2 * X * m - ρ ^ 2 - X * Q ^ 2 : ℝ) : ℂ) η = D3
  push_cast
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
/-- **[P4.h13.u21] The virtual vertex left of the cut** is `e_f² F_V` times the Born endpoint. -/
theorem disOneLoop_vertexG (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    disOneLoop th radialDimReg ct (.quark f) (vertexG f) .F2 Q μ ε =
      partonicTreeDelta (vertexG f)
        ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
  classical
  have hD := vertexG_isDIS f
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (vertexG f)
    (Canon.hasCutWilson_eq_false_of_isDIS hD.1)
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 4) (by simp [qSource, Fin.sum_univ_succ]))
  have hr := route_vertex R
  obtain ⟨j, c, hshape, hac, hbc⟩ := hr.exists_hardShape
  obtain ⟨hext, hon⟩ := insertions_of_loop hr
    (by intro u; fin_cases u <;> simp [Canon.isCut]) ⟨rfl, rfl⟩
    (by intro u; fin_cases u <;> simp [Canon.isCut])
  have hcut : cutReps (Γ := vertexG f) = [(9 : Fin 12)] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  obtain ⟨L, hL, hL0, hLp⟩ := hr.externalPoint rfl rfl (photonMom 1 0 1 Q) (by rw [photonMom_eq])
  rw [disOneLoop_one ct f hR hD (legs_real f rfl rfl) hext hon hcut μ hQ ε hL]
  set t := disTerm th ct R .F2 Q μ 1 hQ one_pos with ht
  have hq : t.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R .F2 Q μ 1 hQ one_pos
  have hbase : t = Term.base t.kin R := rfl
  have hpm : ∀ (h : Fin 12) (M : FullLoop (vertexG f)),
      t.propMom h M = lineMomentum R (photonMom 1 0 1 Q) h M := fun h M => by
    rw [← hq]; exact propMom_base t.kin R h M
  obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
  have p1 := pr 1
  have p2 := pr 2
  have p3 := pr 3
  have p5 := pr 5
  have p8 := pr 8
  simp at p1 p2 p3 p5 p8 v0 v1 v2 v3 v4
  -- the slopes
  set σ : ℤ := R.loopCoeff (2 : Fin 12) i0 * c i0 + R.loopCoeff (2 : Fin 12) i1 * c i1 with hσ
  have hsl : ∀ h : Fin 12, (∑ k, R.loopCoeff h k * c k) = (![0, 0, 1, -1, 0, 0, 1, 0, -1, 0, -1, 1] : Fin 12 → ℤ) h * σ := by
    intro h
    have e2 : (![0, 0, 1, -1, 0, 0, 1, 0, -1, 0, -1, 1] : Fin 12 → ℤ) h = ((![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).2 := by
      fin_cases h <;> rfl
    rw [(two_loops f).2.2.1 fun k => R.loopCoeff h k * c k, hr.eq h i0, hr.eq h i1, e2]
    generalize (![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h = v
    linear_combination v.1 * hac - v.2 * hσ
  -- the momenta at any loop point
  have hlin : ∀ (h : Fin 12) (M : FullLoop (vertexG f)), lineMomentum R (photonMom 1 0 1 Q) h M =
      lcAdd (lcAdd (lcZsmul ((![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
        (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).1 (lineMomentum R (photonMom 1 0 1 Q) (0 : Fin 12) M))
        (lcZsmul ((![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
        (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).2 (lineMomentum R (photonMom 1 0 1 Q) (2 : Fin 12) M)))
        (lcZsmul ((![0, 0, 0, 1, 0, -1, -1, 0, 1, 1, 0, -1] : Fin 12 → ℤ) h) (photonMom 1 0 1 Q)) := by
    intro h M
    have hc := fun k => hr.eq h k
    have hqh : R.qCoeff h = ((![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
        (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).1 * R.qCoeff (0 : Fin 12) + ((![(1, 0), (-1, 0), (0, 1), (0, -1),
        (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0), (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h).2 *
        R.qCoeff (2 : Fin 12) + (![0, 0, 0, 1, 0, -1, -1, 0, 1, 1, 0, -1] : Fin 12 → ℤ) h := by
      fin_cases h <;> simp <;> omega
    generalize (![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
        (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) h = v at hc hqh ⊢
    generalize (![0, 0, 0, 1, 0, -1, -1, 0, 1, 1, 0, -1] : Fin 12 → ℤ) h = w at hqh ⊢
    simp only [lineMomentum, lcAdd, lcZsmul, zlin, LC.mk.injEq, hc, hqh]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; module
  set s0 : LC := lineMomentum R (photonMom 1 0 1 Q) (2 : Fin 12) L with hs0
  have hσR : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by rcases hbc with h | h <;> rw [h] <;> simp
  have hσne : σ ≠ 0 := by rcases hbc with h | h <;> rw [h] <;> decide
  have hs0p : s0.perp = 0 := by
    rw [hs0]; simp [lineMomentum, lcAdd, zlin, lcZsmul, hLp, photonMom_eq]
  -- the two breakpoints
  let bp : Fin 12 → ℝ := fun h => -(t.propMom h L).plus / ((∑ k, t.route.loopCoeff h k * c k : ℤ) : ℝ)
  have hbp : ∀ h : Fin 12, (∑ k, R.loopCoeff h k * c k) ≠ 0 →
      bp h = -(σ : ℝ) * s0.plus ∨ bp h = -(σ : ℝ) * (1 + s0.plus) := by
    intro h hh
    have e1 : bp h = -(lineMomentum R (photonMom 1 0 1 Q) h L).plus / ((∑ k, R.loopCoeff h k * c k : ℤ) : ℝ) := by
      change -(t.propMom h L).plus / _ = _
      rw [hpm]
      rfl
    rw [e1, hsl h, hlin h L, hL0, ← hs0]
    rw [hsl h] at hh
    rcases hσR with e | e <;> fin_cases h <;>
      simp [lcAdd, lcZsmul, momentum, photonMom_eq, e] at hh ⊢ <;>
      (first | (left; ring1) | (right; ring1) | ring1 | linarith | exact absurd rfl hh)
  have hlist : ∀ v : ℝ, v ∈ ((List.finRange (vertexG f).g.nH).filter
      (fun h => (∑ k, t.route.loopCoeff h k * c k : ℤ) != 0)).map bp ↔
      v = -(σ : ℝ) * s0.plus ∨ v = -(σ : ℝ) * (1 + s0.plus) := by
    intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [List.mem_filter, bne_iff_ne] at hh
      exact hbp h hh.2
    · have e2 : bp (2 : Fin 12) = -(σ : ℝ) * s0.plus := by
        have e1 : bp (2 : Fin 12) = -s0.plus / ((∑ k, R.loopCoeff (2 : Fin 12) k * c k : ℤ) : ℝ) := by
          change -(t.propMom (2 : Fin 12) L).plus / _ = _
          rw [hpm]
          rfl
        rw [e1, hsl]
        rcases hσR with e | e <;> simp [e]
      have e6 : bp (6 : Fin 12) = -(σ : ℝ) * (1 + s0.plus) := by
        have e1 : bp (6 : Fin 12) = -(lineMomentum R (photonMom 1 0 1 Q) (6 : Fin 12) L).plus /
            ((∑ k, R.loopCoeff (6 : Fin 12) k * c k : ℤ) : ℝ) := by
          change -(t.propMom (6 : Fin 12) L).plus / _ = _
          rw [hpm]
          rfl
        rw [e1, hsl, hlin, ← hs0]
        rcases hσR with e | e <;> simp [e, lcAdd, lcZsmul, photonMom_eq] <;> ring
      rintro (rfl | rfl)
      · refine ⟨(2 : Fin 12), List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, e2⟩
        rw [bne_iff_ne]; change (∑ k, R.loopCoeff (2 : Fin 12) k * c k) ≠ 0
        rw [hsl]; simpa using hσne
      · refine ⟨(6 : Fin 12), List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, e6⟩
        rw [bne_iff_ne]; change (∑ k, R.loopCoeff (6 : Fin 12) k * c k) ≠ 0
        rw [hsl]; simpa using hσne
  -- the integrand at `l⁺ = X`
  have hsp : (photonSplit (4 - 2 * ε) (momentum 1) t.kin.q t.kin.Q t.kin.i).1 = 2 / (2 - 2 * ε) := by
    have h := photonSplit_F2 one_pos hQ h1
    rw [hq]
    refine (congrArg Prod.fst h).trans (by push_cast; ring)
  have hin : ∀ (lp X : ℝ), 0 < X → X < 1 → X = -(s0.plus + (σ : ℝ) * lp) →
      radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ => limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
        ∫ lm : ℝ, quarkDISNumerator t (hardPoint L c lp lm ρ) η (4 - 2 * ε)) =
      realPre (th.charge f) * (I * (2 / (2 - 2 * ε))) * (-8 * Real.pi * I * Q ^ 2 * (1 - ε)) *
        PartonicV.vertexXIntegrand radialDimReg (Q ^ 2) ε X := by
    intro lp X hX0 hX1 hX
    refine radialDimReg_vertexMinus hQ hX0 hX1 h0 h1 _ fun ρ hρ => ?_
    have hη : ∀ η : ℝ, (∫ lm : ℝ, quarkDISNumerator t (hardPoint L c lp lm ρ) η (4 - 2 * ε)) =
        realPre (th.charge f) * (I * (2 / (2 - 2 * ε))) * ∫ lm : ℝ, vertexMinus Q X (ρ ^ 2) ε η lm := by
      intro η
      have hpt : ∀ lm : ℝ, quarkDISNumerator t (hardPoint L c lp lm ρ) η (4 - 2 * ε) =
          realPre (th.charge f) * (I * (2 / (2 - 2 * ε))) *
            vertexMinus Q X (ρ ^ 2) ε η (Q ^ 2 / 2 - s0.minus - (σ : ℝ) * lm) := by
        intro lm
        set H := hardPoint L c lp lm ρ with hH
        have hP0 : lineMomentum R (photonMom 1 0 1 Q) (0 : Fin 12) H.loops = momentum 1 := by
          rw [hH, lineMomentum_hardPoint, hL0, hsl]
          simp [lcAdd, lcZsmul, momentum]
        have hP2 : lineMomentum R (photonMom 1 0 1 Q) (2 : Fin 12) H.loops =
            lcAdd s0 (lcZsmul σ ⟨lp, lm, EuclideanSpace.single 0 ρ⟩) := by
          rw [hH, lineMomentum_hardPoint, hsl]; simp; rfl
        let l : LC := lcAdd (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)))
          (lcZsmul (-1) (lcAdd s0 (lcZsmul σ ⟨lp, lm, EuclideanSpace.single 0 ρ⟩)))
        have hσ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσR with e | e <;> rw [e] <;> norm_num
        have hv := vertexKin_of (Q := Q) (X := X) (m := Q ^ 2 / 2 - s0.minus - (σ : ℝ) * lm) (ρ := ρ) l
          (by simp [l, lcAdd, lcZsmul, momentum, photonMom_eq]; rw [hX]; ring)
          (by simp [l, lcAdd, lcZsmul, momentum, photonMom_eq]; ring)
          (by
            have : l.perp = -((σ : ℝ) • EuclideanSpace.single 0 ρ) := by
              simp [l, lcAdd, lcZsmul, momentum, photonMom_eq, hs0p]
            rw [this, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ2, one_mul]
            simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])
        have m8 : t.propMom (8 : Fin 12) H.loops = l := by
          rw [hpm, hlin, hP0, hP2]; exact lc_eight _ _ _
        have m6 : t.propMom (6 : Fin 12) H.loops = lcAdd (momentum 1) (lcZsmul (-1) l) := by
          rw [hpm, hlin, hP0, hP2]; exact lc_six _ _ _
        have m2 : t.propMom (2 : Fin 12) H.loops =
            lcAdd (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q))) (lcZsmul (-1) l) := by
          rw [hpm, hP2]; exact lc_two _ _ _
        have m9 : t.propMom (9 : Fin 12) H.loops = lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)) := by
          rw [hpm, hlin, hP0, hP2]; exact lc_nine _ _ _
        have hn := numerator_vertex f t.kin rfl hG R H rfl η ε hv m8 m6 m2 m9
        rw [hsp] at hn
        exact hn.trans (numerator_eq_vertexMinus Q X _ ρ η ε _ _)
      simp only [hpt]
      rw [integral_const_mul, integral_shift (g := fun m => vertexMinus Q X (ρ ^ 2) ε η m) _ hbc]
    simp only [hη]
    have ht' := tendsto_vertex_minus hQ hX0 hX1 (pow_pos hρ 2) ε
    rw [(ht'.const_mul _).limUnder_eq, ht'.limUnder_eq]
  -- the `x` integral
  have hloop : virtualLoop radialDimReg t L c (quarkDISNumerator t) ε = hardMeasure ε *
      (realPre (th.charge f) * (I * (2 / (2 - 2 * ε))) * (-8 * Real.pi * I * Q ^ 2 * (1 - ε)) *
        DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg (Q ^ 2)) 1 ε) := by
    unfold virtualLoop
    refine congrArg (hardMeasure ε * ·) ?_
    rcases hσR with e | e
    · have hb := breakpoints_two (lo := -(σ : ℝ) * (1 + s0.plus)) (hi := -(σ : ℝ) * s0.plus)
        (by rw [e]; linarith) (fun v => (hlist v).trans or_comm)
      dsimp only
      change ((_ : List (ℝ × ℝ)).map _).sum = _
      erw [hb]
      simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [show -(σ : ℝ) * s0.plus - -(σ : ℝ) * (1 + s0.plus) = 1 by rw [e]; ring]
      exact endpoint_vertex_reflect (pow_pos hQ 2) h0 h1 _ fun x hx =>
        hin _ (1 - x) (by linarith [hx.2]) (by linarith [hx.1]) (by rw [e]; ring)
    · have hb := breakpoints_two (lo := -(σ : ℝ) * s0.plus) (hi := -(σ : ℝ) * (1 + s0.plus))
        (by rw [e]; linarith) hlist
      dsimp only
      change ((_ : List (ℝ × ℝ)).map _).sum = _
      erw [hb]
      simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [show -(σ : ℝ) * (1 + s0.plus) - -(σ : ℝ) * s0.plus = 1 by rw [e]; ring]
      exact endpoint_vertex_const (pow_pos hQ 2) h0 h1 _ fun x hx =>
        hin _ x hx.1 hx.2 (by rw [e]; ring)
  -- normalization
  have hctc : ctCoeff t ε = 1 := by simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]
  have hcto : ctOrderSum (Γ := vertexG f) = 0 := by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]
  have hgp : (vertexG f).g.gPower = 2 := by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hsh : hardShape t.route = .one j c := hshape
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h22 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hc2 : FR.couplingFactor t.kin.μ ε (2 - 2 * 0) = FR.couplingSqFactor μ ε := by
    change FR.couplingFactor μ ε 2 = _
    simp [FR.couplingFactor, FR.couplingSqFactor]
  unfold disEndpoint
  rw [hsh]
  dsimp only
  rw [hloop, hctc, hcto, hgp, hc2]
  simp only [oneParticleCut, partonicTreeDelta, CoeffFn.mk.injEq, and_self, and_true]
  change 2 * (Real.pi : ℂ) * _ / (Q : ℂ) ^ 2 = _ / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))
  simp only [PartonicV.vertexFormFactor, realPre, hardMeasure, FR.loopFactor, FR.CF_eq, h22]
  generalize DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg (Q ^ 2)) 1 ε = E
  generalize ((2 * Real.pi : ℂ) ^ (4 - 2 * ε)) = P
  generalize FR.couplingSqFactor μ ε = m
  generalize ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = F
  simp only [div_eq_mul_inv, mul_inv]
  have hQ2 : (Q : ℂ) ^ 2 * ((Q : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hQC)
  have he2 : (1 - ε) * (1 - ε)⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (128 / 3 * (Real.pi : ℂ) ^ 3 * m * P⁻¹ * F⁻¹ * (th.charge f : ℂ) ^ 2 * E) *
    ((1 - ε) * (1 - ε)⁻¹ * hQ2 + he2) -
    (128 / 3 * (Real.pi : ℂ) ^ 3 * m * P⁻¹ * F⁻¹ * (th.charge f : ℂ) ^ 2 * E *
      ((Q : ℂ) ^ 2 * ((Q : ℂ) ^ 2)⁻¹) * ((1 - ε) * (1 - ε)⁻¹)) * (I_sq)

end DISFact.HardKernelReal
