import DISFact.Assembly.UVCatEarsN1Coeff
import DISFact.Assembly.UVCancelCatEarsResidue

/-!
# [R.15a.3.E.h2y38] N1c-tt and N1e for the N1 graphs

`A₀(b, l⁻)` of `uvBarInput … 0` for a.e. outer point `b` and a.e. `l⁻`, from [R.15a.3.E.h2y28f] and
[R.15a.3.E.h2y34c], and `∫dl⁻ A₀ = iπ · Born(b)` in the form of the hypothesis `hB` of [R.15a.3.E.h2k3], [R.15a.3.E.h2k4].
-/

namespace DISFact.GE

open Chain Filter Topology MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y38a]** The transverse momentum of a line at `v`, from the one at `0`. -/
theorem linePerp_withHard (R : MomentumRouting Γ) (q : LC) (u : Fin Γ.g.loops) (b : {j // j ≠ u} → LF.Momentum)
    (lm : ℝ) (w v : (EuclideanSpace ℝ (Fin 2))) (h : Fin Γ.g.nH) : linePerp R q (withHard u b lm w) u v h =
      (R.loopCoeff h u : ℝ) • v + linePerp R q (withHard u b 0 0) u 0 h := by
  have e : ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) • ((withHard u b lm w : LoopMomenta Γ) j).2 =
      ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) • ((withHard u b 0 0 : LoopMomenta Γ) j).2 :=
    Finset.sum_congr rfl fun j hj => by simp [withHard, Finset.ne_of_mem_erase hj]
  simp only [linePerp, e, smul_zero, zero_add, add_assoc]

/-- **[R.15a.3.E.h2y38b]** `Mₙ` of the three lines at the outer point `b`. -/
noncomputable def loopM (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops) (b : {j // j ≠ u} → LF.Momentum)
    (ln : Fin 3 → Fin Γ.g.nH) (n : Fin 3) : ℝ :=
  R.loopCoeff (ln n) u * lineMinus R k.q (withHard u b 0 0) (ln n)

/-- **[R.15a.3.E.h2y38b]** `ρₙ` of the three lines at the outer point `b`. -/
noncomputable def loopRho (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops)
    (b : {j // j ≠ u} → LF.Momentum) (ln : Fin 3 → Fin Γ.g.nH) (n : Fin 3) (i : Fin 2) : ℝ :=
  R.loopCoeff (ln n) u * linePerp R k.q (withHard u b 0 0) u 0 (ln n) i

/-- **[R.15a.3.E.h2y38b]** The minus components are `l⁻ + Mₙ`. -/
theorem loopCoeff_mul_lineMinus (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops)
    (b : {j // j ≠ u} → LF.Momentum) (ln : Fin 3 → Fin Γ.g.nH) (lm : ℝ) (w : (EuclideanSpace ℝ (Fin 2))) (n : Fin 3)
    (hs : (R.loopCoeff (ln n) u : ℝ) * R.loopCoeff (ln n) u = 1) :
    R.loopCoeff (ln n) u * lineMinus R k.q (withHard u b lm w) (ln n) = lm + loopM k R u b ln n := by
  simp only [loopM, lineMinus_withHard]
  linear_combination lm * hs

/-- **[R.15a.3.E.h2y38c] The loop value of N1 in the variables of [R.15a.3.E.h2y34c].** -/
theorem loneValue_loop_eq (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops) (b : {j // j ≠ u} → LF.Momentum)
    (ln : Fin 3 → Fin Γ.g.nH) (S : Bool) (hs : ∀ n, (R.loopCoeff (ln n) u : ℝ) * R.loopCoeff (ln n) u = 1)
    (h01 : R.loopCoeff (ln 0) u = R.loopCoeff (ln 1) u) (V : Fin 4 → ℂ) (i j : Fin 4) (lm : ℝ) (tt φ : ℝ)
    (m : Fin Γ.g.loops → ℝ) :
    LF.loneValue (loopX k R (withHard u b lm 0) u ln S) (loopR k R u ln m)
        (loopE k R (withHard u b lm 0) u ln S (shellV tt φ))
        (loopC k R (withHard u b lm 0) u ln (DiracModel4.γ V) i j (shellV tt φ) m) 0 =
      LF.loneValue (fun n => (i0Sign S : ℝ) * (lm + loopM k R u b ln n)) (loopR k R u ln m)
        (fun n => (i0Sign S : ℝ) *
          ((![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 0 + loopRho k R u b ln n 0) ^ 2 +
          (![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 1 + loopRho k R u b ln n 1) ^ 2))
        (LF.quadCoeff (fun μ ν => -2 * lcNum (DiracModel4.γ V) i j μ ν)
          (LF.lineVec (loopR k R u ln m 0) (lm + loopM k R u b ln 0) fun i =>
            ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + loopRho k R u b ln 0 i)
          (LF.lineVec (loopR k R u ln m 1) (lm + loopM k R u b ln 1) fun i =>
            ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + loopRho k R u b ln 1 i)) 0 := by
  have hv : ∀ i, shellV tt φ i = ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i := fun i => by
    fin_cases i <;> simp [shellV]
  -- the transverse momentum of the line `n` is `sₙ (v + ρₙ)`
  let T : Fin 3 → (EuclideanSpace ℝ (Fin 2)) := fun n => !₂[shellV tt φ 0 + loopRho k R u b ln n 0, shellV tt φ 1 + loopRho k R u b ln n 1]
  have hT : ∀ n, linePerp R k.q (withHard u b lm 0) u (shellV tt φ) (ln n) = (R.loopCoeff (ln n) u : ℝ) • T n := by
    intro n
    rw [linePerp_withHard]
    ext i
    have h := hs n
    fin_cases i <;> simp [T, loopRho] <;>
      first
      | linear_combination (-(linePerp R k.q (withHard u b 0 0) u 0 (ln n) 0)) * h
      | linear_combination (-(linePerp R k.q (withHard u b 0 0) u 0 (ln n) 1)) * h
  have hx : loopX k R (withHard u b lm 0) u ln S = fun n => (i0Sign S : ℝ) * (lm + loopM k R u b ln n) := by
    funext n
    simp only [loopX, loopCoeff_mul_lineMinus k R u b ln lm 0 n (hs n)]
  have hE : loopE k R (withHard u b lm 0) u ln S (shellV tt φ) = fun n => (i0Sign S : ℝ) *
      ((![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 0 + loopRho k R u b ln n 0) ^ 2 +
      (![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 1 + loopRho k R u b ln n 1) ^ 2) := by
    funext n
    have h1 : ‖(R.loopCoeff (ln n) u : ℝ) • T n‖ ^ 2 = ‖T n‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hs n, one_mul]
    rw [loopE, hT, h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hv, ← hv]
    simp [T]
  have hm : ∀ n, lineMinus R k.q (withHard u b lm 0) (ln n) =
      R.loopCoeff (ln n) u * (lm + loopM k R u b ln n) := fun n => by
    rw [← loopCoeff_mul_lineMinus k R u b ln lm 0 n (hs n), ← mul_assoc, hs n, one_mul]
  have hr : ∀ n, restPlus R k.q u m (ln n) = R.loopCoeff (ln n) u * loopR k R u ln m n := fun n => by
    rw [loopR, ← mul_assoc, hs n, one_mul]
  have hC : loopC k R (withHard u b lm 0) u ln (DiracModel4.γ V) i j (shellV tt φ) m =
      LF.quadCoeff (fun μ ν => -2 * ((((R.loopCoeff (ln 0) u : ℝ) : ℂ) * ((R.loopCoeff (ln 1) u : ℝ) : ℂ)) *
        lcNum (DiracModel4.γ V) i j μ ν)) (LF.lineVec (loopR k R u ln m 0) (lm + loopM k R u b ln 0) fun i => T 0 i)
        (LF.lineVec (loopR k R u ln m 1) (lm + loopM k R u b ln 1) fun i => T 1 i) := by
    unfold loopC
    rw [hT, hT, hm, hm, hr, hr]
    exact vertexCoeff_eq_quadCoeff _ _ _ _ _ _ _ _ V i j
  have hss : ((R.loopCoeff (ln 0) u : ℝ) : ℂ) * ((R.loopCoeff (ln 1) u : ℝ) : ℂ) = 1 := by
    rw [← h01]; exact_mod_cast hs 0
  have hTT : ∀ n, (fun i => T n i) = fun i =>
      ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + loopRho k R u b ln n i := fun n => by
    funext i
    rw [← hv]
    fin_cases i <;> simp [T]
  rw [hx, hE, hC, hTT, hTT]
  simp only [hss, one_mul]

/-- **[R.15a.3.E.h2y38d]** The blob weight does not depend on the hard loop's `l⁻`. -/
theorem blobWeight_withHard (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops) (vT : Fin Γ.g.nV)
    (hu : ∀ e ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff e u = 0) (K : ℂ) (h0' b' : Fin Γ.g.nH)
    (i : Assign Γ × Option (Fin 4)) (b : {j // j ≠ u} → LF.Momentum) (lm : ℝ) (m : Fin Γ.g.loops → ℝ) :
    blobWeight k R (withHard u b lm 0) u vT K h0' b' i m =
      blobWeight k R (withHard u b 0 0) u vT K h0' b' i m := by
  refine congrArg (loopK k R K h0' b' i * ·) ?_
  refine targetFactor_congr_legs _ _ _ _ vT fun e he => ?_
  have hb : ∀ L, (Term.base k R).vertexMom e L = (Term.base k R).propMom e L := fun L => by
    simp [Term.vertexMom, Term.propMom, Term.base, MomSub.id_apply]
  rw [hb, hb, propMom_plusLoops, propMom_plusLoops, lineMinus_withHard, lineMinus_withHard,
    linePerp_withHard, linePerp_withHard (lm := 0), hu e he]
  simp

/-- **[R.15a.3.E.h2y38e] The Born value at the outer point:** the shell value [R.15a.3.E.h2y27f] with the loop
taken out and the vertex chain replaced by the bare photon vertex; `K` contains the vertex constant and the
`i0` sign of the side. -/
noncomputable def shellBorn (k : Kin nf) (R : MomentumRouting Γ) (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin Γ.g.loops) (vT : Fin Γ.g.nV) (K : ℂ) (h0 c h0' b' : Fin Γ.g.nH) (b : {j // j ≠ u} → LF.Momentum) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ∑ i ∈ mcdIdx Γ,
    DiracModel4.γ (chainPhotonVec k i.2) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 *
      ∫ a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ,
        blobWeight k R (withHard u b 0 0) u vT K h0' b' i (extPlus hc u a)

/-- **[R.15a.3.E.h2y38f] N1c-tt and N1e at one outer point `b`**, abstract in the graph: if the blob is integrable,
`r` bounded on its support, and [GE.E30c] tends to `shellLimit` for a.e. `l⁻`, then
`∫dl⁻ A₀ = iπ · shellBorn`. -/
theorem integral_uvLogCoeff_of_shellLimit {k : Kin nf} {R : MomentumRouting Γ}
    {hc : ∀ j, cutLoop (Term.base k R) j = false} {u : Fin Γ.g.loops} {vT : Fin Γ.g.nV} {K : ℂ}
    {h0 c h0' b' : Fin Γ.g.nH} {ln : Fin 3 → Fin Γ.g.nH} {S : Bool} {b : {j // j ≠ u} → LF.Momentum}
    (hu : ∀ e ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff e u = 0)
    (hs : ∀ n, (R.loopCoeff (ln n) u : ℝ) * R.loopCoeff (ln n) u = 1)
    (h01 : R.loopCoeff (ln 0) u = R.loopCoeff (ln 1) u)
    (hint : ∀ i, Integrable fun a => blobWeight k R (withHard u b 0 0) u vT K h0' b' i (extPlus hc u a))
    {B : ℝ} (hB : ∀ i a, blobWeight k R (withHard u b 0 0) u vT K h0' b' i (extPlus hc u a) ≠ 0 →
      loopR k R u ln (extPlus hc u a) ∈ LF.rBox B)
    (hgood : ∀ᵐ lm : ℝ, (∀ n, loopX k R (withHard u b lm 0) u ln S n ≠ 0) ∧
      Function.Injective (loopX k R (withHard u b lm 0) u ln S))
    (hlim : ∀ᵐ lm : ℝ, ∀ᶠ tt in atTop,
      Tendsto (fun η => uvBarShell (Term.base k R) u (withHard u b lm 0) 0 tt η 0) (𝓝[>] 0)
        (𝓝 (shellLimit k R hc (withHard u b lm 0) u vT K h0 c h0' b' ln S tt))) :
    ∫ lm : ℝ, uvLogCoeff (uvBarInput (Term.base k R) u (withHard u b lm 0) 0) =
      Real.pi * Complex.I * shellBorn k R hc u vT K h0 c h0' b' b := by
  set M := loopM k R u b ln with hMdef
  set ρ := loopRho k R u b ln
  have hS : (i0Sign S : ℝ) = 1 ∨ (i0Sign S : ℝ) = -1 := by cases S <;> simp [i0Sign]
  have hxy : ∀ lm n, loopX k R (withHard u b lm 0) u ln S n = (i0Sign S : ℝ) * (lm + M n) := fun lm n => by
    simp only [loopX, loopCoeff_mul_lineMinus k R u b ln lm 0 n (hs n), hMdef]
  have hM : Function.Injective M := by
    obtain ⟨lm, -, h⟩ := hgood.exists
    intro n n' e
    exact h (by rw [hxy, hxy, e])
  let m : Assign Γ × Option (Fin 4) → Fin 4 → Fin 4 → ℂ := fun i =>
    lcNum (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2
  let W := fun (i : Assign Γ × Option (Fin 4)) (a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) =>
    blobWeight k R (withHard u b 0 0) u vT K h0' b' i (extPlus hc u a)
  let r := fun (a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) => loopR k R u ln (extPlus hc u a)
  have hr : Measurable r := ((continuous_loopR k R u ln).comp (continuous_extPlus hc u)).measurable
  have hA : ∀ᵐ lm : ℝ, uvLogCoeff (uvBarInput (Term.base k R) u (withHard u b lm 0) 0) =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ∑ i ∈ mcdIdx Γ,
        ∫ a, W i a * LF.loopA0 (fun n => lm + M n) (r a) ρ (m i) := by
    filter_upwards [hgood, hlim] with lm hg hl
    have hy : ∀ n, lm + M n ≠ 0 := fun n h => hg.1 n (by rw [hxy, h, mul_zero])
    choose G₀ hG using fun i => LF.avgExp_loneValue hy ρ (m i) hS B
    choose C T hT hCT using fun i => (hG i).weighted (hint i) hr (hB i)
    have hi := fun i => LF.tendsto_of_expansion (hCT i)
    have e : ∀ tt, shellLimit k R hc (withHard u b lm 0) u vT K h0 c h0' b' ln S tt = _ := fun tt => by
      simp only [shellLimit, blobWeight_withHard k R u vT hu, loneValue_loop_eq k R u b ln S hs h01]
      rw [Complex.ofReal_one, mul_one, mul_left_comm, Finset.mul_sum]
    simp only [e] at hl
    refine uvLogCoeff_uvBarInput_zero _ u _ hl
      ((tendsto_finsetSum _ fun i _ => (hi i).1).const_mul _) ?_
    refine ((tendsto_finsetSum (mcdIdx Γ) fun i _ => (hi i).2).const_mul
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹).congr fun tt => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum (a := (tt : ℂ))]
  rw [integral_congr_ae hA, integral_const_mul]
  have hN := fun i => LF.integral_weighted_loopA0 (hint i) hr (hB i) hM ρ (m i)
  rw [integral_finsetSum _ fun i _ => (hN i).1, shellBorn, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (hN i).2.trans ?_
  have hV := congrFun (congrFun (lcBasis_sandwich (chainPhotonVec k i.2)) (entryAt i.1 h0 c).1) (entryAt i.1 h0 c).2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hV
  simp only [m, lcNum, W]
  rw [← hV]
  ring

/-- **[R.15a.3.E.h2y38f]** [R.15a.3.E.h2y38f] for almost every outer point, from the leg structure [R.15a.3.E.h2y27d]. -/
theorem integral_uvLogCoeff_of_twoLegs {k : Kin nf} {R : MomentumRouting Γ}
    {hc : ∀ j, cutLoop (Term.base k R) j = false} {u p q : Fin Γ.g.loops} {vT : Fin Γ.g.nV}
    {e0 e1 e2 e3 : Fin Γ.g.nH} {s s' : ℤ} (T : TwoLegs k R vT u p q e0 e1 e2 e3 s s')
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus) {K : ℂ}
    {h0 c h0' b' : Fin Γ.g.nH} {ln : Fin 3 → Fin Γ.g.nH} {S : Bool}
    (hs : ∀ n, (R.loopCoeff (ln n) u : ℝ) * R.loopCoeff (ln n) u = 1)
    (h01 : R.loopCoeff (ln 0) u = R.loopCoeff (ln 1) u)
    (hgood : ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ᵐ lm : ℝ, ∀ w : (EuclideanSpace ℝ (Fin 2)),
      (∀ n, loopX k R (withHard u b lm w) u ln S n ≠ 0) ∧
        Function.Injective (loopX k R (withHard u b lm w) u ln S))
    (hlim : ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ᵐ lm : ℝ, ∀ w : (EuclideanSpace ℝ (Fin 2)), ∀ᶠ tt in atTop,
      Tendsto (fun η => uvBarShell (Term.base k R) u (withHard u b lm w) 0 tt η 0) (𝓝[>] 0)
        (𝓝 (shellLimit k R hc (withHard u b lm w) u vT K h0 c h0' b' ln S tt)) ∧
      uvBarInput (Term.base k R) u (withHard u b lm w) 0 tt =
        shellLimit k R hc (withHard u b lm w) u vT K h0 c h0' b' ln S tt) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum,
      ∫ lm : ℝ, uvLogCoeff (uvBarInput (Term.base k R) u (withHard u b lm 0) 0) =
        Real.pi * Complex.I * shellBorn k R hc u vT K h0 c h0' b' b := by
  obtain ⟨B, -, hbox⟩ := T.exists_bound hT
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin Γ.g.loops → ℝ) B).exists_bound_of_continuousOn
    (continuous_loopR k R u ln).continuousOn
  filter_upwards [T.ae_integrable hc hT hq htot, hgood, hlim] with b h1 h2 h3
  refine integral_uvLogCoeff_of_shellLimit (B := C) T.edges_zero hs h01
    (fun i => (h1 0 0 i.1).const_mul _) (fun i a ha n => ?_) (h2.mono fun lm h => h 0)
    (h3.mono fun lm h => (h 0).mono fun tt h => h.1)
  exact (norm_le_pi_norm _ n).trans
    (hC _ (hbox (withHard u b 0 0) 0 i.1 _ (by simp [extPlus]) (right_ne_zero_of_mul ha)))

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2y38g]** The leg structure [R.15a.3.E.h2y27d] of N1, vertex `L`, on every labelling. -/
theorem n1L_twoLegs (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)) (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∃ p q s s', TwoLegs k R (σV 0) u p q (σH 0) (σH 1) (σH 2) (σH 3) s s' := by
  have z0 : R.loopCoeff (σH 0) u = 0 := hu _ (by simp [CutGraph.relabel])
  have z2 : R.loopCoeff (σH 2) u = 0 := hu _ (by simp [CutGraph.relabel])
  obtain ⟨e1, e3, q1, -⟩ := n1L_legRouting f g R.unrelabel
  obtain ⟨q3, hall⟩ := n1L_lines f g R.unrelabel
  have hh : hList (catEarsVertexLeftFG f g) 0 = [0, 1, 2, 3] := rfl
  have hf := f.2
  have hg := g.2
  obtain ⟨p, q, s, s', T⟩ := exists_twoLegs_relabel σV σH k R (by simp [FGraph.loops]) 0 0 1 2 3 hh
    (by
      rw [hh]
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso; simp [targetLegOrderKey] at hab; first | omega | linarith))
    (by decide : [(0 : Fin 14), 1, 2, 3].Nodup) rfl rfl rfl rfl e1 e3 q1 q3 u z0 z2 (hall u z0 z2)
  exact ⟨p, q, s, s', T⟩

/-- **[R.15a.3.E.h2y38g]** The leg structure [R.15a.3.E.h2y27d] of N1, vertex `R`, on every labelling. -/
theorem n1R_twoLegs (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)) (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∃ p q s s', TwoLegs k R (σV 0) u p q (σH 0) (σH 1) (σH 2) (σH 3) s s' := by
  have z0 : R.loopCoeff (σH 0) u = 0 := hu _ (by simp [CutGraph.relabel])
  have z2 : R.loopCoeff (σH 2) u = 0 := hu _ (by simp [CutGraph.relabel])
  obtain ⟨e1, e3, q1, -⟩ := n1R_legRouting f g R.unrelabel
  obtain ⟨q3, hall⟩ := n1R_lines f g R.unrelabel
  have hh : hList (catEarsVertexRightFG f g) 0 = [0, 1, 2, 3] := rfl
  have hf := f.2
  have hg := g.2
  obtain ⟨p, q, s, s', T⟩ := exists_twoLegs_relabel σV σH k R (by simp [FGraph.loops]) 0 0 1 2 3 hh
    (by
      rw [hh]
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso; simp [targetLegOrderKey] at hab; first | omega | linarith))
    (by decide : [(0 : Fin 14), 1, 2, 3].Nodup) rfl rfl rfl rfl e1 e3 q1 q3 u z0 z2 (hall u z0 z2)
  exact ⟨p, q, s, s', T⟩

/-- **[R.15a.3.E.h2y38h] N1c-tt and N1e for N1, vertex `L`:** on every labelling and routing, `ξ = 1`, `0 < x < 1`,
`Q ≠ 0`, for a.e. outer point `b` the `l⁻` integral of the UV coefficient `A₀` is `iπ` times the Born value
[R.15a.3.E.h2y38e]; `K = vertexConst · S · photonConst`. This is `hB` of [R.15a.3.E.h2k3], [R.15a.3.E.h2k4], `c = iπ`. The projector is
the one of `k`, so `F₁` and `F₂` are both covered. -/
theorem n1L_integral_uvLogCoeff (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) (hQ : k.Q ≠ 0)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᵐ b ∂(pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1),
      ∫ lm : ℝ, uvLogCoeff (uvBarInput (Term.base k R) u (withHard u b lm 0) 0) =
        Real.pi * Complex.I * shellBorn k R hc u (σV 0) (n1LConst f g σV σH k) (σH 0) (σH 11) (σH 2) (σH 6) b := by
  have hpin : ∀ j : {j // j ≠ u}, pinPlus (Term.base k R) j.1 = none := fun j => by
    have : (Term.base k R).kin.pdf = none := hk
    simp only [pinPlus, this]
  rw [pinMeasure_of_none _ hpin]
  have z0 : R.loopCoeff (σH 0) u = 0 := hu _ (by simp [CutGraph.relabel])
  have z2 : R.loopCoeff (σH 2) u = 0 := hu _ (by simp [CutGraph.relabel])
  obtain ⟨p, q, s, s', T⟩ := n1L_twoLegs f g σV σH k R u hu
  obtain ⟨c8, c4, c10, -⟩ := n1L_loopCoeff_sq f g R.unrelabel u z0 z2
  obtain ⟨l1, l2, l3⟩ := n1L_loopLines f g R.unrelabel
  obtain ⟨-, -, -, hall⟩ := n1L_legRouting f g R.unrelabel
  obtain ⟨n0, n2⟩ := legs_ne_zero_of_span R.unrelabel (by simp [FGraph.loops]) _ _ _ hall
  obtain ⟨hq, htot⟩ := kin_q_plus_ne k hx0 hx1
  exact integral_uvLogCoeff_of_twoLegs (ln := ![σH 8, σH 4, σH 10]) (S := true) T hT hq htot
    (fun n => by fin_cases n; exacts [c8, c4, c10]) (congrFun l1 u).symm
    (ae_loopX_good k (kin_q_minus_ne k hq hQ) R u (σH 8) (σH 4) (σH 10) (σH 0) true c8 l1 l2 l3 z0 n0)
    (n1L_ae_tendsto_uvBarShell f g σV σH k hk hξ hT hx0 hx1 hQ R hc u hu)

/-- **[R.15a.3.E.h2y38h] N1c-tt and N1e for N1, vertex `R`:** on every labelling and routing, `ξ = 1`, `0 < x < 1`,
`Q ≠ 0`, for a.e. outer point `b` the `l⁻` integral of the UV coefficient `A₀` is `iπ` times the Born value
[R.15a.3.E.h2y38e]; `K = vertexConst · S · photonConst`. This is `hB` of [R.15a.3.E.h2k3], [R.15a.3.E.h2k4], `c = iπ`. The projector is
the one of `k`, so `F₁` and `F₂` are both covered. -/
theorem n1R_integral_uvLogCoeff (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) (hQ : k.Q ≠ 0)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᵐ b ∂(pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1),
      ∫ lm : ℝ, uvLogCoeff (uvBarInput (Term.base k R) u (withHard u b lm 0) 0) =
        Real.pi * Complex.I * shellBorn k R hc u (σV 0) (n1RConst f g σV σH k) (σH 2) (σH 11) (σH 0) (σH 4) b := by
  have hpin : ∀ j : {j // j ≠ u}, pinPlus (Term.base k R) j.1 = none := fun j => by
    have : (Term.base k R).kin.pdf = none := hk
    simp only [pinPlus, this]
  rw [pinMeasure_of_none _ hpin]
  have z0 : R.loopCoeff (σH 0) u = 0 := hu _ (by simp [CutGraph.relabel])
  have z2 : R.loopCoeff (σH 2) u = 0 := hu _ (by simp [CutGraph.relabel])
  obtain ⟨p, q, s, s', T⟩ := n1R_twoLegs f g σV σH k R u hu
  obtain ⟨c8, c4, c10, -⟩ := n1R_loopCoeff_sq f g R.unrelabel u z0 z2
  obtain ⟨l1, l2, l3⟩ := n1R_loopLines f g R.unrelabel
  obtain ⟨-, -, -, hall⟩ := n1R_legRouting f g R.unrelabel
  obtain ⟨n0, n2⟩ := legs_ne_zero_of_span R.unrelabel (by simp [FGraph.loops]) _ _ _ hall
  obtain ⟨hq, htot⟩ := kin_q_plus_ne k hx0 hx1
  exact integral_uvLogCoeff_of_twoLegs (ln := ![σH 8, σH 6, σH 10]) (S := false) T hT hq htot
    (fun n => by fin_cases n; exacts [c8, c4, c10]) (congrFun l1 u).symm
    (ae_loopX_good k (kin_q_minus_ne k hq hQ) R u (σH 8) (σH 6) (σH 10) (σH 2) false c8 l1 l2 l3 z2 n2)
    (n1R_ae_tendsto_uvBarShell f g σV σH k hk hξ hT hx0 hx1 hQ R hc u hu)

end DISFact.CtGraphs
