import DISFact.Assembly.UVCancelVertexLeftLF
import DISFact.Assembly.UVCancelVertexLeftPoly
import DISFact.Assembly.UVCancelVertexLeftFree
import DISFact.Assembly.UVCancelRemainderSupport

/-!
# [R.15a.3.p3] Hard-cut line momenta as minus shifts (B62, step A5, numerator `P`)

With one free loop and the routing hypotheses (b) of B62, the line momenta at the hard-cut
kinematics [GE.E14m] are those at `m = 0` minus-shifted by `m · freeSlope` (h5zz31 with h5zz28), so
the trace polynomials of [R.15a.3.p3.h5zz40]–[R.15a.3.p3.h5zz42] evaluate the numerator.
-/

namespace DISFact

open Polynomial

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz43]** With a single free loop, the minus shift a line receives from
[R.15a.3.p3.h5zz31] `freeShift` is `m · freeSlope`. -/
theorem sum_lsub_freeShift (t : Term Γ) [Unique (FreeLoop t)] (h : Fin Γ.g.nH)
    (m : FreeLoop t → ℝ) :
    ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ k, (t.lsub h j k).minus * freeShift t m k =
      m default * freeSlope t h (default : FreeLoop t).1 := by
  have hsum : ∀ j, ∑ k, (t.lsub h j k).minus * freeShift t m k =
      (t.lsub h j (default : FreeLoop t).1).minus * m default := by
    intro j
    rw [Finset.sum_eq_single (default : FreeLoop t).1]
    · simp [freeShift, (default : FreeLoop t).2]
    · intro k _ hk
      by_cases hc : cutLoop t k = true
      · simp [freeShift, hc]
      · exact absurd (congrArg Subtype.val (Unique.eq_default (⟨k, by simpa using hc⟩ :
          FreeLoop t))) hk
    · simp
  simp only [hsum, freeSlope, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **[R.15a.3.p3.h5zz43] Hard-cut line momenta as minus shifts:** under the hypotheses of
[R.15a.3.p3.h5zz31] `hardMap_eq_freeShift` and one free loop, every line momentum at `m` is its
value at `m = 0` minus-shifted by `m · freeSlope` [R.15a.3.p3.h5zz40]. -/
theorem propMom_hardMap_minusShift (t : Term Γ) [Unique (FreeLoop t)] (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    (m : FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    t.propMom h (hardMap t dir lsq ℓ m).1 =
      (t.propMom h (hardMap t dir lsq ℓ 0).1).minusShift
        (m default * freeSlope t h (default : FreeLoop t).1) := by
  rw [hardMap_eq_freeShift t dir lsq ℓ hk hi hfree hlsub m, Term.propMom_shift_minus,
    sum_lsub_freeShift]
  rfl

/-- **[R.15a.3.p3.h5zz43]** The free slope of a line carrying no free loop vanishes (hypothesis
`hlsub`-type: no loop of the line feeds the free loop's minus component in). -/
theorem freeSlope_eq_zero_of (t : Term Γ) (h : Fin Γ.g.nH) (u : Fin Γ.g.loops)
    (h0 : ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).minus = 0) :
    freeSlope t h u = 0 := h0

end GE

/-- **[R.15a.3.p3.h5zz44]** An unshifted vector: `p.minusShift (m · 0) = p`. -/
theorem LC.minusShift_mul_zero (p : LC) (m : ℝ) : p.minusShift (m * 0) = p := by
  simp [LC.minusShift]

/-- **[R.15a.3.p3.h5zz44]** A six-gamma trace with a single shifted vector has degree at most
two (in fact one). -/
theorem lcTr6Poly_natDegree_le_two_one (a b c e f g : LC) (se : ℝ) :
    (lcTr6Poly a b c e f g 0 0 0 se 0 0).natDegree ≤ 2 := by
  refine natDegree_le_two_of_eval_real _ _ (lcTr6Poly_eval a b c e f g 0 0 0 se 0 0) fun m => ?_
  simp only [lcTr6, lcTr4, LC.dot_minusShift]
  push_cast
  ring


/-- **[R.15a.3.p3.h5zz44] The numerator of `S₁`** [R.15a.3.p3.h5zz23] as a polynomial in the free
minus component: momenta `p₂, p₅, p₇` with slopes `s₂, s₅, s₇`, charge `q`, target momentum `P`. -/
noncomputable def vertexLeftN1 (q d : ℂ) (k P p2 p5 p7 : LC) (s5 s7 : ℝ) (ab : ℂ × ℂ) : ℂ[X] :=
  (C (-ab.1) * (C (Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I *
      (Complex.I * q)))) * (C (1 / 2 : ℂ) * (C 2 * lcTr4Poly p5 p7 k ⟨1, 0, 0⟩ s5 s7 0 0 -
      C 2 * lcTr4Poly k p7 p5 ⟨1, 0, 0⟩ 0 s7 s5 0 + C (2 - d) * lcTr4Poly p7 k p5 ⟨1, 0, 0⟩ s7 0 s5 0))) +
    C ab.2 * (C (Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I *
      (Complex.I * q)))) * (C (1 / 2 : ℂ) * lcTr6Poly P p7 k p5 P ⟨1, 0, 0⟩ 0 s7 0 s5 0 0))) *
    C (Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (p2.plus : ℂ))

/-- **[R.15a.3.p3.h5zz44]** `vertexLeftN1` has degree at most two when the cut line `7` is not
shifted (`s₇ = 0`, routing hypothesis (b)). -/
theorem vertexLeftN1_natDegree (q d : ℂ) (k P p2 p5 p7 : LC) (s5 : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1 q d k P p2 p5 p7 s5 0 ab).natDegree ≤ 2 := by
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 2 → r.natDegree ≤ 2 → (p + r).natDegree ≤ 2 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 2 → r.natDegree ≤ 2 → (p - r).natDegree ≤ 2 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 2 → (C a * p).natDegree ≤ 2 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have hC' : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 2 → (p * C a).natDegree ≤ 2 :=
    fun _ _ h => (natDegree_mul_C_le _ _).trans h
  unfold vertexLeftN1
  exact hC' _ _ (hA _ _ (hC _ _ (hC _ _ (hC _ _ (hA _ _ (hS _ _
    (hC _ _ (lcTr4Poly_natDegree ..)) (hC _ _ (lcTr4Poly_natDegree ..)))
    (hC _ _ (lcTr4Poly_natDegree ..))))))
    (hC _ _ (hC _ _ (hC _ _ (lcTr6Poly_natDegree_le_two_one ..)))))

/-- **[R.15a.3.p3.h5zz44] `S₁` at the hard-cut kinematics** ([R.15a.3.p3.h5zz23] with
[R.15a.3.p3.h5zz43]): `S₁ = c · N₁(m) / (den p₅ · den p₂)`, `N₁` of [R.15a.3.p3.h5zz44] at the momenta
and slopes of `m = 0`. -/
theorem vertexLeftS1_hardMap {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeft f))
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) :
    vertexLeftS1 f t H η d c k ab =
      c * (vertexLeftN1 (t.kin.charge f) d k t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 5 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 5) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 2) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [vertexLeftS1_eq, hH, e 2, e 5, e 7, LC.dot_wilsonDir_left]
  simp only [vertexLeftN1, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    LC.minusShift_mul_zero]
  simp only [LC.minusShift]
  ring

/-- **[R.15a.3.p3.h5zz45] The numerator of `S₂`** [R.15a.3.p3.h5zz26] as a polynomial in the free
minus component (`K = i q · i4π · i · i q · i · i4π` the coupling product without its denominators,
`λ = l_reg² · ltCoeff 4 · ltCoeff 2 / (d − 2)`). -/
noncomputable def vertexLeftN2 (q d lam : ℂ) (k P p2 p5 p7 : LC) (s2 s5 s7 : ℝ) (ab : ℂ × ℂ) :
    ℂ[X] :=
  let K : ℂ := Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * Complex.I *
    (Complex.I * q) * Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))
  let nb : LC := ⟨1, 0, 0⟩
  let nP : LC := ⟨0, √2, 0⟩
  let nM : LC := ⟨(√2)⁻¹, 0, 0⟩
  C (-ab.1) * (C (1 / 2 : ℂ) * (C K * (C 2 * lcTr6Poly p5 p7 k p2 wilsonDir nb s5 s7 0 s2 0 0 -
      C 2 * lcTr6Poly k p7 p5 p2 wilsonDir nb 0 s7 s5 s2 0 0 +
      C (2 - d) * lcTr6Poly p7 k p5 p2 wilsonDir nb s7 0 s5 s2 0 0) +
    C (lam * K) * (C (2 * (d - 2)) * lcTr4Poly p5 p7 wilsonDir nb s5 s7 0 0 +
      C ((d - 2) * (d - 4)) * lcTr4Poly p7 p5 wilsonDir nb s7 s5 0 0 -
      C 2 * lcTr6Poly p5 p7 nP nM wilsonDir nb s5 s7 0 0 0 0 +
      C 2 * lcTr6Poly nP p7 p5 nM wilsonDir nb 0 s7 s5 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nP p5 nM wilsonDir nb s7 0 s5 0 0 0 -
      C 2 * lcTr6Poly p5 p7 nM nP wilsonDir nb s5 s7 0 0 0 0 +
      C 2 * lcTr6Poly nM p7 p5 nP wilsonDir nb 0 s7 s5 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nM p5 nP wilsonDir nb s7 0 s5 0 0 0))) +
  C ab.2 * (C (1 / 2 : ℂ) * (C K * lcTr8Poly P p7 k p5 P p2 wilsonDir nb 0 s7 0 s5 0 s2 0 0 +
    C (lam * K) * (C 2 * lcTr6Poly P p7 P p5 wilsonDir nb 0 s7 0 s5 0 0 +
      C (d - 2) * lcTr6Poly P p7 p5 P wilsonDir nb 0 s7 s5 0 0 0 -
      lcTr8Poly P p7 nP p5 P nM wilsonDir nb 0 s7 0 s5 0 0 0 0 -
      lcTr8Poly P p7 nM p5 P nP wilsonDir nb 0 s7 0 s5 0 0 0 0)))

/-- **[R.15a.3.p3.h5zz45]** `vertexLeftN2` has degree at most two when the cut line `7` is not
shifted (`s₇ = 0`): every six-gamma word has `n` in fifth place [R.15a.3.p3.h5zz41], and the
eight-gamma words have `n` next to the last shifted slot [R.15a.3.p3.h5zz42]. -/
theorem vertexLeftN2_natDegree (q d lam : ℂ) (k P p2 p5 p7 : LC) (s2 s5 : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN2 q d lam k P p2 p5 p7 s2 s5 0 ab).natDegree ≤ 2 := by
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 2 → r.natDegree ≤ 2 → (p + r).natDegree ≤ 2 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 2 → r.natDegree ≤ 2 → (p - r).natDegree ≤ 2 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 2 → (C a * p).natDegree ≤ 2 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have h6 := fun a b c e g sa sc se =>
    lcTr6Poly_natDegree_le_two a b c e wilsonDir g sa sc se rfl
  have h8 := lcTr8Poly_natDegree_le_two
  have h4 := lcTr4Poly_natDegree
  unfold vertexLeftN2
  exact hA _ _ (hC _ _ (hC _ _ (hA _ _ (hC _ _ (hA _ _ (hS _ _ (hC _ _ (h6 ..)) (hC _ _ (h6 ..)))
      (hC _ _ (h6 ..))))
    (hC _ _ (hA _ _ (hA _ _ (hS _ _ (hA _ _ (hA _ _ (hS _ _ (hA _ _ (hC _ _ (h4 ..)) (hC _ _ (h4 ..)))
      (hC _ _ (h6 ..))) (hC _ _ (h6 ..))) (hC _ _ (h6 ..))) (hC _ _ (h6 ..))) (hC _ _ (h6 ..)))
      (hC _ _ (h6 ..)))))))
    (hC _ _ (hC _ _ (hA _ _ (hC _ _ (h8 ..)) (hC _ _ (hS _ _ (hS _ _ (hA _ _ (hC _ _ (h6 ..))
      (hC _ _ (h6 ..))) (h8 ..)) (h8 ..))))))

/-- **[R.15a.3.p3.h5zz45] `S₂` at the hard-cut kinematics** ([R.15a.3.p3.h5zz26] with
[R.15a.3.p3.h5zz43]): `S₂ = c · N₂(m) / (den p₅ · den p₂)`. -/
theorem vertexLeftS2_hardMap {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeft f))
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (hx : H.extra = false) (η : ℝ) (d c : ℂ)
    (k : LC) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    vertexLeftS2 f t H η d c k ab =
      c * (vertexLeftN2 (t.kin.charge f) d
          ((H.lsq : ℂ) * (GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2 / (d - 2))) k t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 2 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 5 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 5) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 2) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [vertexLeftS2_eq f t H hx η d c k ab hins hres h5 h7, hH, e 2, e 5, e 7, vertexLeftC2]
  simp only [vertexLeftN2, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    lcTr8Poly_eval, LC.minusShift_mul_zero]
  ring

/-- **[R.15a.3.p3.h5zz46] The `vertexLeft` fields along the approximation chain** ([R.15a.3.p3.h5zz27]
`ApproxReach`, [R.15a.3.p3.h5zz39]): if the starting term has loop coordinates `1`, `4` and
`(lsub 7)₀₁⁻ = 0`, so has every term reached from it by approximations. -/
theorem approxReach_vertexLeft_fields {th : QCDTheory} (f : Fin th.nf)
    {b t : GE.Term (CtGraphs.vertexLeft f)}
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hoff : (b.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0)
    (hr : GE.ApproxReach b t) :
    t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧
      t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 ∧
      (t.lsub 7 ⟨0, by simp [FGraph.loops]⟩ ⟨1, by simp [FGraph.loops]⟩).minus = 0 := by
  induction hr with
  | base => exact ⟨hc0, hc1, hoff⟩
  | step A _ hu ih => exact approxTerm_vertexLeft_fields f A _ ih.1 ih.2.1 ih.2.2 _ hu

end DISFact
