import DISFact.Assembly.UVCatEarsN1EtaPre
import DISFact.Assembly.UVCatEarsN1EtaFrame
import DISFact.Assembly.UVCatEarsCtFGHintLegs
import DISFact.Assembly.UVCatEarsCtFGSplitF2

/-!
# [R.15a.3.E.h2y27] N1c-η: the `η → 0⁺` limit of the shell average for the N1 graphs

* [h2y27a] the target-leg plus components `a` as a family of loop momenta;
* [h2y27b] continuity of the loop data; [h2y27c] bounds on the support of the blob (H3 `leg_support`);
* [h2y27d] the blob weight is integrable in `a` for a.e. outer point (Fubini on [R.15a.3.E.h2w77]);
* [h2y27e] gap of the poles above a threshold in `tt`; [h2y27f] the limit, abstract in the graph;
* [h2y27g], [h2y27h] the leg structure and the limit on every labelling of the N1 skeletons.
-/

namespace DISFact.GE

open Chain Finset MeasureTheory Filter Topology

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y27a]** The plus components of all loops from those of the loops `≠ u` (`0` at `u`). -/
def extPlus {t : Term Γ} (hc : ∀ j, cutLoop t j = false) (u : Fin Γ.g.loops)
    (a : {j : FreeLoop t // j ≠ ⟨u, hc u⟩} → ℝ) (j : Fin Γ.g.loops) : ℝ :=
  if h : j = u then 0 else a ⟨⟨j, hc j⟩, fun e => h (congrArg Subtype.val e)⟩

/-- **[R.15a.3.E.h2y27a]** -/
theorem extPlus_restrict {t : Term Γ} (hc : ∀ j, cutLoop t j = false) (u : Fin Γ.g.loops)
    (m : FreeLoop t → ℝ) (j : Fin Γ.g.loops) (hj : j ≠ u) :
    m ⟨j, hc j⟩ = extPlus hc u (fun j => m j) j := by
  simp [extPlus, hj]

/-- **[R.15a.3.E.h2y27a]** -/
theorem continuous_extPlus {t : Term Γ} (hc : ∀ j, cutLoop t j = false) (u : Fin Γ.g.loops) :
    Continuous (extPlus hc u) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = u
  · simpa [extPlus, h] using continuous_const
  · simpa [extPlus, h] using continuous_apply _

/-! ### [R.15a.3.E.h2y27b] Continuity of the loop data -/

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_gamma_cvec {X : Type*} [TopologicalSpace X] {r : X → ℝ} {V : X → (EuclideanSpace ℝ (Fin 2))} (e : ℝ)
    (hr : Continuous r) (hV : Continuous V) : Continuous fun x => DiracModel4.γ (cvec ⟨r x, e, V x⟩) := by
  refine (LinearMap.continuous_of_finiteDimensional DiracModel4.γ).comp (continuous_pi fun μ => ?_)
  have h0 : Continuous fun x => V x 0 := by fun_prop
  have h1 : Continuous fun x => V x 1 := by fun_prop
  unfold cvec
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  fin_cases μ <;> simp [LC.toMink] <;> fun_prop

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_restPlus (R : MomentumRouting Γ) (q : LC) (u : Fin Γ.g.loops) (h : Fin Γ.g.nH) :
    Continuous fun m => restPlus R q u m h := by
  unfold restPlus; fun_prop

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_linePerp (R : MomentumRouting Γ) (q : LC) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (h : Fin Γ.g.nH) : Continuous fun v => linePerp R q ℓ u v h := by
  unfold linePerp; fun_prop

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_vertexNum {X : Type*} [TopologicalSpace X] {A B : X → Matrix (Fin 4) (Fin 4) ℂ}
    (V : Matrix (Fin 4) (Fin 4) ℂ) (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => vertexNum (A x) V (B x) := by
  have t1 : Continuous fun x => A x * B x * V := (hA.matrix_mul hB).matrix_mul continuous_const
  have t2 : Continuous fun x => V * B x * A x := (continuous_const.matrix_mul hB).matrix_mul hA
  have t3 : Continuous fun x => B x * V * A x := (hB.matrix_mul continuous_const).matrix_mul hA
  refine continuous_matrix fun i j => ?_
  exact ((continuous_const.mul (t1.matrix_elem i j) :
      Continuous fun x => (2 : ℂ) * (A x * B x * V) i j).sub
    (continuous_const.mul (t2.matrix_elem i j) : Continuous fun x => (2 : ℂ) * (V * B x * A x) i j)).add
    (continuous_const.mul (t3.matrix_elem i j) : Continuous fun x => (2 - 4 : ℂ) * (B x * V * A x) i j)

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => ![f x, g x, h x] := by
  refine continuous_pi fun n => ?_
  fin_cases n
  exacts [hf, hg, hh]

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_loopC (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    Continuous fun p : (EuclideanSpace ℝ (Fin 2)) × (Fin Γ.g.loops → ℝ) => loopC k R ℓ u ln V i j p.1 p.2 := by
  have hA : ∀ h, Continuous fun p : (EuclideanSpace ℝ (Fin 2)) × (Fin Γ.g.loops → ℝ) =>
      DiracModel4.γ (cvec ⟨restPlus R k.q u p.2 h, lineMinus R k.q ℓ h, linePerp R k.q ℓ u p.1 h⟩) := fun h =>
    continuous_gamma_cvec _ ((continuous_restPlus R k.q u h).comp continuous_snd)
      ((continuous_linePerp R k.q ℓ u h).comp continuous_fst)
  have h0 : Continuous fun p : (EuclideanSpace ℝ (Fin 2)) × (Fin Γ.g.loops → ℝ) => vertexNum
      (DiracModel4.γ (cvec ⟨restPlus R k.q u p.2 (ln 0), lineMinus R k.q ℓ (ln 0), linePerp R k.q ℓ u p.1 (ln 0)⟩)) V
      (DiracModel4.γ (cvec ⟨restPlus R k.q u p.2 (ln 1), lineMinus R k.q ℓ (ln 1), linePerp R k.q ℓ u p.1 (ln 1)⟩)) :=
    continuous_vertexNum V (hA (ln 0)) (hA (ln 1))
  have h1 : Continuous fun p : (EuclideanSpace ℝ (Fin 2)) × (Fin Γ.g.loops → ℝ) =>
      vertexNum (((R.loopCoeff (ln 0) u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) V
        (DiracModel4.γ (cvec ⟨restPlus R k.q u p.2 (ln 1), lineMinus R k.q ℓ (ln 1), linePerp R k.q ℓ u p.1 (ln 1)⟩)) +
      vertexNum (DiracModel4.γ (cvec ⟨restPlus R k.q u p.2 (ln 0), lineMinus R k.q ℓ (ln 0),
        linePerp R k.q ℓ u p.1 (ln 0)⟩)) V (((R.loopCoeff (ln 1) u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) :=
    (continuous_vertexNum V continuous_const (hA (ln 1))).add
      (continuous_vertexNum V (hA (ln 0)) continuous_const)
  exact continuous_vec3 (h0.matrix_elem i j) (h1.matrix_elem i j) continuous_const

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_loopR (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) : Continuous fun m => loopR k R u ln m :=
  continuous_pi fun _ => continuous_const.mul (continuous_restPlus R k.q u _)

/-- **[R.15a.3.E.h2y27b]** -/
theorem continuous_loopE (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (S : Bool) : Continuous fun v => loopE k R ℓ u ln S v :=
  continuous_pi fun _ => continuous_const.mul ((continuous_linePerp R k.q ℓ u _).norm.pow 2)

/-! ### [R.15a.3.E.h2y27c] Bounds on the support -/

/-- **[R.15a.3.E.h2y27c]** On the support of the target factor every target leg has `|k⁺| ≤ P⁺`
([H3] `leg_support`). -/
theorem abs_plus_le_of_targetFactor (k : Kin nf) (R : MomentumRouting Γ) (hT : k.T.CollinearScaling)
    (σ : Assign Γ) (L : FullLoop Γ) (vT : Fin Γ.g.nV) (h : targetFactor (Term.base k R) σ L vT ≠ 0)
    (e : Fin Γ.g.nH) (he : e ∈ targetFactorEdges (Term.base k R) vT) :
    |((Term.base k R).vertexMom e L).plus| ≤ k.T.Pplus := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 he
  have h1 := hT.leg_support _ _ _ _ (right_ne_zero_of_mul h) (Fin.cast (List.length_map _).symm j)
  have hb : (Term.base k R).blobMap = none := rfl
  simp only [hb, reduceCtorEq, ite_false] at h1
  have h2 : (targetFactorEdges (Term.base k R) vT).get (Fin.cast (List.length_map _)
      (Fin.cast (List.length_map (fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))))).symm j)) = e := hj
  rw [h2] at h1
  split_ifs at h1
  · exact h1
  · simpa [lcNeg] using h1

/-- **[R.15a.3.E.h2y27d] Leg structure used by the limit:** the loops are `u, p, q`; the target legs are
`h₀, h₁` (left) and `h₂, h₃` (right) with `h₀ = s ℓ_p + n q`, `h₂ = s' ℓ_q + n' q` and partners as in
[R.15a.3.E.h2w77]. -/
structure TwoLegs (k : Kin nf) (R : MomentumRouting Γ) (vT : Fin Γ.g.nV) (u p q : Fin Γ.g.loops)
    (h0 h1 h2 h3 : Fin Γ.g.nH) (s s' : ℤ) : Prop where
  pu : p ≠ u
  qu : q ≠ u
  pq : p ≠ q
  all : ∀ j, j = u ∨ j = p ∨ j = q
  perm : (targetFactorEdges (Term.base k R) vT).Perm [h0, h1, h2, h3]
  nodup : [h0, h1, h2, h3].Nodup
  s0 : Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true
  s1 : Γ.side (Γ.g.vtx (Γ.g.pair h1)) = true
  s2 : Γ.side (Γ.g.vtx (Γ.g.pair h2)) = false
  s3 : Γ.side (Γ.g.vtx (Γ.g.pair h3)) = false
  hs : s = 1 ∨ s = -1
  hs' : s' = 1 ∨ s' = -1
  c0 : R.loopCoeff h0 = s • Pi.single p 1
  c1 : R.loopCoeff h1 = -(s • Pi.single p 1)
  c2 : R.loopCoeff h2 = s' • Pi.single q 1
  c3 : R.loopCoeff h3 = -(s' • Pi.single q 1)
  n1 : R.qCoeff h1 = -R.qCoeff h0 - 1
  n3 : R.qCoeff h3 = 1 - R.qCoeff h2

/-- **[R.15a.3.E.h2y27d]** No target leg carries the loop `u`. -/
theorem TwoLegs.edges_zero {k : Kin nf} {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {u p q : Fin Γ.g.loops} {h0 h1 h2 h3 : Fin Γ.g.nH} {s s' : ℤ}
    (T : TwoLegs k R vT u p q h0 h1 h2 h3 s s') :
    ∀ e ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff e u = 0 := fun e he => by
  have h : e = h0 ∨ e = h1 ∨ e = h2 ∨ e = h3 := by simpa using T.perm.subset he
  rcases h with rfl | rfl | rfl | rfl
  · simp [T.c0, T.pu]
  · simp [T.c1, T.pu]
  · simp [T.c2, T.qu]
  · simp [T.c3, T.qu]

/-- **[R.15a.3.E.h2y27c] On the support of the blob the outer plus components are bounded**, uniformly in the
outer point, the assignment and the transverse momenta. -/
theorem TwoLegs.exists_bound {k : Kin nf} {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {u p q : Fin Γ.g.loops} {h0 h1 h2 h3 : Fin Γ.g.nH} {s s' : ℤ}
    (T : TwoLegs k R vT u p q h0 h1 h2 h3 s s') (hT : k.T.CollinearScaling) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ℓ : LoopMomenta Γ) (v : (EuclideanSpace ℝ (Fin 2))) (σ : Assign Γ) (m : Fin Γ.g.loops → ℝ), m u = 0 →
      targetFactor (Term.base k R) σ (plusLoops ℓ u v m) vT ≠ 0 → m ∈ Metric.closedBall 0 B := by
  have hP := k.T.Pplus_pos
  refine ⟨k.T.Pplus + |(R.qCoeff h0 : ℝ) * k.q.plus| + |(R.qCoeff h2 : ℝ) * k.q.plus|, by positivity,
    fun ℓ v σ m hm h => ?_⟩
  have key : ∀ e ∈ targetFactorEdges (Term.base k R) vT,
      |∑ j, (R.loopCoeff e j : ℝ) * m j + R.qCoeff e * k.q.plus| ≤ k.T.Pplus := fun e he => by
    have := abs_plus_le_of_targetFactor k R hT σ _ vT h e he
    simpa [Term.vertexMom, Term.base, MomSub.id_apply, lineMomentum, lcAdd, zlin, lcZsmul, plusLoops]
      using this
  have k0 := key h0 (T.perm.mem_iff.2 (by simp))
  have k2 := key h2 (T.perm.mem_iff.2 (by simp))
  have e0 : ∑ j, (R.loopCoeff h0 j : ℝ) * m j = s * m p := by simp [T.c0, Pi.single_apply]
  have e2 : ∑ j, (R.loopCoeff h2 j : ℝ) * m j = s' * m q := by simp [T.c2, Pi.single_apply]
  have aux : ∀ (s : ℤ) (x y P : ℝ), (s = 1 ∨ s = -1) → |(s : ℝ) * x + y| ≤ P → |x| ≤ P + |y| := by
    intro s x y P hs h
    have h1 : |(s : ℝ) * x| = |x| := by rcases hs with rfl | rfl <;> simp
    rw [← h1]
    calc |(s : ℝ) * x| = |((s : ℝ) * x + y) - y| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  rw [e0] at k0
  rw [e2] at k2
  have b0 := aux s _ _ _ T.hs k0
  have b2 := aux s' _ _ _ T.hs' k2
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have a0 := abs_nonneg ((R.qCoeff h0 : ℝ) * k.q.plus)
  have a2 := abs_nonneg ((R.qCoeff h2 : ℝ) * k.q.plus)
  rw [Real.norm_eq_abs]
  rcases T.all j with rfl | rfl | rfl
  · rw [hm, abs_zero]; positivity
  · linarith
  · linarith

/-! ### [R.15a.3.E.h2y27d] Integrability of the blob weight -/

/-- **[R.15a.3.E.h2y27d]** `(b, a) ↦` the momenta of the two target-leg loops, up to a shift, is measure
preserving. -/
theorem measurePreserving_twoLoops {I F : Type*} [Fintype I] [Fintype F] (e : Fin 2 ≃ I) (e' : Fin 2 ≃ F)
    (w : (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))) × (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))))) :
    MeasurePreserving (fun x : (I → LF.Momentum) × (F → ℝ) =>
      w + ((x.2 (e' 0), x.1 (e 0)), (x.2 (e' 1), x.1 (e 1)))) (volume.prod volume) volume := by
  have h1 := (CtGraphs.measurePreserving_reindex (M := LF.Momentum) e).prod
    (CtGraphs.measurePreserving_reindex (M := ℝ) e')
  have h2 := (measurePreserving_arrowProdEquivProdArrow LF.Momentum ℝ (Fin 2)
    (fun _ => volume) (fun _ => volume)).symm
  have h3 := measurePreserving_pi (fun _ : Fin 2 => (volume : Measure (LF.Momentum × ℝ)))
    (fun _ : Fin 2 => (volume : Measure (ℝ × LF.Momentum))) (f := fun _ => Prod.swap)
    fun _ => Measure.measurePreserving_swap
  have h4 := measurePreserving_finTwoArrow (volume : Measure (ℝ × LF.Momentum))
  have : (volume : Measure (ℝ × (EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))) × (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact (measurePreserving_add_left (volume : Measure ((ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))) × (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))))) w).comp
    (h4.comp (h3.comp (h2.comp h1)))

/-- **[R.15a.3.E.h2y27d] The target factor is integrable in the plus components `a`** for almost every outer
point `b`, for every `l⁻` and every assignment. -/
theorem TwoLegs.ae_integrable {k : Kin nf} {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {u p q : Fin Γ.g.loops} {h0 h1 h2 h3 : Fin Γ.g.nH} {s s' : ℤ}
    (T : TwoLegs k R vT u p q h0 h1 h2 h3 s s') (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ (lm : ℝ) (w : (EuclideanSpace ℝ (Fin 2))) (σ : Assign Γ),
      Integrable fun a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ =>
        targetFactor (Term.base k R) σ (plusLoops (withHard u b lm w) u 0 (extPlus hc u a)) vT := by
  let L : ({j // j ≠ u} → LF.Momentum) × ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) →
      FullLoop Γ := fun x => plusLoops (withHard u x.1 0 0) u 0 (extPlus hc u x.2)
  have sel : ∀ {I : Type} [Fintype I] (x y : I) (_ : x ≠ y) (_ : ∀ z, z = x ∨ z = y),
      ∃ e : Fin 2 ≃ I, e 0 = x ∧ e 1 = y := by
    intro I _ x y hxy hz
    refine ⟨Equiv.ofBijective ![x, y] ⟨fun i j h => ?_, fun z => ?_⟩, rfl, rfl⟩
    · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · rcases hz z with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  obtain ⟨e, e0, e1⟩ := sel (⟨p, T.pu⟩ : {j // j ≠ u}) ⟨q, T.qu⟩ (fun h => T.pq (congrArg Subtype.val h))
    fun z => by
      rcases T.all z.1 with h | h | h
      · exact absurd h z.2
      · exact .inl (Subtype.ext h)
      · exact .inr (Subtype.ext h)
  obtain ⟨e', e0', e1'⟩ := sel
    (⟨⟨p, hc p⟩, fun h => T.pu (congrArg Subtype.val h)⟩ : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩})
    ⟨⟨q, hc q⟩, fun h => T.qu (congrArg Subtype.val h)⟩
    (fun h => T.pq (congrArg (fun z => z.1.1) h)) fun z => by
      rcases T.all z.1.1 with h | h | h
      · exact absurd (Subtype.ext h) z.2
      · exact .inl (Subtype.ext (Subtype.ext h))
      · exact .inr (Subtype.ext (Subtype.ext h))
  have hint : ∀ σ, Integrable (fun x => targetFactor (Term.base k R) σ (L x) vT) (volume.prod volume) :=
    fun σ => CtGraphs.integrable_targetFactor_twoLeg k R hT hq htot L vT h0 h1 h2 h3 T.perm T.nodup T.s0
      T.s1 T.s2 T.s3 (a := p) (b := q) (fun w => by
        convert measurePreserving_twoLoops e e' w using 1
        funext x
        simp [L, plusLoops, withHard, extPlus, e0, e1, e0', e1', T.pu, T.qu]) s s' T.hs T.hs' T.c0 T.c1
      T.c2 T.c3 T.n1 T.n3 σ
  filter_upwards [ae_all_iff.2 fun σ => (hint σ).prod_right_ae] with b hb lm w σ
  refine (hb σ).congr (Eventually.of_forall fun a => ?_)
  refine targetFactor_congr_legs _ σ _ _ vT fun h hh => ?_
  have hz := T.edges_zero h hh
  have hj : ∀ j, j ≠ u → L (b, a) j = plusLoops (withHard u b lm w) u 0 (extPlus hc u a) j := fun j hj => by
    simp [L, plusLoops, withHard, hj]
  simp only [Term.vertexMom, Term.base, MomSub.id_apply, lineMomentum, zlin]
  refine congrArg (fun x => lcAdd x _) ?_
  refine CtGraphs.lc_eq_of ?_ ?_ ?_ <;>
  · dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : j = u
    · subst h'; simp [hz]
    · rw [hj j h']; rfl

/-! ### [R.15a.3.E.h2y27e] The gap -/

/-- **[R.15a.3.E.h2y27e]** The transverse energy of a loop line is at least `tt/2` on the shell. -/
theorem half_le_linePerp (R : MomentumRouting Γ) (q : LC) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (h : Fin Γ.g.nH) (hs : (R.loopCoeff h u : ℝ) * R.loopCoeff h u = 1) :
    ∃ t₀ : ℝ, ∀ tt, t₀ ≤ tt → ∀ v : (EuclideanSpace ℝ (Fin 2)), ‖v‖ ^ 2 = tt → tt / 2 ≤ ‖linePerp R q ℓ u v h‖ ^ 2 := by
  set c : ℝ := (R.loopCoeff h u : ℝ) with hcdef
  set κ : (EuclideanSpace ℝ (Fin 2)) := ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) • (ℓ j).2 + (R.qCoeff h : ℝ) • q.perp
  refine ⟨16 * ‖-(c • κ)‖ ^ 2, fun tt ht v hv => ?_⟩
  have h1 := (LF.shell_energy_bounds (κ := -(c • κ)) (v := v) (σ := 0) le_rfl ht le_rfl zero_le_one
    (by rw [hv]; ring)).1
  have h2 : linePerp R q ℓ u v h = -(c • (-(c • κ) - v)) := by
    simp only [linePerp, smul_sub, smul_neg, smul_smul, hs, one_smul, ← hcdef, κ]
    abel
  have hc1 : |c| = 1 := by
    have : |c| * |c| = 1 := by rw [abs_mul_abs_self]; exact hs
    nlinarith [abs_nonneg c]
  rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, hc1, one_mul]
  linarith

/-- **[R.15a.3.E.h2y27e] The poles of opposite-sign lines are at least `1` apart** for large `tt`, uniformly in
the angle and in plus components from a bounded set. -/
theorem eventually_gap (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (S : Bool) (hs : ∀ n, (R.loopCoeff (ln n) u : ℝ) * R.loopCoeff (ln n) u = 1)
    (B : ℝ) : ∀ᶠ tt in atTop, ∀ v : (EuclideanSpace ℝ (Fin 2)), ‖v‖ ^ 2 = tt → ∀ m ∈ Metric.closedBall (0 : Fin Γ.g.loops → ℝ) B,
      ∀ j j', loopX k R ℓ u ln S j < 0 → 0 < loopX k R ℓ u ln S j' →
        1 ≤ |LF.poleGap (loopX k R ℓ u ln S) (loopR k R u ln m) (loopE k R ℓ u ln S v) j j'| := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin Γ.g.loops → ℝ) B).exists_bound_of_continuousOn
    (continuous_loopR k R u ln).continuousOn
  choose t₀ ht₀ using fun n => half_le_linePerp R k.q ℓ u (ln n) (hs n)
  have hE : ∀ᶠ tt in atTop, ∀ n, t₀ n ≤ tt := eventually_all.2 fun n => eventually_ge_atTop _
  have hG : ∀ᶠ tt : ℝ in atTop, ∀ j j', loopX k R ℓ u ln S j < 0 → 0 < loopX k R ℓ u ln S j' →
      1 ≤ tt / 2 * (1 / (2 * |loopX k R ℓ u ln S j|) + 1 / (2 * |loopX k R ℓ u ln S j'|)) - 2 * C := by
    refine eventually_all.2 fun j => eventually_all.2 fun j' => ?_
    by_cases h1 : loopX k R ℓ u ln S j < 0
    · by_cases h2 : 0 < loopX k R ℓ u ln S j'
      · have hpos : 0 < 1 / (2 * |loopX k R ℓ u ln S j|) + 1 / (2 * |loopX k R ℓ u ln S j'|) := by
          have := abs_pos.2 h1.ne; have := abs_pos.2 h2.ne'; positivity
        have ht : Tendsto (fun tt : ℝ => tt / 2 *
            (1 / (2 * |loopX k R ℓ u ln S j|) + 1 / (2 * |loopX k R ℓ u ln S j'|)) - 2 * C) atTop atTop :=
          tendsto_atTop_add_const_right _ _ ((tendsto_id.atTop_div_const two_pos).atTop_mul_const hpos)
        filter_upwards [ht.eventually_ge_atTop 1] with tt h _ _ using h
      · exact Eventually.of_forall fun _ _ h => absurd h h2
    · exact Eventually.of_forall fun _ h => absurd h h1
  filter_upwards [hE, hG] with tt hE hG v hv m hm j j' hj hj'
  have hr : ∀ n, |loopR k R u ln m n| ≤ C := fun n =>
    (norm_le_pi_norm (loopR k R u ln m) n).trans (hC m hm)
  have he : ∀ n, tt / 2 ≤ ‖linePerp R k.q ℓ u v (ln n)‖ ^ 2 := fun n => ht₀ n tt (hE n) v hv
  refine (hG j j' hj hj').trans ?_
  cases S
  · have hp : ∀ a b, LF.poleGap (loopX k R ℓ u ln false) (loopR k R u ln m) (loopE k R ℓ u ln false v) a b =
        LF.poleGap (fun n => -loopX k R ℓ u ln false n) (loopR k R u ln m)
          (fun n => -loopE k R ℓ u ln false v n) a b := fun a b => by
      simp only [LF.poleGap, mul_neg, neg_div_neg_eq]
    have h := LF.le_abs_poleGap (x := fun n => -loopX k R ℓ u ln false n) hr
      (E := fun n => -loopE k R ℓ u ln false v n) (e := tt / 2)
      (fun n => by simpa [loopE, i0Sign] using he n) (j := j') (k := j) (by simpa using hj') (by simpa using hj)
    rw [hp, LF.poleGap_comm]
    refine le_trans (le_of_eq ?_) h
    rw [abs_neg, abs_of_neg hj]
    ring
  · have h := LF.le_abs_poleGap (x := loopX k R ℓ u ln true) hr (E := loopE k R ℓ u ln true v)
      (e := tt / 2) (fun n => by simpa [loopE, i0Sign] using he n) hj hj'
    rwa [abs_of_pos hj']

/-! ### [R.15a.3.E.h2y27f] The limit -/

/-- **[R.15a.3.E.h2y27f]** The transverse momentum on the shell [GE.E30c] at `σ = 0`. -/
noncomputable def shellV (tt φ : ℝ) : (EuclideanSpace ℝ (Fin 2)) := Real.sqrt (tt * (1 - 0)) • !₂[Real.cos φ, Real.sin φ]

/-- **[R.15a.3.E.h2y27f]** -/
theorem continuous_shellV (tt : ℝ) : Continuous (shellV tt) := by
  unfold shellV
  have h : Continuous fun φ : ℝ => (![Real.cos φ, Real.sin φ] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [Real.continuous_cos, Real.continuous_sin]
  have h2 : Continuous fun φ : ℝ => (!₂[Real.cos φ, Real.sin φ] : (EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp h
  fun_prop

/-- **[R.15a.3.E.h2y27f]** -/
theorem norm_shellV {tt : ℝ} (h : 0 ≤ tt) (φ : ℝ) : ‖shellV tt φ‖ ^ 2 = tt := by
  rw [shellV, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith),
    EuclideanSpace.norm_sq_eq]
  simp

/-- **[R.15a.3.E.h2y27f]** The value of N1c-η: the limit of the shell average as `η → 0⁺`. `a` are the
plus components of the target-leg loops, `K` the chain constants, `h₀, c` / `h₀', b'` the ends of the
vertex chain / the other chain, `ln` the three loop lines on the side `S`. -/
noncomputable def shellLimit (k : Kin nf) (R : MomentumRouting Γ)
    (hc : ∀ j, cutLoop (Term.base k R) j = false) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (vT : Fin Γ.g.nV)
    (K : ℂ) (h0 c h0' b' : Fin Γ.g.nH) (ln : Fin 3 → Fin Γ.g.nH) (S : Bool) (tt : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ((1 : ℝ) : ℂ) *
    ∑ i ∈ mcdIdx Γ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ,
        blobWeight k R ℓ u vT K h0' b' i (extPlus hc u a) *
          LF.loneValue (loopX k R ℓ u ln S) (loopR k R u ln (extPlus hc u a))
            (loopE k R ℓ u ln S (shellV tt φ))
            (loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2
              (shellV tt φ) (extPlus hc u a)) 0)

/-- **[R.15a.3.E.h2y27f] N1c-η, abstract in the graph:** no cut line, `u` the only virtual loop, the loop form
[R.15a.3.E.h2y26e], the leg structure [R.15a.3.E.h2y27d], and the blob integrable in `a` at this outer point.
If the three minus components are nonzero and distinct, then for all large `tt` the shell average at `ε = 0`,
`σ = 0` tends to `shellLimit` as `η → 0⁺`. -/
theorem tendsto_uvBarShell_of_legs {k : Kin nf} {R : MomentumRouting Γ} {vT : Fin Γ.g.nV}
    {u p q : Fin Γ.g.loops} {h0 h1 h2 h3 : Fin Γ.g.nH} {s s' : ℤ}
    (T : TwoLegs k R vT u p q h0 h1 h2 h3 s s') (hcut : cutReps (Γ := Γ) = [])
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (hv : ∀ j, virtFree (Term.base k R) j = decide (j.1 = u)) (hT : k.T.CollinearScaling)
    (ℓ : LoopMomenta Γ) {K : ℂ} {e c h0' b' : Fin Γ.g.nH} {ln : Fin 3 → Fin Γ.g.nH} {S : Bool}
    (hform : ∀ (dir : Fin Γ.g.loops → ℤ) (v : (EuclideanSpace ℝ (Fin 2))) (η : ℝ) (m m' : Fin Γ.g.loops → ℝ),
      (∀ j, j ≠ u → m j = m' j) →
      preIntegrandD (Term.base k R) ⟨dir, plusLoops ℓ u v m, 0, true⟩ η 4 =
        ∑ i ∈ mcdIdx Γ, blobWeight k R ℓ u vT K h0' b' i m' *
          LF.loopFun (loopX k R ℓ u ln S) (loopR k R u ln m') (loopE k R ℓ u ln S v)
            (loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 e c).1 (entryAt i.1 e c).2 v m')
            η (m u))
    (hs : ∀ n, (R.loopCoeff (ln n) u : ℝ) * R.loopCoeff (ln n) u = 1)
    (hint : ∀ σ : Assign Γ, Integrable fun a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ =>
      targetFactor (Term.base k R) σ (plusLoops ℓ u 0 (extPlus hc u a)) vT)
    (hx : ∀ n, loopX k R ℓ u ln S n ≠ 0) (hinj : Function.Injective (loopX k R ℓ u ln S)) :
    ∀ᶠ tt in atTop, Tendsto (fun η => uvBarShell (Term.base k R) u ℓ 0 tt η 0) (𝓝[>] 0)
      (𝓝 (shellLimit k R hc ℓ u vT K e c h0' b' ln S tt)) := by
  obtain ⟨B, hB, hbox⟩ := T.exists_bound hT
  filter_upwards [eventually_gap k R ℓ u ln S hs B, eventually_ge_atTop 0] with tt hgap htt
  have hmem : ∀ i a, blobWeight k R ℓ u vT K h0' b' i (extPlus hc u a) ≠ 0 →
      extPlus hc u a ∈ Metric.closedBall (0 : Fin Γ.g.loops → ℝ) B := fun i a h =>
    hbox ℓ 0 i.1 _ (by simp [extPlus]) (right_ne_zero_of_mul h)
  have hcomp : IsCompact (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) (Real.sqrt tt) ×ˢ
      Metric.closedBall (0 : Fin Γ.g.loops → ℝ) B) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn
    ((continuous_loopR k R u ln).comp continuous_snd).continuousOn
  obtain ⟨C₂, hC₂⟩ := hcomp.exists_bound_of_continuousOn
    ((continuous_loopE k R ℓ u ln S).comp continuous_fst).continuousOn
  obtain ⟨C₃, hC₃⟩ := hcomp.exists_bound_of_continuousOn (f := fun p => fun x :
      Option (Fin 4) × Fin 4 × Fin 4 => loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k x.1)) x.2.1 x.2.2 p.1 p.2)
    (continuous_pi fun x => continuous_loopC k R ℓ u ln _ _ _).continuousOn
  have hvb : ∀ φ, shellV tt φ ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) (Real.sqrt tt) := fun φ => by
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (norm_shellV htt φ).le
  have hE' := continuous_extPlus (t := Term.base k R) hc u
  have hCb : ∀ (ρ : Option (Fin 4)) (i j : Fin 4), ∀ p ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) (Real.sqrt tt) ×ˢ
      Metric.closedBall (0 : Fin Γ.g.loops → ℝ) B, ∀ n,
      ‖loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k ρ)) i j p.1 p.2 n‖ ≤ C₃ := fun ρ i j p hp n =>
    (norm_le_pi_norm (loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k ρ)) i j p.1 p.2) n).trans
      ((norm_le_pi_norm (fun x : Option (Fin 4) × Fin 4 × Fin 4 =>
        loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k x.1)) x.2.1 x.2.2 p.1 p.2) (ρ, i, j)).trans (hC₃ p hp))
  have hCm : ∀ (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (n : Fin 3), Measurable fun
      p : ℝ × ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) =>
        loopC k R ℓ u ln V i j (shellV tt p.1) (extPlus hc u p.2) n := fun V i j n => by
    have h1 : Continuous fun p : ℝ × ({j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ) =>
        (shellV tt p.1, extPlus hc u p.2) :=
      ((continuous_shellV tt).comp continuous_fst).prodMk (hE'.comp continuous_snd)
    have h2 := (continuous_loopC k R ℓ u ln V i j).comp h1
    exact ((continuous_apply n).comp h2).measurable
  refine tendsto_uvBarShell_of_loopForm k R hc u hv 1
    (fun ℓ => CtGraphs.cutJacMinus_eq_one_of_noCut _ hcut ℓ) ℓ 0 tt 0 hx hinj (mcdIdx Γ)
    (w := fun i a => blobWeight k R ℓ u vT K h0' b' i (extPlus hc u a))
    (r := fun _ a => loopR k R u ln (extPlus hc u a)) (E := fun φ _ => loopE k R ℓ u ln S (shellV tt φ))
    (c := fun i φ a => loopC k R ℓ u ln (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 e c).1 (entryAt i.1 e c).2
      (shellV tt φ) (extPlus hc u a)) (K := max 0 (max C₁ (max C₂ C₃))) (κ := 1)
    (fun φ η m _ => ?_) (fun i _ => (hint i.1).const_mul _) (fun j => ?_) (fun j => ?_) (fun i _ j => ?_)
    (le_max_left _ _) one_pos (fun i _ φ a ha j => ?_) (fun i _ φ a ha j j' => ?_)
  · have h := hform (Pi.single u 1) (shellV tt φ) η (fun j => m ⟨j, hc j⟩)
      (extPlus hc u fun j => m j) (fun j hj => extPlus_restrict hc u m j hj)
    simpa [shellV] using h
  · exact ((continuous_apply j).comp ((continuous_loopR k R u ln).comp
      (hE'.comp continuous_snd))).measurable
  · exact ((continuous_apply j).comp ((continuous_loopE k R ℓ u ln S).comp
      ((continuous_shellV tt).comp continuous_fst))).measurable
  · exact hCm (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 e c).1 (entryAt i.1 e c).2 j
  · have hm : (shellV tt φ, extPlus hc u a) ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) (Real.sqrt tt) ×ˢ
        Metric.closedBall (0 : Fin Γ.g.loops → ℝ) B := ⟨hvb φ, hmem i a ha⟩
    refine ⟨?_, ?_, ?_⟩
    · exact ((norm_le_pi_norm _ j).trans (hC₁ _ hm)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact ((norm_le_pi_norm _ j).trans (hC₂ _ hm)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · refine (hCb i.2 (entryAt i.1 e c).1 (entryAt i.1 e c).2 _ hm j).trans ?_
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact hgap _ (norm_shellV htt φ) _ (hmem i a ha) j j'

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2y27g]** Three loops, `u` not on the target: the target legs carry one of the two other loops
each, with coefficient `±1`. -/
theorem exists_two_loops {n : ℕ} (hn : n = 3) (u : Fin n) (c0 c2 : Fin n → ℤ) (h0 : c0 u = 0) (h2 : c2 u = 0)
    (hco : ∀ j, j ≠ u → Pi.single j 1 = c0 ∨ Pi.single j 1 = -c0 ∨ Pi.single j 1 = c2 ∨
      Pi.single j 1 = -c2) :
    ∃ p q : Fin n, p ≠ u ∧ q ≠ u ∧ p ≠ q ∧ (∀ j, j = u ∨ j = p ∨ j = q) ∧ ∃ s s' : ℤ,
      (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧ c0 = s • Pi.single p 1 ∧ c2 = s' • Pi.single q 1 := by
  have card : Fintype.card {j : Fin n // j ≠ u} = 2 := by simp [hn]
  let ι : Fin 2 ≃ {j : Fin n // j ≠ u} := (Fintype.equivFinOfCardEq card).symm
  have hsing : ∀ i i' : Fin 2, (Pi.single i 1 : Fin 2 → ℤ) i' =
      (Pi.single (ι i).1 1 : Fin n → ℤ) (ι i').1 := fun i i' => by
    by_cases h : i' = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (ι.injective (Subtype.ext e))]
  obtain ⟨a, b, hab, s, s', hs, hs', ha, hb⟩ := twoChain_coeffs rfl (fun i => c0 (ι i).1)
    (fun i => c2 (ι i).1) fun i => by
      rcases hco _ (ι i).2 with h | h | h | h
      · exact .inl (funext fun i' => by rw [hsing, h])
      · exact .inr (.inl (funext fun i' => by rw [hsing, h]; rfl))
      · exact .inr (.inr (.inl (funext fun i' => by rw [hsing, h])))
      · exact .inr (.inr (.inr (funext fun i' => by rw [hsing, h]; rfl)))
  have lift : ∀ (c : Fin n → ℤ) (a : Fin 2) (s : ℤ), c u = 0 →
      (fun i => c (ι i).1) = s • Pi.single a 1 → c = s • Pi.single (ι a).1 1 := by
    intro c a s hc h
    funext j
    by_cases hj : j = u
    · subst hj; simp [hc, (ι a).2.symm]
    · have := congrFun h (ι.symm ⟨j, hj⟩)
      simp only [Pi.smul_apply, hsing, Equiv.apply_symm_apply] at this
      exact this
  refine ⟨(ι a).1, (ι b).1, (ι a).2, (ι b).2, fun e => hab (ι.injective (Subtype.ext e)), fun j => ?_,
    s, s', hs, hs', lift c0 a s h0 ha, lift c2 b s' h2 hb⟩
  by_cases hj : j = u
  · exact .inl hj
  · right
    have h3 : ∀ i : Fin 2, i = a ∨ i = b := fun i => by omega
    rcases h3 (ι.symm ⟨j, hj⟩) with h | h
    · exact .inl (by rw [← h]; simp)
    · exact .inr (by rw [← h]; simp)

/-- **[R.15a.3.E.h2y27g] The leg structure on a labelling**, from facts on the skeleton. -/
theorem exists_twoLegs_relabel {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (hL : Γ.g.loops = 3) (v : Fin Γ.g.nV) (h0 h1 h2 h3 : Fin Γ.g.nH) (hh : hList Γ v = [h0, h1, h2, h3])
    (hkey : ∀ a ∈ hList Γ v, ∀ b ∈ hList Γ v, targetLegOrderKey a = targetLegOrderKey b → a = b)
    (hnd : [h0, h1, h2, h3].Nodup)
    (s0 : Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true) (s1 : Γ.side (Γ.g.vtx (Γ.g.pair h1)) = true)
    (s2 : Γ.side (Γ.g.vtx (Γ.g.pair h2)) = false) (s3 : Γ.side (Γ.g.vtx (Γ.g.pair h3)) = false)
    (e1 : R.unrelabel.loopCoeff h1 = -R.unrelabel.loopCoeff h0)
    (e3 : R.unrelabel.loopCoeff h3 = -R.unrelabel.loopCoeff h2)
    (q1 : R.unrelabel.qCoeff h1 = -R.unrelabel.qCoeff h0 - 1)
    (q3 : R.unrelabel.qCoeff h3 = 1 - R.unrelabel.qCoeff h2) (u : Fin (Γ.relabel σV σH).g.loops)
    (z0 : R.loopCoeff (σH h0) u = 0) (z2 : R.loopCoeff (σH h2) u = 0)
    (hall : ∀ h, R.loopCoeff (σH h) u = 0 → R.loopCoeff (σH h) = R.loopCoeff (σH h0) ∨
      R.loopCoeff (σH h) = -R.loopCoeff (σH h0) ∨ R.loopCoeff (σH h) = R.loopCoeff (σH h2) ∨
      R.loopCoeff (σH h) = -R.loopCoeff (σH h2)) :
    ∃ p q s s', TwoLegs k R (σV v) u p q (σH h0) (σH h1) (σH h2) (σH h3) s s' := by
  have hE := targetFactorEdges_relabel_ge_three σV σH (Term.base k R.unrelabel) (Term.base k R) v
    (by rw [hh]; simp) hkey
  have hp : (targetFactorEdges (Term.base k R.unrelabel) v).Perm [h0, h1, h2, h3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hp' : (targetFactorEdges (Term.base k R) (σV v)).Perm [σH h0, σH h1, σH h2, σH h3] := by
    rw [hE]; exact hp.map σH
  have hs : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)))
      = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by simp [CutGraph.relabel]
  have E1 : R.loopCoeff (σH h1) = -R.loopCoeff (σH h0) := e1
  have E3 : R.loopCoeff (σH h3) = -R.loopCoeff (σH h2) := e3
  obtain ⟨p, q, pu, qu, pq, all, s, s', hs1, hs2, c0, c2⟩ := exists_two_loops (n := (Γ.relabel σV σH).g.loops)
    hL u _ _ z0 z2 fun j hj => by
      obtain ⟨h', hh'⟩ := σH.surjective (R.coord j)
      have hcj := R.coord_loop j
      rw [← hh'] at hcj
      rw [← hcj]
      exact hall h' (by rw [hcj]; exact Pi.single_eq_of_ne (Ne.symm hj) _)
  exact ⟨p, q, s, s', ⟨pu, qu, pq, all, hp', hnd.map σH.injective, (hs _).trans s0, (hs _).trans s1,
    (hs _).trans s2, (hs _).trans s3, hs1, hs2, c0, by rw [E1, c0], c2, by rw [E3, c2], q1, q3⟩⟩

/-- **[R.15a.3.E.h2y27g]** Routing of `catEarsVertexLeftFG`: a line without the loop `u` carries `±c₀` or
`±c₂`, and `q₃ = 1 − q₂`. -/
theorem n1L_lines (f g : Fin nf) (R : MomentumRouting (catEarsVertexLeftFG f g)) :
    R.qCoeff 3 = 1 - R.qCoeff 2 ∧ ∀ u, R.loopCoeff 0 u = 0 → R.loopCoeff 2 u = 0 → ∀ h,
      R.loopCoeff h u = 0 → R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
        R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  constructor
  · have q2 := R.pair_q 2; have q3 := R.pair_q 3
    have d2 := R.cons_q 2
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
      VertexKind.photonFlavor] at q2 q3 d2
    omega
  · intro u h0 h2 h hz
    obtain ⟨e1, e3, -, -⟩ := n1L_legRouting f g R
    obtain ⟨c8, c4, c10, c13⟩ := n1L_loopCoeff_sq f g R u h0 h2
    have nz : ∀ e, (R.loopCoeff e u : ℝ) * R.loopCoeff e u = 1 → R.loopCoeff e u ≠ 0 := fun e he h => by
      rw [h] at he; simp at he
    have p0 : R.loopCoeff 9 = -R.loopCoeff 0 := R.pair_loop 0
    have p1 : R.loopCoeff 11 = -R.loopCoeff 1 := R.pair_loop 1
    have p2 : R.loopCoeff 7 = -R.loopCoeff 2 := R.pair_loop 2
    have p3 : R.loopCoeff 6 = -R.loopCoeff 3 := R.pair_loop 3
    have p4 : R.loopCoeff 12 = -R.loopCoeff 4 := R.pair_loop 4
    have p8 : R.loopCoeff 5 = -R.loopCoeff 8 := R.pair_loop 8
    have n12 : R.loopCoeff 12 u ≠ 0 := by rw [p4]; exact neg_ne_zero.2 (nz _ c4)
    have n5 : R.loopCoeff 5 u ≠ 0 := by rw [p8]; exact neg_ne_zero.2 (nz _ c8)
    fin_cases h
    exacts [.inl rfl, .inr (.inl e1), .inr (.inr (.inl rfl)), .inr (.inr (.inr e3)), absurd hz (nz _ c4),
      absurd hz n5, .inr (.inr (.inl (p3.trans (by rw [e3, neg_neg])))), .inr (.inr (.inr p2)),
      absurd hz (nz _ c8), .inr (.inl p0), absurd hz (nz _ c10), .inl (p1.trans (by rw [e1, neg_neg])),
      absurd hz n12, absurd hz (nz _ c13)]

/-- **[R.15a.3.E.h2y27g]** No labelling of `catEarsVertexLeftFG` has cut lines. -/
theorem n1L_cutReps_relabel (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) :
    cutReps (Γ := (catEarsVertexLeftFG f g).relabel σV σH) = [] := by
  rw [cutReps, List.filter_eq_nil_iff]
  intro h _
  simp [n1L_isCut f g σV σH h]

/-- **[R.15a.3.E.h2y27h] N1c-η for N1, left vertex**, on every labelling and routing, `ξ = 1`: for almost every
outer point `b` and every `l⁻` at which the minus components of the three loop lines are nonzero and
distinct, for all large `tt` the shell average [GE.E30c] at `ε = 0`, `σ = 0` converges as `η → 0⁺`, and
[GE.E30a] at `ε = 0` is the limit `shellLimit`. -/
theorem n1L_tendsto_uvBarShell (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ (lm : ℝ) (w : (EuclideanSpace ℝ (Fin 2))),
      (∀ n, loopX k R (withHard u b lm w) u ![σH 8, σH 4, σH 10] true n ≠ 0) →
      Function.Injective (loopX k R (withHard u b lm w) u ![σH 8, σH 4, σH 10] true) →
      ∀ᶠ tt in atTop,
        Tendsto (fun η => uvBarShell (Term.base k R) u (withHard u b lm w) 0 tt η 0) (𝓝[>] 0)
          (𝓝 (shellLimit k R hc (withHard u b lm w) u (σV 0) (n1LConst f g σV σH k) (σH 0) (σH 11) (σH 2)
            (σH 6) ![σH 8, σH 4, σH 10] true tt)) ∧
        uvBarInput (Term.base k R) u (withHard u b lm w) 0 tt =
          shellLimit k R hc (withHard u b lm w) u (σV 0) (n1LConst f g σV σH k) (σH 0) (σH 11) (σH 2)
            (σH 6) ![σH 8, σH 4, σH 10] true tt := by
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
  obtain ⟨hq, htot⟩ := kin_q_plus_ne k hx0 hx1
  obtain ⟨c8, c4, c10, -⟩ := n1L_loopCoeff_sq f g R.unrelabel u z0 z2
  filter_upwards [T.ae_integrable hc hT hq htot] with b hb lm w hx hinj
  filter_upwards [tendsto_uvBarShell_of_legs T (n1L_cutReps_relabel f g σV σH) hc
    (n1L_virtFree f g σV σH k R u hu) hT (withHard u b lm w)
    (fun dir v η m m' hm => n1L_preIntegrandD_loopForm f g σV σH k hk hξ R _ u hu dir v η m m' hm)
    (fun n => by fin_cases n; exacts [c8, c4, c10]) (fun σ => hb lm w σ) hx hinj] with tt h
  exact ⟨h, by rw [uvBarInput_zero, h.limUnder_eq]⟩

/-- **[R.15a.3.E.h2y27g]** Routing of `catEarsVertexRightFG`: a line without the loop `u` carries `±c₀` or
`±c₂`, and `q₃ = 1 − q₂`. -/
theorem n1R_lines (f g : Fin nf) (R : MomentumRouting (catEarsVertexRightFG f g)) :
    R.qCoeff 3 = 1 - R.qCoeff 2 ∧ ∀ u, R.loopCoeff 0 u = 0 → R.loopCoeff 2 u = 0 → ∀ h,
      R.loopCoeff h u = 0 → R.loopCoeff h = R.loopCoeff 0 ∨ R.loopCoeff h = -R.loopCoeff 0 ∨
        R.loopCoeff h = R.loopCoeff 2 ∨ R.loopCoeff h = -R.loopCoeff 2 := by
  constructor
  · have q2 := R.pair_q 2; have q3 := R.pair_q 3; have q6 := R.pair_q 6; have q8 := R.pair_q 8
    have q10 := R.pair_q 10; have d2 := R.cons_q 2; have d3 := R.cons_q 3; have d4 := R.cons_q 4
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
      VertexKind.photonFlavor] at q2 q3 q6 q8 q10 d2 d3 d4
    omega
  · intro u h0 h2 h hz
    obtain ⟨e1, e3, -, -⟩ := n1R_legRouting f g R
    obtain ⟨c8, c4, c10, c13⟩ := n1R_loopCoeff_sq f g R u h0 h2
    have nz : ∀ e, (R.loopCoeff e u : ℝ) * R.loopCoeff e u = 1 → R.loopCoeff e u ≠ 0 := fun e he h => by
      rw [h] at he; simp at he
    have p0 : R.loopCoeff 5 = -R.loopCoeff 0 := R.pair_loop 0
    have p1 : R.loopCoeff 4 = -R.loopCoeff 1 := R.pair_loop 1
    have p2 : R.loopCoeff 9 = -R.loopCoeff 2 := R.pair_loop 2
    have p3 : R.loopCoeff 11 = -R.loopCoeff 3 := R.pair_loop 3
    have p6 : R.loopCoeff 12 = -R.loopCoeff 6 := R.pair_loop 6
    have p8 : R.loopCoeff 7 = -R.loopCoeff 8 := R.pair_loop 8
    have n12 : R.loopCoeff 12 u ≠ 0 := by rw [p6]; exact neg_ne_zero.2 (nz _ c4)
    have n7 : R.loopCoeff 7 u ≠ 0 := by rw [p8]; exact neg_ne_zero.2 (nz _ c8)
    fin_cases h
    exacts [.inl rfl, .inr (.inl e1), .inr (.inr (.inl rfl)), .inr (.inr (.inr e3)),
      .inl (p1.trans (by rw [e1, neg_neg])), .inr (.inl p0), absurd hz (nz _ c4), absurd hz n7,
      absurd hz (nz _ c8), .inr (.inr (.inr p2)), absurd hz (nz _ c10),
      .inr (.inr (.inl (p3.trans (by rw [e3, neg_neg])))), absurd hz n12, absurd hz (nz _ c13)]

/-- **[R.15a.3.E.h2y27g]** No labelling of `catEarsVertexRightFG` has cut lines. -/
theorem n1R_cutReps_relabel (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) :
    cutReps (Γ := (catEarsVertexRightFG f g).relabel σV σH) = [] := by
  rw [cutReps, List.filter_eq_nil_iff]
  intro h _
  simp [n1R_isCut f g σV σH h]

/-- **[R.15a.3.E.h2y27h] N1c-η for N1, right vertex**, on every labelling and routing, `ξ = 1`: for almost every
outer point `b` and every `l⁻` at which the minus components of the three loop lines are nonzero and
distinct, for all large `tt` the shell average [GE.E30c] at `ε = 0`, `σ = 0` converges as `η → 0⁺`, and
[GE.E30a] at `ε = 0` is the limit `shellLimit`. -/
theorem n1R_tendsto_uvBarShell (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ (lm : ℝ) (w : (EuclideanSpace ℝ (Fin 2))),
      (∀ n, loopX k R (withHard u b lm w) u ![σH 8, σH 6, σH 10] false n ≠ 0) →
      Function.Injective (loopX k R (withHard u b lm w) u ![σH 8, σH 6, σH 10] false) →
      ∀ᶠ tt in atTop,
        Tendsto (fun η => uvBarShell (Term.base k R) u (withHard u b lm w) 0 tt η 0) (𝓝[>] 0)
          (𝓝 (shellLimit k R hc (withHard u b lm w) u (σV 0) (n1RConst f g σV σH k) (σH 2) (σH 11) (σH 0)
            (σH 4) ![σH 8, σH 6, σH 10] false tt)) ∧
        uvBarInput (Term.base k R) u (withHard u b lm w) 0 tt =
          shellLimit k R hc (withHard u b lm w) u (σV 0) (n1RConst f g σV σH k) (σH 2) (σH 11) (σH 0)
            (σH 4) ![σH 8, σH 6, σH 10] false tt := by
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
  obtain ⟨hq, htot⟩ := kin_q_plus_ne k hx0 hx1
  obtain ⟨c8, c4, c10, -⟩ := n1R_loopCoeff_sq f g R.unrelabel u z0 z2
  filter_upwards [T.ae_integrable hc hT hq htot] with b hb lm w hx hinj
  filter_upwards [tendsto_uvBarShell_of_legs T (n1R_cutReps_relabel f g σV σH) hc
    (n1R_virtFree f g σV σH k R u hu) hT (withHard u b lm w)
    (fun dir v η m m' hm => n1R_preIntegrandD_loopForm f g σV σH k hk hξ R _ u hu dir v η m m' hm)
    (fun n => by fin_cases n; exacts [c8, c4, c10]) (fun σ => hb lm w σ) hx hinj] with tt h
  exact ⟨h, by rw [uvBarInput_zero, h.limUnder_eq]⟩

end DISFact.CtGraphs
