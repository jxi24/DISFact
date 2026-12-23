import DISFact.Assembly.UVCatEarsN1TargetMeas
import DISFact.Assembly.UVCatEarsOrdinary
import DISFact.Assembly.UVCatEarsRelabelPre
import DISFact.Assembly.UVCatEarsSplitR2Relabel

/-!
# [R.15a.3.E.h2y13bb]–[R.15a.3.E.h2y13bf] The support boundary on the N1 labellings (B67, N1c)

The routing inputs of [R.15a.3.E.h2y13ba] on every labelling of the two N1 skeletons: the legs of
each chain carry `±c`, `c ≠ 0` (three independent loops cannot be spanned by two coefficient
vectors), and the total left leg momentum is `−q`.
-/

open MeasureTheory

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2y13bb]** Three distinct unit vectors are not spanned by two integer vectors. -/
theorem not_span_two {n : ℕ} (a b : Fin n → ℤ) (hn : 3 ≤ n)
    (h : ∀ j : Fin n, ∃ x y : ℤ, ∀ i, (Pi.single j 1 : Fin n → ℤ) i = x * a i + y * b i) :
    False := by
  obtain ⟨x0, y0, h0⟩ := h ⟨0, by omega⟩
  obtain ⟨x1, y1, h1⟩ := h ⟨1, by omega⟩
  obtain ⟨x2, y2, h2⟩ := h ⟨2, by omega⟩
  have a00 := h0 ⟨0, by omega⟩; have a01 := h0 ⟨1, by omega⟩
  have a10 := h1 ⟨0, by omega⟩; have a11 := h1 ⟨1, by omega⟩
  have a20 := h2 ⟨0, by omega⟩; have a21 := h2 ⟨1, by omega⟩; have a22 := h2 ⟨2, by omega⟩
  simp at a00 a01 a10 a11 a20 a21 a22
  generalize a ⟨0, by omega⟩ = A0 at *
  generalize a ⟨1, by omega⟩ = A1 at *
  generalize a ⟨2, by omega⟩ = A2 at *
  generalize b ⟨0, by omega⟩ = B0 at *
  generalize b ⟨1, by omega⟩ = B1 at *
  generalize b ⟨2, by omega⟩ = B2 at *
  have hw : A0 * B1 - A1 * B0 = 0 := by
    linear_combination (A0 * B1 - A1 * B0) * a22 - (A0 * B2 - A2 * B0) * a21 +
      (A1 * B2 - A2 * B1) * a20
  have h1 : (1 : ℤ) = 0 := by
    linear_combination a00 + (x0 * A0 + y0 * B0) * a11 - (x0 * A1 + y0 * B1) * a10 +
      (x0 * y1 - x1 * y0) * hw
  exact one_ne_zero h1

/-- **[R.15a.3.E.h2y13bb]** With at least three loops and every line in the span of `c₀, c₂, c₁₀`, `c₀` and
`c₂` are nonzero. -/
theorem legs_ne_zero_of_span {Γ : CutGraph nf} (R : MomentumRouting Γ) (hn : 3 ≤ Γ.g.loops)
    (c0 c2 c10 : Fin Γ.g.loops → ℤ)
    (h : ∀ h, ∃ x y z : ℤ, ∀ i, R.loopCoeff h i = x * c0 i + y * c2 i + z * c10 i) :
    c0 ≠ 0 ∧ c2 ≠ 0 := by
  refine ⟨fun h0 => not_span_two c2 c10 hn fun j => ?_,
    fun h0 => not_span_two c0 c10 hn fun j => ?_⟩
  · obtain ⟨x, y, z, e⟩ := h (R.coord j)
    exact ⟨y, z, fun i => by rw [← R.coord_loop j, e i, h0]; simp⟩
  · obtain ⟨x, y, z, e⟩ := h (R.coord j)
    exact ⟨x, z, fun i => by rw [← R.coord_loop j, e i, h0]; simp⟩

/-- **[R.15a.3.E.h2y13bb]** [R.15a.3.E.h2y13ba] on a labelling, from the leg structure of the skeleton. -/
theorem ae_tgtPlusOK_relabel_of_legs {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (Γ.relabel σV σH)) (hP : -k.q.plus ≠ k.T.Pplus)
    (u : Fin (Γ.relabel σV σH).g.loops) (v : Fin Γ.g.nV) (h0 h1 h2 h3 : Fin Γ.g.nH)
    (hh : hList Γ v = [h0, h1, h2, h3])
    (hkey : ∀ a ∈ hList Γ v, ∀ b ∈ hList Γ v, targetLegOrderKey a = targetLegOrderKey b → a = b)
    (s0 : Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true) (s1 : Γ.side (Γ.g.vtx (Γ.g.pair h1)) = true)
    (s2 : Γ.side (Γ.g.vtx (Γ.g.pair h2)) = false) (s3 : Γ.side (Γ.g.vtx (Γ.g.pair h3)) = false)
    (e1 : R.unrelabel.loopCoeff h1 = -R.unrelabel.loopCoeff h0)
    (e3 : R.unrelabel.loopCoeff h3 = -R.unrelabel.loopCoeff h2)
    (q1 : R.unrelabel.qCoeff h1 = -R.unrelabel.qCoeff h0 - 1)
    (n0 : R.unrelabel.loopCoeff h0 ≠ 0) (n2 : R.unrelabel.loopCoeff h2 ≠ 0)
    (hu0 : R.unrelabel.loopCoeff h0 u = 0) (hu2 : R.unrelabel.loopCoeff h2 u = 0) :
    ∀ᵐ z ∂((pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1).prod volume),
      TgtPlusOK k R (σV v) fun j => (withHard u z.1 z.2 0 j).1 := by
  have hE := targetFactorEdges_relabel_ge_three σV σH (Term.base k R.unrelabel) (Term.base k R) v
    (by rw [hh]; simp) hkey
  have hp : (targetFactorEdges (Term.base k R.unrelabel) v).Perm [h0, h1, h2, h3] := by
    simp only [targetFactorEdges, hh]
    exact List.mergeSort_perm _ _
  have hp' : (targetFactorEdges (Term.base k R) (σV v)).Perm [σH h0, σH h1, σH h2, σH h3] := by
    rw [hE]; exact hp.map σH
  have hs : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)))
      = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by simp [CutGraph.relabel]
  have hex : ∀ c : Fin (Γ.relabel σV σH).g.loops → ℤ, c ≠ 0 → c u = 0 → ∃ j, j ≠ u ∧ c j ≠ 0 := by
    intro c hc hcu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    exact ⟨j, fun h => hj (by rw [h, hcu]; rfl), hj⟩
  have E1 : R.loopCoeff (σH h1) = -R.loopCoeff (σH h0) := e1
  have E3 : R.loopCoeff (σH h3) = -R.loopCoeff (σH h2) := e3
  have Q1 : R.qCoeff (σH h1) = -R.qCoeff (σH h0) - 1 := q1
  refine ae_tgtPlusOK k R hk (σV v) u (fun h hm => ?_) 0 (-1) (fun p => ?_)
    (.inr ⟨rfl, by simpa using hP⟩)
  · have mem4 : ∀ {α : Type} (a b c d x : α), x ∈ [a, b, c, d] → x = a ∨ x = b ∨ x = c ∨ x = d :=
      fun a b c d x hx => by simpa using hx
    have hm' := mem4 _ _ _ _ _ (hp'.subset hm)
    rcases hm' with rfl | rfl | rfl | rfl
    · exact hex _ n0 hu0
    · rw [E1]; exact hex _ (neg_ne_zero.2 n0) (by rw [Pi.neg_apply]; exact neg_eq_zero.2 hu0)
    · exact hex _ n2 hu2
    · rw [E3]; exact hex _ (neg_ne_zero.2 n2) (by rw [Pi.neg_apply]; exact neg_eq_zero.2 hu2)
  · have key : ∀ F : Fin (Γ.relabel σV σH).g.nH → ℝ,
        ((targetFactorEdges (Term.base k R) (σV v)).map F).sum =
          F (σH h0) + F (σH h1) + F (σH h2) + F (σH h3) := fun F => by
      rw [(hp'.map F).sum_eq]
      change F (σH h0) + (F (σH h1) + (F (σH h2) + (F (σH h3) + 0))) = _
      ring
    refine (key _).trans ?_
    beta_reduce
    rw [hs h0, hs h1, hs h2, hs h3, s0, s1, s2, s3, E1, Q1]
    simp
    ring

/-- **[R.15a.3.E.h2y13be] The split coefficients [R.15a.3.E.h2y13am] along the hard shell:** for a base
term without cut loops and an outer point off the support boundary, `mcdCoeff` is a.e. strongly
measurable along any continuous family of minus components and hard transverse momenta, with
measurable `l_reg²` and `i0` ([R.15a.3.E.h2y13au] with its hypothesis on the target factor
discharged). -/
theorem aestronglyMeasurable_mcdCoeff_withHard {Γ : CutGraph nf} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (k : Kin nf)
    (R : MomentumRouting Γ) (hT : k.T.CollinearScaling) {v₀ : Fin Γ.g.nV}
    (hv₀ : ∀ v, Γ.g.kind v = .target → v = v₀)
    (hc : ∀ j, cutLoop (Term.base k R) j = false) (u : Fin Γ.g.loops)
    (b : {j // j ≠ u} → LF.Momentum) (lp : ℝ)
    (hp : TgtPlusOK k R v₀ fun j => (withHard u b lp 0 j).1) (dir : Fin Γ.g.loops → ℤ)
    {lsq η : X → ℝ} (hl : Measurable lsq) (hη : Measurable η)
    {m : X → FreeLoop (Term.base k R) → ℝ} (hm : Continuous m)
    {v : X → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) (N : ℕ) (j : Bool × ℕ) :
    AEStronglyMeasurable (fun x => mcdCoeff (Term.base k R) N
      ⟨dir, (hardMap (Term.base k R) dir (lsq x) (withHard u b lp (v x)) (m x)).1, lsq x, true⟩
      (η x) j) μ := by
  have hL : ∀ i, MLC fun x =>
      (hardMap (Term.base k R) dir (lsq x) (withHard u b lp (v x)) (m x)).1 i := fun i => by
    simp only [hardMap_base_of_noCut k R dir _ hc]
    refine ⟨?_, ((continuous_apply _).comp hm).measurable, ?_⟩
    · by_cases h : i = u
      · simpa [withHard, h] using measurable_const
      · simpa [withHard, h] using measurable_const
    · by_cases h : i = u
      · simpa [withHard, h] using hv.measurable
      · simpa [withHard, h] using measurable_const
  refine aestronglyMeasurable_mcdCoeff (c := dir)
    (mSplit_base k R (fun _ => rfl) (fun _ => rfl) hl hη hL) μ (fun σ vT hk => ?_) N j
  obtain rfl := hv₀ vT hk
  exact aestronglyMeasurable_targetFactor_withHard μ k R hT _ σ hc u b lp hp dir lsq hm hv

/-- **[R.15a.3.E.h2y13bc]** Routing of `catEarsVertexLeftFG`: the target legs `0, 1` and `2, 3` carry
`c₀, −c₀` and `c₂, −c₂`, `q₁ = −q₀ − 1`, and every line is an integer combination of `c₀, c₂, c₁₀`
(conservation, `pair`). -/
theorem n1L_legRouting (f g : Fin nf) (R : MomentumRouting (catEarsVertexLeftFG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧
    ∀ h, ∃ x y z : ℤ, ∀ i, R.loopCoeff h i =
      x * R.loopCoeff 0 i + y * R.loopCoeff 2 i + z * R.loopCoeff 10 i := by
  have P : ∀ h i, R.loopCoeff ((catEarsVertexLeftFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsVertexLeftFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4; have p5 := P 5
  have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9; have p10 := P 10
  have p11 := P 11; have p12 := P 12; have p13 := P 13
  have c1 := C 1; have c2 := C 2; have c3 := C 3; have c4 := C 4
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3; have q4 := Q 4; have q5 := Q 5
  have q6 := Q 6; have q7 := Q 7; have q8 := Q 8; have q9 := Q 9; have q10 := Q 10
  have q11 := Q 11; have q12 := Q 12; have q13 := Q 13
  have d1 := D 1; have d2 := D 2; have d3 := D 3; have d4 := D 4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 c1 c2 c3 c4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 d1 d2 d3 d4
  have E : ∀ i, R.loopCoeff 0 i = (1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 1 i = (-1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 2 i = (0) * R.loopCoeff 0 i + (1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 3 i = (0) * R.loopCoeff 0 i + (-1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 4 i = (1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (-1) * R.loopCoeff 10 i ∧
      R.loopCoeff 5 i = (-1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (1) * R.loopCoeff 10 i ∧
      R.loopCoeff 6 i = (0) * R.loopCoeff 0 i + (1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 7 i = (0) * R.loopCoeff 0 i + (-1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 8 i = (1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (-1) * R.loopCoeff 10 i ∧
      R.loopCoeff 9 i = (-1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 10 i = (0) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (1) * R.loopCoeff 10 i ∧
      R.loopCoeff 11 i = (1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 12 i = (-1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (1) * R.loopCoeff 10 i ∧
      R.loopCoeff 13 i = (0) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (-1) * R.loopCoeff 10 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := p4 i; have := p5 i
    have := p6 i; have := p7 i; have := p8 i; have := p9 i; have := p10 i; have := p11 i
    have := p12 i; have := p13 i
    have := c1 i; have := c2 i; have := c3 i; have := c4 i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨funext fun i => ?_, funext fun i => ?_, by omega, fun h => ?_⟩
  · have := (E i).2.1
    rw [Pi.neg_apply]; omega
  · have := (E i).2.2.2.1
    rw [Pi.neg_apply]; omega
  · fin_cases h
    · exact ⟨1, 0, 0, fun i => (E i).1⟩
    · exact ⟨-1, 0, 0, fun i => (E i).2.1⟩
    · exact ⟨0, 1, 0, fun i => (E i).2.2.1⟩
    · exact ⟨0, -1, 0, fun i => (E i).2.2.2.1⟩
    · exact ⟨1, 0, -1, fun i => (E i).2.2.2.2.1⟩
    · exact ⟨-1, 0, 1, fun i => (E i).2.2.2.2.2.1⟩
    · exact ⟨0, 1, 0, fun i => (E i).2.2.2.2.2.2.1⟩
    · exact ⟨0, -1, 0, fun i => (E i).2.2.2.2.2.2.2.1⟩
    · exact ⟨1, 0, -1, fun i => (E i).2.2.2.2.2.2.2.2.1⟩
    · exact ⟨-1, 0, 0, fun i => (E i).2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 0, 1, fun i => (E i).2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨1, 0, 0, fun i => (E i).2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨-1, 0, 1, fun i => (E i).2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 0, -1, fun i => (E i).2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **[R.15a.3.E.h2y13bd] Almost every outer point of an N1 term is off the support boundary**, on every
labelling of `catEarsVertexLeftFG` and for every routing whose target legs do not depend on the hard
loop `u`. -/
theorem n1L_ae_tgtPlusOK (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)) (hP : -k.q.plus ≠ k.T.Pplus)
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu0 : R.unrelabel.loopCoeff 0 u = 0) (hu2 : R.unrelabel.loopCoeff 2 u = 0) :
    ∀ᵐ z ∂((pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1).prod volume),
      TgtPlusOK k R (σV 0) fun j => (withHard u z.1 z.2 0 j).1 := by
  obtain ⟨e1, e3, q1, hall⟩ := n1L_legRouting f g R.unrelabel
  obtain ⟨n0, n2⟩ := legs_ne_zero_of_span R.unrelabel (by simp [FGraph.loops]) _ _ _ hall
  have hh : hList (catEarsVertexLeftFG f g) 0 = [0, 1, 2, 3] := rfl
  have hf := f.2
  have hg := g.2
  refine ae_tgtPlusOK_relabel_of_legs σV σH k hk R hP u 0 0 1 2 3 hh ?_ rfl rfl rfl rfl e1 e3 q1
    n0 n2 hu0 hu2
  rw [hh]
  intro a ha b hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp [targetLegOrderKey] at hab; first | omega | linarith)

/-- **[R.15a.3.E.h2y13bf] Measurability of the N1 split coefficients along the hard shell**, on every
labelling of `catEarsVertexLeftFG`, for almost every outer point ([R.15a.3.E.h2y13bd],
[R.15a.3.E.h2y13be]). -/
theorem n1L_ae_aestronglyMeasurable_mcdCoeff (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)) (hT : k.T.CollinearScaling)
    (hP : -k.q.plus ≠ k.T.Pplus) (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu0 : R.unrelabel.loopCoeff 0 u = 0) (hu2 : R.unrelabel.loopCoeff 2 u = 0)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (N : ℕ) (j : Bool × ℕ) :
    ∀ᵐ z ∂((pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1).prod volume),
      ∀ (dir : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops → ℤ) (lsq η : X → ℝ)
        (m : X → FreeLoop (Term.base k R) → ℝ) (v : X → EuclideanSpace ℝ (Fin 2)),
        Measurable lsq → Measurable η → Continuous m → Continuous v →
        AEStronglyMeasurable (fun x => mcdCoeff (Term.base k R) N
          ⟨dir, (hardMap (Term.base k R) dir (lsq x) (withHard u z.1 z.2 (v x)) (m x)).1, lsq x,
            true⟩ (η x) j) μ := by
  have hcr : cutReps (Γ := catEarsVertexLeftFG f g) = [] := by
    rw [cutReps, List.filter_eq_nil_iff]
    intro h _
    fin_cases h <;> simp [Canon.isCut]
  have hc : ∀ i, cutLoop (Term.base k R) i = false := fun i => by
    simp [cutLoop, solveLoops, cutReps_relabel_nil _ σV σH hcr]
  have hv₀ : ∀ w, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind w = .target → w = σV 0 :=
    fun w hw => by
      have h := ((n1L_facts f g).1 (σV.symm w)).1 hw
      exact (σV.apply_symm_apply w).symm.trans (congrArg σV h)
  filter_upwards [n1L_ae_tgtPlusOK f g σV σH k hk R hP u hu0 hu2] with z hz
  intro dir lsq η m v hl hη hm hv
  exact aestronglyMeasurable_mcdCoeff_withHard μ k R hT hv₀ hc u z.1 z.2 hz dir hl hη hm hv N j

/-- **[R.15a.3.E.h2y13bc]** Routing of `catEarsVertexRightFG`: the target legs `0, 1` and `2, 3` carry
`c₀, −c₀` and `c₂, −c₂`, `q₁ = −q₀ − 1`, and every line is an integer combination of `c₀, c₂, c₁₀`
(conservation, `pair`). -/
theorem n1R_legRouting (f g : Fin nf) (R : MomentumRouting (catEarsVertexRightFG f g)) :
    R.loopCoeff 1 = -R.loopCoeff 0 ∧ R.loopCoeff 3 = -R.loopCoeff 2 ∧
    R.qCoeff 1 = -R.qCoeff 0 - 1 ∧
    ∀ h, ∃ x y z : ℤ, ∀ i, R.loopCoeff h i =
      x * R.loopCoeff 0 i + y * R.loopCoeff 2 i + z * R.loopCoeff 10 i := by
  have P : ∀ h i, R.loopCoeff ((catEarsVertexRightFG f g).g.pair h) i = -R.loopCoeff h i :=
    fun h i => by rw [R.pair_loop h]; rfl
  have C : ∀ v i, ∑ h ∈ (catEarsVertexRightFG f g).g.halfEdgesAt v, R.loopCoeff h i = 0 :=
    fun v i => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have Q := R.pair_q
  have D := R.cons_q
  have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4; have p5 := P 5
  have p6 := P 6; have p7 := P 7; have p8 := P 8; have p9 := P 9; have p10 := P 10
  have p11 := P 11; have p12 := P 12; have p13 := P 13
  have c1 := C 1; have c2 := C 2; have c3 := C 3; have c4 := C 4
  have q0 := Q 0; have q1 := Q 1; have q2 := Q 2; have q3 := Q 3; have q4 := Q 4; have q5 := Q 5
  have q6 := Q 6; have q7 := Q 7; have q8 := Q 8; have q9 := Q 9; have q10 := Q 10
  have q11 := Q 11; have q12 := Q 12; have q13 := Q 13
  have d1 := D 1; have d2 := D 2; have d3 := D 3; have d4 := D 4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 c1 c2 c3 c4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 d1 d2 d3 d4
  have E : ∀ i, R.loopCoeff 0 i = (1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 1 i = (-1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 2 i = (0) * R.loopCoeff 0 i + (1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 3 i = (0) * R.loopCoeff 0 i + (-1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 4 i = (1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 5 i = (-1) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 6 i = (0) * R.loopCoeff 0 i + (1) * R.loopCoeff 2 i + (-1) * R.loopCoeff 10 i ∧
      R.loopCoeff 7 i = (0) * R.loopCoeff 0 i + (-1) * R.loopCoeff 2 i + (1) * R.loopCoeff 10 i ∧
      R.loopCoeff 8 i = (0) * R.loopCoeff 0 i + (1) * R.loopCoeff 2 i + (-1) * R.loopCoeff 10 i ∧
      R.loopCoeff 9 i = (0) * R.loopCoeff 0 i + (-1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 10 i = (0) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (1) * R.loopCoeff 10 i ∧
      R.loopCoeff 11 i = (0) * R.loopCoeff 0 i + (1) * R.loopCoeff 2 i + (0) * R.loopCoeff 10 i ∧
      R.loopCoeff 12 i = (0) * R.loopCoeff 0 i + (-1) * R.loopCoeff 2 i + (1) * R.loopCoeff 10 i ∧
      R.loopCoeff 13 i = (0) * R.loopCoeff 0 i + (0) * R.loopCoeff 2 i + (-1) * R.loopCoeff 10 i := fun i => by
    have := p0 i; have := p1 i; have := p2 i; have := p3 i; have := p4 i; have := p5 i
    have := p6 i; have := p7 i; have := p8 i; have := p9 i; have := p10 i; have := p11 i
    have := p12 i; have := p13 i
    have := c1 i; have := c2 i; have := c3 i; have := c4 i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨funext fun i => ?_, funext fun i => ?_, by omega, fun h => ?_⟩
  · have := (E i).2.1
    rw [Pi.neg_apply]; omega
  · have := (E i).2.2.2.1
    rw [Pi.neg_apply]; omega
  · fin_cases h
    · exact ⟨1, 0, 0, fun i => (E i).1⟩
    · exact ⟨-1, 0, 0, fun i => (E i).2.1⟩
    · exact ⟨0, 1, 0, fun i => (E i).2.2.1⟩
    · exact ⟨0, -1, 0, fun i => (E i).2.2.2.1⟩
    · exact ⟨1, 0, 0, fun i => (E i).2.2.2.2.1⟩
    · exact ⟨-1, 0, 0, fun i => (E i).2.2.2.2.2.1⟩
    · exact ⟨0, 1, -1, fun i => (E i).2.2.2.2.2.2.1⟩
    · exact ⟨0, -1, 1, fun i => (E i).2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 1, -1, fun i => (E i).2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, -1, 0, fun i => (E i).2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 0, 1, fun i => (E i).2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 1, 0, fun i => (E i).2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, -1, 1, fun i => (E i).2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨0, 0, -1, fun i => (E i).2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **[R.15a.3.E.h2y13bd] Almost every outer point of an N1 term is off the support boundary**, on every
labelling of `catEarsVertexRightFG` and for every routing whose target legs do not depend on the hard
loop `u`. -/
theorem n1R_ae_tgtPlusOK (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)) (hP : -k.q.plus ≠ k.T.Pplus)
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu0 : R.unrelabel.loopCoeff 0 u = 0) (hu2 : R.unrelabel.loopCoeff 2 u = 0) :
    ∀ᵐ z ∂((pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1).prod volume),
      TgtPlusOK k R (σV 0) fun j => (withHard u z.1 z.2 0 j).1 := by
  obtain ⟨e1, e3, q1, hall⟩ := n1R_legRouting f g R.unrelabel
  obtain ⟨n0, n2⟩ := legs_ne_zero_of_span R.unrelabel (by simp [FGraph.loops]) _ _ _ hall
  have hh : hList (catEarsVertexRightFG f g) 0 = [0, 1, 2, 3] := rfl
  have hf := f.2
  have hg := g.2
  refine ae_tgtPlusOK_relabel_of_legs σV σH k hk R hP u 0 0 1 2 3 hh ?_ rfl rfl rfl rfl e1 e3 q1
    n0 n2 hu0 hu2
  rw [hh]
  intro a ha b hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp [targetLegOrderKey] at hab; first | omega | linarith)

/-- **[R.15a.3.E.h2y13bf] Measurability of the N1 split coefficients along the hard shell**, on every
labelling of `catEarsVertexRightFG`, for almost every outer point ([R.15a.3.E.h2y13bd],
[R.15a.3.E.h2y13be]). -/
theorem n1R_ae_aestronglyMeasurable_mcdCoeff (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)) (hT : k.T.CollinearScaling)
    (hP : -k.q.plus ≠ k.T.Pplus) (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu0 : R.unrelabel.loopCoeff 0 u = 0) (hu2 : R.unrelabel.loopCoeff 2 u = 0)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (N : ℕ) (j : Bool × ℕ) :
    ∀ᵐ z ∂((pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1).prod volume),
      ∀ (dir : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops → ℤ) (lsq η : X → ℝ)
        (m : X → FreeLoop (Term.base k R) → ℝ) (v : X → EuclideanSpace ℝ (Fin 2)),
        Measurable lsq → Measurable η → Continuous m → Continuous v →
        AEStronglyMeasurable (fun x => mcdCoeff (Term.base k R) N
          ⟨dir, (hardMap (Term.base k R) dir (lsq x) (withHard u z.1 z.2 (v x)) (m x)).1, lsq x,
            true⟩ (η x) j) μ := by
  have hcr : cutReps (Γ := catEarsVertexRightFG f g) = [] := by
    rw [cutReps, List.filter_eq_nil_iff]
    intro h _
    fin_cases h <;> simp [Canon.isCut]
  have hc : ∀ i, cutLoop (Term.base k R) i = false := fun i => by
    simp [cutLoop, solveLoops, cutReps_relabel_nil _ σV σH hcr]
  have hv₀ : ∀ w, ((catEarsVertexRightFG f g).relabel σV σH).g.kind w = .target → w = σV 0 :=
    fun w hw => by
      have h := ((n1R_facts f g).1 (σV.symm w)).1 hw
      exact (σV.apply_symm_apply w).symm.trans (congrArg σV h)
  filter_upwards [n1R_ae_tgtPlusOK f g σV σH k hk R hP u hu0 hu2] with z hz
  intro dir lsq η m v hl hη hm hv
  exact aestronglyMeasurable_mcdCoeff_withHard μ k R hT hv₀ hc u z.1 z.2 hz dir hl hη hm hv N j

end DISFact.CtGraphs
