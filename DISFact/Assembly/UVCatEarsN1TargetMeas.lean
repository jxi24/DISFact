import DISFact.Assembly.UVCatEarsSplitR2Meas
import DISFact.Assembly.UVCatEarsCtFGHintMeas

/-!
# [R.15a.3.E.h2y13aw]–[R.15a.3.E.h2y13ba] Target factor along the hard-loop shell (B67, N1c)

The hypothesis `hT` of [R.15a.3.E.h2y13au]: at a fixed outer point `z = (b, l⁺)` the target factor of
a base term without cut loops is a.e. strongly measurable in the minus components and the
transverse momentum of the hard loop. The plus components of the target legs depend only on `z`,
so the null set of [R.15a.3.E.h2w73] becomes a condition on `z`, true for almost every `z`.
-/

open MeasureTheory Filter Topology

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y13aw] The outer point is off the target's support boundary:** no target leg has
`k⁺ = 0` or `|k⁺| = P⁺`, and the total left plus momentum is not `P⁺`. Reads only the plus
components of the loop momenta. -/
def TgtPlusOK (k : Kin nf) (R : MomentumRouting Γ) (vT : Fin Γ.g.nV) (p : Fin Γ.g.loops → ℝ) :
    Prop :=
  (∀ h ∈ targetFactorEdges (Term.base k R) vT,
    (∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus) ≠ 0 ∧
      |∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus| ≠ k.T.Pplus) ∧
  ((targetFactorEdges (Term.base k R) vT).map fun h =>
    if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then
      ∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus else 0).sum ≠ k.T.Pplus

/-- **[R.15a.3.E.h2y13ax] Measurability of the target factor of a base term** along a family of loop
momenta with fixed plus components and continuous minus and transverse components, off the
support boundary [R.15a.3.E.h2y13aw]. -/
theorem aestronglyMeasurable_targetFactor_base {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (k : Kin nf)
    (R : MomentumRouting Γ) (hT : k.T.CollinearScaling) (vT : Fin Γ.g.nV) (σ : Assign Γ)
    {p : Fin Γ.g.loops → ℝ} (hp : TgtPlusOK k R vT p) {L : X → FullLoop Γ}
    (hLp : ∀ x j, (L x j).plus = p j) (hLm : ∀ j, Continuous fun x => (L x j).minus)
    (hLv : ∀ j, Continuous fun x => (L x j).perp) :
    AEStronglyMeasurable (fun x => targetFactor (Term.base k R) σ (L x) vT) μ := by
  have hv : ∀ h ℓ, (Term.base k R).vertexMom h ℓ = lineMomentum R k.q h ℓ := fun h ℓ => by
    change lineMomentum R k.q h ((MomSub.id Γ).apply ℓ) = _
    rw [MomSub.id_apply]
  have hplus : ∀ h x, (lineMomentum R k.q h (L x)).plus =
      ∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus := fun h x => by
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hLp]
  have hminus : ∀ h, Continuous fun x => (lineMomentum R k.q h (L x)).minus := fun h => by
    simp only [lineMomentum, lcAdd, zlin, lcZsmul]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (hLm j)).add continuous_const
  have hperp : ∀ h, Continuous fun x => (lineMomentum R k.q h (L x)).perp := fun h => by
    simp only [lineMomentum, lcAdd, zlin, lcZsmul]
    exact (continuous_finsetSum _ fun j _ => (hLv j).const_smul (R.loopCoeff h j : ℝ)).add continuous_const
  have hb : (Term.base k R).blobMap = none := rfl
  let G : Fin Γ.g.nH → X → LC := fun h x =>
    if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then lineMomentum R k.q h (L x)
    else lcNeg (lineMomentum R k.q h (L x))
  have hG : ∀ h x, (if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then lineMomentum R k.q h (L x)
    else lcNeg (lineMomentum R k.q h (L x))) = G h x := fun _ _ => rfl
  have G1 : ∀ h, Continuous fun x => (G h x).plus := fun h => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simp only [G, hs, ite_true, hplus]; exact continuous_const
    · simp only [G, hs, lcNeg, hplus]; exact continuous_const
  have G2 : ∀ h, Continuous fun x => (G h x).minus := fun h => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simpa only [G, hs, ite_true] using hminus h
    · simpa [G, hs, lcNeg] using hminus h
  have G3 : ∀ h, Continuous fun x => (G h x).perp := fun h => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simpa only [G, hs, ite_true] using hperp h
    · simpa [G, hs, lcNeg] using hperp h
  have G4 : ∀ h ∈ targetFactorEdges (Term.base k R) vT, ∀ x,
      (G h x).plus ≠ 0 ∧ |(G h x).plus| ≠ k.T.Pplus := fun h hh x => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simpa only [G, hs, ite_true, hplus] using hp.1 h hh
    · have h1 := hp.1 h hh
      rw [← hplus h x] at h1
      have e : (G h x).plus = -(lineMomentum R k.q h (L x)).plus := by simp [G, hs, lcNeg]
      rw [e, abs_neg]
      exact ⟨neg_ne_zero.2 h1.1, h1.2⟩
  have G5 : ∀ h x, (if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then (G h x).plus else 0) =
      if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then
        ∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus else 0 := fun h x => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simp only [G, hs, ite_true, hplus]
    · simp [hs]
  unfold targetFactor targetFactorOn
  simp only [hb, reduceCtorEq, ite_false, hv, hG]
  refine aestronglyMeasurable_amp_comp μ hT _ _ _ _ (fun j => G1 _) (fun j => G2 _)
    (fun j => G3 _) (Eventually.of_forall fun x => ⟨fun j => G4 _ (List.get_mem _ _) x, ?_⟩)
  have h2 := hp.2
  rw [Finset.sum_filter]
  convert h2 using 1
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem, Fin.val_cast]
  exact G5 _ x

/-- **[R.15a.3.E.h2y13ay]** Without cut loops the hard map [GE.E14m] of a base term is the free
assembly: light-front variables `ℓ` and minus components `m`. -/
theorem hardMap_base_of_noCut (k : Kin nf) (R : MomentumRouting Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (hc : ∀ j, cutLoop (Term.base k R) j = false) (ℓ : LoopMomenta Γ)
    (m : FreeLoop (Term.base k R) → ℝ) :
    hardMap (Term.base k R) dir lsq ℓ m = (fun j => ⟨(ℓ j).1, m ⟨j, hc j⟩, (ℓ j).2⟩, 1) := by
  have h : assembleD (Term.base k R) dir lsq ℓ m =
      fun j => ⟨(ℓ j).1, m ⟨j, hc j⟩, (ℓ j).2⟩ := by
    funext j
    simp [assembleD, hc j]
  rw [← h]
  rfl

/-- **[R.15a.3.E.h2y13az] The hypothesis `hT` of [R.15a.3.E.h2y13au] at N1:** at a fixed outer point
`(b, lp)` off the support boundary, the target factor is a.e. strongly measurable along any
continuous family of minus components and hard transverse momenta (e.g. `x = (m, φ)` or
`(m, φ, σ)`), for any `l_reg²` along the family. -/
theorem aestronglyMeasurable_targetFactor_withHard {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (k : Kin nf)
    (R : MomentumRouting Γ) (hT : k.T.CollinearScaling) (vT : Fin Γ.g.nV) (σ : Assign Γ)
    (hc : ∀ j, cutLoop (Term.base k R) j = false) (u : Fin Γ.g.loops)
    (b : {j // j ≠ u} → LF.Momentum) (lp : ℝ)
    (hp : TgtPlusOK k R vT fun j => (withHard u b lp 0 j).1) (dir : Fin Γ.g.loops → ℤ)
    (lsq : X → ℝ) {m : X → FreeLoop (Term.base k R) → ℝ} (hm : Continuous m)
    {v : X → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) :
    AEStronglyMeasurable (fun x => targetFactor (Term.base k R) σ
      (hardMap (Term.base k R) dir (lsq x) (withHard u b lp (v x)) (m x)).1 vT) μ := by
  simp only [hardMap_base_of_noCut k R dir _ hc]
  refine aestronglyMeasurable_targetFactor_base μ k R hT vT σ hp (fun x j => ?_) (fun j => ?_)
    (fun j => ?_)
  · by_cases h : j = u <;> simp [withHard, h]
  · exact (continuous_apply _).comp hm
  · by_cases h : j = u
    · simpa [withHard, h] using hv
    · simpa [withHard, h] using continuous_const

/-- **[R.15a.3.E.h2y13ba]** An affine function of the plus components with a nonzero coefficient on an
outer loop avoids a given value for almost every outer point. -/
theorem ae_withHard_plus_ne {n : ℕ} (u : Fin n) (c : Fin n → ℤ) {j : Fin n} (hj : j ≠ u)
    (hcj : c j ≠ 0) (r a : ℝ) :
    ∀ᵐ z : ({k // k ≠ u} → LF.Momentum) × ℝ,
      ∑ i, (c i : ℝ) * (if h : i = u then z.2 else (z.1 ⟨i, h⟩).1) + r ≠ a := by
  let φ : (({k // k ≠ u} → LF.Momentum) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i, (c i : ℝ) * (if h : i = u then z.2 else (z.1 ⟨i, h⟩).1)
      map_add' := fun z w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split <;> simp [mul_add]
      map_smul' := fun s z => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split <;> simp <;> ring }
  have hx : φ (Pi.single ⟨j, hj⟩ (1, 0), 0) ≠ 0 := by
    have : φ (Pi.single ⟨j, hj⟩ (1, 0), 0) = c j := by
      change ∑ i, (c i : ℝ) * _ = _
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij
        by_cases h : i = u
        · simp [h]
        · simp [h, hij]
      · simp
    rw [this]; exact_mod_cast hcj
  have : (volume : Measure LF.Momentum).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure
  have : (volume : Measure ({k // k ≠ u} → LF.Momentum)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun _ : {k // k ≠ u} => (volume : Measure LF.Momentum)
  have : (volume : Measure (({k // k ≠ u} → LF.Momentum) × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ({k // k ≠ u} → LF.Momentum)).prod
      (volume : Measure ℝ)).IsAddHaarMeasure
  filter_upwards [ae_linearMap_ne volume φ hx (a - r)] with z hz h
  exact hz (by linarith [show φ z = ∑ i, (c i : ℝ) *
    (if h : i = u then z.2 else (z.1 ⟨i, h⟩).1) from rfl])

/-- **[R.15a.3.E.h2y13ba] Almost every outer point is off the support boundary**, if every target
leg depends on a loop other than the hard one, and the total left leg momentum either depends on such a
loop or is a multiple `n q` with `n q⁺ ≠ P⁺` (at N1: `−q`). -/
theorem ae_tgtPlusOK (k : Kin nf) (R : MomentumRouting Γ) (hk : k.pdf = none) (vT : Fin Γ.g.nV)
    (u : Fin Γ.g.loops)
    (hleg : ∀ h ∈ targetFactorEdges (Term.base k R) vT, ∃ j, j ≠ u ∧ R.loopCoeff h j ≠ 0)
    (c : Fin Γ.g.loops → ℤ) (n : ℤ)
    (hsum : ∀ p : Fin Γ.g.loops → ℝ, ((targetFactorEdges (Term.base k R) vT).map fun h =>
      if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then
        ∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus else 0).sum =
          ∑ j, (c j : ℝ) * p j + n * k.q.plus)
    (htot : (∃ j, j ≠ u ∧ c j ≠ 0) ∨ (c = 0 ∧ n * k.q.plus ≠ k.T.Pplus)) :
    ∀ᵐ z ∂((pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1).prod volume),
      TgtPlusOK k R vT fun j => (withHard u z.1 z.2 0 j).1 := by
  have hpin : (pinMeasure fun j : {j // j ≠ u} => pinPlus (Term.base k R) j.1) = volume :=
    pinMeasure_of_none _ fun j => by simp [pinPlus, Term.base, hk]
  rw [hpin, ← Measure.volume_eq_prod]
  have hw : ∀ (z : ({k // k ≠ u} → LF.Momentum) × ℝ) (i : Fin Γ.g.loops),
      (withHard u z.1 z.2 0 i).1 = if h : i = u then z.2 else (z.1 ⟨i, h⟩).1 := fun z i => by
    unfold withHard; split <;> rfl
  have h1 : ∀ᵐ z : ({k // k ≠ u} → LF.Momentum) × ℝ, ∀ h : Fin Γ.g.nH,
      h ∈ targetFactorEdges (Term.base k R) vT → ∀ a ∈ ({0, k.T.Pplus, -k.T.Pplus} : Finset ℝ),
        ∑ i, (R.loopCoeff h i : ℝ) * (if h : i = u then z.2 else (z.1 ⟨i, h⟩).1) +
          R.qCoeff h * k.q.plus ≠ a := by
    refine ae_all_iff.2 fun h => ?_
    by_cases hm : h ∈ targetFactorEdges (Term.base k R) vT
    · obtain ⟨j, hj, hcj⟩ := hleg h hm
      have := (Finset.eventually_all ({0, k.T.Pplus, -k.T.Pplus} : Finset ℝ)).2 fun a _ =>
        ae_withHard_plus_ne u (R.loopCoeff h) hj hcj (R.qCoeff h * k.q.plus) a
      filter_upwards [this] with z hz _ using hz
    · exact Eventually.of_forall fun z hm' => absurd hm' hm
  have h2 : ∀ᵐ z : ({k // k ≠ u} → LF.Momentum) × ℝ,
      ∑ i, (c i : ℝ) * (if h : i = u then z.2 else (z.1 ⟨i, h⟩).1) + n * k.q.plus ≠
        k.T.Pplus := by
    rcases htot with ⟨j, hj, hcj⟩ | ⟨hc, hn⟩
    · exact ae_withHard_plus_ne u c hj hcj _ _
    · exact Eventually.of_forall fun z => by simpa [hc] using hn
  filter_upwards [h1, h2] with z hz1 hz2
  refine ⟨fun h hm => ?_, ?_⟩
  · simp only [hw]
    refine ⟨hz1 h hm 0 (by simp), fun habs => ?_⟩
    rcases (abs_eq k.T.Pplus_pos.le).1 habs with h' | h'
    · exact hz1 h hm _ (by simp) h'
    · exact hz1 h hm _ (by simp) h'
  · rw [hsum]
    simpa only [hw] using hz2

end DISFact.CtGraphs
