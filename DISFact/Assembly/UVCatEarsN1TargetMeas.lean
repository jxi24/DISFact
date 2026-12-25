import DISFact.Assembly.UVCatEarsSplitR2Meas
import DISFact.Assembly.UVCatEarsCtFGHintMeas

/-!
# [R.15a.3.E.h2y13aw], [R.15a.3.E.h2y13bg]–[R.15a.3.E.h2y13bk] Target factor along the hard-loop shell (B67, N1c)

The hypothesis `hT` of [R.15a.3.E.h2y13au], in the variables `(ℓ⁻, ℓ_T)` of [GE.E30b] (B99 (A)): at a fixed
outer point the target factor of a base term without cut loops is a.e. strongly measurable in the
plus components and the transverse momentum of the hard loop. The support boundary is a null set of the
plus components. The version in `(ℓ⁺, ℓ_T)` is in `Archive/UVCatEarsN1TargetMeasPlus.lean`.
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

/-- **[R.15a.3.E.h2y13bg] Measurability of the target factor of a base term** along a family of loop
momenta with continuous components, if almost every point is off the support boundary
[R.15a.3.E.h2y13aw] (in `(ℓ⁻, ℓ_T)` the plus components are integrated, so the boundary is a null set of
the integration). -/
theorem aestronglyMeasurable_targetFactor_base_ae {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (k : Kin nf)
    (R : MomentumRouting Γ) (hT : k.T.CollinearScaling) (vT : Fin Γ.g.nV) (σ : Assign Γ)
    {L : X → FullLoop Γ} (hp : ∀ᵐ x ∂μ, TgtPlusOK k R vT fun j => (L x j).plus)
    (hLp : ∀ j, Continuous fun x => (L x j).plus) (hLm : ∀ j, Continuous fun x => (L x j).minus)
    (hLv : ∀ j, Continuous fun x => (L x j).perp) :
    AEStronglyMeasurable (fun x => targetFactor (Term.base k R) σ (L x) vT) μ := by
  have hv : ∀ h ℓ, (Term.base k R).vertexMom h ℓ = lineMomentum R k.q h ℓ := fun h ℓ => by
    change lineMomentum R k.q h ((MomSub.id Γ).apply ℓ) = _
    rw [MomSub.id_apply]
  have hplus : ∀ h x, (lineMomentum R k.q h (L x)).plus =
      ∑ j, (R.loopCoeff h j : ℝ) * (L x j).plus + R.qCoeff h * k.q.plus := fun h x => by
    simp [lineMomentum, lcAdd, zlin, lcZsmul]
  have hplusc : ∀ h, Continuous fun x => (lineMomentum R k.q h (L x)).plus := fun h => by
    simp only [lineMomentum, lcAdd, zlin, lcZsmul]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (hLp j)).add continuous_const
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
    · simpa only [G, hs, ite_true] using hplusc h
    · simpa [G, hs, lcNeg] using hplusc h
  have G2 : ∀ h, Continuous fun x => (G h x).minus := fun h => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simpa only [G, hs, ite_true] using hminus h
    · simpa [G, hs, lcNeg] using hminus h
  have G3 : ∀ h, Continuous fun x => (G h x).perp := fun h => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simpa only [G, hs, ite_true] using hperp h
    · simpa [G, hs, lcNeg] using hperp h
  have G4 : ∀ x, TgtPlusOK k R vT (fun j => (L x j).plus) →
      ∀ h ∈ targetFactorEdges (Term.base k R) vT, (G h x).plus ≠ 0 ∧ |(G h x).plus| ≠ k.T.Pplus := fun x hp h hh => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simpa only [G, hs, ite_true, hplus] using hp.1 h hh
    · have h1 := hp.1 h hh
      rw [← hplus h x] at h1
      have e : (G h x).plus = -(lineMomentum R k.q h (L x)).plus := by simp [G, hs, lcNeg]
      rw [e, abs_neg]
      exact ⟨neg_ne_zero.2 h1.1, h1.2⟩
  have G5 : ∀ h x, (if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then (G h x).plus else 0) =
      if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then
        ∑ j, (R.loopCoeff h j : ℝ) * (L x j).plus + R.qCoeff h * k.q.plus else 0 := fun h x => by
    by_cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
    · simp only [G, hs, ite_true, hplus]
    · simp [hs]
  unfold targetFactor targetFactorOn
  refine AEStronglyMeasurable.const_mul ?_ _
  simp only [hb, reduceCtorEq, ite_false, hv, hG]
  refine aestronglyMeasurable_amp_comp μ hT _ _ _ _ (fun j => G1 _) (fun j => G2 _)
    (fun j => G3 _) (hp.mono fun x hp => ⟨fun j => G4 x hp _ (List.get_mem _ _), ?_⟩)
  have h2 := hp.2
  rw [Finset.sum_filter]
  convert h2 using 1
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem, Fin.val_cast]
  exact G5 _ x

/-- **[R.15a.3.E.h2y13bh]** The hard map [GE.E15m6] of a base term without cut loops and `hardPlus` is the
plain assembly in `(ℓ⁻, ℓ_T)`: free plus components `m`. -/
theorem hardMapMinus_base_of_noCut (k : Kin nf) (R : MomentumRouting Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (hc : ∀ j, cutLoop (Term.base k R) j = false) (ℓ : LoopMomenta Γ)
    (m : FreeLoop (Term.base k R) → ℝ) :
    hardMapMinus (Term.base k R) dir lsq ℓ m =
      (fun j => ⟨m ⟨j, hc j⟩, (ℓ j).1, (ℓ j).2⟩, 1) := by
  rw [hardMapMinus_of_none _ rfl]
  refine congrArg (·, 1) (funext fun j => ?_)
  simp [assembleMinusD, hc j]

/-- **[R.15a.3.E.h2y13bi] The target factor along the hard shell in `(ℓ⁻, ℓ_T)`:** at every outer point
`(b, l⁻)` the target factor is a.e. strongly measurable along any continuous family of plus components
`m` that is a.e. off the support boundary and continuous hard transverse momenta. Replaces
[R.15a.3.E.h2y13az]. -/
theorem aestronglyMeasurable_targetFactor_withHardMinus {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (k : Kin nf)
    (R : MomentumRouting Γ) (hT : k.T.CollinearScaling) (vT : Fin Γ.g.nV) (σ : Assign Γ)
    (hc : ∀ j, cutLoop (Term.base k R) j = false) (u : Fin Γ.g.loops)
    (b : {j // j ≠ u} → LF.Momentum) (lm : ℝ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : X → ℝ) {m : X → FreeLoop (Term.base k R) → ℝ} (hm : Continuous m)
    (hp : ∀ᵐ x ∂μ, TgtPlusOK k R vT fun j => m x ⟨j, hc j⟩)
    {v : X → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) :
    AEStronglyMeasurable (fun x => targetFactor (Term.base k R) σ
      (hardMapMinus (Term.base k R) dir (lsq x) (withHard u b lm (v x)) (m x)).1 vT) μ := by
  simp only [hardMapMinus_base_of_noCut k R dir _ hc]
  refine aestronglyMeasurable_targetFactor_base_ae μ k R hT vT σ hp
    (fun j => (continuous_apply _).comp hm) (fun j => ?_) (fun j => ?_)
  · by_cases h : j = u
    · simpa [withHard, h] using continuous_const
    · simpa [withHard, h] using continuous_const
  · by_cases h : j = u
    · simpa [withHard, h] using hv
    · simpa [withHard, h] using continuous_const

/-- **[R.15a.3.E.h2y13bj]** A nonzero integer combination of the plus components avoids a given value for
almost every point. -/
theorem ae_plus_ne {n : ℕ} (c : Fin n → ℤ) (hc : c ≠ 0) (r a : ℝ) :
    ∀ᵐ p : Fin n → ℝ, ∑ i, (c i : ℝ) * p i + r ≠ a := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∑ i, (c i : ℝ) * p i
      map_add' := fun z w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s z => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
        exact Finset.sum_congr rfl fun i _ => by ring }
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  have hx : φ (Pi.single j 1) ≠ 0 := by
    have : φ (Pi.single j 1) = c j := by
      change ∑ i, (c i : ℝ) * (Pi.single j (1 : ℝ) : Fin n → ℝ) i = _
      simp [Pi.single_apply]
    rw [this]; exact_mod_cast hj
  filter_upwards [ae_linearMap_ne volume φ hx (a - r)] with z hz h
  exact hz (by linarith [show φ z = ∑ i, (c i : ℝ) * z i from rfl])

/-- **[R.15a.3.E.h2y13bk] Almost every choice of plus components is off the support boundary**, if every
target leg depends on a loop, and the total left leg momentum depends on a loop or is `n q` with
`n q⁺ ≠ P⁺`. Replaces [R.15a.3.E.h2y13ba]; the hard loop plays no role. -/
theorem ae_tgtPlusOK_plus (k : Kin nf) (R : MomentumRouting Γ) (vT : Fin Γ.g.nV)
    (hleg : ∀ h ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff h ≠ 0)
    (c : Fin Γ.g.loops → ℤ) (n : ℤ)
    (hsum : ∀ p : Fin Γ.g.loops → ℝ, ((targetFactorEdges (Term.base k R) vT).map fun h =>
      if Γ.side (Γ.g.vtx (Γ.g.pair h)) = true then
        ∑ j, (R.loopCoeff h j : ℝ) * p j + R.qCoeff h * k.q.plus else 0).sum =
          ∑ j, (c j : ℝ) * p j + n * k.q.plus)
    (htot : c ≠ 0 ∨ (c = 0 ∧ n * k.q.plus ≠ k.T.Pplus)) :
    ∀ᵐ p : Fin Γ.g.loops → ℝ, TgtPlusOK k R vT p := by
  have h1 : ∀ᵐ p : Fin Γ.g.loops → ℝ, ∀ h : Fin Γ.g.nH,
      h ∈ targetFactorEdges (Term.base k R) vT → ∀ a ∈ ({0, k.T.Pplus, -k.T.Pplus} : Finset ℝ),
        ∑ i, (R.loopCoeff h i : ℝ) * p i + R.qCoeff h * k.q.plus ≠ a := by
    refine ae_all_iff.2 fun h => ?_
    by_cases hm : h ∈ targetFactorEdges (Term.base k R) vT
    · have := (Finset.eventually_all ({0, k.T.Pplus, -k.T.Pplus} : Finset ℝ)).2 fun a _ =>
        ae_plus_ne (R.loopCoeff h) (hleg h hm) (R.qCoeff h * k.q.plus) a
      filter_upwards [this] with z hz _ using hz
    · exact Eventually.of_forall fun z hm' => absurd hm' hm
  have h2 : ∀ᵐ p : Fin Γ.g.loops → ℝ,
      ∑ i, (c i : ℝ) * p i + n * k.q.plus ≠ k.T.Pplus := by
    rcases htot with hc | ⟨hc, hn⟩
    · exact ae_plus_ne c hc _ _
    · exact Eventually.of_forall fun z => by simpa [hc] using hn
  filter_upwards [h1, h2] with z hz1 hz2
  refine ⟨fun h hm => ⟨hz1 h hm 0 (by simp), fun habs => ?_⟩, ?_⟩
  · rcases (abs_eq k.T.Pplus_pos.le).1 habs with h' | h'
    · exact hz1 h hm _ (by simp) h'
    · exact hz1 h hm _ (by simp) h'
  · rw [hsum]
    exact hz2

end DISFact.CtGraphs
