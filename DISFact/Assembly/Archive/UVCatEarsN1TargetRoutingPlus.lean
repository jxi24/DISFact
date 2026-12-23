import DISFact.Assembly.UVCatEarsN1TargetRouting
import DISFact.Assembly.Archive.UVCatEarsN1TargetMeasPlus

/-!
# [R.15a.3.E.h2y13bb], [R.15a.3.E.h2y13bd]–[R.15a.3.E.h2y13bf] (archive) N1 support boundary in `(ℓ⁺, ℓ_T)`

Moved verbatim out of `DISFact.Assembly.UVCatEarsN1TargetRouting`: these only served [GE.E30b] in the old variables
`(ℓ⁺, ℓ_T)` (`hardMap`), replaced by B99 (A), 4-d side. Successors: [R.15a.3.E.h2y13bl]–[R.15a.3.E.h2y13bo].
-/


open MeasureTheory

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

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
    simp [cutLoop, solveLoops_of_noCut _ (cutReps_relabel_nil _ σV σH hcr)]
  have hv₀ : ∀ w, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind w = .target → w = σV 0 :=
    fun w hw => by
      have h := ((n1L_facts f g).1 (σV.symm w)).1 hw
      exact (σV.apply_symm_apply w).symm.trans (congrArg σV h)
  filter_upwards [n1L_ae_tgtPlusOK f g σV σH k hk R hP u hu0 hu2] with z hz
  intro dir lsq η m v hl hη hm hv
  exact aestronglyMeasurable_mcdCoeff_withHard μ k R hT hv₀ hc u z.1 z.2 hz dir hl hη hm hv N j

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
    simp [cutLoop, solveLoops_of_noCut _ (cutReps_relabel_nil _ σV σH hcr)]
  have hv₀ : ∀ w, ((catEarsVertexRightFG f g).relabel σV σH).g.kind w = .target → w = σV 0 :=
    fun w hw => by
      have h := ((n1R_facts f g).1 (σV.symm w)).1 hw
      exact (σV.apply_symm_apply w).symm.trans (congrArg σV h)
  filter_upwards [n1R_ae_tgtPlusOK f g σV σH k hk R hP u hu0 hu2] with z hz
  intro dir lsq η m v hl hη hm hv
  exact aestronglyMeasurable_mcdCoeff_withHard μ k R hT hv₀ hc u z.1 z.2 hz dir hl hη hm hv N j

end DISFact.CtGraphs
