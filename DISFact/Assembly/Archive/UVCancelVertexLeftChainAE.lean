import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftChainBeta
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiZero

/-!
# [R.15a.3.p3] The chain pair `T₁V` / `T_{0}(T_{0,3} b)` on `vertexLeft`: the a.e. wrapper

B62 "Step 5 (A), carry-over (5)", item 7: the analogue of `vertexLeft_hbar` for the chain pair
`t₁ ∈ T_{0,3} b`, `t₂ ∈ T_{0} t₁` of the remainder (the pair of [R.15a.3.p3.h5zz61]). The plus
components of lines `4`, `2` and the line-`5` denominator of `t₂` equal those of `t₁` at all
momenta ([R.15a.3.p3.h5zz68]), so the good-point condition is stated for `t₁` only. Off the branch
`p̂⁻ = q₇ q⁻ > 0` both inputs vanish (the hard-cut factor of `t₂` is that of `t₁`).

Note (B87 / PR #194): `vertexLeft_hbar_chain_ae` unfolds `GE.uvBarInputPlus` in the off-branch case.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open MeasureTheory Filter Topology

namespace DISFact

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz71] The `hbar` hypothesis for the chain pair, reduced to good points:**
for `t₁ ∈ T_{0,3} b` and `t₂ ∈ T_{0} t₁` (UV loop `1`), if the three-limit statement holds at
every pinned `bb` and gluon plus component `lp` where lines `4`, `2` of `t₁` have plus components
`≠ 0` with nonzero sum and the line-`5` denominator of `t₁` is nonzero at the frame momenta, then
it holds a.e. (the bad `lp` are `0` and `−q₇ q⁺` on the branch `q₇ q⁻ > 0`; off it both inputs
vanish). -/
theorem vertexLeft_hbar_chain_ae (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgood : ∀ bb lp, (∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (t₁.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
          (t₁.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        ∀ (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD t₁.factorTerm ⟨dir, vertexLeftFrameL f t₁ bb lp tt m, lsq, e⟩ 5 ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  have hk := vertexLeft_hardPlus_approx f hR h₁
  obtain ⟨i, hi⟩ := vertexLeft_hardCut_approx f hR hl h₁
  obtain ⟨hq2, hq4, hq7⟩ := vertexLeft_routing_qCoeff f hR
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have hg : (GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i = 7 := by
    have key : ∀ x ∈ GE.cutReps (Γ := CtGraphs.vertexLeft f), x = 7 := by
      rw [GE.vertexLeft_cutReps f]; simp
    exact key _ (List.get_mem _ _)
  by_cases hpos : 0 < (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus
  · have hq7ne : (b.route.qCoeff 7 : ℝ) ≠ 0 := by rcases hq7 with h | h <;> simp [h]
    have hqp : t₁.factorTerm.kin.q.plus ≠ 0 := by
      have hm : t₁.factorTerm.kin.q.minus ≠ 0 := fun h => by
        rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
      simp only [GE.Kin.q, GE.photonMom] at hm ⊢
      intro h0
      apply hm
      rw [mul_assoc, neg_eq_zero.mp h0, mul_zero, div_zero]
    have hperp : t₁.factorTerm.kin.q.perp = 0 := by simp [GE.Kin.q, GE.photonMom]
    refine ae_ae_of_ne_ne _ (fun _ => 0)
      (fun _ => -((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus)) _
      (fun bb lp ha hc => hgood bb lp ?_)
    intro tt m
    have hp1 : ((vertexLeftFrameL f t₁ bb lp tt m) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)).plus = lp := by
      unfold vertexLeftFrameL
      rw [GE.hardMap_fst_plus_of_ne _ _ _ _ _ hk (by simp [Fin.ext_iff])]
      simp [GE.withHard]
    have hp0 : ((vertexLeftFrameL f t₁ bb lp tt m) ⟨0, by simp [FGraph.loops]⟩).plus =
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus := by
      unfold vertexLeftFrameL
      rw [vertexLeft_hardMap_plus_zero_eq f b hc0 hc1 hl t₁ h₁ hk hi,
        vertexLeft_plusCoeff_seven f b hc0 hc1 hl t₁ h₁, hperp]
      simp
    have hdb : ∀ h ∈ ({2, 4} : Finset (Fin 12)), ∀ j k,
        (b.lsub h j k).plus = if j = k then 1 else 0 := fun h _ j k => by
      rw [hl h]; exact GE.MomSub.id_plus j k
    obtain ⟨e4, e24⟩ := vertexLeft_plus_two_four f b hc0 hc1 hdb t₁ h₁
      (vertexLeftFrameL f t₁ bb lp tt m)
    have hw4 : (t₁.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus = lp := by
      rw [e4, hp1, hq4]
      simp
    have hw24 : (t₁.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
        (t₁.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus =
        -((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus) := by
      rw [e24, hp0, hq2, hq4]
      simp
    have h5 : ∀ (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
        GE.sqD t₁.factorTerm ⟨dir, vertexLeftFrameL f t₁ bb lp tt m, lsq, e⟩ 5 ≠ 0 := by
      intro dir lsq e
      have hq5 := vertexLeft_routing_qCoeff_five f hR
      rw [vertexLeft_sqD_five f b hc0 hc1 (fun j k => by rw [hl 5]; exact GE.MomSub.id_plus j k)
        t₁ h₁ _ hperp]
      refine Complex.ofReal_ne_zero.mpr ?_
      dsimp only
      rw [hp0, hp1, hq5]
      have hlin : -((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus) - lp +
          (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus = -lp := by ring
      rw [hlin]
      exact mul_ne_zero two_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hpos.ne')
    refine ⟨by rw [hw4]; exact ha, fun h => hc ?_, by
      rw [hw24]; exact neg_ne_zero.mpr (mul_ne_zero hq7ne hqp), h5⟩
    linarith
  · have hz : ∀ (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ) (tt : ℝ),
        (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1) (-tt) ℓ m).2 = 0 := fun ℓ m tt =>
      GE.hardMap_snd_eq_zero t₁ hk hi (fun L => by
        rw [hg, vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁]; exact hpos) _ _ ℓ m
    have hk₂ : t₂.hardPlus = some ⟨0, by simp [FGraph.loops]⟩ := by
      rw [(vertexLeft_chain_fields f hb h₁ h₂).2.2.2.2.2.1]; exact hk
    have hi₂ : GE.hardCut t₂ ⟨0, by simp [FGraph.loops]⟩ = some i := by
      have hL : ∀ i, (fun h => if h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) then
          (hardSub b.route {0}).comp (t₁.lsub h) else t₁.lsub h)
            ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) =
          t₁.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) := fun i => by
        rw [GE.vertexLeft_cutReps_get f i]
        simp (config := {decide := true})
      rw [vertexLeft_chain_term f hb h₁ h₂, GE.hardCut_lsub_congr t₁ _ _ hL]
      exact hi
    have hz₂ : ∀ (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₂ → ℝ) (tt : ℝ),
        (GE.hardMap t₂ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1) (-tt) ℓ m).2 = 0 := fun ℓ m tt =>
      GE.hardMap_snd_eq_zero t₂ hk₂ hi₂ (fun L => by
        rw [hg, (vertexLeft_chain_five_seven f hb h₁ h₂ ⟨0, L, 0, false⟩ L).2.2,
          vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁]; exact hpos) _ _ ℓ m
    have z1 : ∀ ℓ ε, GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      exact GE.uvBarInput_eq_zero_of_hardMap_snd t₁ _ ℓ ε hz
    have z2 : ∀ ℓ ε, GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      exact GE.uvBarInput_eq_zero_of_hardMap_snd t₂ _ ℓ ε hz₂
    refine Filter.Eventually.of_forall fun bb => Filter.Eventually.of_forall fun lp =>
      ⟨0, 0, fun ε _ => ?_, fun ε _ => ?_, fun ε _ => ?_⟩ <;>
      simp only [z1, z2, Pi.zero_apply, sub_self, mul_zero] <;> exact tendsto_const_nhds

/-- **[R.15a.3.p3.h5zz71]** The chain-pair `hbar` reduction on the antiquark graph `vertexLeftQ true f`
(mirror of `vertexLeft_hbar_chain_ae`): good points are `p₄⁺ ≠ 0`, `p₆⁺ ≠ 0`, `p₆⁺ ≠ p₄⁺` and
`sqD 8 ≠ 0` for `t₁` (bad `lp`: `0` and `−q₇ q⁺` on the branch `q₇ q⁻ > 0`; off it both inputs vanish). -/
theorem antiVertexLeft_hbar_chain_ae (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgood : ∀ bb lp, (∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (t₁.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠
          (t₁.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ∧
        ∀ (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD t₁.factorTerm ⟨dir, vertexLeftQFrameL true f t₁ bb lp tt m, lsq, e⟩ 8 ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  have hk := vertexLeftQ_hardPlus_approx true f hR h₁
  obtain ⟨i, hi⟩ := vertexLeftQ_hardCut_approx true f hR hl h₁
  obtain ⟨hq2, hq4, hq7⟩ := vertexLeftQ_routing_qCoeff true f hR
  have hq6 : b.route.qCoeff 6 = 0 := by
    have p := b.route.pair_q 2
    change b.route.qCoeff 6 = -b.route.qCoeff 2 at p
    rw [p, hq2, neg_zero]
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  have hg : (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).get i = 7 := GE.vertexLeftQ_cutReps_get true f i
  by_cases hpos : 0 < (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus
  · have hq7ne : (b.route.qCoeff 7 : ℝ) ≠ 0 := by rcases hq7 with h | h <;> simp [h]
    have hqp : t₁.factorTerm.kin.q.plus ≠ 0 := by
      have hm : t₁.factorTerm.kin.q.minus ≠ 0 := fun h => by
        rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
      simp only [GE.Kin.q, GE.photonMom] at hm ⊢
      intro h0
      apply hm
      rw [mul_assoc, neg_eq_zero.mp h0, mul_zero, div_zero]
    have hperp : t₁.factorTerm.kin.q.perp = 0 := by simp [GE.Kin.q, GE.photonMom]
    refine ae_ae_of_ne_ne _ (fun _ => 0)
      (fun _ => -((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus)) _
      (fun bb lp ha hc => hgood bb lp ?_)
    intro tt m
    have hp1 : ((vertexLeftQFrameL true f t₁ bb lp tt m) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops)).plus = lp := by
      unfold vertexLeftQFrameL
      rw [GE.hardMap_fst_plus_of_ne _ _ _ _ _ hk (by simp [Fin.ext_iff])]
      simp [GE.withHard]
    have hp0 : ((vertexLeftQFrameL true f t₁ bb lp tt m) ⟨0, by simp [FGraph.loops]⟩).plus =
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus := by
      unfold vertexLeftQFrameL
      rw [vertexLeftQ_hardMap_plus_zero_eq true f b hc0 hc1 hl t₁ h₁ hk hi,
        vertexLeftQ_plusCoeff_seven true f b hc0 hc1 hl t₁ h₁, hperp]
      simp
    have hdb : ∀ h ∈ ({6, 4} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)), ∀ j k,
        (b.lsub h j k).plus = if j = k then 1 else 0 := fun h _ j k => by
      rw [hl h]; exact GE.MomSub.id_plus j k
    have hw' : (t₁.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus = lp ∧
        (t₁.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus -
          (t₁.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus =
          (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus := by
      obtain ⟨e4, e24⟩ := antiVertexLeft_plus_six_four f b hc0 hc1 hdb t₁ h₁
        (vertexLeftQFrameL true f t₁ bb lp tt m)
      rw [e24, e4, hp1, hp0, hq6, hq4]
      simp
    obtain ⟨hw4, hw24⟩ := hw'
    have h5 : ∀ (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
        GE.sqD t₁.factorTerm ⟨dir, vertexLeftQFrameL true f t₁ bb lp tt m, lsq, e⟩ 8 ≠ 0 := by
      intro dir lsq e
      have hq8 := antiVertexLeft_routing_qCoeff_eight f hR
      rw [antiVertexLeft_sqD_eight f b hc0 hc1 (fun j k => by rw [hl 8]; exact GE.MomSub.id_plus j k)
        t₁ h₁ _ hperp]
      refine Complex.ofReal_ne_zero.mpr ?_
      dsimp only
      rw [hp0, hp1, hq8]
      push_cast
      intro h0
      have h1 : lp * ((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus) = 0 := by
        linear_combination (-1 / 2 : ℝ) * h0
      exact mul_ne_zero ha hpos.ne' h1
    refine ⟨by rw [hw4]; exact ha, fun h => hc (by linarith), fun h => mul_ne_zero hq7ne hqp
      (by rw [← hw24, h, sub_self]), h5⟩
  · have hz : ∀ (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (m : GE.FreeLoop t₁ → ℝ) (tt : ℝ),
        (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1) (-tt) ℓ m).2 = 0 := fun ℓ m tt =>
      GE.hardMap_snd_eq_zero t₁ hk hi (fun L => by
        rw [hg, vertexLeftQ_propMom_seven true f b hc0 hl t₁ h₁]; exact hpos) _ _ ℓ m
    have hk₂ : t₂.hardPlus = some ⟨0, by simp [FGraph.loops]⟩ := by
      rw [(vertexLeftQ_chain_fields true f hb h₁ h₂).2.2.2.2.2.1]; exact hk
    obtain ⟨i₂, hi₂⟩ := vertexLeftQ_hardCut_chain true f hR hl hb h₁ h₂
    have hz₂ : ∀ (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (m : GE.FreeLoop t₂ → ℝ) (tt : ℝ),
        (GE.hardMap t₂ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1) (-tt) ℓ m).2 = 0 := fun ℓ m tt =>
      GE.hardMap_snd_eq_zero t₂ hk₂ hi₂ (fun L => by
        rw [GE.vertexLeftQ_cutReps_get true f i₂,
          (vertexLeftQ_chain_five_seven true f hb h₁ h₂ ⟨0, L, 0, false⟩ L).2.2,
          vertexLeftQ_propMom_seven true f b hc0 hl t₁ h₁]; exact hpos) _ _ ℓ m
    have z1 : ∀ ℓ ε, GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      exact GE.uvBarInput_eq_zero_of_hardMap_snd t₁ _ ℓ ε hz
    have z2 : ∀ ℓ ε, GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      exact GE.uvBarInput_eq_zero_of_hardMap_snd t₂ _ ℓ ε hz₂
    refine Filter.Eventually.of_forall fun bb => Filter.Eventually.of_forall fun lp =>
      ⟨0, 0, fun ε _ => ?_, fun ε _ => ?_, fun ε _ => ?_⟩ <;>
      simp only [z1, z2, Pi.zero_apply, sub_self, mul_zero] <;> exact tendsto_const_nhds

/-- **[R.15a.3.p3.h5zz71] `vertexLeft_hbar_chain_ae` over `Q`** (`a = false`: `vertexLeft_hbar_chain_ae`,
`a = true`: `antiVertexLeft_hbar_chain_ae`), good points `vertexLeftQPlusGood` and `sqD (cond a 8 5) ≠ 0`. -/
theorem vertexLeftQ_hbar_chain_ae (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (hgood : ∀ bb lp, (∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        vertexLeftQPlusGood a f t₁.factorTerm (vertexLeftQFrameL a f t₁ bb lp tt m) ∧
        ∀ (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD t₁.factorTerm ⟨dir, vertexLeftQFrameL a f t₁ bb lp tt m, lsq, e⟩ (cond a 8 5) ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  cases a
  · exact vertexLeft_hbar_chain_ae f hR hl hb h₁ h₂ fun bb lp H => hgood bb lp fun tt m => by
      obtain ⟨x, y, z, e⟩ := H tt m
      exact ⟨⟨x, y, z⟩, e⟩
  · exact antiVertexLeft_hbar_chain_ae f hR hl hb h₁ h₂ fun bb lp H => hgood bb lp fun tt m => by
      obtain ⟨x, y, z, e⟩ := H tt m
      exact ⟨⟨x, y, z⟩, e⟩

/-- **[R.15a.3.p3.h5zz72] Item (b), free slopes:** the chain term `t₂ ∈ T_{0} t₁` and
`t₁ ∈ T_{0,3} b` have the same free slope in loop `1` on lines `2`, `4` (`hardSub {0}` scales only
the inflow loops of `{0}`, and loop `1` is not one of them). -/
theorem vertexLeft_chain_freeSlope (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hb : b.pairProj = []) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₁).support) (h : Fin 12) (hh : h ∈ ({2, 4} : Finset (Fin 12))) :
    GE.freeSlope t₂ h ⟨1, by simp [FGraph.loops]⟩ = GE.freeSlope t₁ h ⟨1, by simp [FGraph.loops]⟩ := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have h31 := vertexLeft_loopCoeff_three_one f b.route hc0 hc1
  have hnot : (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ∉
      inflowLoops b.route {0} := by
    rw [CtGraphs.inflowLoops_vertexLeft_target]; simp [h31]
  have hl₁ : t₁.lsub h = b.lsub h := vertexLeft_approxTerm_lsub_two_four f b t₁ h₁ h hh
  have hh' : h ∈ ({2, 4, 6, 9} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl <;> simp
  have e : t₂.lsub h = (hardSub b.route {0}).comp (t₁.lsub h) := by
    rw [vertexLeft_chain_term f hb h₁ h₂]
    exact if_pos hh'
  have er : t₂.route = t₁.route := (vertexLeft_chain_fields f hb h₁ h₂).2.2.2.2.1
  have key : ∀ j, ((hardSub b.route {0}).comp (GE.MomSub.id (CtGraphs.vertexLeft f)) j
      ⟨1, by simp [FGraph.loops]⟩).minus =
      (GE.MomSub.id (CtGraphs.vertexLeft f) j ⟨1, by simp [FGraph.loops]⟩).minus := by
    intro j
    by_cases hj : j = ⟨1, by simp [FGraph.loops]⟩
    · subst hj
      simp [GE.MomSub.comp, hardSub, GE.MomSub.id, hnot, apply_ite GE.CompScale.minus]
    · simp [GE.MomSub.comp, hardSub, GE.MomSub.id, hj, apply_ite GE.CompScale.minus]
  unfold GE.freeSlope
  rw [e, er, hl₁, hl h]
  exact Finset.sum_congr rfl fun j _ => by rw [key j]

end DISFact
