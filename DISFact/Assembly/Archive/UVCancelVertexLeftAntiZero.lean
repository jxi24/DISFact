import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftZeroQ

/-!
# [R.15a.3.p3] The `hbar` wrapper of h5k on the antiquark graph (B62, route (Q))

[R.15a.3.p3.h5zz52] on `vertexLeftQ true f`: the frame of [GE.E30a] over `Q` and the a.e.
reduction of `hbar` to good plus components, with the den lines `6`, `4` and the `D5` line `8`.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open MeasureTheory Filter Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5n]** Over `Q`: every cut line of `vertexLeftQ a f` (the line `4`–`2`) has
both ends outside `{0, 3}`. -/
theorem vertexLeftQ_cutReps_outside (a : Bool) (f : Fin th.nf) :
    ∀ h ∈ GE.cutReps (Γ := CtGraphs.vertexLeftQ a f),
      (CtGraphs.vertexLeftQ a f).g.vtx h ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair h) ∉
          ({0, 3} : Finset (Fin 5)) := by
  intro h hh
  rw [GE.vertexLeftQ_cutReps a f, List.mem_singleton] at hh
  subst hh
  simp (config := {decide := true})

/-- **[R.15a.3.p3.h5o]** Over `Q`: `T₁V` and `T₀T₁V` share the frame of [GE.E30a]
(`vertexLeft_uvBarPointPlus_frame` for `vertexLeftQ a f`). -/
theorem vertexLeftQ_uvBarPoint_frame (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support) (u : Fin (CtGraphs.vertexLeftQ a f).g.loops)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) :
    GE.uvBarPointPlus t₂ u ℓ ε lsq v η =
      ((2 * Real.pi : ℂ) ^ (4 * (CtGraphs.vertexLeftQ a f).g.loops))⁻¹ *
        (GE.cutJac t₁ (Function.update ℓ u ((ℓ u).1, v)) : ℂ) *
        LF.minusValue (GE.virtFree t₁) fun m : GE.FreeLoop t₁ → ℝ =>
          ((GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).2 : ℂ) *
            GE.preIntegrandD t₂ ⟨Pi.single u 1,
              (GE.hardMap t₁ (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m).1, lsq,
              true⟩ η (4 - 2 * ε) := by
  obtain ⟨r0, -, k0, -⟩ := approxTerm_support_fields {0} b t₀ h₀
  obtain ⟨r1, p1, k1, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  obtain ⟨r2, p2, k2, -⟩ := approxTerm_support_fields {0, 3} t₀ t₂ h₂
  have hsub := vertexLeftQ_nested_subs a f h₀ h₁ h₂
  refine uvBarPointPlus_eq_frame (by rw [k2, k1, k0]) (by rw [r2, r1, r0]) ?_
    (fun h hh => hsub.2 h (vertexLeftQ_cutReps_outside a f h hh).1
      (vertexLeftQ_cutReps_outside a f h hh).2)
    (by rw [approxTerm_support_leadingPower {0, 3} t₀ t₂ h₂,
      approxTerm_support_leadingPower {0, 3} b t₁ h₁]) u ℓ ε lsq v η
  rw [p2, p1]
  exact targetLoop_congr_route r0

/-- **[R.15a.3.p3.h5zz52] The `hbar` hypothesis of [R.15a.3.p3.h5k] on the antiquark graph**
`vertexLeftQ true f` (as `vertexLeft_hbar`; UV loop `1`): the good plus components are those where
lines `4`, `6` of `t₁`, `t₂` have `p₄⁺ ≠ 0`, `p₆⁺ ≠ 0`, `p₆⁺ ≠ p₄⁺` (the hypotheses of
`antiVertexLeft_hx_hinj`) and `sqD 8 ≠ 0`. Bad `lp`: `0` and `−q₇ q⁺`, as on `vertexLeft`. -/
theorem antiVertexLeft_hbar (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ true f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (hgood : ∀ bb lp, (∀ w, (w = t₁ ∨ w = t₂) → ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (w.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠
          (w.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ∧
        ∀ (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD w.factorTerm ⟨dir, vertexLeftQFrameL true f t₁ bb lp tt m, lsq, e⟩ 8 ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  obtain ⟨hq2, hq4, hq7⟩ := vertexLeftQ_routing_qCoeff true f hR
  have hq6 : b.route.qCoeff 6 = 0 := by
    have p := b.route.pair_q 2
    change b.route.qCoeff 6 = -b.route.qCoeff 2 at p
    rw [p, hq2, neg_zero]
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  obtain ⟨-, -, k1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  obtain ⟨-, -, k2, -⟩ := approxTerm_support_fields _ t₀ t₂ h₂
  obtain ⟨-, -, k0, -⟩ := approxTerm_support_fields _ b t₀ h₀
  have hqq : t₂.factorTerm.kin.q = t₁.factorTerm.kin.q := by
    show GE.Kin.q { t₂.kin with leadingPower := t₂.kin.leadingPower || t₂.leadingPower } =
      GE.Kin.q { t₁.kin with leadingPower := t₁.kin.leadingPower || t₁.leadingPower }
    rw [approxTerm_support_leadingPower _ t₀ t₂ h₂, approxTerm_support_leadingPower _ b t₁ h₁,
      k2, k0, k1]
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
    intro w hw tt m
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
    have hw' : (w.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus = lp ∧
        (w.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus -
          (w.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus =
          (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus := by
      rcases hw with hw | hw <;> rw [hw]
      · obtain ⟨e4, e24⟩ := antiVertexLeft_plus_six_four f b hc0 hc1 hdb t₁ h₁
          (vertexLeftQFrameL true f t₁ bb lp tt m)
        rw [e24, e4, hp1, hp0, hq6, hq4]
        simp
      · have hc0' : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r0]; exact hc0
        have hc1' : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r0]; exact hc1
        obtain ⟨e4, e24⟩ := antiVertexLeft_plus_six_four f t₀ hc0' hc1'
          (fun h hh j k => vertexLeftQ_lsub_plus_approx0 true f b hl t₀ h₀ h (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
            rcases hh with rfl | rfl <;> simp) j k) t₂ h₂
          (vertexLeftQFrameL true f t₁ bb lp tt m)
        rw [e24, e4, hp1, hp0, r0, hq6, hq4, hqq]
        simp
    obtain ⟨hw4, hw24⟩ := hw'
    have h5 : ∀ (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
        GE.sqD w.factorTerm ⟨dir, vertexLeftQFrameL true f t₁ bb lp tt m, lsq, e⟩ 8 ≠ 0 := by
      intro dir lsq e
      have hq8 := antiVertexLeft_routing_qCoeff_eight f hR
      have key : ∀ (t u : GE.Term (CtGraphs.vertexLeftQ true f)), t.route = b.route →
          t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 →
          t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 →
          (∀ j k, (t.lsub 8 j k).plus = if j = k then 1 else 0) →
          u ∈ (approxTerm {0, 3} t).support → u.factorTerm.kin.q = t₁.factorTerm.kin.q →
          GE.sqD u.factorTerm ⟨dir, vertexLeftQFrameL true f t₁ bb lp tt m, lsq, e⟩ 8 ≠ 0 := by
        intro t u hrt hct0 hct1 hd hut huq
        rw [antiVertexLeft_sqD_eight f t hct0 hct1 hd u hut _ (by rw [huq]; exact hperp)]
        refine Complex.ofReal_ne_zero.mpr ?_
        dsimp only
        rw [hp0, hp1, huq, hrt, hq8]
        push_cast
        intro h0
        have h1 : lp * ((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus) = 0 := by
          linear_combination (-1 / 2 : ℝ) * h0
        exact mul_ne_zero ha hpos.ne' h1
      have hc0' : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r0]; exact hc0
      have hc1' : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r0]; exact hc1
      rcases hw with hw | hw <;> rw [hw]
      · exact key b t₁ rfl hc0 hc1 (fun j k => by rw [hl 8]; exact GE.MomSub.id_plus j k) h₁ rfl
      · exact key t₀ t₂ r0 hc0' hc1' (antiVertexLeft_lsub_eight_plus_approx0 f b hl t₀ h₀) h₂ hqq
    refine ⟨by rw [hw4]; exact ha, fun h => hc (by linarith), fun h => mul_ne_zero hq7ne hqp
      (by rw [← hw24, h, sub_self]), h5⟩
  · have hz : ∀ (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f)) (m : GE.FreeLoop t₁ → ℝ) (tt : ℝ),
        (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1) (-tt) ℓ m).2 = 0 := fun ℓ m tt =>
      GE.hardMap_snd_eq_zero t₁ hk hi (fun L => by
        rw [hg, vertexLeftQ_propMom_seven true f b hc0 hl t₁ h₁]; exact hpos) _ _ ℓ m
    have z1 : ∀ ℓ ε, GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      exact GE.uvBarInput_eq_zero_of_hardMap_snd t₁ _ ℓ ε hz
    have z2 : ∀ ℓ ε, GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      refine GE.uvBarInput_eq_zero_of_uvBarPoint t₂ _ ℓ ε fun lsq v η => ?_
      have h0' : ∀ (ℓ' : LoopMomenta (CtGraphs.vertexLeftQ true f)) (m : GE.FreeLoop t₁ → ℝ),
          (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1) lsq ℓ' m).2 = 0 :=
        fun ℓ' m => by simpa using hz ℓ' m (-lsq)
      rw [vertexLeftQ_uvBarPoint_frame true f h₀ h₁ h₂]
      simp only [h0', Complex.ofReal_zero, zero_mul, LF.minusValue_zero, mul_zero]
    refine Filter.Eventually.of_forall fun bb => Filter.Eventually.of_forall fun lp =>
      ⟨0, 0, fun ε => ?_, fun ε => ?_, fun ε => ?_⟩ <;>
      simp only [z1, z2, Pi.zero_apply, sub_self, mul_zero] <;> exact tendsto_const_nhds

/-- **[R.15a.3.p3.h5zz52]** The good plus components of `hbar` on `vertexLeftQ a f` at momenta `L`:
`p₄⁺ ≠ 0` and, on `vertexLeft`, `p₂⁺ ≠ 0`, `p₂⁺ + p₄⁺ ≠ 0`; on the antiquark graph `p₆⁺ ≠ 0`,
`p₆⁺ ≠ p₄⁺` (the hypotheses of `vertexLeft_hx_hinj` resp. `antiVertexLeft_hx_hinj`). -/
def vertexLeftQPlusGood (a : Bool) (f : Fin th.nf) (w : GE.Term (CtGraphs.vertexLeftQ a f))
    (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) : Prop :=
  (w.propMom 4 L).plus ≠ 0 ∧
    cond a ((w.propMom 6 L).plus ≠ 0 ∧ (w.propMom 6 L).plus ≠ (w.propMom 4 L).plus)
      ((w.propMom 2 L).plus ≠ 0 ∧ (w.propMom 2 L).plus + (w.propMom 4 L).plus ≠ 0)

/-- **[R.15a.3.p3.h5zz52] `hbar` of [R.15a.3.p3.h5k] over `Q`** (`vertexLeft_hbar` at `a = false`,
`antiVertexLeft_hbar` at `a = true`): reduced to good plus components `vertexLeftQPlusGood` and
`sqD (cond a 8 5) ≠ 0`. -/
theorem vertexLeftQ_hbar (a : Bool) (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (hgood : ∀ bb lp, (∀ w, (w = t₁ ∨ w = t₂) → ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        vertexLeftQPlusGood a f w.factorTerm (vertexLeftQFrameL a f t₁ bb lp tt m) ∧
        ∀ (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD w.factorTerm ⟨dir, vertexLeftQFrameL a f t₁ bb lp tt m, lsq, e⟩ (cond a 8 5) ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  cases a
  · exact vertexLeft_hbar f hR hl h₀ h₁ h₂ hk hi fun bb lp H => hgood bb lp fun w hw tt m => by
      obtain ⟨x, y, z, e⟩ := H w hw tt m
      exact ⟨⟨x, y, z⟩, e⟩
  · exact antiVertexLeft_hbar f hR hl h₀ h₁ h₂ hk hi fun bb lp H => hgood bb lp fun w hw tt m => by
      obtain ⟨x, y, z, e⟩ := H w hw tt m
      exact ⟨⟨x, y, z⟩, e⟩

end DISFact
