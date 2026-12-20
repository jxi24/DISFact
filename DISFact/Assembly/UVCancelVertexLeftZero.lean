import DISFact.Assembly.UVCancelVertexLeftAE

/-!
# R.15a.3.p3 (k = 2): the `k̂⁺ = 0` branch and the `hbar` wrapper of h5k on `vertexLeft`

[R.15a.3.p3.h5zz52] At the hard-cut kinematics [GE.E14m] of `t₁ ∈ approxTerm {0, 3} b` the hard
cut line `7` has `p̂⁻ = q₇ q⁻`. If `p̂⁻ ≤ 0` the factor `θ(p̂⁻)` of [GE.E14m] kills both inputs
`uvBarInput t₁`, `uvBarInput t₂` of [GE.E30a] (this covers `x = 0`, where `q⁻ = 0` in Lean). If
`p̂⁻ > 0` then `q⁺ ≠ 0`, `k̂⁺ = q₇ q⁺ ≠ 0`, and the plus conditions of [R.15a.3.p3.h5zz50] fail only
at two values of the gluon loop's plus component. The wrapper reduces `hbar` of h5k (loop `1`)
to the pointwise statement at good plus components (the large-`tt` expansion, A6).
-/

namespace DISFact

open MeasureTheory Filter Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz52]** The plus coefficient [GE.E29a] does not see the factor kinematics. -/
theorem plusCoeff_factorTerm (t : Term Γ) (j : Fin Γ.g.loops) (h : Fin Γ.g.nH) :
    plusCoeff t.factorTerm j h = plusCoeff t j h := by
  simp only [plusCoeff, Term.propMom, lineMomentum, lcAdd, lcZsmul]
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  rfl

/-- **[R.15a.3.p3.h5zz52]** The factor `θ(p̂⁻)` of [GE.E14m]: if the hard cut line has
`p̂⁻ ≤ 0` at every momentum, the hard-cut factor vanishes. -/
theorem hardMap_snd_eq_zero (t : Term Γ) {k : Fin Γ.g.loops}
    {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k) (hi : hardCut t k = some i)
    (hm : ∀ L, ¬ 0 < (t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L).minus)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    (hardMap t dir lsq ℓ m).2 = 0 := by
  simp only [hardMap, hk, hi]
  rw [if_neg (hm _)]
  simp

/-- **[R.15a.3.p3.h5zz52]** A frame of [GE.E30a] whose hard-cut factor vanishes is `0`. -/
theorem frame_eq_zero_of_hardMap_snd (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ)
    (tt : ℝ) (c : ℂ) (G : (FreeLoop t → ℝ) → ℝ → ℂ)
    (h0 : ∀ m, (hardMap t (Pi.single u 1) (-tt) ℓ m).2 = 0) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => c * LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMap t (Pi.single u 1) (-tt) ℓ m).2 : ℂ) * G m η) = 0 := by
  simp only [h0, Complex.ofReal_zero, zero_mul, LF.minusValue_zero, mul_zero]
  exact tendsto_const_nhds.limUnder_eq

end GE

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz52] The routing of `vertexLeft`:** any `R` with `routing (vertexLeft f) = some R`
has the canonical `q` coefficients [GE.7m] and the chord coordinates `1`, `4`. -/
theorem vertexLeft_routing_eq (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some R) :
    R.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft f) (CtGraphs.vertexLeft f).regionUnion ∧
      R.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have hc := GE.vertexLeft_checks f _ (GE.vertexLeft_regionUnion_subset f)
  have hex : ∃ R' : GE.MomentumRouting (CtGraphs.vertexLeft f),
      GE.routing (CtGraphs.vertexLeft f) = some R' ∧
      R'.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft f) (CtGraphs.vertexLeft f).regionUnion := by
    refine ⟨⟨GE.Canon.loopCoeff (GE.vertexLeft_hlen f),
      GE.Canon.qCoeff (CtGraphs.vertexLeft f).regionUnion, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      GE.Canon.coord (GE.vertexLeft_hlen f), hc.2.2.2.2⟩,
      GE.routing_eq_of_canonical (GE.vertexLeft_hasCutWilson f) ?_, ?_⟩
    · unfold GE.canonicalRoutingAvoiding
      rw [dite_eq_left (GE.vertexLeft_hlen f), dite_eq_left hc]
    · dsimp only
  obtain ⟨R', hR', hq⟩ := hex
  obtain ⟨R'', hR'', -, c0, c1⟩ := GE.vertexLeft_routing f
  have e1 : R = R' := Option.some.inj (hR.symm.trans hR')
  have e2 : R = R'' := Option.some.inj (hR.symm.trans hR'')
  subst e1
  subst e2
  exact ⟨hq, c0, c1⟩

/-- **[R.15a.3.p3.h5zz52] `q` on lines `2`, `4`, `7`** of the routing of `vertexLeft` (`q` runs
`1`–`4`–`2`): `q₂ = q₄ = 0`, `q₇ = ±1`. -/
theorem vertexLeft_routing_qCoeff (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some R) :
    R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ (R.qCoeff 7 = 1 ∨ R.qCoeff 7 = -1) := by
  have e : R.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft (0 : Fin 1)) ∅ := by
    rw [(vertexLeft_routing_eq f hR).1, GE.vertexLeft_qCoeff f,
      GE.vertexLeft0_qCoeff_sub _ (GE.vertexLeft_regionUnion_subset f)]
  have v : GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft (0 : Fin 1)) ∅ 2 = 0 ∧
      GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft (0 : Fin 1)) ∅ 4 = 0 ∧
      (GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft (0 : Fin 1)) ∅ 7 = 1 ∨
        GE.Canon.qCoeff (Γ := CtGraphs.vertexLeft (0 : Fin 1)) ∅ 7 = -1) := by
    decide +kernel
  rw [e]
  exact v

/-- **[R.15a.3.p3.h5zz52]** The hard cut line's loop-`0` plus coefficient on `t₁`: `α = −1`. -/
theorem vertexLeft_plusCoeff_seven (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    GE.plusCoeff t₁ ⟨0, by simp [FGraph.loops]⟩ 7 = -1 := by
  rw [← GE.plusCoeff_factorTerm]
  simp only [GE.plusCoeff, vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁]
  simp

/-- **[R.15a.3.p3.h5zz52] `k̂⁺` explicitly:** at the hard-cut kinematics [GE.E14m] of `t₁`,
`k̂⁺ = (‖q₇ q_T‖²/(2 q₇ q⁻) − q₇ q⁺)/α` (line `7` has `ltCoeff = 0`). -/
theorem vertexLeft_hardMap_plus_zero_eq (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ) :
    ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨0, by simp [FGraph.loops]⟩).plus =
      (‖(b.route.qCoeff 7 : ℝ) • t₁.factorTerm.kin.q.perp‖ ^ 2 /
          (2 * ((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus)) -
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus) /
        GE.plusCoeff t₁ ⟨0, by simp [FGraph.loops]⟩ 7 := by
  have hg : (GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i = 7 := by
    have key : ∀ x ∈ GE.cutReps (Γ := CtGraphs.vertexLeft f), x = 7 := by
      rw [GE.vertexLeft_cutReps f]; simp
    exact key _ (List.get_mem _ _)
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    have hout : (CtGraphs.vertexLeft f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair 7) ∉
          ({0, 3} : Finset (Fin 5)) := by
      simp (config := {decide := true})
    rw [approxTerm_support_lsub _ b t₁ h₁]
    simp only [momProj]
    rw [if_pos hout, hl 7]
  have hlt : ∀ d, GE.ltCoeff t₁ d 7 = 0 := by
    intro d
    have hcomp : (hardSub b.route {0, 3}).comp (GE.MomSub.id _) = hardSub b.route {0, 3} := by
      funext j k
      simp [GE.MomSub.comp, GE.MomSub.id, apply_ite GE.CompScale.plus,
        apply_ite GE.CompScale.minus, apply_ite GE.CompScale.perp]
    rw [GE.ltCoeff_of_hardSub t₁ d 7 b.route {0, 3} (by rw [hl7, hcomp])]
    simp [vertexLeft_mem_inflowLoops f b.route hc0 hc1]
  have hp := vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁
  simp only [GE.hardMap, hk, hi, hg, hlt, hp, Function.update_self, Complex.zero_re, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero, neg_zero, zero_add]

/-- **[R.15a.3.p3.h5zz52] Momenta of the frame** of [GE.E30a] for `t₁` on `vertexLeft` at the
pinned blob momenta `bb`, gluon plus component `lp`, `l_reg² = −tt` and free minus components `m`
(UV direction: loop `1`). -/
noncomputable def vertexLeftFrameL (f : Fin th.nf) (t₁ : GE.Term (CtGraphs.vertexLeft f))
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} →
      LF.Momentum) (lp tt : ℝ) (m : GE.FreeLoop t₁ → ℝ) : GE.FullLoop (CtGraphs.vertexLeft f) :=
  (GE.hardMap t₁ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) (-tt)
    (Function.update (GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0) ⟨1, by simp [FGraph.loops]⟩
      ((GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0 ⟨1, by simp [FGraph.loops]⟩).1, 0)) m).1

/-- **[R.15a.3.p3.h5zz52] The `hbar` hypothesis of [R.15a.3.p3.h5k] on `vertexLeft`** (UV loop `1`,
the gluon), reduced to good plus components: if the three-limit statement holds at every pinned
`bb` and gluon plus component `lp` where lines `4`, `2` of `t₁`, `t₂` have plus components
`≠ 0` with nonzero sum at the frame momenta (the hypotheses of [R.15a.3.p3.h5zz50]), then it
holds a.e. Off the branch `p̂⁻ = q₇ q⁻ > 0` both inputs vanish (`L = A = 0`); on it the bad `lp`
are `0` and `−q₇ q⁺` (`k̂⁺ = q₇ q⁺ ≠ 0`). -/
theorem vertexLeft_hbar (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (hgood : ∀ bb lp, (∀ w, (w = t₁ ∨ w = t₂) → ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0 ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
          (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus ≠ 0) →
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInput t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0)) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
        (∀ ε, Tendsto (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε, Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s -
          GE.uvBarInput t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  obtain ⟨hq2, hq4, hq7⟩ := vertexLeft_routing_qCoeff f hR
  obtain ⟨-, hc0, hc1⟩ := vertexLeft_routing_eq f hR
  have r0 := (approxTerm_support_fields _ b t₀ h₀).1
  obtain ⟨-, -, k1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  obtain ⟨-, -, k2, -⟩ := approxTerm_support_fields _ t₀ t₂ h₂
  obtain ⟨-, -, k0, -⟩ := approxTerm_support_fields _ b t₀ h₀
  have hqq : t₂.factorTerm.kin.q = t₁.factorTerm.kin.q := by
    show GE.Kin.q { t₂.kin with leadingPower := t₂.kin.leadingPower || t₂.leadingPower } =
      GE.Kin.q { t₁.kin with leadingPower := t₁.kin.leadingPower || t₁.leadingPower }
    rw [approxTerm_support_leadingPower _ t₀ t₂ h₂, approxTerm_support_leadingPower _ b t₁ h₁,
      k2, k0, k1]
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
    intro w hw tt m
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
    have hw' : (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus = lp ∧
        (w.factorTerm.propMom 2 (vertexLeftFrameL f t₁ bb lp tt m)).plus +
          (w.factorTerm.propMom 4 (vertexLeftFrameL f t₁ bb lp tt m)).plus =
          -((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus) := by
      rcases hw with hw | hw <;> rw [hw]
      · obtain ⟨e4, e24⟩ := vertexLeft_plus_two_four f b hc0 hc1 hdb t₁ h₁
          (vertexLeftFrameL f t₁ bb lp tt m)
        rw [e24, e4, hp1, hp0, hq2, hq4]
        simp
      · have hc0' : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r0]; exact hc0
        have hc1' : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r0]; exact hc1
        obtain ⟨e4, e24⟩ := vertexLeft_plus_two_four f t₀ hc0' hc1'
          (fun h hh j k => vertexLeft_lsub_plus_approx0 f b hl t₀ h₀ h hh j k) t₂ h₂
          (vertexLeftFrameL f t₁ bb lp tt m)
        rw [e24, e4, hp1, hp0, r0, hq2, hq4, hqq]
        simp
    obtain ⟨hw4, hw24⟩ := hw'
    refine ⟨by rw [hw4]; exact ha, fun h => hc ?_, by
      rw [hw24]; exact neg_ne_zero.mpr (mul_ne_zero hq7ne hqp)⟩
    linarith
  · have hz : ∀ (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (m : GE.FreeLoop t₁ → ℝ) (tt : ℝ),
        (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) 1) (-tt) ℓ m).2 = 0 := fun ℓ m tt =>
      GE.hardMap_snd_eq_zero t₁ hk hi (fun L => by
        rw [hg, vertexLeft_propMom_seven f b hc0 hc1 hl t₁ h₁]; exact hpos) _ _ ℓ m
    have z1 : ∀ ℓ ε, GE.uvBarInput t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      funext s
      unfold GE.uvBarInput
      exact GE.frame_eq_zero_of_hardMap_snd t₁ _ _ s _ _ (fun m => hz _ m s)
    have z2 : ∀ ℓ ε, GE.uvBarInput t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ℓ ε = 0 := fun ℓ ε => by
      funext s
      rw [vertexLeft_uvBarInput_frame f h₀ h₁ h₂]
      exact GE.frame_eq_zero_of_hardMap_snd t₁ _ _ s _ _ (fun m => hz _ m s)
    refine Filter.Eventually.of_forall fun bb => Filter.Eventually.of_forall fun lp =>
      ⟨0, 0, fun ε => ?_, fun ε => ?_, fun ε => ?_⟩ <;>
      simp only [z1, z2, Pi.zero_apply, sub_self, mul_zero] <;> exact tendsto_const_nhds

/-- **[R.15a.3.p3.h5zz52] The UV loop of `vertexLeft` is the gluon loop:** every entry of
[GE.19a] `uvSubsOf R` for the routing of `vertexLeft` has loop `1` (loop `0` runs through the
target line `0`–`2`, [R.15a.3.p3.h4i]). So h5k is needed only for `u = 1`. -/
theorem vertexLeft_uvSubsOf_loop (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeft f)}
    (hR : GE.routing (CtGraphs.vertexLeft f) = some R) {e : GE.UVSub (CtGraphs.vertexLeft f)}
    (he : e ∈ GE.uvSubsOf R) : e.loop = ⟨1, by simp [FGraph.loops]⟩ := by
  obtain ⟨-, hc0, -⟩ := vertexLeft_routing_eq f hR
  by_contra hne
  have hlt : e.loop.val < 2 := by simpa [FGraph.loops] using e.loop.isLt
  have h0 : e.loop = ⟨0, by simp [FGraph.loops]⟩ := by
    rw [Fin.ext_iff] at hne ⊢
    simp only at hne ⊢
    omega
  have hcoef : R.loopCoeff 1 e.loop ≠ 0 := by
    rw [h0, ← hc0, R.coord_loop]
    simp
  have ht := GE.uvSubsOf_loop_ne_target (GE.vertexLeft_isDIS f).1.wf R he hcoef
  simp (config := {decide := true}) at ht

end DISFact
