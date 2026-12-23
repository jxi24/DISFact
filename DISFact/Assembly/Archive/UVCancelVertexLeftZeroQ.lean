import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftAntiAE
import DISFact.Assembly.Archive.UVCancelVertexLeftZero

/-!
# [R.15a.3.p3] The `k̂⁺ = 0` branch over `Q` and line `8` of the antiquark graph (B62, route (Q))

[R.15a.3.p3.h5zz52] and [R.15a.3.p3.h5zz54] on `vertexLeftQ a f`: the routing data, the hard cut line
`7` and the frame momenta do not depend on `a`; on the antiquark graph the `D5` line is `8` (the
pair of `5`): `p₈ = (L₀⁺ + L₁⁺ + q₈ q⁺, q₈ q⁻, q₈ q_T)` with `q₈ = −q₇`.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open MeasureTheory Filter Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz52]** Over `Q`: The routing of `vertexLeft`:** any `R` with `routing (vertexLeft f) = some R`
has the canonical `q` coefficients [GE.7m] and the chord coordinates `1`, `4`. -/
theorem vertexLeftQ_routing_eq (a : Bool) (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some R) :
    R.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a f) (CtGraphs.vertexLeftQ a f).regionUnion ∧
      R.coord ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by
  have hc := GE.vertexLeftQ_checks a f _ (GE.vertexLeftQ_regionUnion_subset a f)
  have hex : ∃ R' : GE.MomentumRouting (CtGraphs.vertexLeftQ a f),
      GE.routing (CtGraphs.vertexLeftQ a f) = some R' ∧
      R'.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a f) (CtGraphs.vertexLeftQ a f).regionUnion := by
    refine ⟨⟨GE.Canon.loopCoeff (GE.vertexLeftQ_hlen a f),
      GE.Canon.qCoeff (CtGraphs.vertexLeftQ a f).regionUnion, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      GE.Canon.coord (GE.vertexLeftQ_hlen a f), hc.2.2.2.2⟩,
      GE.routing_eq_of_canonical (GE.vertexLeftQ_hasCutWilson a f) ?_, ?_⟩
    · unfold GE.canonicalRoutingAvoiding
      rw [dite_eq_left (GE.vertexLeftQ_hlen a f), dite_eq_left hc]
    · dsimp only
  obtain ⟨R', hR', hq⟩ := hex
  obtain ⟨R'', hR'', -, c0, c1⟩ := GE.vertexLeftQ_routing a f
  have e1 : R = R' := Option.some.inj (hR.symm.trans hR')
  have e2 : R = R'' := Option.some.inj (hR.symm.trans hR'')
  subst e1
  subst e2
  exact ⟨hq, c0, c1⟩

/-- **[R.15a.3.p3.h5zz52]** Over `Q`: `q` on lines `2`, `4`, `7`** of the routing of `vertexLeft` (`q` runs
`1`–`4`–`2`): `q₂ = q₄ = 0`, `q₇ = ±1`. -/
theorem vertexLeftQ_routing_qCoeff (a : Bool) (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some R) :
    R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ (R.qCoeff 7 = 1 ∨ R.qCoeff 7 = -1) := by
  have e : R.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a (0 : Fin 1)) ∅ := by
    rw [(vertexLeftQ_routing_eq a f hR).1, GE.vertexLeftQ_qCoeff a f,
      GE.vertexLeftQ0_qCoeff_sub a _ (GE.vertexLeftQ_regionUnion_subset a f)]
  have v : GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a (0 : Fin 1)) ∅ 2 = 0 ∧
      GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a (0 : Fin 1)) ∅ 4 = 0 ∧
      (GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a (0 : Fin 1)) ∅ 7 = 1 ∨
        GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ a (0 : Fin 1)) ∅ 7 = -1) := by
    cases a <;> decide +kernel
  rw [e]
  exact v

/-- **[R.15a.3.p3.h5zz52]** Over `Q`: The hard cut line's loop-`0` plus coefficient on `t₁`: `α = −1`. -/
theorem vertexLeftQ_plusCoeff_seven (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeftQ a f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    GE.plusCoeff t₁ ⟨0, by simp [FGraph.loops]⟩ 7 = -1 := by
  rw [← GE.plusCoeff_factorTerm]
  simp only [GE.plusCoeff, vertexLeftQ_propMom_seven a f b hc0 hl t₁ h₁]
  simp

/-- **[R.15a.3.p3.h5zz52]** Over `Q`: `k̂⁺` explicitly:** at the hard-cut kinematics [GE.E14m] of `t₁`,
`k̂⁺ = (‖q₇ q_T‖²/(2 q₇ q⁻) − q₇ q⁺)/α` (line `7` has `ltCoeff = 0`). -/
theorem vertexLeftQ_hardMap_plus_zero_eq (a : Bool) (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ a f))
    (hc0 : b.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : b.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₁ : GE.Term (CtGraphs.vertexLeftQ a f))
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (hk : t₁.hardPlus = some ⟨0, by simp [FGraph.loops]⟩)
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).length}
    (hi : GE.hardCut t₁ ⟨0, by simp [FGraph.loops]⟩ = some i)
    (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ a f)) (m : GE.FreeLoop t₁ → ℝ) :
    ((GE.hardMap t₁ dir lsq ℓ m).1 ⟨0, by simp [FGraph.loops]⟩).plus =
      (‖(b.route.qCoeff 7 : ℝ) • t₁.factorTerm.kin.q.perp‖ ^ 2 /
          (2 * ((b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.minus)) -
        (b.route.qCoeff 7 : ℝ) * t₁.factorTerm.kin.q.plus) /
        GE.plusCoeff t₁ ⟨0, by simp [FGraph.loops]⟩ 7 := by
  have hg : (GE.cutReps (Γ := CtGraphs.vertexLeftQ a f)).get i = 7 := by
    have key : ∀ x ∈ GE.cutReps (Γ := CtGraphs.vertexLeftQ a f), x = 7 := by
      rw [GE.vertexLeftQ_cutReps a f]; simp
    exact key _ (List.get_mem _ _)
  have hl7 : t₁.lsub 7 = (hardSub b.route {0, 3}).comp (GE.MomSub.id _) := by
    have hout : (CtGraphs.vertexLeftQ a f).g.vtx 7 ∉ ({0, 3} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeftQ a f).g.vtx ((CtGraphs.vertexLeftQ a f).g.pair 7) ∉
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
    simp [CtGraphs.inflowLoops_vertexLeftQ_targetVertex a f b.route]
  have hp := vertexLeftQ_propMom_seven a f b hc0 hl t₁ h₁
  simp only [GE.hardMap, hk, hi, hg, hlt, hp, Function.update_self, Complex.zero_re, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero, neg_zero, zero_add]

/-- **[R.15a.3.p3.h5zz52]** Over `Q`: Momenta of the frame** of [GE.E30a] for `t₁` on `vertexLeft` at the
pinned blob momenta `bb`, gluon plus component `lp`, `l_reg² = −tt` and free minus components `m`
(UV direction: loop `1`). -/
noncomputable def vertexLeftQFrameL (a : Bool) (f : Fin th.nf) (t₁ : GE.Term (CtGraphs.vertexLeftQ a f))
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops)} →
      LF.Momentum) (lp tt : ℝ) (m : GE.FreeLoop t₁ → ℝ) : GE.FullLoop (CtGraphs.vertexLeftQ a f) :=
  (GE.hardMap t₁ (Pi.single ⟨1, by simp [FGraph.loops]⟩ 1) (-tt)
    (Function.update (GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0) ⟨1, by simp [FGraph.loops]⟩
      ((GE.withHard ⟨1, by simp [FGraph.loops]⟩ bb lp 0 ⟨1, by simp [FGraph.loops]⟩).1, 0)) m).1


/-! ### Line `8` of the antiquark graph (the pair of `5`, the anti `D5` line) -/

/-- **[R.15a.3.p3.h5zz54]** Antiquark graph: half-edge `8` (`4 → 1`) carries `ℓ₀ + ℓ₁`
(`vertexLeft_loopCoeff_five` on the transported routing, `loopCoeff 8 = −loopCoeff 5`). -/
theorem antiVertexLeft_loopCoeff_eight (f : Fin th.nf) (R : GE.MomentumRouting (CtGraphs.vertexLeftQ true f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : R.coord ⟨1, by simp [FGraph.loops]⟩ = 4) :
    R.loopCoeff 8 ⟨0, by simp [FGraph.loops]⟩ = 1 ∧ R.loopCoeff 8 ⟨1, by simp [FGraph.loops]⟩ = 1 := by
  obtain ⟨c0, c1⟩ := vertexLeft_loopCoeff_five f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ R) hc0 hc1
  have p0 := congrFun (R.pair_loop 5) ⟨0, by simp [FGraph.loops]⟩
  have p1 := congrFun (R.pair_loop 5) ⟨1, by simp [FGraph.loops]⟩
  change R.loopCoeff 8 _ = -R.loopCoeff 5 _ at p0 p1
  exact ⟨by rw [p0, neg_eq_iff_eq_neg]; exact c0, by rw [p1, neg_eq_iff_eq_neg]; exact c1⟩

/-- **[R.15a.3.p3.h5zz54]** Antiquark graph: `q₈ = −q₇` in the routing (`q₅ = q₇`, `8` the pair
of `5`). -/
theorem antiVertexLeft_routing_qCoeff_eight (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some R) : R.qCoeff 8 = -R.qCoeff 7 := by
  have e : R.qCoeff = GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ true (0 : Fin 1)) ∅ := by
    rw [(vertexLeftQ_routing_eq true f hR).1, GE.vertexLeftQ_qCoeff true f,
      GE.vertexLeftQ0_qCoeff_sub true _ (GE.vertexLeftQ_regionUnion_subset true f)]
  have v : GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ true (0 : Fin 1)) ∅ 8 =
      -GE.Canon.qCoeff (Γ := CtGraphs.vertexLeftQ true (0 : Fin 1)) ∅ 7 := by
    decide +kernel
  rw [e]
  exact v

/-- **[R.15a.3.p3.h5zz54]** Antiquark graph: on `u ∈ approxTerm {0, 3} t` line `8`'s substitution
is `(1, 0, 0)` on the diagonal, if `t`'s has identity plus scales. -/
theorem antiVertexLeft_approxTerm_lsub_eight (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hd : ∀ j k, (t.lsub 8 j k).plus = if j = k then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeftQ true f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (j k : Fin (CtGraphs.vertexLeftQ true f).g.loops) :
    (u.lsub 8 j k).plus = (if j = k then 1 else 0) ∧ (u.lsub 8 j k).minus = 0 ∧
      (u.lsub 8 j k).perp = 0 := by
  rw [approxTerm_support_lsub _ t u hu]
  have hin : j ∈ inflowLoops t.route {0, 3} := by
    rw [CtGraphs.inflowLoops_vertexLeftQ_targetVertex true f t.route]; exact Finset.mem_univ j
  have hout : (CtGraphs.vertexLeftQ true f).g.vtx 8 ∉ ({0, 3} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ true f).g.vtx ((CtGraphs.vertexLeftQ true f).g.pair 8) ∉ ({0, 3} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  simp only [momProj]
  rw [if_pos hout]
  simp only [GE.MomSub.comp]
  have hz : ∀ m, m ≠ j → hardSub t.route {0, 3} j m = ⟨0, 0, 0⟩ := fun m hm => by
    simp [hardSub, Ne.symm hm]
  have hj : hardSub t.route {0, 3} j j = GE.CompScale.collinear := by simp [hardSub, hin]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Finset.sum_eq_single j (fun m _ hm => by rw [hz m hm]; simp) (by simp), hj] <;>
    simp [GE.CompScale.collinear, hd]

/-- **[R.15a.3.p3.h5zz54]** Antiquark graph: `p₈ = (L₀⁺ + L₁⁺ + q₈ q⁺, q₈ q⁻, q₈ q_T)` on
`u ∈ approxTerm {0, 3} t`. -/
theorem antiVertexLeft_propMom_eight (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hd : ∀ j k, (t.lsub 8 j k).plus = if j = k then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeftQ true f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (L : GE.FullLoop (CtGraphs.vertexLeftQ true f)) :
    u.factorTerm.propMom 8 L =
      ⟨(L ⟨0, by simp [FGraph.loops]⟩).plus + (L ⟨1, by simp [FGraph.loops]⟩).plus + (t.route.qCoeff 8 : ℝ) * u.factorTerm.kin.q.plus,
        (t.route.qCoeff 8 : ℝ) * u.factorTerm.kin.q.minus,
        (t.route.qCoeff 8 : ℝ) • u.factorTerm.kin.q.perp⟩ := by
  have hr := (approxTerm_support_fields _ t u hu).1
  have he := antiVertexLeft_approxTerm_lsub_eight f t hd u hu
  have ha : ∀ j, (u.lsub 8).apply L j = ⟨(L j).plus, 0, 0⟩ := fun j => by
    simp only [GE.MomSub.apply, GE.CompScale.apply, (he _ _).1, (he _ _).2.1, (he _ _).2.2,
      ite_mul, one_mul, zero_mul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const_zero]
  obtain ⟨c0, c1⟩ := antiVertexLeft_loopCoeff_eight f t.route hc0 hc1
  change GE.lineMomentum u.route u.factorTerm.kin.q 8 ((u.lsub 8).apply L) = _
  rw [hr]
  simp only [GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, ha, mul_zero, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [vertexLeftQ_sum_loops true f, c0, c1]
  push_cast
  ring_nf

/-- **[R.15a.3.p3.h5zz54]** Antiquark graph: for `t₀ ∈ approxTerm {0} b` (`b` with identity
substitutions), line `8` has identity plus scales. -/
theorem antiVertexLeft_lsub_eight_plus_approx0 (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeftQ true f))
    (hl : ∀ h, b.lsub h = GE.MomSub.id _) (t₀ : GE.Term (CtGraphs.vertexLeftQ true f))
    (h₀ : t₀ ∈ (approxTerm {0} b).support) (j k : Fin (CtGraphs.vertexLeftQ true f).g.loops) :
    (t₀.lsub 8 j k).plus = if j = k then 1 else 0 := by
  have hout : (CtGraphs.vertexLeftQ true f).g.vtx 8 ∉ ({0} : Finset (Fin 5)) ∧
      (CtGraphs.vertexLeftQ true f).g.vtx ((CtGraphs.vertexLeftQ true f).g.pair 8) ∉ ({0} : Finset (Fin 5)) := by
    simp (config := {decide := true})
  rw [approxTerm_support_lsub _ b t₀ h₀]
  simp only [momProj]
  rw [if_pos hout, hl 8]
  exact hardSub_comp_id_plus _ _ j k

/-- **[R.15a.3.p3.h5zz54]** Antiquark graph: `sqD 8 = 2 p₈⁺ p₈⁻` with `p₈` of
`antiVertexLeft_propMom_eight` (`ltCoeff 8 = 0`, `q_T = 0`). -/
theorem antiVertexLeft_sqD_eight (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hc0 : t.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1) (hc1 : t.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (hd : ∀ j k, (t.lsub 8 j k).plus = if j = k then 1 else 0)
    (u : GE.Term (CtGraphs.vertexLeftQ true f)) (hu : u ∈ (approxTerm {0, 3} t).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hperp : u.factorTerm.kin.q.perp = 0) :
    GE.sqD u.factorTerm H 8 =
      (((2 : ℝ) * (((H.loops ⟨0, by simp [FGraph.loops]⟩).plus + (H.loops ⟨1, by simp [FGraph.loops]⟩).plus +
          (t.route.qCoeff 8 : ℝ) * u.factorTerm.kin.q.plus) *
        ((t.route.qCoeff 8 : ℝ) * u.factorTerm.kin.q.minus)) : ℝ) : ℂ) := by
  have hlt : GE.ltCoeff u.factorTerm H.dir 8 = 0 := (vertexLeftQ_ltCoeff_hard true f hu H.dir).1
  simp only [GE.sqD, hlt, antiVertexLeft_propMom_eight f t hc0 hc1 hd u hu, hperp, LC.dot,
    smul_zero, inner_zero_left, sub_zero]
  push_cast
  ring

end DISFact
