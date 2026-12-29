import DISFact.Assembly.OrderTwoAntiMirror

/-!
# [P4.h13.anti.t] The conjugate target and the approximators on a reversed graph

The target conditions [H3] and the bare tree PDF of `C T C` [R.15a.3.p2.v142b], and the approximators [RG.11.d8] on the reversed graph.
-/

namespace DISFact

open MeasureTheory

variable {nf : ℕ}

/-! ### The conjugate target -/

/-- **[P4.h13.anti.t.h1]** The conjugate amplitude on the leg pair of a quark. -/
theorem cjAmp_pair (A : TargetLegAmplitude nf) (g g' : Fin nf) (ks : Fin 2 → LC) (spins colors) :
    cjAmp A [(.quark g, true), (.antiquark g', false)] ks spins colors =
      ∑ a : Fin 4, ∑ b : Fin 4, DiracModel4.C a (spins 0) * DiracModel4.C (spins 1) b *
        A [(.antiquark g, true), (.quark g', false)] ks (Fin.cons a (Fin.cons b finZeroElim))
          (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim)) := rfl

/-- **[P4.h13.anti.t.h2]** A leg list with a nonzero conjugate amplitude is the pair of a quark. -/
theorem cjAmp_ne_zero {A : TargetLegAmplitude nf} {legs} {ks spins colors} (h : cjAmp A legs ks spins colors ≠ 0) :
    ∃ g g', legs = [(.quark g, true), (.antiquark g', false)] := by
  unfold cjAmp at h
  split at h
  · exact ⟨_, _, rfl⟩
  · exact absurd rfl h

/-- **[P4.h13.anti.t.h3]** The conjugate amplitude is nonzero only where the amplitude is. -/
theorem exists_of_cjAmp_ne_zero {A : TargetLegAmplitude nf} {g g' : Fin nf} {ks : Fin 2 → LC} {spins colors}
    (h : cjAmp A [(.quark g, true), (.antiquark g', false)] ks spins colors ≠ 0) :
    ∃ s c, A [(.antiquark g, true), (.quark g', false)] ks s c ≠ 0 := by
  rw [cjAmp_pair] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨_, _, right_ne_zero_of_mul hb⟩

/-- **[P4.h13.anti.t.h4]** The two leg lists have the same sides of the cut. -/
theorem side_eq (g g' : Fin nf) (b : Bool) :
    (fun j : Fin 2 => (([(.quark g, true), (.antiquark g', false)] : List (FieldKind nf × Bool)).get j).2 = b) =
      fun j : Fin 2 => (([(.antiquark g, true), (.quark g', false)] : List (FieldKind nf × Bool)).get j).2 = b := by
  funext j
  fin_cases j <;> rfl

/-- **[P4.h13.anti.t.h5]** A sum over the legs on one side of the cut is the same for the two leg lists. -/
theorem sum_side_eq {M : Type*} [AddCommMonoid M] (g g' : Fin nf) (b : Bool) (F : Fin 2 → M) :
    (∑ j : Fin 2 with (([(.quark g, true), (.antiquark g', false)] : List (FieldKind nf × Bool)).get j).2 = b, F j) =
      ∑ j : Fin 2 with (([(.antiquark g, true), (.quark g', false)] : List (FieldKind nf × Bool)).get j).2 = b, F j :=
  Finset.sum_congr (Finset.filter_congr fun j _ => iff_of_eq (congrFun (side_eq g g' b) j)) fun _ _ => rfl

/-- **[P4.h13.anti.t.h6]** A bound for the conjugate amplitude from bounds for each spin component. -/
theorem norm_cj_sum_le {F : Fin 4 → Fin 4 → ℂ} {B : Fin 4 → Fin 4 → ℝ} {s0 s1 : Fin 4} {W V : ℝ}
    (h : ∀ a b, W * ‖F a b‖ ≤ B a b * V) (hW : 0 ≤ W) :
    W * ‖∑ a : Fin 4, ∑ b : Fin 4, DiracModel4.C a s0 * DiracModel4.C s1 b * F a b‖ ≤
      (∑ a, ∑ b, ‖DiracModel4.C a s0 * DiracModel4.C s1 b‖ * B a b) * V := by
  calc _ ≤ W * ∑ a, ∑ b, ‖DiracModel4.C a s0 * DiracModel4.C s1 b‖ * ‖F a b‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_mul _ _).le))) hW
    _ = ∑ a, ∑ b, ‖DiracModel4.C a s0 * DiracModel4.C s1 b‖ * (W * ‖F a b‖) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ∑ a, ∑ b, ‖DiracModel4.C a s0 * DiracModel4.C s1 b‖ * (B a b * V) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b) (norm_nonneg _)
    _ = _ := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **[P4.h13.anti.t.h7]** The difference of two conjugate amplitudes. -/
theorem cjAmp_sub (A : TargetLegAmplitude nf) (g g' : Fin nf) (ks ks' : Fin 2 → LC) (spins colors) :
    cjAmp A [(.quark g, true), (.antiquark g', false)] ks spins colors -
        cjAmp A [(.quark g, true), (.antiquark g', false)] ks' spins colors =
      ∑ a : Fin 4, ∑ b : Fin 4, DiracModel4.C a (spins 0) * DiracModel4.C (spins 1) b *
        (A [(.antiquark g, true), (.quark g', false)] ks (Fin.cons a (Fin.cons b finZeroElim))
          (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim)) -
        A [(.antiquark g, true), (.quark g', false)] ks' (Fin.cons a (Fin.cons b finZeroElim))
          (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim))) := by
  rw [cjAmp_pair, cjAmp_pair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => (mul_sub _ _ _).symm

/-- **[P4.h13.anti.t1] The conjugate target obeys [H3]** if the target does. -/
theorem collinearScaling_cjTarget {T : TargetSubgraph nf} (hT : T.CollinearScaling) : (cjTarget T).CollinearScaling where
  support legs ks spins colors h := by
    obtain ⟨g, g', rfl⟩ := cjAmp_ne_zero h
    obtain ⟨s, c, h'⟩ := exists_of_cjAmp_ne_zero h
    have := hT.support [(.antiquark g, true), (.quark g', false)] ks s c h'
    have e := sum_side_eq g g' true fun j => (ks j).plus
    exact ⟨(this.1).trans_eq (congrArg (· / T.Pplus) e.symm), (congrArg (· / T.Pplus) e).trans_le this.2⟩
  leg_support legs ks spins colors h := by
    obtain ⟨g, g', rfl⟩ := cjAmp_ne_zero h
    obtain ⟨s, c, h'⟩ := exists_of_cjAmp_ne_zero h
    exact hT.leg_support [(.antiquark g, true), (.quark g', false)] ks s c h'
  conservation legs ks spins colors h := by
    obtain ⟨g, g', rfl⟩ := cjAmp_ne_zero h
    obtain ⟨s, c, h'⟩ := exists_of_cjAmp_ne_zero h
    obtain ⟨h1, h2, h3⟩ := hT.conservation [(.antiquark g, true), (.quark g', false)] ks s c h'
    exact ⟨(sum_side_eq g g' true _).trans (h1.trans (sum_side_eq g g' false _).symm),
      (sum_side_eq g g' true _).trans (h2.trans (sum_side_eq g g' false _).symm),
      (sum_side_eq g g' true _).trans (h3.trans (sum_side_eq g g' false _).symm)⟩
  decay := by
    obtain ⟨η, N₀, h0, h1, h2, H⟩ := hT.decay
    refine ⟨η, N₀, h0, h1, h2, fun legs spins colors => ?_⟩
    by_cases hl : ∃ g g', legs = [(.quark g, true), (.antiquark g', false)]
    · obtain ⟨g, g', rfl⟩ := hl
      have key : ∀ (N : ℝ) (B : Fin 4 → Fin 4 → ℝ) (ks : Fin 2 → LC),
          (∀ a b, (∏ j : Fin 2, |(ks j).plus / T.Pplus| ^ (1 - η)) *
            ‖T.amp [(.antiquark g, true), (.quark g', false)] ks (Fin.cons a (Fin.cons b finZeroElim))
              (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim))‖ ≤
            B a b * T.decayWeight (legs := [(.antiquark g, true), (.quark g', false)]) N ks) →
          (∏ j : Fin 2, |(ks j).plus / T.Pplus| ^ (1 - η)) *
            ‖(cjTarget T).amp [(.quark g, true), (.antiquark g', false)] ks spins colors‖ ≤
            (∑ a, ∑ b, ‖DiracModel4.C a (spins 0) * DiracModel4.C (spins 1) b‖ * B a b) *
              T.decayWeight (legs := [(.antiquark g, true), (.quark g', false)]) N ks := fun N B ks h =>
        norm_cj_sum_le (W := ∏ j : Fin 2, |(ks j).plus / T.Pplus| ^ (1 - η)) (s0 := spins 0) (s1 := spins 1) (B := B)
          (F := fun a b => T.amp [(.antiquark g, true), (.quark g', false)] ks (Fin.cons a (Fin.cons b finZeroElim))
            (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim)))
          (V := T.decayWeight (legs := [(.antiquark g, true), (.quark g', false)]) N ks) h
          (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      refine ⟨fun δ hδ N => ?_, ?_⟩
      · choose B hB using fun a b : Fin 4 => (H [(.antiquark g, true), (.quark g', false)]
          (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim))).1 δ hδ N
        refine ⟨_, fun ks hk => key N B ks fun a b => hB a b ks ?_⟩
        exact (congrArg (· / T.Pplus) (sum_side_eq g g' true fun j => (ks j).plus)).symm.trans_le hk
      · choose B hB using fun a b : Fin 4 => (H [(.antiquark g, true), (.quark g', false)]
          (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim))).2
        exact ⟨_, fun ks => key N₀ B ks fun a b => hB a b ks⟩
    · have z : ∀ ks, (cjTarget T).amp legs ks spins colors = 0 := fun ks => by
        by_contra h
        exact hl (cjAmp_ne_zero h)
      refine ⟨fun δ _ N => ⟨0, fun ks _ => ?_⟩, ⟨0, fun ks => ?_⟩⟩ <;>
        rw [z, norm_zero, mul_zero, zero_mul]
  holder := by
    obtain ⟨α, h0, h1, H⟩ := hT.holder
    refine ⟨α, h0, h1, fun legs spins colors δ hδ N => ?_⟩
    by_cases hl : ∃ g g', legs = [(.quark g, true), (.antiquark g', false)]
    · obtain ⟨g, g', rfl⟩ := hl
      choose B hB using fun a b : Fin 4 => H [(.antiquark g, true), (.quark g', false)] (Fin.cons a (Fin.cons b finZeroElim))
        (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim)) δ hδ N
      have hI : ∀ ks : Fin 2 → LC, (cjTarget T).InteriorConserving δ [(.quark g, true), (.antiquark g', false)] ks →
          T.InteriorConserving δ [(.antiquark g, true), (.quark g', false)] ks := by
        rintro ks ⟨a1, a2, a3, a4, a5, a6⟩
        have e := sum_side_eq g g' true fun j => (ks j).plus
        exact ⟨a1.trans_eq (congrArg (· / T.Pplus) e), (congrArg (· / T.Pplus) e.symm).trans_le a2, a3,
          (sum_side_eq g g' true _).symm.trans (a4.trans (sum_side_eq g g' false _)),
          (sum_side_eq g g' true _).symm.trans (a5.trans (sum_side_eq g g' false _)),
          (sum_side_eq g g' true _).symm.trans (a6.trans (sum_side_eq g g' false _))⟩
      refine ⟨∑ a, ∑ b, ‖DiracModel4.C a (spins 0) * DiracModel4.C (spins 1) b‖ * B a b, fun ks ks' hk hk' => ?_⟩
      have h2 := norm_cj_sum_le (W := 1) (s0 := spins 0) (s1 := spins 1) (B := B)
        (V := T.collinearDist (legs := [(.antiquark g, true), (.quark g', false)]) ks ks' ^ α *
          (T.decayWeight (legs := [(.antiquark g, true), (.quark g', false)]) N ks +
            T.decayWeight (legs := [(.antiquark g, true), (.quark g', false)]) N ks'))
        (fun a b => by rw [one_mul, ← mul_assoc]; exact hB a b ks ks' (hI ks hk) (hI ks' hk')) zero_le_one
      rw [one_mul, ← mul_assoc] at h2
      exact (congrArg norm (cjAmp_sub T.amp g g' ks ks' spins colors)).trans_le h2
    · refine ⟨0, fun ks ks' _ _ => ?_⟩
      have h3 : ∀ ks, cjAmp T.amp legs ks spins colors = 0 := fun ks => by
        by_contra h
        exact hl (cjAmp_ne_zero h)
      change ‖cjAmp T.amp legs ks spins colors - cjAmp T.amp legs ks' spins colors‖ ≤ _
      rw [h3, h3, sub_self, norm_zero, zero_mul, zero_mul]
  gluon_zero := by
    refine ⟨1, one_pos, le_rfl, fun legs spins colors δ₀ hδ₀ N =>
      ⟨1, 2, 0, 0, one_pos, le_rfl, one_lt_two, le_rfl, fun S δ hδ => ?_⟩⟩
    have h3 : ∀ k, (cjTarget T).GluonSetConserving δ₀ δ legs S k →
        ∀ ks, cjAmp T.amp legs ks spins colors = 0 := fun k hk ks => by
      by_contra h
      obtain ⟨g, g', rfl⟩ := cjAmp_ne_zero h
      obtain ⟨⟨i, hi⟩, hS, -⟩ := hk
      have := hS i hi
      change Fin 2 at i
      fin_cases i <;> cases this
    refine ⟨fun ks hk => ?_, fun ks ks' hk _ => ?_⟩
    · change _ * ‖cjAmp T.amp legs ks spins colors‖ ≤ _
      rw [h3 ks hk ks, norm_zero, mul_zero, zero_mul]
    · change ‖cjAmp T.amp legs ks spins colors - cjAmp T.amp legs ks' spins colors‖ ≤ _
      rw [h3 ks hk ks, h3 ks hk ks', sub_self, norm_zero, zero_mul, zero_mul, zero_mul]
  spacelike legs ks spins colors h := by
    obtain ⟨g, g', rfl⟩ := cjAmp_ne_zero h
    obtain ⟨s, c, h'⟩ := exists_of_cjAmp_ne_zero h
    have := hT.spacelike [(.antiquark g, true), (.quark g', false)] ks s c h'
    have e : (⟨∑ j : Fin 2 with (([(.quark g, true), (.antiquark g', false)] : List (FieldKind nf × Bool)).get j).2 = true, (ks j).plus,
        ∑ j : Fin 2 with (([(.quark g, true), (.antiquark g', false)] : List (FieldKind nf × Bool)).get j).2 = true, (ks j).minus,
        ∑ j : Fin 2 with (([(.quark g, true), (.antiquark g', false)] : List (FieldKind nf × Bool)).get j).2 = true, (ks j).perp⟩ : LC) =
      ⟨∑ j : Fin 2 with (([(.antiquark g, true), (.quark g', false)] : List (FieldKind nf × Bool)).get j).2 = true, (ks j).plus,
        ∑ j : Fin 2 with (([(.antiquark g, true), (.quark g', false)] : List (FieldKind nf × Bool)).get j).2 = true, (ks j).minus,
        ∑ j : Fin 2 with (([(.antiquark g, true), (.quark g', false)] : List (FieldKind nf × Bool)).get j).2 = true, (ks j).perp⟩ := by
      rw [sum_side_eq, sum_side_eq, sum_side_eq]
    exact (congrArg (fun v : LC => LC.dot v v) e).trans_le this

/-- **[P4.h13.anti.t2] The bare tree PDF** of an antiquark is the one of the quark in the conjugate target. -/
theorem pdfBare_cjTarget {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (μr : ℝ) (ε : ℂ) : ren.pdfBare (cjTarget T) 0 (.quark f) μr ε = ren.pdfBare T 0 (.antiquark f) μr ε := by
  funext ξ
  rw [(CtGraphs.pdfBare_zero_eq_collins ren (cjTarget T) f μr ξ ε).1, (CtGraphs.pdfBare_zero_eq_collins ren T f μr ξ ε).2, CtGraphs.treeQuarkDensity_cj]
  rfl

namespace GE

/-! ### The approximators -/

variable {Γ : CutGraph nf}

/-- **[P4.h13.anti.t.a1]** A species is the gluon exactly when its dual is. -/
theorem dual_eq_gluon (a : FieldKind nf) : a.dual = .gluon ↔ a = .gluon := by
  cases a <;> simp [FieldKind.dual]

/-- **[P4.h13.anti.t.a2]** The quark attachments [RG.11.d9] agree. -/
theorem quarkAttach_rev (A : Finset (Fin Γ.g.nV)) (s : Bool) : quarkAttach Γ.rev A s = quarkAttach Γ A s := by
  have h : ∀ a : FieldKind nf, CutGraph.isQuarkLike a.dual ↔ CutGraph.isQuarkLike a := fun a => by
    cases a <;> simp [FieldKind.dual, CutGraph.isQuarkLike]
  unfold quarkAttach
  exact Finset.filter_congr fun e _ => h (Γ.g.field e)

/-- **[P4.h13.anti.t.a3a]** Three tests with values, under a map. -/
theorem ite_map {α β : Type*} (g : α → β) (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (x y : α) :
    (if a then none else if b then some (g x) else if c then some (g y) else none) =
      (if a then none else if b then some x else if c then some y else none).map g := by
  split_ifs <;> rfl

/-- **[P4.h13.anti.t.a3]** The UV entries [GE.19a] of the reversed graph. -/
theorem uvSubsOf_rev (R : MomentumRouting Γ) : uvSubsOf (revRouting R) = (uvSubsOf R).map revUV := by
  let isQ : FieldKind nf → Bool := fun a => match a with
    | .quark _ | .antiquark _ => true
    | _ => false
  have h1 : (fun h : Fin Γ.g.nH => isQ (Γ.g.field h).dual) = fun h => isQ (Γ.g.field h) := by
    funext h
    cases Γ.g.field h <;> rfl
  have h2 : (fun h : Fin Γ.g.nH => (Γ.g.field h).dual == .gluon) = fun h => Γ.g.field h == .gluon := by
    funext h
    exact beq_eq_beq.mpr (dual_eq_gluon _)
  let F : (Fin Γ.g.nH → Bool) → (Fin Γ.g.nH → Bool) → Fin Γ.g.loops → Option UVKind := fun q g u =>
    let lines := (List.finRange Γ.g.nH).filter fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0
    let atT : Fin Γ.g.nH → Bool := fun h =>
      Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target
    let atCurrent : Fin Γ.g.nH → Bool := fun h =>
      (Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome || (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).photonFlavor.isSome
    if lines.any atT || lines.any (Canon.isCut Γ) then none
    else if lines.length == 2 && lines.any q && lines.any g then some .selfEnergy
    else if lines.length == 3 && lines.any atCurrent then some .vertex
    else none
  have e1 : uvSubsOf R = (List.finRange Γ.g.loops).filterMap fun u =>
      (F (fun h => isQ (Γ.g.field h)) (fun h => Γ.g.field h == .gluon) u).map fun k => ⟨u, k⟩ := by
    refine congrArg (fun G => (List.finRange Γ.g.loops).filterMap G) (funext fun u => ?_)
    exact ite_map (fun k => (⟨u, k⟩ : UVSub Γ)) _ _ _ _ _
  have e2 : uvSubsOf (revRouting R) = (List.finRange Γ.g.loops).filterMap fun u =>
      (F (fun h => isQ (Γ.g.field h).dual) (fun h => (Γ.g.field h).dual == .gluon) u).map fun k => (⟨u, k⟩ : UVSub Γ.rev) := by
    refine congrArg (fun G => (List.finRange Γ.g.loops).filterMap G) (funext fun u => ?_)
    exact ite_map (fun k => (⟨u, k⟩ : UVSub Γ.rev)) _ _ _ _ _
  rw [e1, e2, h1, h2, List.map_filterMap]
  refine congrArg (fun G => (List.finRange Γ.g.loops).filterMap G) (funext fun u => ?_)
  rw [Option.map_map]
  rfl

/-- **[P4.h13.anti.t.a4] The region term** [RG.11.d8] of a reversed term. -/
theorem revTerm_region (T : TargetSubgraph nf) (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ) :
    pairRegionTerm (Γ := Γ.rev) (revPair p) A (revTerm T t) = revTerm T (pairRegionTerm p A t) := by
  have hl : targetLoop (momProj (Γ := Γ.rev) A (revTerm T t)) = targetLoop (momProj A t) := by
    have h1 : solveLoops (momProj (Γ := Γ.rev) A (revTerm T t)) = solveLoops (momProj A t) := solveLoops_revTerm T (momProj A t)
    unfold targetLoop
    rw [h1, cutReps_rev]
    rfl
  have hg : (pairRegionTerm (Γ := Γ.rev) (revPair p) A (revTerm T t)).gnum = (pairRegionTerm p A t).gnum := by
    funext h
    exact ite_congr (propext (and_congr Iff.rfl (and_congr (dual_eq_gluon _) Iff.rfl))) (fun _ => rfl) fun _ => rfl
  have he : ∀ q : PairProj Γ, pairEnds (Γ := Γ.rev) (revPair q) = pairEnds q := fun q => by cases q <;> rfl
  have hs : ∀ q : PairProj Γ, sharesEnd (Γ := Γ.rev) (revPair p) (revPair q) = sharesEnd p q := fun q => by
    unfold sharesEnd
    rw [he, he]
  have hp : (pairRegionTerm (Γ := Γ.rev) (revPair p) A (revTerm T t)).pairProj = (pairRegionTerm p A t).pairProj.map revPair := by
    have ha : (t.pairProj.map revPair).any (sharesEnd (Γ := Γ.rev) (revPair p)) = t.pairProj.any (sharesEnd p) := by
      rw [List.any_map]
      exact congrArg (fun G => t.pairProj.any G) (funext hs)
    change (if (t.pairProj.map revPair).any (sharesEnd (Γ := Γ.rev) (revPair p)) then t.pairProj.map revPair
      else revPair p :: t.pairProj.map revPair) = (if t.pairProj.any (sharesEnd p) then t.pairProj else p :: t.pairProj).map revPair
    rw [ha]
    split_ifs <;> rfl
  have key : ∀ (B : Term Γ.rev) (g g') (q q' : List (PairProj Γ.rev)) (o o'), g = g' → q = q' → o = o' →
      ({ B with gnum := g, pairProj := q, hardPlus := o } : Term Γ.rev) = { B with gnum := g', pairProj := q', hardPlus := o' } := by
    rintro B _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact key { revTerm T (momProj A t) with leadingPower := true } _ _ _ _ _ _ hg hp hl

open RegionReal in
/-- **[P4.h13.anti.t.a5] A list of approximators** on a labelling and on its reversal: one term and its reversal. As [P4.h13.reg.c.z.e3]. -/
theorem approxChain_rev {th : QCDTheory} {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : routing (Γ.relabel σV σH) = some R') (hRr : routing (Γ.relabel σV σH).rev = some (revRouting R')) :
    ∃ l : List (UVSub Γ), ∀ L : List (Finset (Fin Γ.g.nV) × Fin Γ.g.nH × Fin Γ.g.nH),
      (∀ y ∈ L, quarkAttach Γ y.1 true = {y.2.1} ∧ quarkAttach Γ y.1 false = {y.2.2}) →
      ∃ t : Term (Γ.relabel σV σH), approxChain σV σH (L.map Prod.fst) (disExpr th ct (cjTarget T) (Γ.relabel σV σH) i x Q μ) =
          Finsupp.single t 1 ∧
        approxChain (Γ := Γ.rev) σV σH (L.map Prod.fst) (disExpr th ct T (Γ.rev.relabel σV σH) i x Q μ) =
          Finsupp.single (revTerm T t) 1 ∧ t.pdfCt = none ∧ t.kin = disKin th ct (cjTarget T) i x Q μ ∧
        t.unrelabel = regionChain L { Term.base (disKin th ct (cjTarget T) i x Q μ) R'.unrelabel with uvSub := l } := by
  have q : ∀ (A : Finset (Fin Γ.g.nV)) (s : Bool) (e : Fin Γ.g.nH), quarkAttach Γ A s = {e} →
      quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s = {σH e} := fun A s e h => by
    rw [quarkAttach_relabel, h, Finset.map_singleton]; rfl
  let b₀ : Term (Γ.relabel σV σH) := { Term.base (disKin th ct (cjTarget T) i x Q μ) R' with uvSub := uvSubsOf R' }
  have hb : ({ Term.base (disKin th ct T i x Q μ) (revRouting R') with uvSub := uvSubsOf (revRouting R') } : Term (Γ.relabel σV σH).rev) =
      revTerm T b₀ := by
    rw [uvSubsOf_rev]
    rfl
  refine ⟨b₀.unrelabel.uvSub, fun L => ?_⟩
  induction L with
  | nil => exact fun _ => ⟨b₀, disExpr_eq_single_of_routing ct (cjTarget T) i x Q μ hR,
      (disExpr_eq_single_of_routing ct T i x Q μ hRr).trans (congrArg (fun u => Finsupp.single u (1 : ℂ)) hb), rfl, rfl, rfl⟩
  | cons y L ih =>
    intro hL
    obtain ⟨t, h1, h1', h2, h3, h4⟩ := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    obtain ⟨a1, a2⟩ := hL y List.mem_cons_self
    have he := approxTerm_eq_quark (G := Γ.relabel σV σH) (y.1.map σV.toEmbedding) t (q _ true _ a1) (q _ false _ a2)
    have he' := approxTerm_eq_quark (G := (Γ.relabel σV σH).rev) (y.1.map σV.toEmbedding) (revTerm T t)
      ((quarkAttach_rev _ _).trans (q _ true _ a1)) ((quarkAttach_rev _ _).trans (q _ false _ a2))
    refine ⟨pairRegionTerm (Γ := Γ.relabel σV σH) (.quark (σH y.2.1) (σH y.2.2)) (y.1.map σV.toEmbedding) t, ?_, ?_, h2, h3, ?_⟩
    · refine (congrArg (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (y.1.map σV.toEmbedding))) h1).trans ?_
      rw [Finsupp.linearCombination_single, one_smul]
      exact he
    · refine (congrArg (Finsupp.linearCombination ℂ (approxTerm (Γ := (Γ.relabel σV σH).rev) (y.1.map σV.toEmbedding))) h1').trans ?_
      rw [Finsupp.linearCombination_single, one_smul]
      exact he'.trans (congrArg (fun u => Finsupp.single u (1 : ℂ))
        (revTerm_region (Γ := Γ.relabel σV σH) T (.quark (σH y.2.1) (σH y.2.2)) (y.1.map σV.toEmbedding) t))
    · refine (unrelabel_of_mem_approxTerm a1 a2 (t := t) (by
        rw [he]; exact Finsupp.mem_support_iff.2 (by erw [Finsupp.single_eq_same]; exact one_ne_zero))).trans ?_
      rw [h4]
      rfl

end GE

end DISFact
