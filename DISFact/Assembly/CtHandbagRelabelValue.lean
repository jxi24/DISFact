import DISFact.Assembly.CtHandbagRelabelRouting
import DISFact.Assembly.PartnerIdentityLimit
import DISFact.Assembly.PartnerIdentityAntiBare
import DISFact.Assembly.PartnerIdentityRegroup

/-!
# Dim-reg value of a relabelled counterterm handbag ([R.15a.3.p2i], first conjunct)

Both labellings are one-loop trees ([GE.19], [GE.15d]); the integrals over the cut variables of
two routings agree after the affine change of variables matching the light-front cut momenta.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.p2i.h46]** A relabelled graph has a routing [GE.7] when the canonical routing of
the original graph exists and it has no cut Wilson line. -/
theorem exists_routing_relabel {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV)
    (hq : ∑ v, qSource Γ v = 0) (hW : Canon.hasCutWilson Γ = false)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    ∃ R, routing (Γ.relabel σV σH) = some R := by
  refine exists_routing_of_canonical _ ?_ (canonicalRouting_isSome _
    (CutGraph.wellFormed_relabel hwf σV σH) hV ?_)
  · unfold Canon.hasCutWilson at hW ⊢
    rw [List.any_eq_false] at hW ⊢
    intro x _
    obtain ⟨h, rfl⟩ := σH.surjective x
    rw [Canon.cutWilson_relabel]
    exact hW h (List.mem_finRange h)
  · rw [← hq]
    exact Fintype.sum_equiv σV.symm _ _ fun v => rfl

/-- **[R.15a.3.p2i.h47]** No UV subtraction [GE.19a] when a target half-edge, of either
orientation, has nonzero coefficient on every loop. -/
theorem uvSubsOf_eq_nil_of_target' {Γ : CutGraph nf} (R : MomentumRouting Γ) (h₀ : Fin Γ.g.nH)
    (hT : Γ.g.kind (Γ.g.vtx h₀) = .target) (hfix : Γ.g.pair h₀ ≠ h₀)
    (hC : ∀ j, R.loopCoeff h₀ j ≠ 0) : uvSubsOf R = [] := by
  rcases lt_or_gt_of_ne hfix with hlt | hlt
  · unfold uvSubsOf
    rw [List.filterMap_eq_nil_iff]
    intro u _
    dsimp only
    split
    · rfl
    rename_i hn
    exfalso
    apply hn
    simp only [Bool.or_eq_true, List.any_eq_true]
    left
    refine ⟨Γ.g.pair h₀, ?_, ?_⟩
    · have hp := congrFun (R.pair_loop h₀) u
      simp [List.mem_filter, Γ.g.pair_invol, hlt, hp, hC u]
    · simp [Γ.g.pair_invol, hT]
  · exact uvSubsOf_eq_nil_of_target R h₀ hT hlt hC

/-- **[R.15a.3.p2i.h48] [GE.E29] of a handbag at matching cut momenta**: for two routings of a
one-cut, one-loop handbag whose pre-integrand is read off the target legs `h0`, `h1`, the cut
line `c` and a line `e` parallel to `b ∈ {h0, h1}`, [GE.E29] agrees at loop momenta with equal
light-front cut momentum. -/
theorem termEvalDAt_eq_of_lfMom_handbag {Γ : CutGraph nf} (k : Kin nf) (R R' : MomentumRouting Γ)
    (c h0 h1 e b : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : ∀ (R : MomentumRouting Γ) j, R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1)
    (heik : ∀ (R : MomentumRouting Γ) j, eikCoord R j = false)
    (hco : ∀ R : MomentumRouting Γ, (∀ j, R.loopCoeff h1 j = -R.loopCoeff h0 j) ∧
      R.qCoeff h1 = -R.qCoeff h0 ∧ (∀ j, R.loopCoeff h0 j = R.loopCoeff c j) ∧
      R.qCoeff h0 = R.qCoeff c + -1 ∧ R.loopCoeff e = R.loopCoeff b ∧ R.qCoeff e = R.qCoeff b)
    (hb : b = h0 ∨ b = h1)
    (hF : ∀ (R R' : MomentumRouting Γ) (L L' : FullLoop Γ) (η : ℝ) (d : ℂ),
      (Term.base k R).vertexMom h0 L = (Term.base k R').vertexMom h0 L' →
      (Term.base k R).vertexMom h1 L = (Term.base k R').vertexMom h1 L' →
      (Term.base k R).propMom c L = (Term.base k R').propMom c L' →
      (Term.base k R).propMom e L = (Term.base k R').propMom e L' →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η d)
    (ℓ ℓ' : LoopMomenta Γ) (hcut : lfMom R k.q c ℓ = lfMom R' k.q c ℓ') (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R') false 0 0 ℓ' η ε := by
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := hco R
  obtain ⟨B1, B2, B3, B4, B5, B6⟩ := hco R'
  have m := handbag_moms k R c h0 h1 j0 hj hc (ha R j0) (heik R j0) A1 A2 A3 A4 ℓ
  have m' := handbag_moms k R' c h0 h1 j0 hj hc (ha R' j0) (heik R' j0) B1 B2 B3 B4 ℓ'
  rw [hcut] at m
  have hve : ∀ (R : MomentumRouting Γ) (L : FullLoop Γ), R.loopCoeff e = R.loopCoeff b →
      R.qCoeff e = R.qCoeff b → (Term.base k R).propMom e L = (Term.base k R).vertexMom b L := by
    intro R L h1 h2
    simp only [Term.propMom, Term.vertexMom, Term.base, MomSub.id_apply]
    exact lineMomentum_congr R k.q e b (congrFun h1) h2 L
  have hbm : (Term.base k R).vertexMom b (assembleD (Term.base k R) 0 0 ℓ 0) =
      (Term.base k R').vertexMom b (assembleD (Term.base k R') 0 0 ℓ' 0) := by
    rcases hb with rfl | rfl
    · exact m.2.1.trans m'.2.1.symm
    · exact m.2.2.trans m'.2.2.symm
  have hcf : (lineMomentum R k.q c (fullOf ℓ 0)).plus =
      (lineMomentum R' k.q c (fullOf ℓ' 0)).plus := congrArg Prod.fst hcut
  rw [termEvalDAt_base_of_oneCut k R c j0 hj hc (ha R j0) (heik R j0) ℓ η ε,
    termEvalDAt_base_of_oneCut k R' c j0 hj hc (ha R' j0) (heik R' j0) ℓ' η ε, hcf,
    hF R R' _ _ η _ (m.2.1.trans m'.2.1.symm) (m.2.2.trans m'.2.2.symm) (m.1.trans m'.1.symm)
      ((hve R _ A5 A6).trans (hbm.trans (hve R' _ B5 B6).symm))]

/-- **[R.15a.3.p2i.h49]** The integral of [GE.E29] of a handbag as in [R.15a.3.p2i.h48] does not
depend on the routing ([R.15a.3.p2i.h23]). -/
theorem integral_termEvalDAt_eq_handbag {Γ : CutGraph nf} (k : Kin nf) (R R' : MomentumRouting Γ)
    (c h0 h1 e b : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : ∀ (R : MomentumRouting Γ) j, R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1)
    (heik : ∀ (R : MomentumRouting Γ) j, eikCoord R j = false)
    (hco : ∀ R : MomentumRouting Γ, (∀ j, R.loopCoeff h1 j = -R.loopCoeff h0 j) ∧
      R.qCoeff h1 = -R.qCoeff h0 ∧ (∀ j, R.loopCoeff h0 j = R.loopCoeff c j) ∧
      R.qCoeff h0 = R.qCoeff c + -1 ∧ R.loopCoeff e = R.loopCoeff b ∧ R.qCoeff e = R.qCoeff b)
    (hb : b = h0 ∨ b = h1)
    (hF : ∀ (R R' : MomentumRouting Γ) (L L' : FullLoop Γ) (η : ℝ) (d : ℂ),
      (Term.base k R).vertexMom h0 L = (Term.base k R').vertexMom h0 L' →
      (Term.base k R).vertexMom h1 L = (Term.base k R').vertexMom h1 L' →
      (Term.base k R).propMom c L = (Term.base k R').propMom c L' →
      (Term.base k R).propMom e L = (Term.base k R').propMom e L' →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η d)
    (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_eq_of_lfMom_eq R R' k.q c j0 hj (ha R j0) (ha R' j0) _ _ fun ℓ ℓ' h =>
    termEvalDAt_eq_of_lfMom_handbag k R R' c h0 h1 e b j0 hj hc ha heik hco hb hF ℓ ℓ' h η ε

set_option maxHeartbeats 1000000 in
open Filter Topology in
/-- **[R.15a.3.p2i.h50] Value of a relabelled one-loop handbag** ([GE.19], [GE.15d]): given the
handbag data of [R.15a.3.p2i.h48] for all routings, a relabelling of a counterterm handbag has the
dim-reg value of the handbag. -/
theorem evalD_disExpr_relabel_of_handbag {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (c h0 h1 e b : Fin Γ.g.nH) (hL : Γ.g.loops = 1) (hc : cutReps (Γ := Γ) = [c])
    (ha : ∀ (R : MomentumRouting Γ) j, R.loopCoeff c j = 1 ∨ R.loopCoeff c j = -1)
    (heik : ∀ (R : MomentumRouting Γ) j, eikCoord R j = false)
    (hco : ∀ R : MomentumRouting Γ, (∀ j, R.loopCoeff h1 j = -R.loopCoeff h0 j) ∧
      R.qCoeff h1 = -R.qCoeff h0 ∧ (∀ j, R.loopCoeff h0 j = R.loopCoeff c j) ∧
      R.qCoeff h0 = R.qCoeff c + -1 ∧ R.loopCoeff e = R.loopCoeff b ∧ R.qCoeff e = R.qCoeff b)
    (hb : b = h0 ∨ b = h1)
    (hF : ∀ k : Kin th.nf, k.pdf = none → ∀ (R R' : MomentumRouting Γ) (L L' : FullLoop Γ)
      (η : ℝ) (d : ℂ),
      (Term.base k R).vertexMom h0 L = (Term.base k R').vertexMom h0 L' →
      (Term.base k R).vertexMom h1 L = (Term.base k R').vertexMom h1 L' →
      (Term.base k R).propMom c L = (Term.base k R').propMom c L' →
      (Term.base k R).propMom e L = (Term.base k R').propMom e L' →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η d)
    (hT : Γ.g.kind (Γ.g.vtx h0) = .target) (hfix : Γ.g.pair h0 ≠ h0)
    (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hW : Canon.hasCutWilson Γ = false)
    (hOn : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), onShellInsertion (Term.base k R) = false)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (Γ.relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T Γ i x Q μ) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  let j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj0 : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  have hne : ∀ (R : MomentumRouting Γ) j, R.loopCoeff h0 j ≠ 0 := fun R j => by
    rw [(hco R).2.2.1 j]
    rcases ha R j with h | h <;> simp [h]
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hwf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hwf hV hq hW σV σH
  have hS0 := hardShape_eq_tree_of R0 hL h0 hT (hne R0)
  have hS : hardShape R = .tree :=
    (hardShape_unrelabel R).trans (hardShape_eq_tree_of R.unrelabel hL h0 hT (hne R.unrelabel))
  have hO : ∀ t : Term (Γ.relabel σV σH), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht, onShellInsertion_unrelabel]
    exact hOn _ _
  have hO0 : ∀ t : Term Γ, t.route = R0 → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact hOn _ _
  have hu0 := uvSubsOf_eq_nil_of_target' R0 h0 hT hfix (hne R0)
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target' R (σH h0)
    (by erw [relabel_vtx, relabel_kind]; exact hT)
    (by erw [relabel_pair]; exact fun h => hfix (σH.injective h)) (hne R.unrelabel)
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR0 hS0 hO0 ε, hu, hu0, base_with_uvSub_nil,
    base_with_uvSub_nil, ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R0) rfl,
    couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => termEvalDAt_ctHandbag_relabel f hΓ k hk R c j0
    hj0 hc (ha R.unrelabel j0) ((eikCoord_unrelabel R j0).trans (heik R.unrelabel j0)) ℓ η
      ε)).trans ?_
  exact integral_termEvalDAt_eq_handbag k R.unrelabel R0 c h0 h1 e b j0 hj0 hc ha heik hco hb
    (hF k hk) η ε

/-- **[R.15a.3.p2i.h51]** No term on any routing of [ctCurrentLeft] is an on-shell insertion [GE.E27b]. -/
theorem onShellInsertion_ctCurrentLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCurrentLeft f)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H

/-- **[R.15a.3.p2i.h51]** No term on any routing of [ctCurrentRight] is an on-shell insertion [GE.E27b]. -/
theorem onShellInsertion_ctCurrentRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctCurrentRight f)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H

/-- **[R.15a.3.p2i.h52]** No term on any routing of [ctQuarkLeft] is an on-shell insertion [GE.E27b]
(as [R.15a.3.p2j], for every routing). -/
theorem onShellInsertion_ctQuarkLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkLeft f)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H
  all_goals
    obtain ⟨h', H⟩ := H
    have j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
    have hnz := loopCoeff_ne_zero_of_pm R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    have hpm := loopCoeff_pm_ctQuarkLeft f R j0 2
    have el := congrFun (R.cons_loop 1) j0
    have eq := R.cons_q 1
    have p2 := congrFun (R.pair_loop 2) j0
    have q2 := R.pair_q 2
    have pu := congrFun (R.pair_loop 3) j0
    have qu := R.pair_q 3
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at el eq p2 q2 pu qu
    fin_cases h' <;> simp [Term.base] at H
    all_goals
      rcases H with ⟨hl, hq⟩ | ⟨hl, hq⟩ <;> have := hl j0 <;> omega

/-- **[R.15a.3.p2i.h52]** No term on any routing of [ctQuarkRight] is an on-shell insertion [GE.E27b]
(as [R.15a.3.p2j], for every routing). -/
theorem onShellInsertion_ctQuarkRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (ctQuarkRight f)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H
  all_goals
    obtain ⟨h', H⟩ := H
    have j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
    have hnz := loopCoeff_ne_zero_of_pm R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    have hpm := loopCoeff_pm_ctQuarkRight f R j0 2
    have el := congrFun (R.cons_loop 2) j0
    have eq := R.cons_q 2
    have p2 := congrFun (R.pair_loop 2) j0
    have q2 := R.pair_q 2
    have pu := congrFun (R.pair_loop 4) j0
    have qu := R.pair_q 4
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at el eq p2 q2 pu qu
    fin_cases h' <;> simp [Term.base] at H
    all_goals
      rcases H with ⟨hl, hq⟩ | ⟨hl, hq⟩ <;> have := hl j0 <;> omega

/-- **[R.15a.3.p2i.h53]** Conservation in [antiCtQuarkLeft]: line `3` carries the momentum of the target
leg `1`. -/
theorem coeff_3_1_antiCtQuarkLeft (f : Fin nf) (R : MomentumRouting (antiCtQuarkLeft f)) :
    R.loopCoeff 3 = R.loopCoeff 1 ∧ R.qCoeff 3 = R.qCoeff 1 := by
  refine ⟨funext fun j => ?_, ?_⟩
  ·
    have e0 := congrFun (R.cons_loop 0) j
    have e1 := congrFun (R.cons_loop 1) j
    have e2 := congrFun (R.cons_loop 2) j
    have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    have p1 := congrFun (R.pair_loop 1) j
    have p2 := congrFun (R.pair_loop 2) j
    have p3 := congrFun (R.pair_loop 3) j
    have p4 := congrFun (R.pair_loop 4) j
    have p5 := congrFun (R.pair_loop 5) j
    have p6 := congrFun (R.pair_loop 6) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e0 e1 e2 e3 p0 p1 p2 p3 p4 p5 p6 p7
    omega
  ·
    have e0 := R.cons_q 0
    have e1 := R.cons_q 1
    have e2 := R.cons_q 2
    have e3 := R.cons_q 3
    have p0 := R.pair_q 0
    have p1 := R.pair_q 1
    have p2 := R.pair_q 2
    have p3 := R.pair_q 3
    have p4 := R.pair_q 4
    have p5 := R.pair_q 5
    have p6 := R.pair_q 6
    have p7 := R.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e0 e1 e2 e3 p0 p1 p2 p3 p4 p5 p6 p7
    omega

/-- **[R.15a.3.p2i.h53]** Conservation in [antiCtQuarkRight]: line `7` carries the momentum of the target
leg `1`. -/
theorem coeff_7_1_antiCtQuarkRight (f : Fin nf) (R : MomentumRouting (antiCtQuarkRight f)) :
    R.loopCoeff 7 = R.loopCoeff 1 ∧ R.qCoeff 7 = R.qCoeff 1 := by
  refine ⟨funext fun j => ?_, ?_⟩
  ·
    have e0 := congrFun (R.cons_loop 0) j
    have e1 := congrFun (R.cons_loop 1) j
    have e2 := congrFun (R.cons_loop 2) j
    have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    have p1 := congrFun (R.pair_loop 1) j
    have p2 := congrFun (R.pair_loop 2) j
    have p3 := congrFun (R.pair_loop 3) j
    have p4 := congrFun (R.pair_loop 4) j
    have p5 := congrFun (R.pair_loop 5) j
    have p6 := congrFun (R.pair_loop 6) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e0 e1 e2 e3 p0 p1 p2 p3 p4 p5 p6 p7
    omega
  ·
    have e0 := R.cons_q 0
    have e1 := R.cons_q 1
    have e2 := R.cons_q 2
    have e3 := R.cons_q 3
    have p0 := R.pair_q 0
    have p1 := R.pair_q 1
    have p2 := R.pair_q 2
    have p3 := R.pair_q 3
    have p4 := R.pair_q 4
    have p5 := R.pair_q 5
    have p6 := R.pair_q 6
    have p7 := R.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e0 e1 e2 e3 p0 p1 p2 p3 p4 p5 p6 p7
    omega

/-- **[R.15a.3.p2i.h54]** The routing coefficients of [antiCtQuarkLeft] at the target legs and the cut line
(as for its quark partner). -/
theorem coeff_antiCtQuarkLeft (f : Fin nf) (R : MomentumRouting (antiCtQuarkLeft f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 := by
  obtain ⟨Q1, Q2, Q3, Q4, -, -⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  exact ⟨Q1, Q2, Q3, Q4⟩

/-- **[R.15a.3.p2i.h54]** The routing coefficients of [antiCtQuarkRight] at the target legs and the cut line
(as for its quark partner). -/
theorem coeff_antiCtQuarkRight (f : Fin nf) (R : MomentumRouting (antiCtQuarkRight f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 := by
  obtain ⟨Q1, Q2, Q3, Q4, -, -⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  exact ⟨Q1, Q2, Q3, Q4⟩

/-- **[R.15a.3.p2i.h55] Relabelling invariance of the dim-reg value of a counterterm handbag**
(first conjunct of [R.15a.3.p2i]): [R.15a.3.p2i.h50] with the data of each of the eight handbags. -/
theorem evalD_disExpr_ctHandbag_relabel_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (Γ.relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T Γ i x Q μ) ε := by
  have hΓ' := hΓ
  rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hD := ctCurrentLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 0 0 (by simp [FGraph.loops]) (cutReps_ctHandbags f).1
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
        rwa [(coeff_ctCurrentLeft f R).2.2.1 j] at this)
      (eikCoord_ctHandbags f).1 (fun R => let ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentLeft f R; ⟨C1, C2, C3, C4, rfl, rfl⟩) (Or.inl rfl)
      (fun k hk R R' L L' η d m0 m1 m2 _m3 => by
      rw [preIntegrandD_ctCurrentLeft f k hk R _ rfl, preIntegrandD_ctCurrentLeft f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_ctCurrentLeft f k R) σV σH i x Q μ ε
  · have hD := ctCurrentRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 0 0 (by simp [FGraph.loops]) (cutReps_ctHandbags f).2.1
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentRight f R j)
        rwa [(coeff_ctCurrentRight f R).2.2.1 j] at this)
      (eikCoord_ctHandbags f).2.1 (fun R => let ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentRight f R; ⟨C1, C2, C3, C4, rfl, rfl⟩) (Or.inl rfl)
      (fun k hk R R' L L' η d m0 m1 m2 _m3 => by
      rw [preIntegrandD_ctCurrentRight f k hk R _ rfl, preIntegrandD_ctCurrentRight f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_ctCurrentRight f k R) σV σH i x Q μ ε
  · have hD := ctQuarkLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 6 0 (by simp [FGraph.loops]) (cutReps_ctHandbags f).2.2.1
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctQuarkLeft f R j)
        rwa [(coeff_ctQuarkLeft f R).2.2.1 j] at this)
      (eikCoord_ctHandbags f).2.2.1 (fun R => let ⟨C1, C2, C3, C4, C5, C6⟩ := coeff_ctQuarkLeft f R; ⟨C1, C2, C3, C4, funext C5, C6⟩) (Or.inl rfl)
      (fun k hk R R' L L' η d m0 m1 m2 m3 => by
      rw [preIntegrandD_ctQuarkLeft f k hk R _ rfl, preIntegrandD_ctQuarkLeft f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2, m3])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_ctQuarkLeft f k R) σV σH i x Q μ ε
  · have hD := ctQuarkRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 4 0 (by simp [FGraph.loops]) (cutReps_ctHandbags f).2.2.2
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctQuarkRight f R j)
        rwa [(coeff_ctQuarkRight f R).2.2.1 j] at this)
      (eikCoord_ctHandbags f).2.2.2 (fun R => let ⟨C1, C2, C3, C4, C5, C6⟩ := coeff_ctQuarkRight f R; ⟨C1, C2, C3, C4, funext C5, C6⟩) (Or.inl rfl)
      (fun k hk R R' L L' η d m0 m1 m2 m3 => by
      rw [preIntegrandD_ctQuarkRight f k hk R _ rfl, preIntegrandD_ctQuarkRight f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2, m3])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_ctQuarkRight f k R) σV σH i x Q μ ε
  · have hD := antiCtCurrentLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 0 0 (by simp [FGraph.loops]) (cut_data_antiCtCurrent f).2.2.1
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j)
        rwa [(coeff_antiCtCurrentLeft f R).2.2.1 j] at this)
      (eikCoord_antiCtHandbags f).1 (fun R => let ⟨C1, C2, C3, C4⟩ := coeff_antiCtCurrentLeft f R; ⟨C1, C2, C3, C4, rfl, rfl⟩) (Or.inl rfl)
      (fun k hk R R' L L' η d m0 m1 m2 _m3 => by
      rw [preIntegrandD_antiCtCurrentLeft f k hk R _ rfl, preIntegrandD_antiCtCurrentLeft f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_antiCtCurrentLeft f k R) σV σH i x Q μ ε
  · have hD := antiCtCurrentRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 0 0 (by simp [FGraph.loops]) (cut_data_antiCtCurrent f).2.2.2
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentRight f R j)
        rwa [(coeff_antiCtCurrentRight f R).2.2.1 j] at this)
      (eikCoord_antiCtHandbags f).2.1 (fun R => let ⟨C1, C2, C3, C4⟩ := coeff_antiCtCurrentRight f R; ⟨C1, C2, C3, C4, rfl, rfl⟩) (Or.inl rfl)
      (fun k hk R R' L L' η d m0 m1 m2 _m3 => by
      rw [preIntegrandD_antiCtCurrentRight f k hk R _ rfl, preIntegrandD_antiCtCurrentRight f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_antiCtCurrentRight f k R) σV σH i x Q μ ε
  · have hD := antiCtQuarkLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 3 1 (by simp [FGraph.loops]) (cut_data_antiCtQuark f).2.2.1
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtQuarkLeft f R j)
        rwa [(coeff_antiCtQuarkLeft f R).2.2.1 j] at this)
      (eikCoord_antiCtHandbags f).2.2.1 (fun R => let ⟨C1, C2, C3, C4⟩ := coeff_antiCtQuarkLeft f R; ⟨C1, C2, C3, C4, (coeff_3_1_antiCtQuarkLeft f R).1, (coeff_3_1_antiCtQuarkLeft f R).2⟩) (Or.inr rfl)
      (fun k hk R R' L L' η d m0 m1 m2 m3 => by
      rw [preIntegrandD_antiCtQuarkLeft f k hk R _ rfl, preIntegrandD_antiCtQuarkLeft f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2, m3])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_antiCtQuarkLeft f k R) σV σH i x Q μ ε
  · have hD := antiCtQuarkRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
    exact evalD_disExpr_relabel_of_handbag D ct T f hΓ' 2 0 1 7 1 (by simp [FGraph.loops]) (cut_data_antiCtQuark f).2.2.2
      (fun R j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtQuarkRight f R j)
        rwa [(coeff_antiCtQuarkRight f R).2.2.1 j] at this)
      (eikCoord_antiCtHandbags f).2.2.2 (fun R => let ⟨C1, C2, C3, C4⟩ := coeff_antiCtQuarkRight f R; ⟨C1, C2, C3, C4, (coeff_7_1_antiCtQuarkRight f R).1, (coeff_7_1_antiCtQuarkRight f R).2⟩) (Or.inr rfl)
      (fun k hk R R' L L' η d m0 m1 m2 m3 => by
      rw [preIntegrandD_antiCtQuarkRight f k hk R _ rfl, preIntegrandD_antiCtQuarkRight f k hk R' _ rfl]
      dsimp only
      rw [m0, m1, m2, m3])
      rfl (by simp (config := {decide := true})) hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
      (fun k R => onShellInsertion_antiCtQuarkRight f k R) σV σH i x Q μ ε

end DISFact.CtGraphs
