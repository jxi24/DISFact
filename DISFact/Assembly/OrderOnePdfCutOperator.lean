import DISFact.Assembly.OrderOnePdfVanish
import DISFact.Assembly.OrderOneTargetOnlyClassify

/-! # Target-only insertions attached to an operator across the cut (B90 (A))

In a PDF graph whose `qqg` vertex takes two legs from the target and is joined to an operator by a
cut quark line, conservation at the operator pins the plus momentum of that line, flowing from the
left of the cut to the right, to `−ξP⁺ < 0`. The cut Jacobian [GE.E14a] then contains `θ(p⁺) = 0`. -/

namespace DISFact

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s2.z50]** Almost every loop momentum of [GE.E31a] has its pinned plus component. -/
theorem ae_pinMeasure_plus {ι : Type*} [Fintype ι] (pin : ι → Option ℝ) (i : ι) {x : ℝ}
    (h : pin i = some x) : ∀ᵐ ℓ ∂pinMeasure pin, (ℓ i).1 = x := by
  classical
  let μ : ι → Measure LF.Momentum := fun i => match pin i with
    | some x => (Measure.dirac x).prod volume
    | none => volume
  haveI hsf : ∀ i, SigmaFinite (μ i) := by
    intro i; dsimp only [μ]; split <;> infer_instance
  have h1 : ∀ᵐ k ∂(μ i), k.1 = x := by
    dsimp only [μ]
    rw [h]
    have h0 : ∀ᵐ a ∂(Measure.dirac x : Measure ℝ), a = x := by
      rw [ae_dirac_eq]; rfl
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have h2 := (Measure.quasiMeasurePreserving_eval μ i).ae h1
  exact h2

/-- **[P4.h8.s2.z51]** The cut Jacobian [GE.E14a] vanishes if an ordinary cut line carries the
opposite of a loop momentum with positive plus component. -/
theorem cutJac_eq_zero_of_neg {Γ : CutGraph nf} (t : Term Γ) (hp : t.hardPlus = none)
    (c : Fin Γ.g.nH) (hc : c ∈ cutReps (Γ := Γ)) (j : Fin Γ.g.loops)
    (hl : t.route.loopCoeff c = -Pi.single j 1) (hq : t.route.qCoeff c = 0) (ℓ : LoopMomenta Γ)
    (hℓ : 0 < (ℓ j).1) : cutJac t ℓ = 0 := by
  classical
  obtain ⟨i, hi⟩ := List.get_of_mem hc
  have hplus : (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (fullOf ℓ 0)).plus =
      -(ℓ j).1 := by
    rw [hi]
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hl, hq, fullOf, Pi.single_apply]
  unfold cutJac
  rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  rw [if_neg (by simp [hardCutOf, hp]), hplus, LF.cutFactor, if_neg (by linarith)]

/-- **[P4.h8.s2.z48]** An order-one target-only insertion whose `qqg` vertex is joined to an
operator by a cut quark line [P4.h8.s2.z45] has value `0`. Kinematic, not a scope statement: the
graph is in the scope of [GE.E32], but momentum conservation at the operator pins the cut line's
plus momentum, flowing left to right, to `−ξP⁺ < 0`, so its factor `θ(p⁺)` [GE.E14a] is `0`. -/
theorem pdfGraphValue_one_eq_zero_of_cutOperatorLine {th : QCDTheory} {D : DimReg}
    (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ) (f : Fin th.nf) (anti : Bool)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : IsTargetOnlyInsertion Γ) (hc : HasCutOperatorLine Γ) (ε : ℂ) :
    pdfGraphValue th D ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  classical
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h1⟩ := hΓ
  obtain ⟨X⟩ := exists_orderOnePdfData f anti hP h1
  have pinv := Γ.g.pair_invol
  obtain ⟨x', f', s, t, g, kx, hvs, hvt, hvg, hsu, hgu, hfg, hfs, hft, hatx⟩ :=
    targetOnly_legs hP.wf hI
  have hxX : ∀ v k, Γ.g.kind v = .qqg k → v = X.x := by
    intro v k kv
    rcases X.cover v with h | h | h | h
    · rw [h, (X.ht _).2 rfl] at kv; cases kv
    · rw [h, X.kp] at kv; cases kv
    · rw [h, X.kq] at kv; cases kv
    · exact h
  have hx' := hxX x' f' kx
  subst hx'
  obtain ⟨t', a, ⟨k, kt'⟩, kop, hcut⟩ := hc
  have htt : t' = t := by
    rcases hatx t' (hxX _ k kt') with h | h | h
    · rw [h, hsu] at kop; cases kop
    · exact h
    · rw [h, hgu] at kop; cases kop
  subst htt
  have hee := X.pair_ep hP (by rw [kx]; simp)
  have hfpt : CutGraph.isQuarkLike (Γ.g.field (Γ.g.pair t')) := by
    rw [hP.wf.dual, hft]; rcases hfs with h | h <;> rw [h] <;> trivial
  have hopv : Γ.g.vtx (Γ.g.pair t') = X.p ∨ Γ.g.vtx (Γ.g.pair t') = X.q := by
    rcases X.cover (Γ.g.vtx (Γ.g.pair t')) with h | h | h | h
    · rw [h, (X.ht _).2 rfl] at kop; cases kop
    · exact .inl h
    · exact .inr h
    · rw [h, kx] at kop; cases kop
  have hyt : Γ.g.pair t' = X.yp ∨ Γ.g.pair t' = X.yq := by
    rcases hopv with h | h
    · rcases X.atp _ h with e | e
      · exact .inl e
      · rw [e, X.fep] at hfpt; exact hfpt.elim
    · rcases X.atq _ h with e | e
      · exact .inr e
      · rw [e, X.feq] at hfpt; exact hfpt.elim
  obtain ⟨h, hw, hl⟩ := exists_cutWilson_left hP
  obtain ⟨R, hR, ⟨i, hi⟩, hq⟩ := routing_pdf_cutWilson hP h hw hl
  have hR' : routing Γ = some R := hR
  have hcoord : R.loopCoeff h = Pi.single i 1 := by rw [← hi]; exact R.coord_loop i
  have hhe : Γ.IsCutEikonal h := (Canon.cutWilson_iff Γ h).1 hw
  obtain ⟨o1, o2⟩ := X.loopCoeff_op R
  -- the cut Wilson half-edge on the left is `ep` or `eq`
  have hhop : h = X.ep ∨ h = X.eq := by
    rcases X.cover (Γ.g.vtx h) with e | e | e | e
    · exact absurd ((X.ht _).2 e) (pdf_eikonal_not_target hP hhe.2)
    · rcases X.atp _ e with e' | e'
      · have := X.fyp; rw [← e', hhe.2] at this; exact this.elim
      · exact .inl e'
    · rcases X.atq _ e with e' | e'
      · have := X.fyq; rw [← e', hhe.2] at this; exact this.elim
      · exact .inr e'
    · have := field_mem_signature hP.wf (by rw [kx]; simp) (by rw [kx]; rfl) e
      rw [hhe.2] at this; simp at this
  have hepq : R.loopCoeff X.eq = -R.loopCoeff X.ep := by rw [← hee, R.pair_loop]
  have hsides : Γ.side (Γ.g.vtx X.ep) ≠ Γ.side (Γ.g.vtx X.eq) := by
    rcases hhop with e | e
    · have := hhe.1.2.2; rw [e, hee] at this; exact this
    · have := hhe.1.2.2
      rw [e, ← hee, pinv] at this
      rw [← hee]; exact this.symm
  -- the left half of the cut quark line carries minus the pinned loop
  obtain ⟨c, hcr, hcl⟩ : ∃ c ∈ cutReps (Γ := Γ), R.loopCoeff c = -Pi.single i 1 := by
    have hcutC : Canon.isCut Γ t' = true := by
      simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using hcut
    have hcutC' : Canon.isCut Γ (Γ.g.pair t') = true := by
      have := hcut
      simp only [CutGraph.IsCut] at this
      simp only [Canon.isCut, pinv]
      simpa [and_assoc] using ⟨this.2.1, this.1, this.2.2.symm⟩
    have hne1 : Γ.g.field t' ≠ .eikonal := by
      rw [hft]; rcases hfs with h | h <;> rw [h] <;> simp [FieldKind.dual]
    have hne2 : Γ.g.field (Γ.g.pair t') ≠ .eikonal := by
      intro h; rw [h] at hfpt; exact hfpt
    have hmem : ∀ e, Canon.isCut Γ e = true → Γ.side (Γ.g.vtx e) = true →
        Γ.g.field e ≠ .eikonal → e ∈ cutReps (Γ := Γ) := by
      intro e h1 h2 h3
      simp [cutReps, h1, h2, h3]
    have hyside : ∀ y e, Γ.g.vtx y = Γ.g.vtx e → Γ.g.pair t' = y →
        R.loopCoeff e = -R.loopCoeff y → (h = e ∨ (R.loopCoeff e = -R.loopCoeff h ∧
          Γ.side (Γ.g.vtx e) = false)) → ∃ c ∈ cutReps (Γ := Γ),
          R.loopCoeff c = -Pi.single i 1 := by
      intro y e hye hty hco hcase
      have hy : R.loopCoeff y = -R.loopCoeff e := by rw [hco, neg_neg]
      rcases hcase with rfl | ⟨h', hs⟩
      · refine ⟨y, ?_, by rw [hy, hcoord]⟩
        rw [← hty]
        exact hmem _ hcutC' (by rw [hty, hye]; exact hl) hne2
      · refine ⟨t', ?_, ?_⟩
        · refine hmem _ hcutC ?_ hne1
          have := hcut.2.2
          rw [hty, hye, hs] at this
          simpa using this
        · have : R.loopCoeff t' = -R.loopCoeff y := by rw [← hty, R.pair_loop, neg_neg]
          rw [this, hy, h', neg_neg, hcoord]
    rcases hyt with e | e
    · refine hyside X.yp X.ep (by rw [X.hyp, X.hep]) e o1 ?_
      rcases hhop with e' | e'
      · exact .inl e'
      · refine .inr ⟨by rw [e', hepq, neg_neg], ?_⟩
        rw [e'] at hl; rw [hl] at hsides; simpa using hsides
    · refine hyside X.yq X.eq (by rw [X.hyq, X.heq]) e o2 ?_
      rcases hhop with e' | e'
      · refine .inr ⟨by rw [e', hepq], ?_⟩
        rw [e'] at hl; rw [hl] at hsides; simpa using hsides.symm
      · exact .inl e'
  -- every line carries the momentum of a target leg, so there is no hard loop
  obtain ⟨y1, y2⟩ := X.pair_y hP
  have hnox : ∀ y, Γ.g.vtx (Γ.g.pair y) = X.x → Γ.g.vtx y ≠ X.u → y = Γ.g.pair t' := by
    intro y hy hyu
    rcases hatx _ hy with e | e | e
    · rw [← e, pinv, X.ht] at hsu; exact absurd hsu hyu
    · rw [← e, pinv]
    · rw [← e, pinv, X.ht] at hgu; exact absurd hgu hyu
  have htl : ∀ e, ∃ w, Γ.g.kind (Γ.g.vtx w) = .target ∧
      (R.loopCoeff e = R.loopCoeff w ∨ R.loopCoeff e = -R.loopCoeff w) := by
    have hpr : ∀ e, R.loopCoeff e = -R.loopCoeff (Γ.g.pair e) := fun e => by
      rw [R.pair_loop, neg_neg]
    -- the operator not joined to `x` returns to the target
    obtain ⟨w, hwT, hwh⟩ : ∃ w, Γ.g.kind (Γ.g.vtx w) = .target ∧
        (R.loopCoeff X.ep = R.loopCoeff w ∨ R.loopCoeff X.ep = -R.loopCoeff w) := by
      have hpq : X.yp ≠ X.yq := fun h => X.hpq (by rw [← X.hyp, h, X.hyq])
      rcases hyt with e | e
      · refine ⟨Γ.g.pair X.yq, ?_, ?_⟩
        · rcases y2 with h' | h' | h'
          · exact (X.ht _).2 h'
          · exact (X.not_closed hP (by rw [← h', pinv]) hee).elim
          · exact absurd ((hnox _ h' (by rw [X.hyq]; exact X.huq.symm)).trans e) hpq.symm
        · right; rw [R.pair_loop, neg_neg]
          have := hepq; rw [o2] at this
          rw [← neg_neg (R.loopCoeff X.ep), ← this, neg_neg]
      · refine ⟨Γ.g.pair X.yp, ?_, ?_⟩
        · rcases y1 with h' | h' | h'
          · exact (X.ht _).2 h'
          · exact (X.not_closed hP h' hee).elim
          · exact absurd ((hnox _ h' (by rw [X.hyp]; exact X.hup.symm)).trans e) hpq
        · left; rw [R.pair_loop, o1]
    have hE : ∀ e, R.loopCoeff e = R.loopCoeff X.ep ∨ R.loopCoeff e = -R.loopCoeff X.ep →
        ∃ w, Γ.g.kind (Γ.g.vtx w) = .target ∧
          (R.loopCoeff e = R.loopCoeff w ∨ R.loopCoeff e = -R.loopCoeff w) := by
      intro e he
      refine ⟨w, hwT, ?_⟩
      rcases he with he | he <;> rcases hwh with h' | h' <;> rw [he, h'] <;> simp
    have hyp' : R.loopCoeff X.yp = -R.loopCoeff X.ep := by rw [o1, neg_neg]
    have hyq' : R.loopCoeff X.yq = R.loopCoeff X.ep := by
      rw [← neg_neg (R.loopCoeff X.yq), ← o2, hepq, neg_neg]
    intro e
    rcases X.cover (Γ.g.vtx e) with h' | h' | h' | h'
    · exact ⟨e, (X.ht _).2 h', .inl rfl⟩
    · rcases X.atp _ h' with e' | e' <;> rw [e']
      · exact hE _ (.inr hyp')
      · exact hE _ (.inl rfl)
    · rcases X.atq _ h' with e' | e' <;> rw [e']
      · exact hE _ (.inl hyq')
      · exact hE _ (.inr hepq)
    · rcases hatx _ h' with e' | e' | e' <;> rw [e']
      · exact ⟨_, hsu, .inr (hpr _)⟩
      · refine hE _ ?_
        rw [hpr t']
        rcases hyt with h'' | h'' <;> rw [h'']
        · left; rw [hyp', neg_neg]
        · right; rw [hyq']
      · exact ⟨_, hgu, .inr (hpr _)⟩
  have hnone : ∀ j c', hardShape R ≠ .one j c' := by
    intro j c' hs
    obtain ⟨hann, hcj, -⟩ := hardShape_one_spec hs
    obtain ⟨w, hwT, hw'⟩ := htl (R.coord j)
    have h0 : ∑ k, R.loopCoeff w k * c' k = 0 := by
      have := List.all_eq_true.1 hann w (List.mem_finRange w)
      simpa [hwT] using this
    have h1 : ∑ k, R.loopCoeff (R.coord j) k * c' k = c' j := by
      rw [R.coord_loop]; simp [Pi.single_apply]
    apply hcj
    rw [← h1]
    rcases hw' with e | e <;> rw [e]
    · exact h0
    · simpa using h0
  unfold pdfGraphValue pdfExpr
  rw [hR']
  dsimp only
  split_ifs
  · simp
  simp only [evalD, Finsupp.linearCombination_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ rfl]
  set tm : Term Γ := Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, x, μr, μr,
    some (orderOneParton f anti, (x : ℝ)), false⟩ R with htm
  have hrt : tm.route = R := rfl
  have hpin : pinPlus tm i = some ((x : ℝ) * T.Pplus) := by
    have he : eikCoord R i = true := by
      have := hw
      simpa [eikCoord, hi, Canon.cutWilson] using this
    simp [pinPlus, hrt, he, hi, hq, hl, htm, Term.base]
  have hpos : 0 < (x : ℝ) * T.Pplus := mul_pos x.2.1 T.Pplus_pos
  have hint : ∀ η : ℝ,
      ∫ ℓ : LoopMomenta Γ, termEvalDAt tm false 0 0 ℓ η ε ∂pinMeasure (pinPlus tm) = 0 := by
    intro η
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pinMeasure_plus (pinPlus tm) i hpin] with ℓ hℓ
    have hJ : cutJac tm ℓ = 0 :=
      cutJac_eq_zero_of_neg tm rfl c hcr i hcl (hq c) ℓ (by rw [hℓ]; exact hpos)
    simp [termEvalDAt, hJ]
  unfold termEvalDBare
  split_ifs
  · rfl
  · cases hs : hardShape tm.route with
    | tree =>
      simp only [hint]
      rw [(tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).limUnder_eq, mul_zero]
    | one j c' => exact absurd hs (hnone j c')
    | other => simp

end DISFact
