import DISFact.Assembly.OrderOneClassify
import DISFact.Assembly.OrderOnePdfColor
import DISFact.Assembly.OrderOnePdfVanish
import DISFact.Assembly.OrderOnePdfCutOperator
import DISFact.Renorm.Hypotheses

/-! # PDF side of the order-one classification

The order-one bare PDF graph sum for a quark or antiquark regroups into the two labelling
classes of the one-emission Wilson representatives [P4.h8.d2]. -/

namespace DISFact

open Filter Set Topology
open _root_.DISFact.GE CtGraphs

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h8.s2.z32]** A PDF term whose graph has a `ggg` or ghost vertex is outside the scope of
the PDF chain [GE.E32], so its pre-integrand [GE.E26a] is `0`. This does not use the colour factor
[GE.E25] of these vertices (B85 (A)). -/
theorem pdfPreIntegrandD_eq_zero_of_gluonic {nf : ℕ} {Γ : CutGraph nf} (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost) (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (d : ℂ) : pdfPreIntegrandD t H η d = 0 := by
  have hc : pdfChain t = none := by
    unfold pdfChain
    dsimp only
    split
    · split
      · split
        · split
          · rw [ite_eq_right_iff]
            intro h
            exfalso
            have hall := (Bool.and_eq_true _ _ ▸ h).2
            rw [List.all_eq_true] at hall
            have := hall v (List.mem_finRange v)
            rcases hv with hv | hv <;> simp [hv, isPdfOp] at this
          · rfl
        · rfl
      · rfl
    · rfl
  unfold pdfPreIntegrandD
  rw [hc]

/-- **[P4.h8.s2.z33]** An order-one quark or antiquark PDF graph with a `ggg` or ghost vertex has
value `0`, for every `ε` and every functional `D`. The pre-integrand vanishes by [P4.h8.s2.z32];
the only possible hard loop is a self-loop at the vertex, which has a single breakpoint
([P4.h8.s2.z25]). -/
theorem pdfGraphValue_one_eq_zero_of_gluonic (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (x μr : ℝ) (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : ∃ v, Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost) (ε : ℂ) :
    pdfGraphValue th D ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  classical
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h1⟩ := hΓ
  obtain ⟨X⟩ := exists_orderOnePdfData f anti hP h1
  obtain ⟨v, hv⟩ := hI
  have hvx : v = X.x := by
    rcases X.cover v with h | h | h | h
    · rw [h, (X.ht _).2 rfl] at hv; simp at hv
    · rw [h, X.kp] at hv; simp at hv
    · rw [h, X.kq] at hv; simp at hv
    · exact h
  subst hvx
  have hxe : Γ.g.kind X.x ≠ .eikonalG := by rcases hv with h | h <;> rw [h] <;> simp
  have hee := X.pair_ep hP hxe
  -- species at the interaction vertex
  have hsp : ∀ z, Γ.g.vtx z = X.x → ¬ CutGraph.isQuarkLike (Γ.g.field z) ∧
      Γ.g.field z ≠ .eikonal := by
    intro z hz
    rcases hv with k | k
    · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) hz
      simp at this; rw [this]; simp [CutGraph.isQuarkLike]
    · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) hz
      simp at this
      rcases this with h | h | h <;> rw [h] <;> simp [CutGraph.isQuarkLike]
  have hcard : (Γ.g.halfEdgesAt X.x).card = 3 := by
    rcases hv with k | k
    · rcases hP.wf.signature X.x _ (by rw [k]; rfl) with h | ⟨b, hb, -⟩
      · have := congrArg Multiset.card h; simpa using this
      · rw [k] at hb; cases hb
    · rcases hP.wf.signature X.x _ (by rw [k]; rfl) with h | ⟨b, hb, -⟩
      · have := congrArg Multiset.card h; simpa using this
      · rw [k] at hb; cases hb
  have pinv := Γ.g.pair_invol
  have hyy : Γ.g.pair X.yp ≠ X.yq := fun h => X.not_closed hP h hee
  obtain ⟨y1, y2⟩ := X.pair_y hP
  have hyp : Γ.g.vtx (Γ.g.pair X.yp) = X.u := by
    rcases y1 with h | h | h
    · exact h
    · exact absurd h hyy
    · exact absurd (X.quark_pair hP X.fyp).1 (hsp _ h).1
  have hyq : Γ.g.vtx (Γ.g.pair X.yq) = X.u := by
    rcases y2 with h | h | h
    · exact h
    · exact absurd (by rw [← h, pinv]) hyy
    · exact absurd (X.quark_pair hP X.fyq).1 (hsp _ h).1
  -- a leg of the interaction vertex ends at the target or at the vertex itself
  have hxx : ∀ e, Γ.g.vtx e = X.x → Γ.g.vtx (Γ.g.pair e) = X.u ∨ Γ.g.vtx (Γ.g.pair e) = X.x := by
    intro e he
    have hq : ∀ y, Γ.g.pair e = y → CutGraph.isQuarkLike (Γ.g.field y) → False := by
      intro y hy hf
      have := (X.quark_pair hP hf).1
      rw [← hy, pinv] at this
      exact (hsp e he).1 this
    have hk : ∀ y, Γ.g.pair e = y → Γ.g.field y = .eikonal → False := by
      intro y hy hf
      have := hP.wf.dual y
      rw [← hy, pinv, hy, hf] at this
      exact (hsp e he).2 this
    rcases X.cover (Γ.g.vtx (Γ.g.pair e)) with h | h | h | h
    · exact .inl h
    · rcases X.atp _ h with h' | h'
      exacts [(hq _ h' X.fyp).elim, (hk _ h' X.fep).elim]
    · rcases X.atq _ h with h' | h'
      exacts [(hq _ h' X.fyq).elim, (hk _ h' X.feq).elim]
    · exact .inr h
  have hloop : ∃ b, ∀ e, Γ.g.vtx e = X.x →
      e = b ∨ e = Γ.g.pair b ∨ Γ.g.vtx (Γ.g.pair e) = X.u := by
    by_cases hb : ∃ b, Γ.g.vtx b = X.x ∧ Γ.g.vtx (Γ.g.pair b) = X.x
    · obtain ⟨b, hb, hb'⟩ := hb
      refine ⟨b, fun e he => ?_⟩
      rcases hxx e he with h | h
      · exact .inr (.inr h)
      · by_contra hne
        push_neg at hne
        have hne3 : Γ.g.pair e ≠ b := fun h' => hne.2.1 (by rw [← h', pinv])
        have hne4 : Γ.g.pair e ≠ Γ.g.pair b := fun h' => hne.1 (by rw [← pinv e, h', pinv])
        have h4 : ({e, Γ.g.pair e, b, Γ.g.pair b} : Finset (Fin Γ.g.nH)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using (hP.wf.no_external b).symm
          · simp [hne3, hne4]
          · simp [hne.1, hne.2.1, (hP.wf.no_external e).symm]
        have hsub : ({e, Γ.g.pair e, b, Γ.g.pair b} : Finset (Fin Γ.g.nH)) ⊆
            Γ.g.halfEdgesAt X.x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        omega
    · push_neg at hb
      exact ⟨X.yp, fun e he => .inr (.inr ((hxx e he).resolve_right (hb e he)))⟩
  obtain ⟨b, hb⟩ := hloop
  exact pdfGraphValue_eq_zero_of_single_line D ct T hP
    (pdfPreIntegrandD_eq_zero_of_gluonic X.x hv)
    (fun R _ j c hs => ⟨b, loopCoeff_of_target_like b (X.target_like b hyp hyq hb R) hs⟩) x μr ε

/-- **[P4.h8.s2.z49]** An order-one PDF graph whose `qqg` vertex hangs on the target alone
[P4.h8.s2.z46] has value `0`, for every `ε` and every `D`. **By scope:** the target has five legs,
outside the chain [GE.E32]. Like `ggg` ([P4.h8.s2.z7]) it is a target self-interaction, excluded by
`photon_reach` [G.20] on the DIS side and left to Q-PDF-self on the PDF side (B90). -/
theorem pdfGraphValue_one_eq_zero_of_targetSelfVertex (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (x μr : ℝ) (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1) (hI : HasTargetSelfVertex Γ) (ε : ℂ) :
    pdfGraphValue th D ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  classical
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h1⟩ := hΓ
  obtain ⟨X⟩ := exists_orderOnePdfData f anti hP h1
  obtain ⟨x', f', kx, hx⟩ := hI
  have hxX : x' = X.x := by
    rcases X.cover x' with h | h | h | h
    · rw [h, (X.ht _).2 rfl] at kx; cases kx
    · rw [h, X.kp] at kx; cases kx
    · rw [h, X.kq] at kx; cases kx
    · exact h
  subst hxX
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hee := X.pair_ep hP (by rw [kx]; simp)
  have hyy : Γ.g.pair X.yp ≠ X.yq := fun h => X.not_closed hP h hee
  have hxl : ∀ y, Γ.g.vtx (Γ.g.pair y) = X.x → Γ.g.vtx y = X.u := by
    intro y hy
    have := (X.ht _).1 (hx _ hy)
    rwa [pinv] at this
  obtain ⟨y1, y2⟩ := X.pair_y hP
  have hyp : Γ.g.vtx (Γ.g.pair X.yp) = X.u := by
    rcases y1 with h | h | h
    · exact h
    · exact absurd h hyy
    · exact absurd ((hxl _ h).symm.trans X.hyp) X.hup
  have hyq : Γ.g.vtx (Γ.g.pair X.yq) = X.u := by
    rcases y2 with h | h | h
    · exact h
    · exact absurd (by rw [← h, pinv]) hyy
    · exact absurd ((hxl _ h).symm.trans X.hyq) X.huq
  obtain ⟨a, b, c, hva, hvb, hvc, hfa, hfb, hfc, -⟩ := orderOne_qqg_legs hP.wf kx
  have hab : a ≠ b := by rintro rfl; rw [hfa] at hfb; cases hfb
  have hay : ∀ {z y}, Γ.g.vtx z = X.x → Γ.g.vtx y = X.p → z ≠ y := by
    rintro z y hz hy rfl; exact X.hxp (hz.symm.trans hy)
  have hbq : ∀ {z y}, Γ.g.vtx z = X.x → Γ.g.vtx y = X.q → z ≠ y := by
    rintro z y hz hy rfl; exact X.hxq (hz.symm.trans hy)
  have hpq : X.yp ≠ X.yq := fun h => X.hpq (by rw [← X.hyp, h, X.hyq])
  have hlen : ∀ vT, Γ.g.kind vT = .target → 4 ≤ (hList Γ vT).length := by
    intro vT hvT
    obtain rfl := (X.ht vT).1 hvT
    have hnd : (hList Γ X.u).Nodup := (List.nodup_finRange _).filter _
    have hm : ∀ z, Γ.g.vtx z = X.u → z ∈ hList Γ X.u := by
      intro z hz; simp [hList, hz]
    have h4 : ({Γ.g.pair a, Γ.g.pair b, Γ.g.pair X.yp, Γ.g.pair X.yq} :
        Finset (Fin Γ.g.nH)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using fun h => hpq (pinj h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hay hvb X.hyp (pinj h), fun h => hbq hvb X.hyq (pinj h)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hab (pinj h), fun h => hay hva X.hyp (pinj h),
          fun h => hbq hva X.hyq (pinj h)⟩
    rw [← List.toFinset_card_of_nodup hnd, ← h4]
    refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact hm _ ((X.ht _).1 (hx _ hva))
    · exact hm _ ((X.ht _).1 (hx _ hvb))
    · exact hm _ hyp
    · exact hm _ hyq
  have h0 : ∀ (t : Term Γ) H η d, pdfPreIntegrandD t H η d = 0 := by
    intro t H η d
    have hc : pdfChain t = none := by
      unfold pdfChain
      dsimp only
      split
      · next vT hpdf hvT =>
        have hk : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
        have h4 := hlen vT hk
        split
        · split
          · split
            · rw [ite_eq_right_iff]
              intro h
              exfalso
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, pdfThreeLegTarget] at h
              omega
            · rfl
          · rfl
        · rfl
      · rfl
    unfold pdfPreIntegrandD
    rw [hc]
  refine pdfGraphValue_eq_zero_of_single_line D ct T hP h0 (fun R hW j c hs => ?_) x μr ε
  exact ⟨X.yp, loopCoeff_of_target_like X.yp (fun e => X.target_like X.yp hyp hyq
    (fun e he => .inr (.inr ((X.ht _).1 (hx e he)))) R e) hs⟩

/-- **[P4.h8.s2.z5]** An order-one PDF graph whose target has a single gluon leg has value `0`
for small nonzero `ε`. Decision of the project lead, 2026-12-21: it vanishes by colour, for every
target (H3 targets may have gluon legs, so no target-leg mismatch is used). The quark line runs
from operator to operator and the colour line closes along the Wilson line; the only gluon
attachment is one generator, on the quark line (`qqg` vertex) or, when the parton legs join the
operators directly, on the Wilson line (`eikonalG` vertex). Both give `tr t^a = 0`
([P4.h8.s2.z20]). For an arbitrary functional `D` one also needs that no hard loop is integrated
by `D`: the only loop is the eikonal-cut loop. -/
theorem pdfGraphValue_one_eq_zero_of_targetSingleGluon (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : TargetSingleGluon Γ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  classical
  refine Filter.Eventually.of_forall fun ε => ?_
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h1⟩ := hΓ
  obtain ⟨X⟩ := exists_orderOnePdfData f anti hP h1
  obtain ⟨g, hg, hfg, hgu⟩ := hI
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hdual := hP.wf.dual
  have hne := hP.wf.no_external
  have hfpg : Γ.g.field (Γ.g.pair g) = .gluon := by rw [hdual, hfg]; rfl
  -- only gluons at the target
  have hnt : ∀ z, Γ.g.field z ≠ .gluon → Γ.g.vtx z ≠ X.u := by
    intro z hz h
    rw [hgu z ((X.ht _).2 h)] at hz; exact hz hfg
  have hyu : Γ.g.vtx (Γ.g.pair X.yp) ≠ X.u := hnt _ (X.quark_pair hP X.fyp).2.1
  have hyu' : Γ.g.vtx (Γ.g.pair X.yq) ≠ X.u := hnt _ (X.quark_pair hP X.fyq).2.1
  have hyne : X.yp ≠ X.yq := fun h => X.hpq (by rw [← X.hyp, h, X.hyq])
  have hene : X.ep ≠ X.eq := fun h => X.hpq (by rw [← X.hep, h, X.heq])
  obtain ⟨y1, y2⟩ := X.pair_y hP
  -- the structure of the closed colour line
  have hstr : ∃ s r c, Γ.g.vtx s = X.x ∧ Γ.g.vtx r = X.x ∧ Γ.g.vtx c = X.x ∧
      Γ.g.field c = .gluon ∧ (∀ z, Γ.g.vtx z = X.x → z = s ∨ z = r ∨ z = c) ∧
      ((∃ f, Γ.g.kind X.x = .qqg f) ∨ Γ.g.kind X.x = .eikonalG) ∧
      ((Γ.g.pair X.yp = s ∧ Γ.g.pair X.yq = r ∧ Γ.g.pair X.ep = X.eq) ∨
        (Γ.g.pair X.yp = X.yq ∧ Γ.g.pair X.ep = s ∧ Γ.g.pair X.eq = r)) := by
    have hnoq : (∀ z, Γ.g.vtx z = X.x → ¬ CutGraph.isQuarkLike (Γ.g.field z)) →
        Γ.g.pair X.yp = X.yq := by
      intro hz
      rcases y1 with h | h | h
      · exact absurd h hyu
      · exact h
      · exact absurd (X.quark_pair hP X.fyp).1 (hz _ h)
    have hgl : ∀ (_ : Γ.g.kind X.x = .ggg ∨ Γ.g.kind X.x = .ghost), False := by
      intro k
      refine X.not_closed hP (hnoq fun z hz => ?_)
        (X.pair_ep hP (by rcases k with k | k <;> rw [k] <;> simp))
      rcases k with k | k
      · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) hz
        simp at this; rw [this]; simp [CutGraph.isQuarkLike]
      · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) hz
        simp at this
        rcases this with h | h | h <;> rw [h] <;> simp [CutGraph.isQuarkLike]
    rcases X.kx with ⟨f', k⟩ | k | k | k
    · obtain ⟨s, r, c, hs, hr, hc, fs, fr, fc, hat⟩ := orderOne_qqg_legs hP.wf k
      have hee := X.pair_ep hP (by rw [k]; simp)
      have hyy : Γ.g.pair X.yp ≠ X.yq := fun h => X.not_closed hP h hee
      have h1' := (y1.resolve_left hyu).resolve_left hyy
      have h2' := (y2.resolve_left hyu').resolve_left fun h => hyy (by rw [← h, pinv])
      have hc1 : Γ.g.pair X.yp ≠ c := fun h => (X.quark_pair hP X.fyp).2.1 (by rw [h, fc])
      have hc2 : Γ.g.pair X.yq ≠ c := fun h => (X.quark_pair hP X.fyq).2.1 (by rw [h, fc])
      rcases hat _ h1' with e1 | e1 | e1 <;> rcases hat _ h2' with e2 | e2 | e2
      · exact absurd (pinj (e1.trans e2.symm)) hyne
      · exact ⟨s, r, c, hs, hr, hc, fc, hat, .inl ⟨f', k⟩, .inl ⟨e1, e2, hee⟩⟩
      · exact absurd e2 hc2
      · exact ⟨r, s, c, hr, hs, hc, fc, fun z hz => by rcases hat z hz with h | h | h <;> simp [h],
          .inl ⟨f', k⟩, .inl ⟨e1, e2, hee⟩⟩
      · exact absurd (pinj (e1.trans e2.symm)) hyne
      · exact absurd e2 hc2
      all_goals exact absurd e1 hc1
    · exact (hgl (.inl k)).elim
    · exact (hgl (.inr k)).elim
    · obtain ⟨s, r, c, hs, hr, hc, fs, fr, fc, hat⟩ := orderOne_eikonalG_legs hP.wf k
      have hyy : Γ.g.pair X.yp = X.yq := hnoq fun z hz => by
        rcases hat z hz with h | h | h <;> rw [h] <;>
          simp only [fs, fr, fc, CutGraph.isQuarkLike, not_false_iff]
      have hee : Γ.g.pair X.ep ≠ X.eq := fun h => X.not_closed hP hyy h
      have hfe : Γ.g.field (Γ.g.pair X.ep) = .eikonal := by rw [hdual, X.fep]; rfl
      have hfe' : Γ.g.field (Γ.g.pair X.eq) = .eikonal := by rw [hdual, X.feq]; rfl
      have h1' : Γ.g.vtx (Γ.g.pair X.ep) = X.x := by
        rcases X.cover (Γ.g.vtx (Γ.g.pair X.ep)) with h | h | h | h
        · exact absurd h (hnt _ (by rw [hfe]; simp))
        · rcases X.atp _ h with e | e
          · have := X.fyp; rw [← e, hfe] at this; exact this.elim
          · exact absurd e (hne _)
        · rcases X.atq _ h with e | e
          · have := X.fyq; rw [← e, hfe] at this; exact this.elim
          · exact absurd e hee
        · exact h
      have h2' : Γ.g.vtx (Γ.g.pair X.eq) = X.x := by
        rcases X.cover (Γ.g.vtx (Γ.g.pair X.eq)) with h | h | h | h
        · exact absurd h (hnt _ (by rw [hfe']; simp))
        · rcases X.atp _ h with e | e
          · have := X.fyp; rw [← e, hfe'] at this; exact this.elim
          · exact absurd (by rw [← e, pinv]) hee
        · rcases X.atq _ h with e | e
          · have := X.fyq; rw [← e, hfe'] at this; exact this.elim
          · exact absurd e (hne _)
        · exact h
      have hc1 : Γ.g.pair X.ep ≠ c := fun h => by rw [h, fc] at hfe; cases hfe
      have hc2 : Γ.g.pair X.eq ≠ c := fun h => by rw [h, fc] at hfe'; cases hfe'
      rcases hat _ h1' with e1 | e1 | e1 <;> rcases hat _ h2' with e2 | e2 | e2
      · exact absurd (pinj (e1.trans e2.symm)) hene
      · exact ⟨s, r, c, hs, hr, hc, fc, hat, .inr k, .inr ⟨hyy, e1, e2⟩⟩
      · exact absurd e2 hc2
      · exact ⟨r, s, c, hr, hs, hc, fc, fun z hz => by rcases hat z hz with h | h | h <;> simp [h],
          .inr k, .inr ⟨hyy, e1, e2⟩⟩
      · exact absurd (pinj (e1.trans e2.symm)) hene
      · exact absurd e2 hc2
      all_goals exact absurd e1 hc1
  obtain ⟨s, r, c, hs, hr, hc, fc, hat, hkx, hring⟩ := hstr
  -- the closed line: all fundamental half-edges off the target
  set S : Finset (Fin Γ.g.nH) := Finset.univ.filter fun h =>
    IsFund (Γ.g.field h) ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target with hSdef
  have hmem : ∀ h, h ∈ S ↔ IsFund (Γ.g.field h) ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target := by
    intro h; simp [hSdef]
  have hfd : ∀ h, IsFund (Γ.g.field h) → IsFund (Γ.g.field (Γ.g.pair h)) := by
    intro h hh
    rw [hdual]
    cases hf : Γ.g.field h <;> simp [hf, IsFund, CutGraph.isQuarkLike, FieldKind.dual] at hh ⊢
  have hfng : ∀ h, IsFund (Γ.g.field h) → Γ.g.field h ≠ .gluon := by
    intro h hh h'; rw [h'] at hh; simp [IsFund, CutGraph.isQuarkLike] at hh
  have hyS : X.yp ∈ S ∧ X.ep ∈ S ∧ X.yq ∈ S ∧ X.eq ∈ S := by
    refine ⟨(hmem _).2 ⟨.inl X.fyp, ?_⟩, (hmem _).2 ⟨.inr X.fep, ?_⟩,
      (hmem _).2 ⟨.inl X.fyq, ?_⟩, (hmem _).2 ⟨.inr X.feq, ?_⟩⟩
    · rw [X.hyp, X.kp]; simp
    · rw [X.hep, X.kp]; simp
    · rw [X.hyq, X.kq]; simp
    · rw [X.heq, X.kq]; simp
  obtain ⟨myp, mep, myq, meq⟩ := hyS
  have hcol : ∀ (t : Term Γ) (σ : Assign Γ), ∑ k : Fin 3, colorFactorD t (shiftOn S k σ) = 0 := by
    refine sum_colorFactorD_shiftOn hP (by cases anti <;> simp [orderOneParton]) S X.x hkx ?_
      (fun h hh => ((hmem h).1 hh).1) ?_ ?_ ?_ ?_
    · intro v
      rcases X.cover v with h | h | h | h
      · exact .inl ((X.ht v).2 h)
      · exact .inr (.inl ⟨_, by rw [h, X.kp]⟩)
      · exact .inr (.inl ⟨_, by rw [h, X.kq]⟩)
      · exact .inr (.inr h)
    · intro h hh
      have hf := hfd h ((hmem h).1 hh).1
      exact (hmem _).2 ⟨hf, fun h' => hnt _ (hfng _ hf) ((X.ht _).1 h')⟩
    · intro h hx hf
      exact (hmem _).2 ⟨hf, fun h' => X.hxu (by rw [← hx]; exact (X.ht _).1 h')⟩
    · intro h h' hv hop _
      obtain ⟨b, hb⟩ := hop
      rcases X.cover (Γ.g.vtx h) with e | e | e | e
      · rw [e, (X.ht _).2 rfl] at hb; cases hb
      · rcases X.atp h' (hv.symm.trans e) with rfl | rfl <;> assumption
      · rcases X.atq h' (hv.symm.trans e) with rfl | rfl <;> assumption
      · rw [e] at hb; rcases hkx with ⟨f', k⟩ | k <;> rw [k] at hb <;> cases hb
    · intro κ hA hB
      have b1 : κ X.yp = κ X.ep :=
        hB _ myp _ mep ⟨_, by rw [X.hyp, X.kp]⟩ (by rw [X.hyp, X.hep])
      have b2 : κ X.yq = κ X.eq :=
        hB _ myq _ meq ⟨_, by rw [X.hyq, X.kq]⟩ (by rw [X.hyq, X.heq])
      have a1 := hA _ myp
      have a2 := hA _ myq
      have a3 := hA _ mep
      have a4 := hA _ meq
      have hsr : κ s = κ r := by
        rcases hring with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · rw [← e1, ← a1, b1, a3, e3, ← b2, a2, e2]
        · rw [← e2, ← a3, ← b1, a1, e1, b2, a4, e3]
      have hin : ∀ h ∈ S, Γ.g.vtx h = X.x → κ h = κ s := by
        intro h hh hx
        rcases hat h hx with rfl | rfl | rfl
        · rfl
        · exact hsr.symm
        · exact absurd fc (hfng _ ((hmem _).1 hh).1)
      intro h hh h' hh' hx hx'
      rw [hin h hh hx, hin h' hh' hx']
  refine pdfGraphValue_eq_zero_of_single_line D ren.ct T hP
    (pdfPreIntegrandD_eq_zero_of_shift S (fun h hh => ((hmem h).1 hh).2) hcol) ?_ x μr ε
  -- the only loop is the eikonal-cut loop
  rintro R ⟨i, w, hi, hw⟩ j c' hs'
  exfalso
  obtain ⟨-, -, heik⟩ := hardShape_one_spec hs'
  have hgat : Γ.g.halfEdgesAt X.u = {g} := by
    ext z
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun h => hgu z ((X.ht _).2 h), by rintro rfl; exact (X.ht _).1 hg⟩
  have hg0 : R.loopCoeff g = 0 := by
    have := R.cons_loop X.u
    rwa [hgat, Finset.sum_singleton] at this
  have hpg : Γ.g.pair g = c := by
    have hx : Γ.g.vtx (Γ.g.pair g) = X.x := by
      rcases X.cover (Γ.g.vtx (Γ.g.pair g)) with h | h | h | h
      · exact absurd (hgu _ ((X.ht _).2 h)) (hne g)
      · rcases X.atp _ h with e | e
        · have := X.fyp; rw [← e, hfpg] at this; exact this.elim
        · have := X.fep; rw [← e, hfpg] at this; cases this
      · rcases X.atq _ h with e | e
        · have := X.fyq; rw [← e, hfpg] at this; exact this.elim
        · have := X.feq; rw [← e, hfpg] at this; cases this
      · exact h
    have hfs : ∀ z, z = s ∨ z = r → Γ.g.field z ≠ .gluon := by
      intro z hz
      have : ∃ y ∈ S, Γ.g.pair y = z := by
        rcases hring with ⟨e1, e2, -⟩ | ⟨-, e2, e3⟩ <;> rcases hz with rfl | rfl
        exacts [⟨_, myp, e1⟩, ⟨_, myq, e2⟩, ⟨_, mep, e2⟩, ⟨_, meq, e3⟩]
      obtain ⟨y, hy, rfl⟩ := this
      exact hfng _ (hfd _ ((hmem _).1 hy).1)
    rcases hat _ hx with h | h | h
    · exact absurd hfpg (h ▸ hfs s (.inl rfl))
    · exact absurd hfpg (h ▸ hfs r (.inr rfl))
    · exact h
  have hc0 : R.loopCoeff c = 0 := by rw [← hpg, R.pair_loop, hg0, neg_zero]
  have hsr0 : R.loopCoeff r = -R.loopCoeff s := by
    have hsr : s ≠ r := by
      rintro rfl
      rcases hring with ⟨e1, e2, -⟩ | ⟨-, e2, e3⟩
      · exact hyne (pinj (e1.trans e2.symm))
      · exact hene (pinj (e2.trans e3.symm))
    have hgl : ∀ z, z = s ∨ z = r → z ≠ c := by
      rintro z hz rfl
      have : ∃ y ∈ S, Γ.g.pair y = z := by
        rcases hring with ⟨e1, e2, -⟩ | ⟨-, e2, e3⟩ <;> rcases hz with rfl | rfl
        exacts [⟨_, myp, e1⟩, ⟨_, myq, e2⟩, ⟨_, mep, e2⟩, ⟨_, meq, e3⟩]
      obtain ⟨y, hy, rfl⟩ := this
      exact hfng _ (hfd _ ((hmem _).1 hy).1) fc
    have hxs : Γ.g.halfEdgesAt X.x = {s, r, c} := by
      ext z
      simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hat z, by rintro (rfl | rfl | rfl) <;> assumption⟩
    have := R.cons_loop X.x
    rw [hxs, Finset.sum_insert (by simp [hsr, hgl s (.inl rfl)]),
      Finset.sum_pair (hgl r (.inr rfl)), hc0, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  obtain ⟨o1, o2⟩ := X.loopCoeff_op R
  -- every line carries `0` or `±` the momentum of `yp`
  have hrow : ∀ e, R.loopCoeff e = 0 ∨ R.loopCoeff e = R.loopCoeff X.yp ∨
      R.loopCoeff e = -R.loopCoeff X.yp := by
    have q1 := R.pair_loop X.yp
    have q2 := R.pair_loop X.yq
    have q3 := R.pair_loop X.ep
    have q4 := R.pair_loop X.eq
    have hrs : (R.loopCoeff s = R.loopCoeff X.yp ∨ R.loopCoeff s = -R.loopCoeff X.yp) ∧
        (R.loopCoeff X.yq = R.loopCoeff X.yp ∨ R.loopCoeff X.yq = -R.loopCoeff X.yp) := by
      rcases hring with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · rw [e1] at q1; rw [e2] at q2
        refine ⟨.inr q1, .inr ?_⟩
        rw [← neg_neg (R.loopCoeff X.yq), ← q2, hsr0, q1]; simp
      · rw [e1] at q1; rw [e2] at q3
        exact ⟨.inl (by rw [q3, o1, neg_neg]), .inr q1⟩
    obtain ⟨r1, r2⟩ := hrs
    intro e
    rcases X.cover (Γ.g.vtx e) with h | h | h | h
    · rw [hgu e ((X.ht _).2 h)]; exact .inl hg0
    · rcases X.atp e h with rfl | rfl
      exacts [.inr (.inl rfl), .inr (.inr o1)]
    · rcases X.atq e h with rfl | rfl
      · exact .inr r2
      · right; rw [o2]; rcases r2 with h | h <;> rw [h] <;> simp
    · rcases hat e h with rfl | rfl | rfl
      · exact .inr r1
      · right; rw [hsr0]; rcases r1 with h | h <;> rw [h] <;> simp
      · exact .inl hc0
  have hij : j = i := by
    by_contra hne'
    have hj := R.coord_loop j
    have hi' := R.coord_loop i
    have hz : ∀ k, R.loopCoeff (R.coord k) ≠ 0 := by
      intro k h
      rw [R.coord_loop] at h
      have := congrFun h k
      simp at this
    have v1 : R.loopCoeff X.yp i ≠ 0 := by
      rcases hrow (R.coord i) with h | h | h
      · exact absurd h (hz i)
      · rw [← h, hi']; simp
      · rw [← neg_neg (R.loopCoeff X.yp), ← h, hi']; simp
    apply v1
    rcases hrow (R.coord j) with h | h | h
    · exact absurd h (hz j)
    · rw [← h, hj]; simp [Ne.symm hne']
    · rw [← neg_neg (R.loopCoeff X.yp), ← h, hj]; simp [Ne.symm hne']
  subst hij
  unfold eikCoord at heik
  unfold Canon.cutWilson at hw
  rw [hi] at heik
  rw [heik] at hw
  cases hw

/-- **[P4.h8.s2.z6]** An order-one PDF graph with a quark tadpole has value `0` for small nonzero
`ε`: the self-loop at the `qqg` vertex is a closed colour line with one generator, `tr t^a = 0`
([P4.h8.s2.z20]). For an arbitrary functional `D` the hard loop is the tadpole itself, with a
single breakpoint (scaleless, [P4.h8.s2.z25]). -/
theorem pdfGraphValue_one_eq_zero_of_quarkTadpole (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : HasQuarkTadpole Γ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  classical
  refine Filter.Eventually.of_forall fun ε => ?_
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h1⟩ := hΓ
  obtain ⟨X⟩ := exists_orderOnePdfData f anti hP h1
  obtain ⟨b, ⟨f', hk⟩, hfb, hb⟩ := hI
  have pinv := Γ.g.pair_invol
  have hbx : Γ.g.vtx b = X.x := by
    rcases X.cover (Γ.g.vtx b) with h | h | h | h
    · rw [h, (X.ht _).2 rfl] at hk; cases hk
    · rw [h, X.kp] at hk; cases hk
    · rw [h, X.kq] at hk; cases hk
    · exact h
  rw [hbx] at hk hb
  obtain ⟨-, hpg, hpe⟩ := X.quark_pair hP hfb
  have hfpb := (X.quark_pair hP hfb).1
  obtain ⟨s, r, c, hs, hr, hc, fs, fr, fc, hat⟩ := orderOne_qqg_legs hP.wf hk
  have hbg : Γ.g.field b ≠ .gluon := by intro h; rw [h] at hfb; exact hfb
  have hat' : ∀ z, Γ.g.vtx z = X.x → z = b ∨ z = Γ.g.pair b ∨ z = c := by
    have hno := hP.wf.no_external b
    have hbc : b ≠ c := fun h => hbg (by rw [h, fc])
    have hpc : Γ.g.pair b ≠ c := fun h => hpg (by rw [h, fc])
    intro z hz
    rcases hat b hbx with e | e | e <;> rcases hat _ hb with e' | e' | e' <;>
      first
      | exact absurd (e'.trans e.symm) hno
      | exact absurd e hbc
      | exact absurd e' hpc
      | (rw [e', e]; rcases hat z hz with h | h | h <;> simp [h])
  have hee := X.pair_ep hP (by rw [hk]; simp)
  have hyy : Γ.g.pair X.yp ≠ X.yq := fun h => X.not_closed hP h hee
  have hxq : ∀ y, CutGraph.isQuarkLike (Γ.g.field y) → Γ.g.vtx y ≠ X.x →
      Γ.g.vtx (Γ.g.pair y) ≠ X.x := by
    intro y hy hyx h
    rcases hat' _ h with e | e | e
    · exact hyx (by rw [← pinv y, e, hb])
    · exact hyx (by rw [← pinv y, e, pinv, hbx])
    · exact (X.quark_pair hP hy).2.1 (by rw [e, fc])
  obtain ⟨y1, y2⟩ := X.pair_y hP
  have hyp : Γ.g.vtx (Γ.g.pair X.yp) = X.u := by
    rcases y1 with h | h | h
    · exact h
    · exact absurd h hyy
    · exact absurd h (hxq _ X.fyp (by rw [X.hyp]; exact X.hxp.symm))
  have hyq : Γ.g.vtx (Γ.g.pair X.yq) = X.u := by
    rcases y2 with h | h | h
    · exact h
    · exact absurd (by rw [← h, pinv]) hyy
    · exact absurd h (hxq _ X.fyq (by rw [X.hyq]; exact X.hxq.symm))
  have hcu : Γ.g.vtx (Γ.g.pair c) = X.u := by
    have hfpc : Γ.g.field (Γ.g.pair c) = .gluon := by rw [hP.wf.dual, fc]; rfl
    rcases X.cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h | h
    · exact h
    · rcases X.atp _ h with e | e
      · have := X.fyp; rw [← e, hfpc] at this; exact this.elim
      · have := X.fep; rw [← e, hfpc] at this; cases this
    · rcases X.atq _ h with e | e
      · have := X.fyq; rw [← e, hfpc] at this; exact this.elim
      · have := X.feq; rw [← e, hfpc] at this; cases this
    · rcases hat' _ h with e | e | e
      · exact absurd (by rw [← e, hfpc]) hbg
      · exact absurd (by rw [← e, hfpc]) hpg
      · exact absurd e (hP.wf.no_external c)
  have hmem : ∀ h, h ∈ ({b, Γ.g.pair b} : Finset (Fin Γ.g.nH)) ↔ h = b ∨ h = Γ.g.pair b := by
    intro h; simp
  have hmx : ∀ h ∈ ({b, Γ.g.pair b} : Finset (Fin Γ.g.nH)), Γ.g.vtx h = X.x := by
    intro h hh; rcases (hmem h).1 hh with rfl | rfl <;> assumption
  refine pdfGraphValue_eq_zero_of_single_line D ren.ct T hP
    (pdfPreIntegrandD_eq_zero_of_shift {b, Γ.g.pair b}
      (fun h hh => by rw [hmx h hh, hk]; simp)
      (sum_colorFactorD_shiftOn hP (by cases anti <;> simp [orderOneParton]) _ X.x
        (.inl ⟨f', hk⟩) ?_ ?_ ?_ ?_ ?_ ?_)) ?_ x μr ε
  · intro v
    rcases X.cover v with h | h | h | h
    · exact .inl ((X.ht v).2 h)
    · exact .inr (.inl ⟨_, by rw [h, X.kp]⟩)
    · exact .inr (.inl ⟨_, by rw [h, X.kq]⟩)
    · exact .inr (.inr h)
  · intro h hh
    rcases (hmem h).1 hh with rfl | rfl
    exacts [.inl hfb, .inl hfpb]
  · intro h hh
    rcases (hmem h).1 hh with rfl | rfl
    · exact (hmem _).2 (.inr rfl)
    · exact (hmem _).2 (.inl (pinv _))
  · intro h hx hf
    rcases hat' h hx with e | e | e
    · exact (hmem _).2 (.inl e)
    · exact (hmem _).2 (.inr e)
    · rw [e, fc] at hf; simp [IsFund, CutGraph.isQuarkLike] at hf
  · intro h h' _ hop hh
    obtain ⟨a', ha'⟩ := hop
    rw [hmx h hh, hk] at ha'; cases ha'
  · intro κ hA _ h hh h' hh' _ _
    have hbb := hA b ((hmem _).2 (.inl rfl))
    rcases (hmem h).1 hh with rfl | rfl <;> rcases (hmem h').1 hh' with rfl | rfl <;>
      first | rfl | exact hbb | exact hbb.symm
  · intro R _ j c' hs'
    refine ⟨b, loopCoeff_of_target_like b (X.target_like b hyp hyq (fun e he => ?_) R) hs'⟩
    rcases hat' e he with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by rw [h, hcu]))

/-- **[P4.h8.s2.z7]** An order-one PDF graph with a `ggg` vertex has value `0` for small nonzero
`ε` ([P4.h8.s2.z33]). `colorFactorD = 0` on `ggg` graphs is not used (B85 (A)). Two shapes occur:
the gluon tadpole on the target (also `f^{abb} = 0`, scaleless) and the `ggg` vertex with all
three gluons on the target. The second has no colour or scaleless reason to vanish: its value is
`0` because the evaluator's PDF chain [GE.E32] does not cover five-leg targets (a target
self-interaction, excluded in DIS graphs by `photon_reach`, B32 (e)). -/
theorem pdfGraphValue_one_eq_zero_of_ggg (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : ∃ v, Γ.g.kind v = .ggg) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 :=
  Filter.Eventually.of_forall fun ε =>
    pdfGraphValue_one_eq_zero_of_gluonic ren.ct T x μr f anti hΓ (hI.imp fun _ h => .inl h) ε

/-- **[P4.h8.s2.z8]** An order-one PDF graph with a ghost vertex has value `0` for small nonzero
`ε` ([P4.h8.s2.z33]; the same two shapes and the same caution as [P4.h8.s2.z7]). -/
theorem pdfGraphValue_one_eq_zero_of_ghost (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hI : ∃ v, Γ.g.kind v = .ghost) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 :=
  Filter.Eventually.of_forall fun ε =>
    pdfGraphValue_one_eq_zero_of_gluonic ren.ct T x μr f anti hΓ (hI.imp fun _ h => .inr h) ε

/-- **[P4.h8.s2.z] Order-one PDF graphs outside the one-emission and target-only classes.** An
order-one PDF graph for a quark or antiquark that is no relabelling of a one-emission Wilson
representative [P4.h8.d2] nor of a target-only representative [P4.h8.d6] has value `0` for small
nonzero `ε`: by the classifications [P4.h8.s2.z3], [P4.h8.s2.z47] and the vanishing lemmas
[P4.h8.s2.z5]–[P4.h8.s2.z8], [P4.h8.s2.z48], [P4.h8.s2.z49].

Old → new (B90 (A), project lead 2026-12-22): without the hypothesis `hn'` (the target-only classes
were claimed to vanish) → with it. -/
theorem pdfGraphValue_one_eq_zero_of_not_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti))
    (hn' : ∀ left, Γ ∉ CtGraphs.labellings (targetOnlyPDF f left anti)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  rcases pdfOrderOne_classify f anti hΓ hn with h | h | h | h | h
  · rcases targetOnlyPDF_classify f anti hΓ h with ⟨left, h'⟩ | h' | h'
    · exact absurd h' (hn' left)
    · exact Filter.Eventually.of_forall fun ε =>
        pdfGraphValue_one_eq_zero_of_cutOperatorLine ren.ct T x μr f anti hΓ h h' ε
    · exact Filter.Eventually.of_forall fun ε =>
        pdfGraphValue_one_eq_zero_of_targetSelfVertex ren.ct T x μr f anti hΓ h' ε
  · exact pdfGraphValue_one_eq_zero_of_targetSingleGluon ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_quarkTadpole ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_ggg ren hren T hT x μr f anti hΓ h
  · exact pdfGraphValue_one_eq_zero_of_ghost ren hren T hT x μr f anti hΓ h

/-- **[P4.h8.s2.m11]** Regrouping a finite sum along pairwise disjoint subfamilies of its index
set, when every index outside the subfamilies contributes `0`. Stated over an abstract index type
so that no concrete `Finset.univ` (e.g. of `Bool`) is unfolded by the kernel. -/
theorem sum_eq_sum_sum_of_disjoint_of_zero {α ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (S : Finset α) (L : ι → Finset α) (g : α → M)
    (hdisj : ∀ i j a, a ∈ L i → a ∈ L j → i = j) (hsub : ∀ i, L i ⊆ S)
    (hz : ∀ a ∈ S, (∀ i, a ∉ L i) → g a = 0) :
    ∑ a ∈ S, g a = ∑ i, ∑ a ∈ L i, g a := by
  classical
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint L := by
    intro i _ j _ hij
    exact Finset.disjoint_left.2 fun a hi hj => hij (hdisj i j a hi hj)
  rw [← Finset.sum_biUnion hd]
  symm
  refine Finset.sum_subset (Finset.biUnion_subset.2 fun i _ => hsub i) fun a ha hnot => hz a ha ?_
  intro i hi
  exact hnot (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩)

/-- **[P4.h8.s2.m12]** [P4.h8.s2.m11] for two kinds of subfamilies, each sum kept separately. -/
theorem sum_eq_add_of_disjoint_of_zero {α ι κ M : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid M] (S : Finset α) (L : ι → Finset α) (K : κ → Finset α) (g : α → M)
    (hL : ∀ i j a, a ∈ L i → a ∈ L j → i = j) (hK : ∀ i j a, a ∈ K i → a ∈ K j → i = j)
    (hLK : ∀ i j a, a ∈ K j → a ∉ L i) (hLS : ∀ i, L i ⊆ S) (hKS : ∀ i, K i ⊆ S)
    (hz : ∀ a ∈ S, (∀ i, a ∉ L i) → (∀ i, a ∉ K i) → g a = 0) :
    ∑ a ∈ S, g a = (∑ i, ∑ a ∈ L i, g a) + ∑ i, ∑ a ∈ K i, g a := by
  rw [sum_eq_sum_sum_of_disjoint_of_zero S (Sum.elim L K) g ?_ ?_ ?_]
  · exact Fintype.sum_sum_type _
  · rintro (i | i) (j | j) a hi hj
    · exact congrArg _ (hL _ _ _ hi hj)
    · exact absurd hi (hLK _ _ _ hj)
    · exact absurd hj (hLK _ _ _ hi)
    · exact congrArg _ (hK _ _ _ hi hj)
  · rintro (i | i)
    exacts [hLS i, hKS i]
  · exact fun a ha h => hz a ha (fun i => h (.inl i)) fun i => h (.inr i)

/-- **[P4.h8.s2.m10]** For a quark or antiquark, the order-one bare PDF graph sum is the
sum over the two one-emission Wilson labelling classes and the two target-only classes [P4.h8.d6],
for small nonzero `ε`. Regrouped by [P4.h8.s2.m11] using disjointness ([P4.h8.s2.m6],
[P4.h8.s2.z41], [P4.h8.s2.z42]), [P4.h8.s2.m7], [P4.h8.s2.z38] and [P4.h8.s2.z].

Old → new (B90 (A), project lead 2026-12-22): the Wilson classes only → plus the explicit sum over
the target-only classes. -/
theorem sum_pdfGraphs_one_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1,
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε =
        (∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left anti),
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε) +
        ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti),
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε := by
  have hz : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1,
      (∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) →
      (∀ left, Γ ∉ CtGraphs.labellings (targetOnlyPDF f left anti)) →
        pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
    rw [Filter.eventually_all_finset]
    intro Γ hΓ
    by_cases hn : (∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) ∧
        ∀ left, Γ ∉ CtGraphs.labellings (targetOnlyPDF f left anti)
    · filter_upwards [pdfGraphValue_one_eq_zero_of_not_wilson ren hren T hT x μr f anti hΓ
        hn.1 hn.2] with ε hε _ _ using hε
    · exact Filter.Eventually.of_forall fun _ h h' => absurd ⟨h, h'⟩ hn
  filter_upwards [hz] with ε hε
  exact sum_eq_add_of_disjoint_of_zero (pdfGraphs th.nf (orderOneParton f anti) 1)
    (fun left => CtGraphs.labellings (orderOneWilsonGraph f left anti))
    (fun left => CtGraphs.labellings (targetOnlyPDF f left anti))
    (fun Γ => pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε)
    (fun _ _ _ hi hj => (eq_of_mem_orderOneWilsonLabellings hi hj).symm)
    (fun _ _ _ hi hj => (eq_of_mem_targetOnlyPDFLabellings hi hj).symm)
    (fun _ _ _ h => not_mem_wilson_of_mem_targetOnlyPDF h)
    (fun left => orderOneWilsonLabellings_subset f left anti)
    (fun left => targetOnlyPDFLabellings_subset f left anti) hε

end DISFact
