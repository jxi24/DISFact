import DISFact.Assembly.BornVariables
import DISFact.Assembly.StruckZero
import DISFact.Assembly.DimRegTermLimit
import DISFact.Assembly.DimRegTreeLimit
import DISFact.Assembly.LowOrderChainBridge
import DISFact.Assembly.DimRegTreePole
import DISFact.Assembly.UVCancelNonCt
import DISFact.Assembly.PartnerIdentityIntegrable
import DISFact.Assembly.PartnerIdentityProjectedHi
import DISFact.Graphs.LowOrderBubble
import DISFact.Graphs.PairFlow
import DISFact.Graphs.RegionMatPoly
import DISFact.Regions.SpacelikeWitness

/-! # Dimensional-regularization continuity for the spacelike witness -/

namespace DISFact

open Filter MeasureTheory Set Topology

/-- **[P5.V.d1]** A nonzero witness amplitude has precisely the flavour-matched quark pair. -/
theorem spacelikeQuarkTarget_legs_of_amp_ne_zero {nf : ℕ} (f : Fin nf)
    {legs : List (FieldKind nf × Bool)} {ks : Fin legs.length → LC}
    {spins : (j : Fin legs.length) → (legs.get j).1.spinIdx}
    {colors : (j : Fin legs.length) → (legs.get j).1.colorIdx}
    (h : (spacelikeQuarkTarget nf f).amp legs ks spins colors ≠ 0) :
    legs = [(.quark f, true), (.antiquark f, false)] :=
  eq_of_quarkPairWeight_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))

/-- **[P5.V.d1]** At positive plus momentum the witness's minus cutoff cancels the
massless target-leg pole, with a bound uniform in the regulator. -/
theorem norm_spacelikeCutoff_div_le (k : LC) (hp : 0 < k.plus) (η : ℝ) :
    ‖(spacelikeCutoff k.minus : ℂ) / ((LC.dot k k : ℂ) - (η : ℂ) * Complex.I)‖ ≤
      (2 * k.plus)⁻¹ := by
  let s := LC.dot k k
  let cutoff : ℝ → ℂ := fun u => spacelikeCutoff ((u + ‖k.perp‖ ^ 2) / (2 * k.plus))
  have hd : 0 < 2 * k.plus := mul_pos zero_lt_two hp
  have hdot : s = 2 * k.plus * k.minus - ‖k.perp‖ ^ 2 := by
    simp only [s, LC.dot, real_inner_self_eq_norm_sq]
    ring
  have hs : cutoff s = (spacelikeCutoff k.minus : ℂ) := by
    simp only [cutoff, hdot, sub_add_cancel, mul_div_cancel_left₀ _ hd.ne']
  have h0 : cutoff 0 = 0 := by
    unfold cutoff spacelikeCutoff
    rw [← Complex.ofReal_zero, Complex.ofReal_inj, max_eq_left, min_eq_right zero_le_one]
    linarith [div_nonneg (by positivity : 0 ≤ 0 + ‖k.perp‖ ^ 2) hd.le]
  by_cases hsn : s = 0
  · rw [← hs, hsn, h0, zero_div, norm_zero]
    positivity
  have hLip : ‖cutoff s - cutoff 0‖ ≤ (2 * k.plus)⁻¹ * |s| ^ (1 : ℝ) := by
    simp only [cutoff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
    refine (abs_spacelikeCutoff_sub_le _ _).trans_eq ?_
    rw [← sub_div, add_sub_add_right_eq_sub, sub_zero, abs_div, abs_of_pos hd, div_eq_inv_mul]
  simpa only [h0, zero_mul, sub_zero, hs, sub_self, Real.rpow_zero, mul_one] using
    (norm_treePole_subtracted_le (χ := fun _ => 1) hsn rfl hLip (η := η))

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d1]** The two possible target-leg orders both include every target half-edge. -/
private theorem mem_targetFactorEdges_of_vtx (t : Term Γ) (v : Fin Γ.g.nV) {h : Fin Γ.g.nH}
    (hv : Γ.g.vtx h = v) : h ∈ targetFactorEdges t v :=
  (mem_targetFactorEdges t v h).2 (by simp [hList, hv])

/-- **[P5.V.d1]** The witness factor vanishes outside its leg list in the evaluator's
left-before-right order. -/
private theorem targetFactor_spacelike_eq_zero_of_legs (t : Term Γ) (f : Fin nf)
    (hT : t.kin.T = spacelikeQuarkTarget nf f) (σ : Assign Γ) (L : FullLoop Γ)
    (v : Fin Γ.g.nV)
    (hlegs : (targetFactorEdges t v).map (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) ≠
      [(.quark f, true), (.antiquark f, false)]) : targetFactor t σ L v = 0 := by
  by_contra hn
  replace hn := right_ne_zero_of_mul hn
  unfold targetFactorOn at hn
  rw [hT] at hn
  exact hlegs (spacelikeQuarkTarget_legs_of_amp_ne_zero f hn)

/-- **[P5.V.d1]** A gluon leg at the target forces the witness factor to vanish for any
momentum substitution or pair projection. -/
private theorem targetFactor_spacelike_eq_zero_of_gluon (t : Term Γ) (f : Fin nf)
    (hT : t.kin.T = spacelikeQuarkTarget nf f) (σ : Assign Γ) (L : FullLoop Γ)
    (v : Fin Γ.g.nV) {h : Fin Γ.g.nH} (hv : Γ.g.vtx h = v)
    (hg : Γ.g.field h = .gluon) : targetFactor t σ L v = 0 := by
  apply targetFactor_spacelike_eq_zero_of_legs t f hT σ L v
  intro hlegs
  have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
      (targetFactorEdges t v).map (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) :=
    List.mem_map.mpr ⟨h, mem_targetFactorEdges_of_vtx t v hv, rfl⟩
  rw [hlegs, hg] at hm
  simp at hm

/-- **[P5.V.d1]** A low-order DIS graph of order one has a gluon at the target. -/
private theorem exists_target_gluon_of_order_one (hD : Γ.IsDIS) (horder : Γ.g.gPower = 1) :
    ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .gluon := by
  have hlow : Γ.g.gPower ≤ 1 := horder.le
  have hpos : ∃ v, 0 < (Γ.g.kind v).gPower := by
    by_contra! hz
    simp only [Nat.le_zero] at hz
    simp [FGraph.gPower, hz] at horder
  obtain ⟨v, hv⟩ := hpos
  have hnt : Γ.g.kind v ≠ .target := by
    intro ht
    simp [ht, VertexKind.gPower] at hv
  obtain ⟨f, hc | hc⟩ := lowOrder_nonTarget_kind hD hlow hnt
  · simp [hc, VertexKind.gPower] at hv
  · obtain ⟨h, hhv, hhg, _⟩ := findField_gluon_of_qqg hD hc
    exact ⟨Γ.g.pair h, ((line_species_lowOrder hD hlow).2 h hhg).resolve_left
      (fun ht => hnt (hhv ▸ ht)), by rw [hD.wf.dual, hhg]; rfl⟩

/-- **[P5.V.d1]** At order zero every non-target half-edge sits at one of the two currents. -/
private theorem order_zero_current (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    {v : Fin Γ.g.nV} (hv : Γ.g.kind v ≠ .target) : ∃ f, (Γ.g.kind v).photonFlavor = some f := by
  obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD (by omega) hv
  · exact ⟨f, by simp [hf, VertexKind.photonFlavor]⟩
  · have hp := Γ.g.gPower_kind_le v
    simp [hf, horder, VertexKind.gPower] at hp

/-- **[P5.V.d1]** Each Born current has exactly two half-edges. -/
private theorem card_halfEdgesAt_born_current (hD : Γ.IsDIS)
    {v : Fin Γ.g.nV} {f : Fin nf} (hf : (Γ.g.kind v).photonFlavor = some f) :
    (Γ.g.halfEdgesAt v).card = 2 := by
  have hnt : Γ.g.kind v ≠ .target := by intro he; simp [he, VertexKind.photonFlavor] at hf
  obtain ⟨sig, hs, _⟩ := VertexKind.signature_card_le _ hnt
  rcases hD.wf.signature _ _ hs with hs' | ⟨a, ha, _⟩
  · have hc := congrArg Multiset.card hs'
    rw [Multiset.card_map, Finset.card_val] at hc
    have hk := (Γ.g.kind v).gPower_facts hs (hD.wf.ct_pos _) (hD.no_pdfOp _)
    exact hc.trans (hk.2.1 (hf ▸ rfl))
  · exact (hD.no_pdfOp _ a ha).elim

/-- **[P5.V.d1]** At order zero every line either has a target endpoint or is cut.
A self-loop at a current would use up both its slots and isolate it. -/
private theorem target_or_cut_of_order_zero (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (h : Fin Γ.g.nH) :
    Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
      Canon.isCut Γ h = true := by
  classical
  by_cases hl : Γ.g.kind (Γ.g.vtx h) = .target
  · exact Or.inl hl
  by_cases hr : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
  · exact Or.inr (Or.inl hr)
  refine Or.inr (Or.inr ?_)
  obtain ⟨f, hf⟩ := order_zero_current hD horder hl
  obtain ⟨g, hg⟩ := order_zero_current hD horder hr
  obtain ⟨fL, fR, vL, vR, _, _, _, hL, hR, hu⟩ := hD.currents
  have hne : Γ.g.vtx h ≠ Γ.g.vtx (Γ.g.pair h) := by
    intro hv
    have hcard := card_halfEdgesAt_born_current hD hf
    have hlegs : Γ.g.halfEdgesAt (Γ.g.vtx h) = {h, Γ.g.pair h} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, FGraph.halfEdgesAt, hv]
      · rw [hcard, Finset.card_pair (Ne.symm (hD.wf.no_external h))]
    obtain ⟨vT, ht⟩ := hD.exists_target
    have he := FGraph.eq_of_isolated hD.wf (v := Γ.g.vtx h) (fun j hj => by
      have hm : j ∈ Γ.g.halfEdgesAt (Γ.g.vtx h) := by simp [FGraph.halfEdgesAt, hj]
      rw [hlegs, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hv.symm
      · exact congrArg Γ.g.vtx (Γ.g.pair_invol h)) vT
    exact hl ((ht _).mpr he.symm)
  have hsides : Γ.side (Γ.g.vtx h) ≠ Γ.side (Γ.g.vtx (Γ.g.pair h)) := by
    rcases hu _ f hf with hv | hv <;> rcases hu _ g hg with hw | hw
    · exact (hne (hv.trans hw.symm)).elim
    · simp [hv, hw, hL, hR]
    · simp [hv, hw, hL, hR]
    · exact (hne (hv.trans hw.symm)).elim
  simp [Canon.isCut, hl, hr, hsides]

/-- **[P5.V.d1]** The cut and target coordinates of a Born graph that matches the witness.
Conservation relates their momenta in any routing. The hard chain follows the quark flow
from the left target leg through the cut to the right target leg. -/
private theorem born_witness_cut_data (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (f : Fin nf) {vT : Fin Γ.g.nV} (hvT : Γ.g.kind vT = .target)
    (hlegs : (targetFactorEdges t vT).map
      (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) =
        [(.quark f, true), (.antiquark f, false)]) :
    ∃ (a b c : Fin Γ.g.nH) (j : Fin Γ.g.loops),
      IsEmpty (FreeLoop t) ∧ targetFactorEdges t vT = [a, b] ∧
      Γ.g.field a = .quark f ∧ Γ.g.field b = .antiquark f ∧
      Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧ Γ.side (Γ.g.vtx (Γ.g.pair b)) = false ∧
      Γ.g.vtx a = vT ∧ Γ.g.vtx b = vT ∧
      Γ.g.kind (Γ.g.vtx c) = .current f ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .current f ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target ∧
      Canon.isCut Γ c = true ∧ Γ.side (Γ.g.vtx c) = true ∧
      (∀ i, i = j) ∧ cutReps (Γ := Γ) = [c] ∧
      (t.route.loopCoeff c j = 1 ∨ t.route.loopCoeff c j = -1) ∧
      eikCoord t.route j = false ∧
      (∀ i, t.route.loopCoeff b i = -t.route.loopCoeff a i) ∧
      t.route.qCoeff b = -t.route.qCoeff a ∧
      (∀ i, t.route.loopCoeff a i = t.route.loopCoeff c i) ∧
      t.route.qCoeff a = t.route.qCoeff c + -1 ∧
      (t.kin.pdf = none → t.pairProj = [] → openChain t = some [a, c, Γ.g.pair b]) := by
  classical
  obtain ⟨v, ht⟩ := hD.exists_target
  have hvt := (ht vT).mp hvT
  subst v
  obtain ⟨fL, fR, vL, vR, hLR, hFL, hFR, hL, hR, hcurr⟩ := hD.currents
  have hTL : vT ≠ vL := by rintro rfl; simp [hvT, VertexKind.photonFlavor] at hFL
  have hTR : vT ≠ vR := by rintro rfl; simp [hvT, VertexKind.photonFlavor] at hFR
  have hV (w : Fin Γ.g.nV) : w = vT ∨ w = vL ∨ w = vR := by
    by_cases hw : Γ.g.kind w = .target
    · exact Or.inl ((ht w).mp hw)
    · obtain ⟨g, hg⟩ := order_zero_current hD horder hw
      exact Or.inr (hcurr w g hg)
  obtain ⟨a, b, hab⟩ : ∃ a b, targetFactorEdges t vT = [a, b] :=
    List.length_eq_two.mp (by simpa using congrArg List.length hlegs)
  have hslot (e : Fin Γ.g.nH) : Γ.g.vtx e = vT ↔ e = a ∨ e = b := by
    constructor
    · intro he
      simpa [hab] using mem_targetFactorEdges_of_vtx t vT he
    · intro he
      have hm : e ∈ targetFactorEdges t vT := by simpa [hab] using he
      simpa [hList] using (mem_targetFactorEdges t vT e).1 hm
  simp only [hab, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hlegs
  obtain ⟨⟨haf, has⟩, hbf, hbs⟩ := hlegs
  have hab' : a ≠ b := by rintro rfl; simp_all
  have hap : Γ.g.vtx (Γ.g.pair a) = vL := by
    rcases hV (Γ.g.vtx (Γ.g.pair a)) with he | he | he
    · exact (hD.wf.no_target_selfloop a ((hslot a).2 (Or.inl rfl) ▸ hvT) (he ▸ hvT)).elim
    · exact he
    · simp [he, hR] at has
  have hbp : Γ.g.vtx (Γ.g.pair b) = vR := by
    rcases hV (Γ.g.vtx (Γ.g.pair b)) with he | he | he
    · exact (hD.wf.no_target_selfloop b ((hslot b).2 (Or.inr rfl) ▸ hvT) (he ▸ hvT)).elim
    · simp [he, hL] at hbs
    · exact he
  have hcardL := card_halfEdgesAt_born_current hD hFL
  have hcardR := card_halfEdgesAt_born_current hD hFR
  obtain ⟨c, hcv, hcne⟩ : ∃ c, Γ.g.vtx c = vL ∧ c ≠ Γ.g.pair a := by
    obtain ⟨u, w, huw, he⟩ := Finset.card_eq_two.mp hcardL
    have hp : Γ.g.pair a ∈ Γ.g.halfEdgesAt vL := by simp [FGraph.halfEdgesAt, hap]
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hm : w ∈ Γ.g.halfEdgesAt vL := by rw [he]; simp
      exact ⟨w, by simpa [FGraph.halfEdgesAt] using hm, huw.symm⟩
    · have hm : u ∈ Γ.g.halfEdgesAt vL := by rw [he]; simp
      exact ⟨u, by simpa [FGraph.halfEdgesAt] using hm, huw⟩
  have hcpt : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target := by
    intro hc
    rcases (hslot _).1 ((ht _).mp hc) with he | he
    · exact hcne (by simpa only [Γ.g.pair_invol] using congrArg Γ.g.pair he)
    · have he' : c = Γ.g.pair b := by simpa only [Γ.g.pair_invol] using congrArg Γ.g.pair he
      exact hLR (hcv.symm.trans (he' ▸ hbp))
  have hcnt : Γ.g.kind (Γ.g.vtx c) ≠ .target := by
    intro hc
    exact hTL (((ht _).mp hc).symm.trans hcv)
  have hcut := (target_or_cut_of_order_zero hD horder c).resolve_left hcnt |>.resolve_left hcpt
  have hcpv : Γ.g.vtx (Γ.g.pair c) = vR := by
    rcases hV (Γ.g.vtx (Γ.g.pair c)) with he | he | he
    · exact (hcpt (he ▸ hvT)).elim
    · simp [Canon.isCut, hcv, he, hL] at hcut
    · exact he
  have hTc : Γ.g.halfEdgesAt vT = {a, b} := by
    ext e
    simpa [FGraph.halfEdgesAt] using hslot e
  have hLc : Γ.g.halfEdgesAt vL = {Γ.g.pair a, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, FGraph.halfEdgesAt, hap, hcv]
    · rw [hcardL, Finset.card_pair hcne.symm]
  have hcne' : Γ.g.pair b ≠ Γ.g.pair c := by
    intro he
    have he' := (Γ.g.pair_invol b).symm.trans ((congrArg Γ.g.pair he).trans (Γ.g.pair_invol c))
    exact hTL (((hslot b).2 (Or.inr rfl)).symm.trans (he' ▸ hcv))
  have hRc : Γ.g.halfEdgesAt vR = {Γ.g.pair b, Γ.g.pair c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, FGraph.halfEdgesAt, hbp, hcpv]
    · rw [hcardR, Finset.card_pair hcne']
  have hall (e : Fin Γ.g.nH) :
      e = a ∨ e = b ∨ e = Γ.g.pair a ∨ e = Γ.g.pair b ∨ e = c ∨ e = Γ.g.pair c := by
    rcases hV (Γ.g.vtx e) with he | he | he
    · exact (hslot e).1 he |>.imp_right Or.inl
    · have hm : e ∈ Γ.g.halfEdgesAt vL := by simp [FGraph.halfEdgesAt, he]
      rw [hLc, Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr (Or.inr (hm.imp_right fun hc => Or.inr (Or.inl hc)))
    · have hm : e ∈ Γ.g.halfEdgesAt vR := by simp [FGraph.halfEdgesAt, he]
      rw [hRc, Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr (Or.inr (Or.inr (hm.imp_right Or.inr)))
  have hnV : Γ.g.nV = 3 := by
    have he : (Finset.univ : Finset (Fin Γ.g.nV)) = {vT, vL, vR} := by
      ext w; simp [hV w]
    simpa [Finset.card_insert_of_notMem, hTL, hTR, hLR] using congrArg Finset.card he
  have hnH : Γ.g.nH = 6 := by
    have hc (w : Fin Γ.g.nV) : (Γ.g.halfEdgesAt w).card = 2 := by
      rcases hV w with rfl | rfl | rfl
      · rw [hTc, Finset.card_pair hab']
      · exact hcardL
      · exact hcardR
    have he := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin Γ.g.nH)) (Finset.univ : Finset (Fin Γ.g.nV)) Γ.g.vtx
    change (∑ w, (Γ.g.halfEdgesAt w).card) = _ at he
    simpa [hc, hnV] using he.symm
  have hloops : Γ.g.loops = 1 := by simp [FGraph.loops, hnH, hnV]
  let j : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj (i : Fin Γ.g.loops) : i = j := Fin.ext (by have := i.isLt; omega)
  have hnEik (e : Fin Γ.g.nH) : Γ.g.field e ≠ .eikonal := by
    have hs := (line_species_lowOrder hD (by omega)).1 e
    intro he
    simp [he, FieldKind.quarkLike] at hs
  have hcutReps : cutReps (Γ := Γ) = [c] := by
    have hnd : (cutReps (Γ := Γ)).Nodup := (List.nodup_finRange _).filter _
    apply List.Perm.eq_singleton
    rw [List.perm_ext_iff_of_nodup hnd (by simp)]
    intro e
    rw [List.mem_singleton]
    refine ⟨fun he => ?_, fun he => by rw [he]; simp [cutReps, hcut, hcv, hL, hnEik]⟩
    simp only [cutReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at he
    have hat := (hslot a).2 (Or.inl rfl)
    have hbt := (hslot b).2 (Or.inr rfl)
    rcases hall e with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Canon.isCut, hat, hvT] at he
    · simp [Canon.isCut, hbt, hvT] at he
    · simp [Canon.isCut, Γ.g.pair_invol, hat, hvT] at he
    · simp [Canon.isCut, Γ.g.pair_invol, hbt, hvT] at he
    · rfl
    · simp [hcpv, hR] at he
  have hcoef : ∀ e, t.route.loopCoeff e j = t.route.loopCoeff c j ∨
      t.route.loopCoeff e j = -t.route.loopCoeff c j := by
    intro e
    have ha := congrFun (t.route.cons_loop vL) j
    have hb := congrFun (t.route.cons_loop vT) j
    rw [Finset.sum_apply, hLc, Finset.sum_insert (Finset.notMem_singleton.mpr hcne.symm),
      Finset.sum_singleton] at ha
    rw [Finset.sum_apply, hTc, Finset.sum_insert (Finset.notMem_singleton.mpr hab'),
      Finset.sum_singleton] at hb
    change t.route.loopCoeff (Γ.g.pair a) j + t.route.loopCoeff c j = 0 at ha
    change t.route.loopCoeff a j + t.route.loopCoeff b j = 0 at hb
    have hpair (x : Fin Γ.g.nH) : t.route.loopCoeff (Γ.g.pair x) j = -t.route.loopCoeff x j :=
      congrFun (t.route.pair_loop x) j
    have hpa := hpair a
    have hpb := hpair b
    have hpc := hpair c
    rcases hall e with he | he | he | he | he | he <;> rw [he] <;> omega
  have hne := loopCoeff_ne_zero_of_pm t.route j c (hcoef ·)
  have heik : eikCoord t.route j = false := by simp [eikCoord, hnEik]
  have hsolve := solveLoops_eq_of_oneCut t c j hj hcutReps hne heik
  have hlow : Γ.g.gPower ≤ 1 := by omega
  have hpFa : Γ.g.field (Γ.g.pair a) = .antiquark f := by rw [hD.wf.dual, haf]; rfl
  obtain ⟨q, hnextA, hqv, hqf⟩ :=
    nextQuark_lowOrder hD hlow haf (hap ▸ fun he => hTL ((ht vL).mp he).symm)
  have hqc : q = c := by
    have hm : q ∈ Γ.g.halfEdgesAt vL := by simp [FGraph.halfEdgesAt, hqv, hap]
    rw [hLc, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left (fun he => by simp [he, hpFa] at hqf)
  subst q
  obtain ⟨q, hnextC, hqv, hqf'⟩ := nextQuark_lowOrder hD hlow hqf hcpt
  have hqp : q = Γ.g.pair b := by
    have hm : q ∈ Γ.g.halfEdgesAt vR := by simp [FGraph.halfEdgesAt, hqv, hcpv]
    rw [hRc, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right (fun he => by rw [he, hD.wf.dual, hqf] at hqf'; cases hqf')
  subst q
  have hvb := (hslot b).2 (Or.inr rfl)
  have hva := (hslot a).2 (Or.inl rfl)
  have hc_kind (e : Fin Γ.g.nH) (he : Γ.g.kind (Γ.g.vtx e) ≠ .target)
      (hf : Γ.g.field e = .quark f) : Γ.g.kind (Γ.g.vtx e) = .current f := by
    obtain ⟨g, hg | hg⟩ := lowOrder_nonTarget_kind hD hlow he
    · rcases hD.wf.signature _ _ (by rw [hg]; rfl) with hsig | ⟨p, hp, _⟩
      · have hm : e ∈ (Γ.g.halfEdgesAt (Γ.g.vtx e)).val := by simp [FGraph.halfEdgesAt]
        have hmem := Multiset.mem_map_of_mem Γ.g.field hm
        rw [hsig, hf] at hmem
        have hfg : f = g := by simpa using hmem
        exact hfg.symm ▸ hg
      · exact (hD.no_pdfOp _ p hp).elim
    · have h := Γ.g.gPower_kind_le (Γ.g.vtx e)
      rw [hg, horder] at h
      simp [VertexKind.gPower] at h
  have hcnt' : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target := by
    rw [hbp]
    exact fun he => hTR ((ht vR).mp he).symm
  have hcurrL := hc_kind c hcnt hqf
  have hcurrR := hc_kind (Γ.g.pair b) hcnt' hqf'
  have hloopT (i) : t.route.loopCoeff b i = -t.route.loopCoeff a i := by
    have h := congrFun (t.route.cons_loop vT) i
    rw [Finset.sum_apply, hTc, Finset.sum_pair hab'] at h
    change t.route.loopCoeff a i + t.route.loopCoeff b i = 0 at h
    omega
  have hqT : t.route.qCoeff b = -t.route.qCoeff a := by
    have h := t.route.cons_q vT
    rw [hTc, Finset.sum_pair hab'] at h
    simp [qSource, hvT, VertexKind.photonFlavor] at h
    omega
  have hloopL (i) : t.route.loopCoeff a i = t.route.loopCoeff c i := by
    have h := congrFun (t.route.cons_loop vL) i
    rw [Finset.sum_apply, hLc, Finset.sum_pair hcne.symm] at h
    change t.route.loopCoeff (Γ.g.pair a) i + t.route.loopCoeff c i = 0 at h
    have he : t.route.loopCoeff (Γ.g.pair a) i = -t.route.loopCoeff a i :=
      congrFun (t.route.pair_loop a) i
    rw [he] at h
    omega
  have hqL : t.route.qCoeff a = t.route.qCoeff c + -1 := by
    have h := t.route.cons_q vL
    rw [hLc, Finset.sum_pair hcne.symm, t.route.pair_q a] at h
    have hsrc : qSource Γ vL = 1 := by
      unfold qSource
      rw [hFL, hL]
      rfl
    rw [hsrc] at h
    omega
  refine ⟨a, b, c, j, ⟨fun i => by simpa [cutLoop, hsolve, hj i.1] using i.2⟩,
    hab, haf, hbf, has, hbs, hva, hvb, hcurrL, hcurrR, hcpt, hcut, by rw [hcv, hL], hj, hcutReps,
    loopCoeff_eq_pm_one t.route j c (hcoef ·), heik, hloopT, hqT, hloopL, hqL, ?_⟩
  intro hpdf hpp
  have hnextB : nextQuark (Γ.g.pair b) = none := by
    simp [nextQuark, Γ.g.pair_invol, hvb, hvT]
  have hwalk : walkQuark Γ.g.nH a = [c, Γ.g.pair b] := by
    simp [hnH, walkQuark, hnextA, hnextC, hnextB]
  have hfind : ((List.finRange Γ.g.nV).find? fun w => Γ.g.kind w == .target) = some vT := by
    cases he : ((List.finRange Γ.g.nV).find? fun w => Γ.g.kind w == .target) with
    | none =>
      have hn := List.find?_eq_none.mp he vT (List.mem_finRange _)
      simp [hvT] at hn
    | some w => exact congrArg some ((ht w).mp (by simpa using List.find?_some he))
  have hstart : ((hList Γ vT).find? (fun h => match Γ.g.field h with
      | .quark _ => true | _ => false)) = some a := by
    generalize hp : (fun h => match Γ.g.field h with
      | .quark _ => true | _ => false) = P
    cases he : (hList Γ vT).find? P with
    | none =>
      have hm : a ∈ hList Γ vT := by simp [hList, (hslot a).2 (Or.inl rfl)]
      have hn := List.find?_eq_none.mp he a hm
      simp [← hp, haf] at hn
    | some h =>
      have hm : Γ.g.vtx h = vT := by simpa [hList] using List.mem_of_find?_eq_some he
      have hP := List.find?_some he
      rcases (hslot h).mp hm with rfl | rfl
      · rfl
      · simp [← hp, hbf] at hP
  have hfilt : ((hList Γ vT).filter fun h => match Γ.g.field h with
      | .quark _ | .antiquark _ => true | _ => false) = hList Γ vT := by
    apply List.filter_eq_self.mpr
    intro h hm
    have hhv : Γ.g.vtx h = vT := by simpa [hList] using hm
    rcases (hslot h).mp hhv with rfl | rfl <;> simp [haf, hbf]
  have hlen : (hList Γ vT).length = 2 := by
    have hnd : (hList Γ vT).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have he : (hList Γ vT).toFinset = Γ.g.halfEdgesAt vT := by ext h; simp [hList, FGraph.halfEdgesAt]
    rw [he, hTc, Finset.card_pair hab']
  unfold openChain
  rw [hfind]
  dsimp only
  erw [hstart]
  dsimp only
  have hallowed : (hList Γ vT).all (fun h => match Γ.g.field h with
      | .quark _ | .antiquark _ => true
      | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
      | _ => false) = true := by
    apply List.all_eq_true.mpr
    intro h hh
    have hhv : Γ.g.vtx h = vT := by simpa [hList] using hh
    rcases (hslot h).mp hhv with rfl | rfl <;> simp [haf, hbf]
  have hon : (List.finRange Γ.g.nV).all
      (fun w => Γ.g.kind w == .target ||
        ([c, Γ.g.pair b].any fun h => Γ.g.vtx h == w) &&
          (match Γ.g.kind w with
           | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
           | _ => false)) = true := by
    apply List.all_eq_true.mpr
    intro w _
    by_cases hw : Γ.g.kind w = .target
    · simp [hw]
    · obtain ⟨g, hg | hg⟩ := lowOrder_nonTarget_kind hD hlow hw <;>
        rcases (hV w).resolve_left (fun he => hw (he ▸ hvT)) with rfl | rfl <;>
        simp [hg, hcv, hbp]
  erw [hfilt, hallowed, hwalk]
  erw [hon]
  simp [hlen, hpdf, hpp, Γ.g.pair_invol, hvb, hvT]

/-- **[P5.V.d1]** When a Born graph matches the witness leg list, the two target lines
and the one cut line form a triangle. Its cut fixes the sole loop's minus component. -/
private theorem born_witness_cut_and_chain (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (f : Fin nf) {vT : Fin Γ.g.nV} (hvT : Γ.g.kind vT = .target)
    (hlegs : (targetFactorEdges t vT).map
      (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) =
        [(.quark f, true), (.antiquark f, false)]) :
    IsEmpty (FreeLoop t) ∧ (t.kin.pdf = none → t.pairProj = [] → ∃ hs, openChain t = some hs) := by
  obtain ⟨a, b, c, _, hfree, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchain⟩ :=
    born_witness_cut_data hD horder t f hvT hlegs
  exact ⟨hfree, fun hpdf hpp => ⟨[a, c, Γ.g.pair b], hchain hpdf hpp⟩⟩

/-- **[P5.V.d1]** The Born hard path is a slash between two currents in each photon
mode. Amputation of the target lines gives the same matrices for the full and
pair-projected chains. -/
private theorem born_cut_chain_matrices (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (f : Fin nf) (a b c : Fin Γ.g.nH)
    (ha : Γ.g.kind (Γ.g.vtx a) = .target)
    (hb : Γ.g.kind (Γ.g.vtx b) = .target)
    (hc : Γ.g.kind (Γ.g.vtx c) = .current f)
    (hpc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target)
    (hr : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .current f)
    (hcut : Canon.isCut Γ c = true) (hl : Γ.side (Γ.g.vtx c) = true)
    (hside : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hins : t.ins = fun _ => 1) (hres : ∀ e, t.res e = none) (L : FullLoop Γ) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4) :
    let H : HardSplit Γ := ⟨0, L, 0, true⟩
    let M := (t.kin.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom c L)) pm
    chainMatTD t H η d pm [a, c, Γ.g.pair b] μT = M ∧
      pairHardMatD t H η d pm [a, c, Γ.g.pair b] μT = M := by
  have hsp (e : Fin Γ.g.nH) : Γ.g.field e ≠ .gluon := by
    intro he
    by_cases h : Γ.g.kind (Γ.g.vtx e) = .target
    · obtain ⟨g, hg⟩ := order_zero_current hD horder (hD.wf.no_target_selfloop e h)
      have hq := CutGraph.isQuarkLike_of_photon hD.wf hg (e := e) rfl
      simp [he, CutGraph.isQuarkLike] at hq
    · obtain ⟨g, hg⟩ := order_zero_current hD horder h
      have hq := CutGraph.isQuarkLike_of_photon hD.wf hg (e := Γ.g.pair e)
        (congrArg Γ.g.vtx (Γ.g.pair_invol e))
      rw [hD.wf.dual, he] at hq
      simp [FieldKind.dual, CutGraph.isQuarkLike] at hq
  have hgl : gluonReps (Γ := Γ) = [] := by simp [gluonReps, hsp]
  have hg : innerGluonReps (Γ := Γ) = [] := by simp [innerGluonReps, hgl]
  have hgt : tgtGluonReps (Γ := Γ) = [] := by simp [tgtGluonReps, hgl]
  have hlt : ltCoeff t 0 c = 0 := by simp [ltCoeff]
  constructor <;> cases pm
  all_goals
    simp [chainMatTD, chainLineD, pairHardMatD, pairHardLineD, hg, hgt, chainElemsD,
      quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hlt,
      ha, hb, hc, hpc, hr, hcut, hl, hside, Γ.g.pair_invol, Model.SM.lineRule, Chain.sideConj]
    first
    | rw [CtGraphs.flatMatD_metric_lT, CtGraphs.photonChainMat, smul_smul]
    | rw [CtGraphs.flatMatD_momenta_lT, CtGraphs.photonChainMat]
  all_goals
    congr 1
    ring_nf
    norm_num [Complex.I_sq, sub_eq_add_neg]

/-- **[P5.V.d1]** A Born photon matrix entry in a fixed mode is a continuous
complex-linear form in the cut momentum vector. -/
private theorem exists_born_photon_entry (d : ℂ) (P : Fin 4 → ℂ) (pm : PhotonMode)
    (r s : Fin 4) : ∃ φ : (Fin 4 → ℂ) →L[ℂ] ℂ, ∀ v,
      φ v = CtGraphs.photonChainMat d P v pm r s := by
  cases pm
  · refine ⟨((Matrix.entryLinearMap ℂ ℂ r s) ∘ₗ ((2 - d) • DiracModel4.γ))
      |>.toContinuousLinearMap, fun v => ?_⟩
    simp [CtGraphs.photonChainMat, Matrix.smul_apply]
  · refine ⟨((Matrix.entryLinearMap ℂ ℂ r s) ∘ₗ
      (LinearMap.mulRight ℂ (DiracModel4.γ P) ∘ₗ
        (LinearMap.mulLeft ℂ (DiracModel4.γ P) ∘ₗ DiracModel4.γ)))
      |>.toContinuousLinearMap, fun v => ?_⟩
    simp [CtGraphs.photonChainMat, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]

/-- **[P5.V.d1]** The projected Born photon-mode part factors into its hard trace
and a target amplitude contracted with the plus projector. -/
private theorem ppModeD_born_eq_trace (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (f : Fin nf) (a b c : Fin Γ.g.nH) (vT : Fin Γ.g.nV)
    (ha : Γ.g.kind (Γ.g.vtx a) = .target) (hb : Γ.g.kind (Γ.g.vtx b) = .target)
    (haf : Γ.g.field a = .quark f) (hab : a ≠ b)
    (hc : Γ.g.kind (Γ.g.vtx c) = .current f)
    (hpc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target)
    (hr : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .current f)
    (hcut : Canon.isCut Γ c = true) (hl : Γ.side (Γ.g.vtx c) = true)
    (hside : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hins : t.ins = fun _ => 1) (hres : ∀ e, t.res e = none) (hp : t.pairProj = [.quark a b])
    (hchain : pairChain t = some [a, c, Γ.g.pair b])
    (hfind : ((List.finRange Γ.g.nV).find? fun w => Γ.g.kind w == .target) = some vT)
    (L : FullLoop Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode) :
    let gp := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
    let gm := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
    let k := t.factorTerm.kin
    let M := (k.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec k.projectorP) (cvec (t.factorTerm.propMom c L)) pm
    ppModeD t ⟨0, L, 0, true⟩ η pm d =
      (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
            colorFactorD t.factorTerm σ * targetFactor t σ L vT *
              (Matrix.trace (M * gm) * gp (spinOf σ b) (spinOf σ a)) := by
  dsimp only
  have hOn : pairOnTargets [a, c, Γ.g.pair b] t.pairProj = true := by
    simp [pairOnTargets, hp, Γ.g.pair_invol]
  have hm : ppModeD t ⟨0, L, 0, true⟩ η pm d =
      ppTModeD t ⟨0, L, 0, true⟩ η [a, c, Γ.g.pair b] vT pm d := by
    unfold ppModeD
    rw [hchain, hfind]
    exact ite_eq_left hOn
  rw [hm]
  simp only [ppTModeD, hp, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton]
  refine congrArg (fun z : ℂ =>
    (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * z) ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(born_cut_chain_matrices hD horder t.factorTerm f a b c ha hb hc hpc hr hcut hl hside
    hins hres L η d pm _).2]
  have hpair (i j : Fin Γ.g.nH) (hi : Γ.g.kind (Γ.g.vtx i) = .target)
      (hj : Γ.g.kind (Γ.g.vtx j) = .target) : i ≠ Γ.g.pair j := by
    intro he
    exact hD.wf.no_target_selfloop j hj (he ▸ hi)
  have hne : Γ.g.pair b ≠ Γ.g.pair a := by
    intro he
    exact hab (by simpa only [Γ.g.pair_invol] using (congrArg Γ.g.pair he).symm)
  have hflow : pairFlow (.quark a b : PairProj Γ) = .quark a b := by simp [pairFlow, haf]
  rw [hflow, sum_pairSpinFactor_update _ _ _ _ _ a b hne (hpair b b hb hb)
    (hpair b a hb ha) (hpair a b ha hb) (hpair a a ha ha)]
  have hqa : quarkLineMat t L η a = 1 := by simp [quarkLineMat, ha, hins]
  have hqb : quarkLineMat t L η (Γ.g.pair b) = 1 := by
    simp [quarkLineMat, hb, Γ.g.pair_invol, hins]
  simp [hqa, hqb, spinOf]

open Chain in
/-- **[P5.V.d1]** Contracting the two Born photon slots yields the two photon-mode
matrices at dimension four. -/
private theorem sum_born_photon_trace (k : Kin nf) (v : Fin 4 → ℂ)
    (B : Matrix (Fin 4) (Fin 4) ℂ) :
    let D := photonSplit 4 k.projectorP k.q k.Q k.i
    let T (u w : Fin 4 → ℂ) := Matrix.trace ((D4.γ w * D4.γ v * D4.γ u) * B)
    ∑ ρ : Fin 4, ∑ σ : Fin 4, photonWeight 4 k.projectorP k.q k.Q k.i ρ σ *
      T (basisSlot ρ) (basisSlot σ) =
      -D.1 * Matrix.trace (CtGraphs.photonChainMat 4 (cvec k.projectorP) v .metric * B) +
      D.2 * Matrix.trace (CtGraphs.photonChainMat 4 (cvec k.projectorP) v .momenta * B) := by
  intro D T
  let P := cvec k.projectorP
  have hvec : ∑ ρ : Fin 4, P ρ • basisSlot ρ = P := by
    ext j
    simp [basisSlot, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have hγ : ∑ ρ : Fin 4, P ρ • D4.γ (basisSlot ρ) = D4.γ P := by
    conv_rhs => rw [← hvec, map_sum]
    simp only [map_smul]
  have hmetric :
      (∑ ρ : Fin 4, DiracModel4.η ρ • (D4.γ (basisSlot ρ) * D4.γ v * D4.γ (basisSlot ρ))) =
        CtGraphs.photonChainMat 4 P v .metric := by
    simpa only [D4, DiracModelD.rules, DiracModel4.contract_sandwich, basisSlot, CtGraphs.photonChainMat,
      show (2 - 4 : ℂ) = -2 by norm_num] using
      DiracModel4.contract_sandwich_slash v
  have hM :
      ∑ ρ : Fin 4, ∑ σ : Fin 4, P ρ * P σ * T (basisSlot ρ) (basisSlot σ) =
        Matrix.trace (CtGraphs.photonChainMat 4 P v .momenta * B) := by
    change _ = Matrix.trace ((D4.γ P * D4.γ v * D4.γ P) * B)
    conv_rhs => rw [← hγ]
    simp only [T, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hG :
      (∑ ρ : Fin 4, -DiracModel4.η ρ * T (basisSlot ρ) (basisSlot ρ)) =
        -Matrix.trace (CtGraphs.photonChainMat 4 P v .metric * B) := by
    rw [← hmetric]
    simp only [T, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  rw [sum_photonWeight_mul 4 k.projectorP k.q k.Q k.i
    (fun ρ σ => T (basisSlot ρ) (basisSlot σ))]
  change D.1 * _ + D.2 * (∑ ρ : Fin 4, ∑ σ : Fin 4, P ρ * P σ *
    T (basisSlot ρ) (basisSlot σ)) = _
  rw [hM, hG, mul_neg, neg_mul]

set_option maxHeartbeats 450000 in
open Chain in
/-- **[P5.V.d1]** For a projected Born chain the four free spin labels close its
hard path to a trace. The two target labels retain the plus projector. -/
private theorem born_projected_dirac_sum (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (hbub : ¬ Γ.g.PhotonBubble) (t : Term Γ) (f : Fin nf) (a b c : Fin Γ.g.nH)
    (hss : openChains {t with pairProj := []} = some [[a, c, Γ.g.pair b]])
    (ha : Γ.g.kind (Γ.g.vtx a) = .target) (hb : Γ.g.kind (Γ.g.vtx b) = .target)
    (haf : Γ.g.field a = .quark f) (hbf : Γ.g.field b = .antiquark f)
    (hCL : Γ.g.kind (Γ.g.vtx c) = .current f)
    (hCR : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .current f)
    (hcut : Canon.isCut Γ c = true) (hcs : Γ.side (Γ.g.vtx c) = true)
    (hsb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hIns : t.ins = fun _ => 1) (hRes : ∀ e, t.res e = none) (hp : t.pairProj = [.quark a b])
    (σ : Assign Γ) (hσ : tgtSpinOnly σ) (hcolor : colorFactorD t σ ≠ 0)
    (L : FullLoop Γ) (η : ℝ) :
    let gp := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
    let gm := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
    let k := t.kin
    let P := cvec k.projectorP
    let v := cvec (t.propMom c L)
    let D := photonSplit 4 k.projectorP k.q k.Q k.i
    diracSumPair t σ L η (.quark a b) =
      -D.1 * (Matrix.trace (((k.charge f : ℂ) ^ 2 • CtGraphs.photonChainMat 4 P v .metric) * gm) *
        gp (spinOf σ b) (spinOf σ a)) +
      D.2 * (Matrix.trace (((k.charge f : ℂ) ^ 2 • CtGraphs.photonChainMat 4 P v .momenta) * gm) *
        gp (spinOf σ b) (spinOf σ a)) := by
  intro gp gm k P v D
  have hk : Γ.g.gPower ≤ 1 := by omega
  let e := Γ.g.pair b
  let j := Γ.g.pair c
  let i := Γ.g.pair a
  have hqA : (Γ.g.field a).quarkLike := by simp [haf, FieldKind.quarkLike]
  have hqB : (Γ.g.field b).quarkLike := by simp [hbf, FieldKind.quarkLike]
  have hno (g : Fin Γ.g.nH) : Γ.g.field g ≠ .gluon := by
    intro hg
    by_cases h : Γ.g.kind (Γ.g.vtx g) = .target
    · obtain ⟨f', hf'⟩ := order_zero_current hD horder (hD.wf.no_target_selfloop g h)
      have hq := CutGraph.isQuarkLike_of_photon hD.wf hf' (e := g) rfl
      simp [hg, CutGraph.isQuarkLike] at hq
    · obtain ⟨f', hf'⟩ := order_zero_current hD horder h
      have hq := CutGraph.isQuarkLike_of_photon hD.wf hf' (e := Γ.g.pair g)
        (congrArg Γ.g.vtx (Γ.g.pair_invol g))
      rw [hD.wf.dual, hg] at hq
      simp [FieldKind.dual, CutGraph.isQuarkLike] at hq
  have hfg : freeGluons (Γ := Γ) = [] := by simp [freeGluons, hno]
  have ⟨hfree, hnd⟩ := freeHE_openChains_lowOrder hD hk hbub hss
  rw [hfg] at hfree hnd
  change freeHE (Γ := Γ) = [c, e, i, j].toFinset at hfree
  change [c, e, i, j].Nodup at hnd
  have hperm : [c, e, i, j].Perm [e, j, c, i] :=
    (List.Perm.swap e c [i, j]).trans
      (.cons e ((List.Perm.cons c (List.Perm.swap j i [])).trans (.swap j c [i])))
  have hnd' : [e, j, c, i].Nodup := hperm.nodup hnd
  have hfree' : freeHE (Γ := Γ) = [e, j, c, i].toFinset :=
    hfree.trans (List.toFinset_eq_of_perm _ _ hperm)
  obtain ⟨a', hwalk⟩ := openChains_mem_walk hss (by simp : [a, c, e] ∈ [[a, c, e]])
  have ha' : a = a' := (List.cons.inj hwalk).1
  subst a'
  have steps (n : ℕ) (hw : walkQuark n a = [c, e]) :
      nextQuark a = some c ∧ nextQuark c = some e := by
    cases n with
    | zero => simp [walkQuark] at hw
    | succ n =>
      cases hg : nextQuark a with
      | none => simp [walkQuark, hg] at hw
      | some g =>
        simp only [walkQuark, hg, List.cons.injEq] at hw
        obtain ⟨he, hw⟩ := hw
        subst g
        refine ⟨rfl, ?_⟩
        cases n with
        | zero => simp [walkQuark] at hw
        | succ n =>
          cases hg' : nextQuark c with
          | none => simp [walkQuark, hg'] at hw
          | some g' =>
            simp only [walkQuark, hg', List.cons.injEq] at hw
            exact congrArg some hw.1
  have hnext := steps Γ.g.nH (List.cons.inj hwalk).2.symm
  have hcfield := (nextQuark_field hnext.1)
  have hqC : (Γ.g.field c).quarkLike := by
    obtain ⟨g, hg⟩ := hcfield
    simp [hg, FieldKind.quarkLike]
  have hδ (s : Fin Γ.g.nH → Fin 4) :
      lineColor (liftSpin σ s) (min c (Γ.g.pair c)) = 1 := by
    apply lineColor_liftSpin_eq_one t _ _ hcolor
    rcases lt_or_gt_of_ne (hD.wf.no_external c).symm with h | h
    · simpa [min_eq_left h.le] using h
    · simpa [min_eq_right h.le, Γ.g.pair_invol] using h
  have hnoG (τ : Assign Γ) :
      (∏ x ∈ Finset.univ.filter (fun x : Fin Γ.g.nH => x < Γ.g.pair x ∧
        Γ.g.field x = .gluon), lineFactor t τ L η x) = 1 := by simp [hno]
  have hpair : pairFlow (.quark a b : PairProj Γ) = .quark a b := by simp [pairFlow, haf]
  have hA : quarkLineMat t L η a = 1 := by simp [quarkLineMat, ha, hIns]
  have hB : quarkLineMat t L η (Γ.g.pair b) = 1 := by
    simp [quarkLineMat, hb, hIns, Γ.g.pair_invol]
  have hnc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target := by
    rw [← (nextQuark_spec' _ _ hnext.2).1]
    simp [e, hCR]
  have hC : quarkLineMat t L η c = D4.γ v := by
    simp [quarkLineMat, hCL, hnc, hcut, hcs, hIns, hRes, v]
  have hcPair : min c (Γ.g.pair c) ∉ pairEdges t := by
    simp only [pairEdges, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    have hct : Γ.g.kind (Γ.g.vtx c) ≠ .target := by simp [hCL]
    have hd : c ≠ i ∧ c ≠ e ∧ j ≠ i ∧ j ≠ e := by
      dsimp only [i, j, e] at hnd' ⊢
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true] at hnd'
      tauto
    rcases min_choice c (Γ.g.pair c) with hh | hh
    · rw [hh]
      exact fun h => h.elim (fun he => hct (he ▸ ha)) fun h =>
        h.elim hd.1 fun h => h.elim (fun he => hct (he ▸ hb)) hd.2.1
    · rw [hh]
      exact fun h => h.elim (fun he => hnc (he ▸ ha)) fun h =>
        h.elim hd.2.2.1 fun h => h.elim (fun he => hnc (he ▸ hb)) hd.2.2.2
  let V (ρ : Fin 4) := (Complex.I * 1 * (k.charge f : ℂ)) • D4.γ (basisSlot ρ)
  let U (ρ : Fin 4) := Chain.sideConj false (Complex.I * 1 * (k.charge f : ℂ)) •
    D4.γ (basisSlot ρ)
  have hVL (τ : Assign Γ) (ρL ρR : Fin 4) :
      vertexDirac t τ L ρL ρR (Γ.g.vtx c) = V ρL (spinOf τ c) (spinOf τ i) := by
    rw [vertexDirac_chain_lowOrder hD hk t hnext.1
      (fun g hg => by rw [hCL] at hg; cases hg) τ L ρL ρR]
    simp [chainVtxMat, hCL, hcs, V, i, Chain.sideConj, k, D4, DiracModelD.rules]
  have hVR (τ : Assign Γ) (ρL ρR : Fin 4) :
      vertexDirac t τ L ρL ρR (Γ.g.vtx (Γ.g.pair b)) = U ρR (spinOf τ e) (spinOf τ j) := by
    rw [vertexDirac_chain_lowOrder hD hk t hnext.2
      (fun g hg => by rw [hCR] at hg; cases hg) τ L ρL ρR]
    simp [chainVtxMat, hCR, hsb, U, e, j, k, D4, DiracModelD.rules]
  let O : PathData (Fin Γ.g.nH) := ⟨[gp], [], spinOf σ b, spinOf σ a⟩
  have htrace (ρL ρR : Fin 4) :
      (∑ τ ∈ Finset.univ.filter (fun τ : Assign Γ => tgtProj τ = σ),
        diracBodyPair t τ L η ρL ρR (.quark a b)) =
        Matrix.trace ((U ρR * D4.γ v * V ρL) * gm) * gp (spinOf σ b) (spinOf σ a) := by
    let F (s : Fin Γ.g.nH → Fin 4) :=
      pathProd s [U ρR, D4.γ v, V ρL, gm] [j, c, i] (s e) (s e) *
        pathProd s O.Ms O.cs O.a O.b
    have hf := sum_freeSet_projected_paths (spinOf σ) (spinOf σ) [] e
      [U ρR, D4.γ v, V ρL] [j, c, i] O hnd' rfl rfl
    have hf' : (∑ s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)), F s) =
        Matrix.trace ((U ρR * D4.γ v * V ρL) * gm) * gp (spinOf σ b) (spinOf σ a) := by
      rw [hfree']
      simpa only [F, O, gm, List.map_nil, List.prod_nil, one_mul, List.prod_cons,
        List.nil_append, List.append_nil, List.cons_append, mul_one, mul_assoc] using hf
    rw [← hf']
    refine sum_fibre_eq_sum_freeSet σ hσ _ F fun τ hτ => ?_
    have hla : spinOf τ a = spinOf σ a := by rw [← hτ]; simp [spinOf, tgtProj_of_target τ ha]
    have hlb : spinOf τ b = spinOf σ b := by rw [← hτ]; simp [spinOf, tgtProj_of_target τ hb]
    have hτ' : liftSpin σ (spinOf τ) = τ := liftSpin_spinOf hτ
    have hδ' := hδ (spinOf τ)
    rw [hτ'] at hδ'
    have haMem : min a (Γ.g.pair a) ∈ pairEdges t := by
      rcases min_choice a (Γ.g.pair a) with h | h <;> simp [h, pairEdges, hp]
    have hbMem : min (Γ.g.pair b) (Γ.g.pair (Γ.g.pair b)) ∈ pairEdges t := by
      rw [Γ.g.pair_invol]
      rcases min_choice (Γ.g.pair b) b with h | h <;> rw [h] <;> simp [pairEdges, hp]
    have hlines :
        ([a, c, Γ.g.pair b].filter (fun q => min q (Γ.g.pair q) ∉ pairEdges t)) = [c] := by
      simp [haMem, hbMem, hcPair]
    rw [diracBodyPair_openChains hD hk hbub hss hp hqA hqB]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.tail_cons,
      List.flatten_cons, List.flatten_nil, hlines, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, hnoG, hVL, hVR, hδ', hpair, pairSpinFactor, hA, hB, hC, hla, hlb,
      one_mul, mul_one]
    dsimp only [F, O, pathProd, e, j, i, gm, gp]
    ring
  have hphase (ρL ρR : Fin 4) :
      U ρR * D4.γ v * V ρL =
        (k.charge f : ℂ) ^ 2 • (D4.γ (basisSlot ρR) * D4.γ v * D4.γ (basisSlot ρL)) := by
    simp only [U, V, Chain.sideConj, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Bool.false_eq_true, ↓reduceIte, ← starRingEnd_apply, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    congr 1
    linear_combination -((k.charge f : ℂ) ^ 2) * Complex.I_sq
  have hs := sum_born_photon_trace k v gm
  simp only [diracSumPair, htrace, hphase, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  simp only [mul_left_comm _ ((k.charge f : ℂ) ^ 2), ← mul_assoc _ _ (gp _ _),
    ← Finset.sum_mul, ← Finset.mul_sum]
  have h := congrArg (fun z : ℂ => (k.charge f : ℂ) ^ 2 * z * gp (spinOf σ b) (spinOf σ a)) hs
  linear_combination h

open Polynomial in
/-- **[P5.V.d1]** The exact chain coefficient is determined by its matrix entry at
the same finite interpolation nodes used for the projected pieces. -/
private theorem chainCoeff_entry_eq_interp (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (r s : Fin 4) {k : ℕ} (hk : k ∈ Finset.range (18 * hs.length + 1)) :
    chainCoeff t L η pm hs μT k r s =
      interpCoeff (18 * hs.length) (fun d => chainMatTD t ⟨0, L, 0, true⟩ η d pm hs μT r s) k := by
  let I := Finset.range (18 * hs.length + 1)
  let p : ℂ[X] := ∑ j ∈ I, C (chainCoeff t L η pm hs μT j r s) * X ^ j
  have hcoeff : p.coeff k = chainCoeff t L η pm hs μT k r s := by
    simp [p, I, hk]
  have hdeg : p.degree < I.card := by
    refine (degree_le_of_natDegree_le (n := 18 * hs.length) ?_).trans_lt ?_
    · exact natDegree_sum_le_of_forall_le I _ fun j hj =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · simpa only [I, Finset.card_range, Nat.cast_lt] using Nat.lt_succ_self (18 * hs.length)
  have heval (d : ℂ) : p.eval d = chainMatTD t ⟨0, L, 0, true⟩ η d pm hs μT r s := by
    rw [chainMatTD_eq_sum_chainCoeff]
    simp only [p, I, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (I : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective (R := ℂ) (show (a : ℂ) = (b : ℂ) from h)
  rw [← hcoeff, Lagrange.eq_interpolate hinj hdeg]
  simp [Lagrange.interpolate_apply, coeff_C_mul, interpCoeff, heval, I]

/-- **[P5.V.d1]** The four-dimensional Born pre-integrand is independent of `η`. The target
lines are amputated in the evaluator and the remaining propagators are cut. -/
theorem preIntegrand_eta_indep_of_order_zero (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (L : FullLoop Γ) (η η' : ℝ) : preIntegrand t L η = preIntegrand t L η' := by
  have hq (u : Term Γ) (h : Fin Γ.g.nH) : quarkLineMat u L η h = quarkLineMat u L η' h := by
    rcases target_or_cut_of_order_zero hD horder h with hh | hh | hh <;> simp [quarkLineMat, hh]
  have hg (u : Term Γ) (h : Fin Γ.g.nH) (μ ν : Fin 4) :
      gluonLineNum u L η h μ ν = gluonLineNum u L η' h μ ν := by
    rcases target_or_cut_of_order_zero hD horder h with hh | hh | hh <;> simp [gluonLineNum, hh]
  have hspecies (h : Fin Γ.g.nH) : CutGraph.isQuarkLike (Γ.g.field h) := by
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · obtain ⟨f, hf⟩ := order_zero_current hD horder (hD.wf.no_target_selfloop h ht)
      exact CutGraph.isQuarkLike_of_photon hD.wf hf (e := h) rfl
    · obtain ⟨f, hf⟩ := order_zero_current hD horder ht
      have hp := CutGraph.isQuarkLike_of_photon hD.wf hf (e := Γ.g.pair h)
        (congrArg Γ.g.vtx (Γ.g.pair_invol h))
      rw [hD.wf.dual] at hp
      cases hh : Γ.g.field h <;> simp_all [CutGraph.isQuarkLike, FieldKind.dual]
  have hline (u : Term Γ) (σ : Assign Γ) (h : Fin Γ.g.nH) :
      lineFactor u σ L η h = lineFactor u σ L η' h := by
    have hs := hspecies h
    cases hh : Γ.g.field h <;> simp_all [CutGraph.isQuarkLike, lineFactor]
  have hpair (u : Term Γ) (σ : Assign Γ) :
      pairFactor u σ L η = pairFactor u σ L η' := by
    funext p
    cases p with
    | quark l r => cases Γ.g.field l <;> simp [pairFactor, quarkPairFactor, hq]
    | gluon l r => simp [pairFactor, hg]
  simp only [preIntegrand, hline, hpair]

/-- **[P5.V.d1]** The `d`-dimensional DIS Born pre-integrand is independent of `η`, also
for the pair-projected terms. -/
theorem preIntegrandD_eta_indep_of_order_zero (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (hpdf : t.kin.pdf = none) (H : HardSplit Γ) (η η' : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t H η' d := by
  have hinner := innerGluonReps_nil_lowOrder hD (by omega)
  have hline (u : Term Γ) (h : Fin Γ.g.nH) : quarkLineD u H η h = quarkLineD u H η' h := by
    rcases target_or_cut_of_order_zero hD horder h with hh | hh | hh <;> simp [quarkLineD, hh]
  have helems (u : Term Γ) (pm : PhotonMode) (hs ch) :
      chainElemsD u H η pm hs ch = chainElemsD u H η' pm hs ch := by
    cases hs <;> simp only [chainElemsD, hline]
  have hpair (u : Term Γ) (sp : Fin Γ.g.nH → Fin 4) (p : PairProj Γ) :
      pairSpinFactor u H.loops η sp p = pairSpinFactor u H.loops η' sp p := by
    have hq (h : Fin Γ.g.nH) : quarkLineMat u H.loops η h = quarkLineMat u H.loops η' h := by
      rcases target_or_cut_of_order_zero hD horder h with hh | hh | hh <;> simp [quarkLineMat, hh]
    cases p <;> simp only [pairSpinFactor, hq]
  have hG : openChainG t = none := by
    unfold openChainG
    split
    · rfl
    · split
      · rfl
      · rw [ite_eq_right_iff]
        intro h
        exfalso
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨-, hany⟩, -⟩ := h
        obtain ⟨v, -, hv⟩ := List.any_eq_true.mp hany
        have hle := Γ.g.gPower_kind_le v
        rw [beq_iff_eq.mp hv, horder] at hle
        simp [VertexKind.gPower] at hle
  simp only [preIntegrandD, hpdf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    preIntegrandMCD, preIntegrandPPD, preIntegrandGD, hG, preIntegrandPPT, preIntegrandPPN, multiChainAmpD,
    chainMatTD, chainMatMD, chainGluonReps, pairHardMatD, hinner, List.filter_nil,
    List.map_nil, chainLineD, pairHardLineD, pairPieceLines, helems, hpair]

/-- **[P5.V.d1]** The Born regulator limits take the values of the two evaluators at `η = 0`.
On the dim-reg side this holds also after the outer loop integration, at each `ε`. -/
theorem tendsto_regulator_born (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0) (t : Term Γ)
    (hpdf : t.kin.pdf = none) (ε : ℂ) :
    (∀ ℓ, Tendsto (termEvalAt t ℓ) (𝓝[>] 0) (𝓝 (termEvalAt t ℓ 0))) ∧
      (∀ ℓ η, termEvalDAt t false 0 0 ℓ η ε = termEvalDAt t false 0 0 ℓ 0 ε) ∧
        Tendsto (fun η => ∫ ℓ, termEvalDAt t false 0 0 ℓ η ε)
        (𝓝[>] 0) (𝓝 (∫ ℓ, termEvalDAt t false 0 0 ℓ 0 ε)) := by
  have he (ℓ : LoopMomenta Γ) (η : ℝ) :
      termEvalDAt t false 0 0 ℓ η ε = termEvalDAt t false 0 0 ℓ 0 ε := by
    simp only [termEvalDAt, preIntegrandD_eta_indep_of_order_zero hD horder t hpdf _ η 0]
  refine ⟨?_, he, ?_⟩
  · intro ℓ
    have he : termEvalAt t ℓ = fun _ => termEvalAt t ℓ 0 := by
      funext η
      simp only [termEvalAt, preIntegrand_eta_indep_of_order_zero hD horder t _ η 0]
    rw [he]
    exact tendsto_const_nhds
  · simp only [he]
    exact tendsto_const_nhds

/-- **[P5.V.d1] The two 4-d evaluators have the same integral on a Born term of the witness**
(B99 (A)): the values [GE.E15p] in `(ℓ⁺, ℓ_T)` and [GE.14] in `(ℓ⁻, ℓ_T)`, by [R.15c.1.m16]. This is the
hypothesis `hcv` of [R.15c.1.h87]. -/
private theorem born_change_variables (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (f : Fin nf) {vT : Fin Γ.g.nV} (hvT : Γ.g.kind vT = .target)
    (hlegs : (targetFactorEdges t vT).map
      (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) =
        [(.quark f, true), (.antiquark f, false)])
    (hpdf : t.kin.pdf = none) (huv : t.uvSub = []) (hct : t.pdfCt = none)
    (hhas : hasCt (Γ := Γ) = false) (hos : onShellInsertion t = false)
    (hqT : t.kin.q.perp = 0) :
    Integrable (fun ℓ => limUnder (𝓝[>] (0 : ℝ)) fun η => termEvalPlusAt t ℓ η) →
      Integrable (termEval t) ∧ ∫ ℓ, termEval t ℓ =
        ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) fun η => termEvalPlusAt t ℓ η := by
  obtain ⟨_, _, c, j₀, _, _, _, _, _, _, _, _, _, _, _, _, _, hloop, hreps, ha, heik, _⟩ :=
    born_witness_cut_data hD horder t f hvT hlegs
  obtain ⟨hi, hI⟩ := integrable_termEvalPlusAt_iff t c j₀ hloop hreps ha heik hqT 0
  have hP : (fun ℓ => limUnder (𝓝[>] (0 : ℝ)) fun η => termEvalPlusAt t ℓ η) =
      fun ℓ => termEvalPlusAt t ℓ 0 := by
    funext ℓ
    have he : (fun η => termEvalPlusAt t ℓ η) = fun _ => termEvalPlusAt t ℓ 0 := by
      funext η
      simp only [termEvalPlusAt, preIntegrand_eta_indep_of_order_zero hD horder t _ η 0]
    rw [he]
    exact tendsto_const_nhds.limUnder_eq
  have hE : termEval t = fun ℓ => termEvalAt t ℓ 0 := by
    funext ℓ
    have he : (fun η => termEvalAt t ℓ η) = fun _ => termEvalAt t ℓ 0 := by
      funext η
      simp only [termEvalAt, preIntegrand_eta_indep_of_order_zero hD horder t _ η 0]
    simp only [termEval, hct, hpdf, hhas, hos, huv, Option.isSome_none, Bool.or_false,
      Bool.false_eq_true, if_false, List.map_nil, List.sum_nil, sub_zero]
    rw [he]
    exact tendsto_const_nhds.limUnder_eq
  rw [hP, hE]
  exact fun h => ⟨hi.mp h, hI.symm⟩

/-- **[P5.V.d1]** There are no on-shell insertions at Born order, since every line either
touches the target or crosses the cut. -/
private theorem onShellInsertion_eq_false_of_order_zero (hD : Γ.IsDIS)
    (horder : Γ.g.gPower = 0) (t : Term Γ) : onShellInsertion t = false := by
  unfold onShellInsertion
  rw [List.any_eq_false]
  intro h _
  rcases target_or_cut_of_order_zero hD horder h with hh | hh | hh <;> simp [hh]

/-- **[P5.V.d1]** The two pre-integrands of a DIS term vanish when its witness target factor
vanishes for all assignments at the target. -/
private theorem preIntegrands_eq_zero_of_targetFactor (hD : Γ.IsDIS) (t : Term Γ)
    (hpdf : t.kin.pdf = none)
    (hzero : ∀ v, Γ.g.kind v = .target → ∀ σ L, targetFactor t σ L v = 0) :
    (∀ L η, preIntegrand t L η = 0) ∧ (∀ H η d, preIntegrandD t H η d = 0) := by
  have hpdf' : t.factorTerm.kin.pdf = none := hpdf
  obtain ⟨v, ht⟩ := hD.exists_target
  have hvt := (ht v).mpr rfl
  have hv : ((List.finRange Γ.g.nV).find? fun w => Γ.g.kind w == .target) = some v := by
    cases he : (List.finRange Γ.g.nV).find? (fun w => Γ.g.kind w == .target) with
    | none => simpa [hvt] using List.find?_eq_none.mp he v (List.mem_finRange v)
    | some w => exact congrArg some ((ht w).mp (by simpa using List.find?_some he))
  have hz := hzero v hvt
  constructor
  · intro L η
    simp [preIntegrand, hpdf', hv, hz]
  · intro H η d
    have hppt (hs) : preIntegrandPPT t H η d hs v = 0 := by
      unfold preIntegrandPPT
      split <;> simp [hz]
    have hppn (hs) : preIntegrandPPN t H η d hs v = 0 := by
      unfold preIntegrandPPN
      split <;> simp [hz]
    have hppd : preIntegrandPPD t H η d = 0 := by
      have hgd : preIntegrandGD t H η d = 0 := by
        cases hg : openChainG t with
        | none => simp [preIntegrandGD, hg]
        | some hs =>
          simp only [preIntegrandGD, hg, hv]
          split <;> simp [hz]
      cases hp : pairChain t <;> simp [preIntegrandPPD, hv, hp, hppt, hppn, hgd]
    have hmcd : preIntegrandMCD t H η d = 0 := by
      cases hcs : openChains t <;> simp [preIntegrandMCD, hcs, hv, hz, hppd]
    cases hc : openChain t with
    | some hs =>
      simp only [preIntegrandD, hpdf, hv, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [hz]
    | none => rw [preIntegrandD_eq_preIntegrandMCD t hpdf hc, hmcd]

end GE

variable {th : QCDTheory}

/-- **[P5.V.d1]** On the positive Born cut the target-leg cutoff divided by the regulated
quark pole has one bound across the cut. The exact photon supplies the lower plus margin. -/
theorem norm_spacelikeWitness_exact_cut_pole_le (ct : CounterTerms th.nf) (f : Fin th.nf)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μ : ℝ) (p : LF.Momentum) (hp : 0 < p.1) (η : ℝ) :
    let q := (GE.disKin th ct (spacelikeQuarkTarget th.nf f) i x Q μ).q
    let k := CtGraphs.legMom q p
    ‖(spacelikeCutoff k.minus : ℂ) / ((LC.dot k k : ℂ) - (η : ℂ) * Complex.I)‖ ≤
      (2 * (-q.plus))⁻¹ := by
  intro q k
  have hq : q.plus < 0 :=
    CtGraphs.disKin_q_plus_neg ct (spacelikeQuarkTarget th.nf f) i Q μ x.2.1
  have hk : k.plus = p.1 - q.plus := (CtGraphs.legMom_comps q rfl p).1
  have hkp : 0 < k.plus := by linarith
  refine (norm_spacelikeCutoff_div_le k hkp η).trans ?_
  exact inv_anti₀ (by linarith) (by linarith)

/-- **[P5.V.d1]** The exact Born witness cut is integrable in the cut coordinates
when its spin and colour contributions are contracted against linear forms in the cut slash.
The Q9 photon keeps the target plus component away from zero on the positive cut. -/
theorem integrable_spacelikeWitness_exact_cut (ct : CounterTerms th.nf) (f : Fin th.nf)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μ : ℝ)
    (spins : (Fin 3 × Fin 4 × Fin 4) → ∀ j : Fin 2,
      (([(.quark f, true), (.antiquark f, false)] : List (FieldKind th.nf × Bool)).get j).1.spinIdx)
    (colors : (Fin 3 × Fin 4 × Fin 4) → ∀ j : Fin 2,
      (([(.quark f, true), (.antiquark f, false)] : List (FieldKind th.nf × Bool)).get j).1.colorIdx)
    (φ : Fin 3 × Fin 4 × Fin 4 → (Fin 4 → ℂ) →L[ℂ] ℂ) :
    let T := spacelikeQuarkTarget th.nf f
    let q := (GE.disKin th ct T i x Q μ).q
    Integrable (fun p : LF.Momentum => (LF.cutFactor p.1 : ℂ) * ∑ j,
      T.amp [(.quark f, true), (.antiquark f, false)]
        ![CtGraphs.legMom q p, CtGraphs.legMom q p] (spins j) (colors j) *
          φ j (GE.cvec (LF.onShell p))) := by
  let T := spacelikeQuarkTarget th.nf f
  exact CtGraphs.integrable_target_handbag_cut (GE.disKin th ct T i x Q μ)
    (spacelikeQuarkTarget_collinearScaling th.nf f) (.quark f) (.antiquark f)
    spins colors φ (CtGraphs.disKin_q_plus_neg ct T i Q μ x.2.1) rfl

/-- **[P5.V.d1]** The projected Born witness slice, including the exact cut Jacobian,
is integrable at a fixed interior plus fraction. The decay estimate applies across the
minus and transverse edges of the cut. -/
theorem integrable_spacelikeWitness_projected_cut (ct : CounterTerms th.nf) (f : Fin th.nf)
    (i : StructFn) (x Q μ : ℝ) (j : Fin 3 × Fin 4 × Fin 4)
    {A : ℝ} (hA : 0 < A) (hAP : A < 1) (c : ℝ) :
    let k := GE.disKin th ct (spacelikeQuarkTarget th.nf f) i x Q μ
    Integrable (fun p : LF.Momentum =>
      ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
        CtGraphs.handbagAmp k f
          ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c, p.2⟩
          ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c, p.2⟩ j) := by
  let k := GE.disKin th ct (spacelikeQuarkTarget th.nf f) i x Q μ
  have hT : k.T.CollinearScaling := spacelikeQuarkTarget_collinearScaling th.nf f
  obtain ⟨C, hC, hdecay⟩ := CtGraphs.exists_handbagAmp_proj_bound k hT f hA hAP j
  exact CtGraphs.integrable_slope_slice_of_decay
    (G := fun m v => CtGraphs.handbagAmp k f ⟨A, m, v⟩ ⟨A, m, v⟩ j)
    (CtGraphs.continuous_handbagAmp_proj k hT f hA hAP j).measurable
    hA k.T.m_pos.ne' hC hdecay c

/-- **[P5.V.d1]** A single spin-colour contraction of the exact cut is integrable.
The one-cut estimate applies to each assignment before the finite spin sum. -/
private theorem integrable_exact_cut_assignment {nf : ℕ} (k : GE.Kin nf)
    (hT : k.T.CollinearScaling) (hq : k.q.plus < 0) (hqT : k.q.perp = 0)
    (l r : FieldKind nf)
    (spins : ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx)
    (φ : (Fin 4 → ℂ) →L[ℂ] ℂ) :
    Integrable (fun p : LF.Momentum => (LF.cutFactor p.1 : ℂ) *
      (k.T.amp [(l, true), (r, false)] ![CtGraphs.legMom k.q p, CtGraphs.legMom k.q p]
        spins colors * φ (GE.cvec (LF.onShell p)))) := by
  let σ : Fin 3 × Fin 4 × Fin 4 := (0, 0, 0)
  have hI := CtGraphs.integrable_target_handbag_cut k hT l r (fun _ => spins) (fun _ => colors)
    (fun i => if i = σ then φ else 0) hq hqT
  refine hI.congr (ae_of_all _ fun p => congrArg ((LF.cutFactor p.1 : ℂ) * ·) ?_)
  rw [Finset.sum_eq_single σ]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

open _root_.DISFact.GE in
/-- **[P5.V.d1]** The exact cut at one interpolation node has an integrable
spin-colour contraction after the affine loop change of variables. -/
private theorem integrable_born_exact_cut_node {nf : ℕ} {Γ : CutGraph nf}
    (k : Kin nf) (R : MomentumRouting Γ) (hT : k.T.CollinearScaling)
    (hq : k.q.plus < 0) (hqT : k.q.perp = 0)
    (a b c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops) (vT : Fin Γ.g.nV)
    (hab : targetFactorEdges (Term.base k R) vT = [a, b])
    (hsa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hsb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hloop : ∀ i, i = j₀) (hreps : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j₀ = 1 ∨ R.loopCoeff c j₀ = -1) (heik : eikCoord R j₀ = false)
    (hla : ∀ i, R.loopCoeff b i = -R.loopCoeff a i) (hqa : R.qCoeff b = -R.qCoeff a)
    (hlc : ∀ i, R.loopCoeff a i = R.loopCoeff c i) (hqc : R.qCoeff a = R.qCoeff c + -1)
    (σ : Assign Γ) (m : ℕ) (pm : PhotonMode) :
    let t := Term.base k R
    Integrable (fun ℓ : LoopMomenta Γ => (LF.cutFactor (lfMom R k.q c ℓ).1 : ℂ) *
      (targetFactor t σ (assembleD t 0 0 ℓ 0) vT *
        CtGraphs.photonChainMat m (cvec k.projectorP) (cvec (LF.onShell (lfMom R k.q c ℓ)))
          pm (spinOf σ b) (spinOf σ a))) := by
  dsimp only
  let p (ℓ : LoopMomenta Γ) := lfMom R k.q c ℓ
  have hc₀ : R.loopCoeff c j₀ ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hmom (ℓ : LoopMomenta Γ) := handbag_moms k R c a b j₀ hloop hreps ha heik hla hqa hlc hqc ℓ
  obtain ⟨φ, hφ⟩ := exists_born_photon_entry m (cvec k.projectorP) pm (spinOf σ b) (spinOf σ a)
  let spins : ∀ i : Fin 2,
      (([(Γ.g.field a, true), (Γ.g.field b, false)] : List (FieldKind nf × Bool)).get i).1.spinIdx :=
    Fin.cons (σ a).1 (Fin.cons (σ b).1 finZeroElim)
  let colors : ∀ i : Fin 2,
      (([(Γ.g.field a, true), (Γ.g.field b, false)] : List (FieldKind nf × Bool)).get i).1.colorIdx :=
    Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ b).2) finZeroElim)
  let F (p : LF.Momentum) :=
    (LF.cutFactor p.1 : ℂ) *
      (k.T.amp [(Γ.g.field a, true), (Γ.g.field b, false)]
        ![CtGraphs.legMom k.q p, CtGraphs.legMom k.q p] spins colors * φ (cvec (LF.onShell p)))
  have hF : Integrable F :=
    integrable_exact_cut_assignment k hT hq hqT _ _ spins colors φ
  have hne : ((R.loopCoeff c j₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc₀
  refine (CtGraphs.integrable_comp_affine_loop j₀ hloop F hF hne
    ((R.qCoeff c : ℝ) • (k.q.plus, k.q.perp))).congr (ae_of_all _ fun ℓ => ?_)
  dsimp only
  rw [← lfMom_eq R k.q c j₀ hloop]
  change F (p ℓ) = _
  rw [targetFactor_eq_on_of_edges hab (by simp)]
  rw [targetFactorOn_pair k R]
  generalize hsa' : Γ.side (Γ.g.vtx (Γ.g.pair a)) = sa
  generalize hsb' : Γ.side (Γ.g.vtx (Γ.g.pair b)) = sb
  cases hsa'.symm.trans hsa
  cases hsb'.symm.trans hsb
  simp only [Bool.false_eq_true, ↓reduceIte, (hmom ℓ).2.1, (hmom ℓ).2.2,
    CtGraphs.lcNeg_lcNeg_eq]
  simp only [F, spins, colors, CtGraphs.legMom, hφ]
  rfl

set_option maxHeartbeats 1500000 in
open _root_.DISFact.GE in
/-- **[P5.V.d1]** The exact Born piece is integrable after finite interpolation
of the one-cut matrix entries. -/
private theorem integrable_born_exact_piece {nf : ℕ} {Γ : CutGraph nf}
    (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0) (k : Kin nf) (R : MomentumRouting Γ)
    (hT : k.T.CollinearScaling) (hq : k.q.plus < 0) (hqT : k.q.perp = 0)
    (f : Fin nf) (a b c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops) (vT : Fin Γ.g.nV)
    (hfind : ((List.finRange Γ.g.nV).find? fun w => Γ.g.kind w == .target) = some vT)
    (hab : targetFactorEdges (Term.base k R) vT = [a, b])
    (hta : Γ.g.kind (Γ.g.vtx a) = .target) (htb : Γ.g.kind (Γ.g.vtx b) = .target)
    (hCL : Γ.g.kind (Γ.g.vtx c) = .current f)
    (hpc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target)
    (hCR : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .current f)
    (hcut : Canon.isCut Γ c = true) (hcs : Γ.side (Γ.g.vtx c) = true)
    (hsa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hsb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hloop : ∀ i, i = j₀) (hreps : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j₀ = 1 ∨ R.loopCoeff c j₀ = -1) (heik : eikCoord R j₀ = false)
    (hla : ∀ i, R.loopCoeff b i = -R.loopCoeff a i) (hqa : R.qCoeff b = -R.qCoeff a)
    (hlc : ∀ i, R.loopCoeff a i = R.loopCoeff c i) (hqc : R.qCoeff a = R.qCoeff c + -1)
    (j : Bool × ℕ) (hj : j.2 ∈ Finset.range (18 * [a, c, Γ.g.pair b].length + 1)) :
    let t := Term.base k R
    Integrable (fun ℓ : LoopMomenta Γ => (cutJac t ℓ : ℂ) *
      splitPiece t [a, c, Γ.g.pair b] j (assembleD t 0 0 ℓ 0) 0) := by
  intro t
  have hne : R.loopCoeff c j₀ ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hs := solveLoops_eq_of_oneCut t c j₀ hloop hreps hne heik
  let : Unique (Fin (cutReps (Γ := Γ)).length) :=
    ⟨⟨⟨0, by simp [hreps]⟩⟩, fun i => Fin.ext (cutIdx_val_eq_zero c hreps i)⟩
  have hmat : ∀ i i', cutMat t i i' = (R.loopCoeff c j₀ : ℝ) := by
    intro i i'
    simp only [cutMat, hs, cutIdx_val_eq_zero c hreps i',
      cutReps_get_of_oneCut c hreps i]
    rfl
  have hJ (ℓ : LoopMomenta Γ) : cutJac t ℓ = LF.cutFactor (lfMom R k.q c ℓ).1 := by
    rw [cutJac, show hardCutOf t = none from rfl, Matrix.det_unique, hmat,
      Fintype.prod_subsingleton _ default, cutTerm_of_subsingleton]
    simp only [reduceCtorEq, ite_false, cutReps_get_of_oneCut c hreps, lfMom]
    rcases ha with h | h <;> simp [h, t, Term.base]
  let S := [a, c, Γ.g.pair b]
  let I := Finset.range (18 * S.length + 1)
  let w (m : ℕ) := (Lagrange.basis I (fun i : ℕ => (i : ℂ)) m).coeff j.2
  let pm : PhotonMode := if j.1 then .momenta else .metric
  let C := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
    (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)
  let A (σ : Assign Γ) (m : ℕ) (ℓ : LoopMomenta Γ) :=
    (LF.cutFactor (lfMom R k.q c ℓ).1 : ℂ) *
      (targetFactor t σ (assembleD t 0 0 ℓ 0) vT *
        CtGraphs.photonChainMat m (cvec k.projectorP) (cvec (LF.onShell (lfMom R k.q c ℓ)))
          pm (spinOf σ b) (spinOf σ a))
  let B (σ : Assign Γ) (m : ℕ) := colorFactorD t σ * (k.charge f : ℂ) ^ 2 * w m
  have hA (σ : Assign Γ) (m : ℕ) : Integrable (A σ m) :=
    integrable_born_exact_cut_node k R hT hq hqT a b c j₀ vT hab hsa hsb hloop hreps ha
      heik hla hqa hlc hqc σ m pm
  have hI : Integrable (fun ℓ => C * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
      ∑ m ∈ I, B σ m * A σ m ℓ) :=
    (integrable_finsetSum _ fun σ _ =>
      integrable_finsetSum I fun m _ => (hA σ m).const_mul (B σ m)).const_mul C
  refine hI.congr (ae_of_all _ fun ℓ => ?_)
  have hmom := (handbag_moms k R c a b j₀ hloop hreps ha heik hla hqa hlc hqc ℓ).1
  have hc (σ : Assign Γ) (m : ℕ) :
      chainMatTD t ⟨0, assembleD t 0 0 ℓ 0, 0, true⟩ 0 m pm S (spinOf σ)
          (spinOf σ b) (spinOf σ a) =
        (k.charge f : ℂ) ^ 2 * CtGraphs.photonChainMat m (cvec k.projectorP)
          (cvec (LF.onShell (lfMom R k.q c ℓ))) pm (spinOf σ b) (spinOf σ a) := by
    rw [(GE.born_cut_chain_matrices hD horder t f a b c hta htb hCL hpc hCR hcut hcs hsb
      rfl (fun _ => rfl) _ 0 m pm _).1, Matrix.smul_apply, smul_eq_mul]
    change _ * CtGraphs.photonChainMat _ _ (cvec ((Term.base k R).propMom c _)) _ _ _ = _
    rw [hmom]
    rfl
  have hpiece : splitPiece t S j (assembleD t 0 0 ℓ 0) 0 =
      C * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor t σ (assembleD t 0 0 ℓ 0) vT *
          chainCoeff t (assembleD t 0 0 ℓ 0) 0 pm S (spinOf σ) j.2 (spinOf σ b) (spinOf σ a) := by
    have hfactor : t.factorTerm = t := Term.factorTerm_base k R
    simp only [splitPiece, hfind, S, List.head?_cons, List.getLast?_cons_cons,
      List.getLast?_singleton, hfactor]
    change C * (∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
      colorFactorD t σ * targetFactor t σ (assembleD t 0 0 ℓ 0) vT *
        chainCoeff t (assembleD t 0 0 ℓ 0) 0 pm S (spinOf σ) j.2
          (spinOf σ (Γ.g.pair (Γ.g.pair b))) (spinOf σ a)) = _
    rw [Γ.g.pair_invol]
  change (C * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
    ∑ m ∈ I, B σ m * A σ m ℓ) = (cutJac t ℓ : ℂ) * splitPiece t S j (assembleD t 0 0 ℓ 0) 0
  let jac := (LF.cutFactor (lfMom R k.q c ℓ).1 : ℂ)
  rw [hpiece, hJ]
  change _ = jac * (C * _)
  rw [mul_left_comm jac C, Finset.mul_sum _ _ jac]
  refine congrArg (C * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  have hcoeff := GE.chainCoeff_entry_eq_interp t (assembleD t 0 0 ℓ 0) 0 pm S
    (spinOf σ) (spinOf σ b) (spinOf σ a) hj
  rw [hcoeff, interpCoeff]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hc]
  dsimp only [A, B, w, jac, I]
  ring

set_option maxHeartbeats 500000 in
open _root_.DISFact.GE _root_.DISFact.CtGraphs in
/-- **[P5.V.d1]** The projected Born cut has a constant hard momentum, a target
slice at the Bjorken plus fraction, and the exact minus-slope weight. -/
private theorem born_projected_cut_kinematics {nf : ℕ} {Γ : CutGraph nf}
    (k : Kin nf) (R : MomentumRouting Γ) (a b c : Fin Γ.g.nH)
    (vT : Fin Γ.g.nV) (j₀ : Fin Γ.g.loops)
    (hvT : Γ.g.kind vT = .target) (hta : Γ.g.vtx a = vT) (htb : Γ.g.vtx b = vT)
    (hpa : Γ.g.vtx (Γ.g.pair a) ≠ vT) (htc : Γ.g.vtx c ≠ vT)
    (hpc : Γ.g.vtx (Γ.g.pair c) ≠ vT)
    (hloop : ∀ j, j = j₀) (hreps : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j₀ = 1 ∨ R.loopCoeff c j₀ = -1) (heik : eikCoord R j₀ = false)
    (hla : ∀ i, R.loopCoeff b i = -R.loopCoeff a i) (hqa : R.qCoeff b = -R.qCoeff a)
    (hlc : ∀ i, R.loopCoeff a i = R.loopCoeff c i) (hq0 : R.qCoeff a = 0)
    (hq1 : R.qCoeff c = 1) (hqT : k.q.perp = 0) (hqFT : (factorKin k).q.perp = 0)
    (ℓ : LoopMomenta Γ) :
    let t := addPair (.quark a b) (kGluonsExcept {vT} ∅ (onShellHard (momProj {vT} (Term.base k R))))
    let L := (hardMap t 0 0 ℓ 0).1
    let p := lfMom R k.q c ℓ
    let K : LC := ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ - k.q.minus, p.2⟩
    t.vertexMom a L = K ∧ t.vertexMom b L = lcNeg K ∧
      t.factorTerm.propMom c L = ⟨0, (factorKin k).q.minus, 0⟩ ∧
      cutJac t ℓ = 1 ∧
      (hardMap t 0 0 ℓ 0).2 =
        Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
          |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| := by
  intro t L p K
  let q := (factorKin k).q
  let α : ℝ := R.loopCoeff c j₀
  have hn : R.loopCoeff c j₀ ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hα : α ≠ 0 := by dsimp [α]; exact_mod_cast hn
  have habs : |α| = 1 := by rcases ha with h | h <;> simp [α, h]
  have hna : R.loopCoeff a j₀ ≠ 0 := hlc j₀ ▸ hn
  have hl : (List.finRange Γ.g.loops) = [j₀] := by
    let : Unique (Fin Γ.g.loops) := ⟨⟨j₀⟩, hloop⟩
    have hcard : Γ.g.loops = 1 := (Fintype.card_fin _).symm.trans Fintype.card_unique
    exact List.ext_get (by simp [hcard]) fun n hn hn' =>
      (hloop _).trans (hloop _).symm
  have hj : t.hardPlus = some j₀ := by
    have := targetLoop_of_oneCut_oneLoop (momProj {vT} (Term.base k R)) hreps hl hn heik
    simpa only [t, addPair, kGluonsExcept, onShellHard] using this
  have hin : j₀ ∈ inflowLoops R {vT} := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Γ.g.pair a, ?_, ?_⟩
    · simp [hardAttach, hpa, hta, Γ.g.pair_invol]
    · exact (congrFun (R.pair_loop a) j₀).trans_ne (neg_ne_zero.mpr hna)
  have hs {M : Type} [AddCommMonoid M] (g : Fin Γ.g.loops → M) : ∑ j, g j = g j₀ :=
    Fintype.sum_eq_single j₀ (fun j h => (h (hloop j)).elim)
  have hP (k' : Kin nf) (X : FullLoop Γ) :
      (addPair (.quark a b) (kGluonsExcept {vT} ∅
        (onShellHard (momProj {vT} (Term.base k' R))))).propMom c X =
      ⟨α * (X j₀).plus + k'.q.plus, k'.q.minus, k'.q.perp⟩ := by
    simp [Term.propMom, addPair, kGluonsExcept, onShellHard, momProj, Term.base, htc, hpc,
      MomSub.apply, MomSub.comp, MomSub.id, CompScale.apply, hardSub, hin, hs, CompScale.collinear,
      lineMomentum, lcAdd, zlin, lcZsmul, α, hq1]
  have hPF (X : FullLoop Γ) :
      t.factorTerm.propMom c X = ⟨α * (X j₀).plus + q.plus, q.minus, 0⟩ := by
    change (addPair (.quark a b) (kGluonsExcept {vT} ∅
      (onShellHard (momProj {vT} (Term.base (factorKin k) R))))).propMom c X = _
    rw [hP, hqFT]
  have hpC : plusCoeff t j₀ c = α := by
    change ((addPair (.quark a b) (kGluonsExcept {vT} ∅
      (onShellHard (momProj {vT} (Term.base k R))))).propMom c
      (fun j => if j = j₀ then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩)).plus -
      (t.propMom c (fun _ => ⟨0, 0, 0⟩)).plus = α
    change ((t.propMom c _).plus - (t.propMom c _).plus) = _
    simp only [t, hP, ite_true, mul_one, mul_zero, zero_add, add_sub_cancel_right]
  obtain ⟨ix, hix⟩ := hardCut_isSome_of_oneCut t c hreps j₀ (hpC ▸ hα)
  have hc := cutReps_get_of_oneCut c hreps ix
  have hsl := solveLoops_eq_of_oneCut t c j₀ hloop hreps hn heik
  have hcl : cutLoop t j₀ = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops t).idxOf j₀ < (cutReps (Γ := Γ)).length := by simp [hsl, hreps]
  have hcutJac : cutJac t ℓ = 1 := by
    let : Unique (Fin (cutReps (Γ := Γ)).length) := ⟨⟨ix⟩, fun j => Fin.ext
      ((cutIdx_val_eq_zero c hreps j).trans (cutIdx_val_eq_zero c hreps ix).symm)⟩
    rw [cutJac, Fintype.prod_subsingleton _ ix, Matrix.det_unique]
    change (if hardCutOf t = some ix then 1 else _) * |cutMat t ix ix|⁻¹ = _
    have ho : hardCutOf t = some ix := by simp [hardCutOf, hj, hix]
    simp only [ho, ↓reduceIte, cutMat, hsl, cutIdx_val_eq_zero c hreps ix, hc,
      List.getElem?_cons_zero, one_mul]
    exact (congrArg Inv.inv habs).trans inv_one
  have hsumMom (X : FullLoop Γ) :
      lineMomentum R k.q c X = lcAdd (zlin (R.loopCoeff c) X) k.q := by
    simp [lineMomentum, hq1, lcZsmul]
  let E := assembleD t 0 0 ℓ 0
  have hE : lineMomentum R k.q c E = LF.onShell p :=
    lineMomentum_assembleD_of_oneCut t c j₀ hloop hreps hn heik 0 ℓ 0
  have hEm : α * (E j₀).minus = ‖p.2‖ ^ 2 / 2 * p.1⁻¹ - k.q.minus := by
    have h := congrArg LC.minus hE
    simp only [hsumMom, lcAdd, zlin, hs, LF.onShell, LF.onShellMinus] at h
    dsimp only [α]
    rw [eq_sub_iff_add_eq]
    convert h using 1
    ring
  have hEt : α • (E j₀).perp = p.2 := by
    have h := congrArg LC.perp hE
    simpa only [hsumMom, lcAdd, zlin, lcZsmul, hs, hqT, add_zero, LF.onShell] using h
  have hAx (X : FullLoop Γ) : t.vertexMom a X = ⟨α * (X j₀).plus, α * (X j₀).minus,
      α • (X j₀).perp⟩ := by
    simp [t, Term.vertexMom, addPair, kGluonsExcept, onShellHard, momProj, Term.base,
      hta, MomSub.id_apply, lineMomentum, lcAdd, zlin, lcZsmul, hs, α, hlc, hq0]
  have hBx (X : FullLoop Γ) : t.vertexMom b X = lcNeg (t.vertexMom a X) := by
    have hv (e : Fin Γ.g.nH) (he : Γ.g.vtx e = vT) :
        t.vertexMom e X = lineMomentum R k.q e X := by
      simp [t, Term.vertexMom, addPair, kGluonsExcept, onShellHard, momProj, Term.base, he,
        MomSub.id_apply]
    rw [hv a hta, hv b htb]
    exact lineMomentum_of_neg R k.q b a hla hqa X
  have hL0 : t.factorTerm.propMom c
      (Function.update E j₀ ⟨0, (E j₀).minus, (E j₀).perp⟩) = ⟨q.plus, q.minus, 0⟩ := by
    rw [hPF, Function.update_self]
    simp
  have hmap : L j₀ = ⟨-q.plus / α, (E j₀).minus, (E j₀).perp⟩ := by
    simp only [L, hardMap, hj, hix, hc, ← show E = assembleD t 0 0 ℓ 0 from rfl,
      hL0, hpC, norm_zero, Function.update_self]
    norm_num
  have hLplus : α * (L j₀).plus = -q.plus := by
    rw [hmap, ← mul_div_assoc, mul_comm α, mul_div_cancel_right₀ _ hα]
  have hK : t.vertexMom a L = K := by
    rw [hAx, hLplus, hmap]
    exact congrArg₂ (LC.mk (-q.plus)) hEm hEt
  refine ⟨hK, (hBx L).trans (congrArg lcNeg hK), ?_, hcutJac, ?_⟩
  · rw [hPF, hLplus, neg_add_cancel]
  have hSlope : ∀ ix', cutSlope t 0 0 E j₀ ix' = ‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹) := by
    intro ix'
    rw [cutSlope_of_oneCut t c j₀ hloop hreps hn heik E ix']
    simp only [cutTarget, show t.route = R from rfl, show t.kin = k from rfl, hE, LF.onShell,
      LF.onShellMinus, mul_zero]
    ring
  simp only [hardMap, hj, hix, hc, ← show E = assembleD t 0 0 ℓ 0 from rfl, hL0,
    hpC, hcl, hidx, dite_true, hSlope, ← show α = (t.route.loopCoeff c j₀ : ℝ) from rfl,
    habs, one_mul, ite_true, q]
  ring

open _root_.DISFact.GE in
/-- **[P5.V.d1]** A fixed-spin and fixed-colour target slice is integrable with
the Born cut-slope weight. -/
private theorem integrable_projected_cut_assignment {nf : ℕ} (k : Kin nf)
    (hT : k.T.CollinearScaling) (l r : FieldKind nf)
    (spins : ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx)
    {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (c : ℝ) :
    let U (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :=
      k.T.amp [(l, true), (r, false)] ![⟨A, m, v⟩, ⟨A, m, v⟩] spins colors
    Integrable (fun p : LF.Momentum =>
      ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) * U (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) p.2) := by
  intro U
  let legs := [(l, true), (r, false)]
  have hks (m : LC) (j : Fin 2) : (![m, m] : Fin 2 → LC) j = m := by fin_cases j <;> rfl
  have hP := k.T.Pplus_pos
  have h0 : 0 < A / k.T.Pplus := div_pos hA hP
  have h1 : A / k.T.Pplus < 1 := (div_lt_one hP).2 hAP
  let δ := min (A / k.T.Pplus) (1 - A / k.T.Pplus) / 2
  have hδ : 0 < δ := half_pos (lt_min h0 (by linarith))
  have hδL : δ ≤ A / k.T.Pplus := by
    dsimp [δ]; linarith [min_le_left (A / k.T.Pplus) (1 - A / k.T.Pplus)]
  have hδR : A / k.T.Pplus ≤ 1 - δ := by
    dsimp [δ]; linarith [min_le_right (A / k.T.Pplus) (1 - A / k.T.Pplus)]
  have hU : Continuous (Function.uncurry U) := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    apply CtGraphs.continuousAt_amp_of_holder hT legs spins colors
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩]) z₀
      ?_ hδ (Eventually.of_forall fun z =>
        CtGraphs.interiorConserving_two_leg_handbag k.T l r ⟨A, z.1, z.2⟩ hδL hδR hA)
    have hd : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
        k.T.collinearDist (legs := legs)
          ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩]
          ![(⟨A, z₀.1, z₀.2⟩ : LC), ⟨A, z₀.1, z₀.2⟩]) := by
      simp only [TargetSubgraph.collinearDist, legs, List.length_cons, List.length_nil, hks,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      fun_prop
    simpa [TargetSubgraph.collinearDist] using hd.tendsto z₀
  obtain ⟨η, _, _, hdec⟩ := hT.decayMargin.margin
  obtain ⟨C, -, hC⟩ := hdec legs spins colors _ (k.T.margin_pos hAP) 2
  let W := (|A / k.T.Pplus| ^ (1 - η)) ^ 2
  have hW : 0 < W := by dsimp [W]; positivity
  refine CtGraphs.integrable_slope_slice_of_decay hU.measurable hA k.T.m_pos.ne'
    (C := max C 0 / W) (by positivity) (fun m v => ?_) c
  have hm := hC ![⟨A, m, v⟩, ⟨A, m, v⟩] (k.T.two_leg_margin _ _ _ le_rfl)
  simp only [legs, TargetSubgraph.decayWeight, List.length_cons, List.length_nil, hks,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  have hd : LC.dot ⟨A, m, v⟩ ⟨A, m, v⟩ = 2 * A * m - ‖v‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  rw [hd] at hm
  rw [div_mul_eq_mul_div, le_div_iff₀ hW, mul_comm]
  exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

set_option maxHeartbeats 400000 in
open _root_.DISFact.GE _root_.DISFact.CtGraphs in
/-- **[P5.V.d1]** The projected target factor times its slope is integrable
in the original loop variables, for each assignment separately. -/
private theorem integrable_born_projected_target {nf : ℕ} {Γ : CutGraph nf}
    (t : Term Γ) (k : Kin nf) (R : MomentumRouting Γ) (hkin : t.kin = k)
    (hT : k.T.CollinearScaling) (a b c : Fin Γ.g.nH) (j₀ : Fin Γ.g.loops) (vT : Fin Γ.g.nV)
    (hab : targetFactorEdges t vT = [a, b]) (hblob : t.blobMap = none)
    (hsa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hsb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false)
    (hloop : ∀ j, j = j₀) (ha : R.loopCoeff c j₀ ≠ 0)
    {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus)
    (hmom : ∀ ℓ, let L := (hardMap t 0 0 ℓ 0).1
      let p := lfMom R k.q c ℓ
      let K : LC := ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ - k.q.minus, p.2⟩
      t.vertexMom a L = K ∧ t.vertexMom b L = lcNeg K)
    (σ : Assign Γ) :
    Integrable (fun ℓ : LoopMomenta Γ =>
      (let p := lfMom R k.q c ℓ
       ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ)) *
        targetFactor t σ (hardMap t 0 0 ℓ 0).1 vT) := by
  let sa := Γ.side (Γ.g.vtx (Γ.g.pair a))
  let sb := Γ.side (Γ.g.vtx (Γ.g.pair b))
  have key (s₁ s₂ : Bool) (h₁ : sa = s₁) (h₂ : sb = s₂) (ℓ : LoopMomenta Γ) :
      (let p := lfMom R k.q c ℓ
       ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ)) *
        targetFactor t σ (hardMap t 0 0 ℓ 0).1 vT =
      let p := lfMom R k.q c ℓ
      let K : LC := ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ - k.q.minus, p.2⟩
      ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
        k.T.amp [(Γ.g.field a, s₁), (Γ.g.field b, s₂)]
          ![if s₁ then K else lcNeg K, if s₂ then lcNeg K else lcNeg (lcNeg K)]
          (Fin.cons (σ a).1 (Fin.cons (σ b).1 finZeroElim))
          (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ b).2) finZeroElim)) := by
    subst s₁; subst s₂
    rw [targetFactor_eq_on_of_edges hab (by simp)]
    dsimp only [targetFactorOn]
    rw [hkin]
    congr 2
    all_goals funext j; fin_cases j <;> first
      | rfl
      | simp only [hblob, reduceCtorEq, ↓reduceIte]; first
        | exact congrArg (fun p => if sa then p else lcNeg p) (hmom ℓ).1
        | exact congrArg (fun p => if sb then p else lcNeg p) (hmom ℓ).2
  let F (p : LF.Momentum) :=
    let K : LC := ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ - k.q.minus, p.2⟩
    ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
      k.T.amp [(Γ.g.field a, true), (Γ.g.field b, false)] ![K, K]
        (Fin.cons (σ a).1 (Fin.cons (σ b).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ b).2) finZeroElim))
  have hF : Integrable F := by
    simpa only [F, sub_eq_add_neg] using integrable_projected_cut_assignment k hT
      (Γ.g.field a) (Γ.g.field b)
      (Fin.cons (σ a).1 (Fin.cons (σ b).1 finZeroElim))
      (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ b).2) finZeroElim))
      hA hAP (-k.q.minus)
  have ha' : (R.loopCoeff c j₀ : ℝ) ≠ 0 := by exact_mod_cast ha
  refine (integrable_comp_affine_loop j₀ hloop F hF ha'
    ((R.qCoeff c : ℝ) • (k.q.plus, k.q.perp))).congr (ae_of_all _ fun ℓ => ?_)
  dsimp only
  rw [← lfMom_eq R k.q c j₀ hloop, key true false hsa hsb]
  simp only [F, ite_true, Bool.false_eq_true, ite_false, lcNeg_lcNeg_eq]

open _root_.DISFact.GE in
/-- **[P5.V.d1]** Fixed projected photon matrices and the slope control every
interpolation coefficient of a pair-projected Born cut. -/
private theorem integrable_born_projected_piece {nf : ℕ} {Γ : CutGraph nf}
    (t : Term Γ) (vT : Fin Γ.g.nV) (j : Bool × ℕ)
    (S : LoopMomenta Γ → ℝ) (C : ℝ) (W : ℕ → Assign Γ → ℂ)
    (hJ : ∀ ℓ, (hardMap t 0 0 ℓ 0).2 = C * S ℓ)
    (hI : ∀ σ : Assign Γ, Integrable (fun ℓ : LoopMomenta Γ =>
      (S ℓ : ℂ) * targetFactor t σ (hardMap t 0 0 ℓ 0).1 vT))
    (hmode : ∀ (m : ℕ) (ℓ : LoopMomenta Γ),
      ppModeD t ⟨0, (hardMap t 0 0 ℓ 0).1, 0, true⟩ 0 (if j.1 then .momenta else .metric) m =
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          W m σ * targetFactor t σ (hardMap t 0 0 ℓ 0).1 vT) :
    Integrable (fun ℓ : LoopMomenta Γ =>
      ((hardMap t 0 0 ℓ 0).2 : ℂ) * regionPiece t j (hardMap t 0 0 ℓ 0).1 0) := by
  let N := Finset.range (ppDeg t + 1)
  let w (m : ℕ) := (Lagrange.basis N (fun i : ℕ => (i : ℂ)) m).coeff j.2
  let A := Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ)
  have h (m : ℕ) : Integrable (fun ℓ : LoopMomenta Γ => ∑ σ ∈ A,
      (W m σ * w m) * ((S ℓ : ℂ) * targetFactor t σ (hardMap t 0 0 ℓ 0).1 vT)) :=
    integrable_finsetSum A fun σ _ => (hI σ).const_mul (W m σ * w m)
  have hsum : Integrable (fun ℓ : LoopMomenta Γ => ∑ m ∈ N, ∑ σ ∈ A,
      (W m σ * w m) * ((S ℓ : ℂ) * targetFactor t σ (hardMap t 0 0 ℓ 0).1 vT)) :=
    integrable_finsetSum N fun m _ => h m
  refine (hsum.const_mul (C : ℂ)).congr (ae_of_all _ fun ℓ => ?_)
  dsimp only
  rw [regionPiece_eq_sum, hJ, Complex.ofReal_mul, mul_assoc]
  refine congrArg ((C : ℂ) * ·) ?_
  simp only [hmode, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [w, N]
  ring

/-- **[P5.V.d1]** A vanishing witness factor gives zero 4-d and UV-subtracted dim-reg values. -/
private theorem spacelikeWitness_zero_term_values (ct : CounterTerms th.nf) (f : Fin th.nf)
    {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (i : StructFn) (x Q μr : ℝ)
    {t : GE.Term Γ}
    (ht : t ∈ (regionRemainderExpr th ct (spacelikeQuarkTarget th.nf f) Γ i x Q μr).support)
    (hzero : t.kin.T = spacelikeQuarkTarget th.nf f → ∀ v, Γ.g.kind v = .target →
      ∀ σ L, GE.targetFactor t σ L v = 0) :
    GE.termEval t = 0 ∧
      ∀ ε, GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0 := by
  cases hR : GE.routing Γ with
  | none => simp [regionRemainderExpr_eq_zero_of_routing_none ct _ i x Q μr hR] at ht
  | some R =>
    obtain ⟨_, hkin, _, hpc⟩ := regionRemainderExpr_support_fields th ct _ Γ i x Q μr hR t ht
    have hpdf : t.kin.pdf = none := by rw [hkin]; rfl
    have hT : t.kin.T = spacelikeQuarkTarget th.nf f := by rw [hkin]; rfl
    have h r := GE.preIntegrands_eq_zero_of_targetFactor hD (t.withRes r) hpdf (hzero hT)
    refine ⟨GE.termEval_eq_zero_of_preIntegrand_of_preIntegrandD t (fun r => (h r).1)
      fun _ r => (h r).2, fun ε => ?_⟩
    have hevald : GE.termEvalD radialDimReg t ε = 0 := by
      rw [GE.termEvalD_of_pdfCt_none _ _ hpc]
      exact GE.termEvalDBare_radial_eq_zero t (fun r => (h r).2) ε
    cases hct : GE.hasCt (Γ := Γ) with
    | true => rw [termUVValueD_of_hasCt radialDimReg hct, sub_self]
    | false =>
      rw [hevald, termUVValueD_radial_eq_zero_of_preIntegrandD t (by simp [hpc, hpdf, hct])
        (fun r => (h r).2), sub_zero]

/-- **[P5.V.d1]** A DIS remainder term with a vanishing witness factor is integrable
and satisfies the dim-reg limit. -/
private theorem tendsto_spacelikeWitness_zero_term (ct : CounterTerms th.nf) (f : Fin th.nf)
    {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (i : StructFn) (x Q μr : ℝ)
    {t : GE.Term Γ}
    (ht : t ∈ (regionRemainderExpr th ct (spacelikeQuarkTarget th.nf f) Γ i x Q μr).support)
    (hzero : t.kin.T = spacelikeQuarkTarget th.nf f → ∀ v, Γ.g.kind v = .target →
      ∀ σ L, GE.targetFactor t σ L v = 0) :
    Integrable (GE.termEval t) ∧
      Tendsto (fun ε => GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε)
        (𝓝[≠] 0) (𝓝 (∫ ℓ, GE.termEval t ℓ)) := by
  obtain ⟨h4, hd⟩ := spacelikeWitness_zero_term_values ct f hD i x Q μr ht hzero
  refine ⟨h4 ▸ integrable_zero _ _ _, ?_⟩
  simp only [h4, hd, Pi.zero_apply, integral_zero]
  exact tendsto_const_nhds

/-- **[P5.V.d1]** A target gluon places a remainder term outside the support of the witness. -/
private theorem tendsto_spacelikeWitness_gluon_term (ct : CounterTerms th.nf) (f : Fin th.nf)
    {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (i : StructFn) (x Q μr : ℝ)
    (hg : ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .gluon)
    {t : GE.Term Γ}
    (ht : t ∈ (regionRemainderExpr th ct (spacelikeQuarkTarget th.nf f) Γ i x Q μr).support) :
    Integrable (GE.termEval t) ∧
      Tendsto (fun ε => GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε)
        (𝓝[≠] 0) (𝓝 (∫ ℓ, GE.termEval t ℓ)) := by
  obtain ⟨h, htarget, hfield⟩ := hg
  obtain ⟨vT, hvT⟩ := hD.exists_target
  exact tendsto_spacelikeWitness_zero_term ct f hD i x Q μr ht fun hT v hv σ L =>
    GE.targetFactor_spacelike_eq_zero_of_gluon t f hT σ L v
      (((hvT _).mp htarget).trans ((hvT _).mp hv).symm) hfield

/-- **[P5.V.d1]** Any forward graph with a gluon leg at the target has dim-reg continuity
for the spacelike quark-only witness. This includes the gluon-initiated one-loop family. -/
theorem dimRegContinuity_spacelikeWitness_gluon (ren : MSbarScheme th radialDimReg)
    (f : Fin th.nf) {k : ℕ} (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) {G : FGraph th.nf}
    (hg : ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  refine dimRegContinuityAt_of_terms (Eventually.of_forall fun Q s hs t ht => ?_)
  have hΓ : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf k := by
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  exact tendsto_spacelikeWitness_gluon_term ren.ct f hΓ.1 i x Q μr hg ht

/-- **[P5.V.d1]** The spacelike witness has dim-reg continuity for every order-one forward graph. -/
theorem dimRegContinuity_spacelikeWitness_order_one (ren : MSbarScheme th radialDimReg)
    (f : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) {G : FGraph th.nf}
    (hG : G ∈ forwardGraphs th.nf 1) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 1 i x μr G := by
  classical
  obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.mp hG
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  exact dimRegContinuity_spacelikeWitness_gluon ren f i x μr
    (GE.exists_target_gluon_of_order_one hΓ.1 hΓ.2)

/-- **[P5.V.d1]** Witness case of [R.15c.3] (withdrawn): the gluon-initiated order-two cuts vanish,
including the UV contributions. -/
theorem dimRegContinuity_spacelikeWitness_order_two_gluon (ren : MSbarScheme th radialDimReg)
    (f : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) {G : FGraph th.nf}
    (_hG : G ∈ forwardGraphs th.nf 2)
    (hg : ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G :=
  dimRegContinuity_spacelikeWitness_gluon ren f i x μr hg

set_option maxHeartbeats 750000 in
/-- **[P5.V.d1]** The low-order cut estimates give dim-reg continuity directly for the
spacelike witness at every positive renormalization scale. -/
theorem dimRegContinuity_spacelikeWitness_lowOrder_of_forwardGraph
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf)
    {k : ℕ} (hk : k ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf k) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  by_cases hk1 : k = 1
  · subst k
    exact dimRegContinuity_spacelikeWitness_order_one ren f i x μr hG
  have hk0 : k = 0 := by omega
  refine dimRegContinuityAt_of_terms (Eventually.of_forall fun Q s hs t ht => ?_)
  have hΓ : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf k := by
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  have hΓmem := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  rcases hΓ with ⟨hD, horder⟩
  obtain ⟨vT, hvT⟩ := hD.exists_target
  by_cases hlegs : (GE.targetFactorEdges t vT).map (fun e => (G.field e, s (G.vtx (G.pair e)))) =
      [(.quark f, true), (.antiquark f, false)]
  · cases hR : GE.routing (⟨G, s⟩ : CutGraph th.nf) with
    | none => simp [regionRemainderExpr_eq_zero_of_routing_none ren.ct _ i x Q μr hR] at ht
    | some R =>
      obtain ⟨_, hkin, huvS, hpct⟩ := regionRemainderExpr_support_fields th ren.ct _ _ i x Q μr hR t ht
      have hpdf : t.kin.pdf = none := by rw [hkin]; rfl
      have hborn := horder.trans hk0
      have hlow := horder ▸ hk
      obtain ⟨hfree, hchain⟩ := GE.born_witness_cut_and_chain hD hborn t f ((hvT vT).mpr rfl) hlegs
      let _ : IsEmpty (GE.FreeLoop t) := hfree
      have hη (ε : ℂ) := GE.tendsto_regulator_born hD hborn t hpdf ε
      have hos := GE.onShellInsertion_eq_false_of_order_zero hD hborn t
      have hhas : GE.hasCt (Γ := (⟨G, s⟩ : CutGraph th.nf)) = false := by
        unfold GE.hasCt
        rw [List.any_eq_false]
        intro v _
        by_cases hv : G.kind v = .target
        · simp [hv, VertexKind.ctOrder]
        · obtain ⟨g, hg | hg⟩ := lowOrder_nonTarget_kind hD (horder ▸ hk) hv <;>
            change G.kind v = _ at hg <;> simp [hg, VertexKind.ctOrder]
      have hbub : ¬ G.PhotonBubble := by
        rintro ⟨a, b, hab, hv, hp, hN, hNT⟩
        have hpos := (GE.photonBubble_shape hD (horder ▸ hk) hab hv hp hN hNT).1
        change 0 < (G.kind (G.vtx (G.pair a))).gPower at hpos
        have hle := G.gPower_kind_le (G.vtx (G.pair a))
        omega
      have htree := GE.hardShape_eq_tree_of_mem_disGraphs hk hΓmem hbub R
      have huv := uvSubsOf_eq_nil_of_lowOrder hk hΓmem R
      have hb_exact (hp : t.pairProj = []) (ℓ η) :
          GE.termEvalDAt t false 0 0 ℓ η 0 = GE.termEvalPlusAt t ℓ η := by
        obtain ⟨_, hchains⟩ := GE.openChains_of_lowOrder hD (horder ▸ hk) hbub t hp hpdf
        exact termEvalDAt_zero_eq_termEvalPlusAt t
          (GE.preIntegrandD_four_eq_of_openChains hD (horder ▸ hk) hbub t hpdf hp hchains) ℓ η
      let hs := (GE.openChain t).getD []
      let J : Finset (Bool × ℕ) :=
        Finset.univ ×ˢ Finset.range ((if t.pairProj = [] then 18 * hs.length else GE.ppDeg t) + 1)
      let piece (j : Bool × ℕ) (L : GE.FullLoop (⟨G, s⟩ : CutGraph th.nf)) :=
        if t.pairProj = [] then GE.splitPiece t hs j L 0 else GE.regionPiece t j L 0
      have hsplit (ε : ℂ) (L : GE.FullLoop (⟨G, s⟩ : CutGraph th.nf)) :
          GE.preIntegrandD t ⟨0, L, 0, true⟩ 0 (4 - 2 * ε) =
            ∑ j ∈ J, GE.splitCoeff t j ε * piece j L := by
        by_cases hp : t.pairProj = []
        · obtain ⟨chain, hc⟩ := hchain hpdf hp
          simpa [J, piece, hp, hs, hc] using GE.preIntegrandD_eq_split t hpdf hc ε L 0
        · simpa [J, piece, hp] using GE.preIntegrandD_eq_split_region t hpdf hp ε L 0
      let F (j : Bool × ℕ) (ℓ : LoopMomenta (⟨G, s⟩ : CutGraph th.nf)) :=
        ((2 * Real.pi : ℂ) ^ (4 * G.loops))⁻¹ * (GE.cutJac t ℓ : ℂ) *
          (((GE.hardMap t 0 0 ℓ 0).2 : ℂ) * piece j (GE.hardMap t 0 0 ℓ 0).1)
      have hdec (ε : ℂ) (ℓ) :
          GE.termEvalDAt t false 0 0 ℓ 0 ε = ∑ j ∈ J, GE.splitCoeff t j ε * F j ℓ := by
        simp only [GE.termEvalDAt, Bool.false_eq_true, ite_false, mul_one, LF.minusValue_of_isEmpty,
          hsplit, Finset.mul_sum, F]
        exact Finset.sum_congr rfl fun j _ => by ring
      obtain ⟨hF, hb_proj⟩ : (∀ j ∈ J, Integrable (F j)) ∧
          (t.pairProj ≠ [] →
            ∀ ℓ η, GE.termEvalDAt t false 0 0 ℓ η 0 = GE.termEvalPlusAt t ℓ η) := by
        rcases regionRemainderExpr_pairProj_lowOrder th ren.ct _ hD (horder ▸ hk)
            i x Q μr hR ht with hbase | ⟨r, hL, hR', hpair, hl, hr⟩
        · have htbase : t =
              GE.Term.base (GE.disKin th ren.ct (spacelikeQuarkTarget th.nf f) i x Q μr) R := by
            rw [hbase, huv]
            rfl
          have hmap (ℓ) : GE.hardMap t 0 0 ℓ 0 = (GE.assembleD t 0 0 ℓ 0, 1) :=
            GE.hardMap_of_none t (by rw [htbase]; rfl) _ _ _ _
          have hp : t.pairProj = [] := by rw [htbase]; rfl
          obtain ⟨a, b, c, j₀, _, hab, _, _, hsa, hsb, hta, htb, hCL, hCR, hpc, hcut, hcs,
            hloop, hreps, ha, heik, hla, hqa, hlc, hqc, hpath⟩ :=
            GE.born_witness_cut_data hD hborn t f ((hvT vT).mpr rfl) hlegs
          have hfind : ((List.finRange G.nV).find? fun w => G.kind w == .target) = some vT := by
            cases he : ((List.finRange G.nV).find? fun w => G.kind w == .target) with
            | none =>
              have hn := List.find?_eq_none.mp he vT (List.mem_finRange _)
              exact (by simpa using hn : G.kind vT ≠ .target).elim ((hvT vT).mpr rfl)
            | some w => exact congrArg some ((hvT w).mp (by simpa using List.find?_some he))
          have hhs : hs = [a, c, G.pair b] := by simp [hs, hpath hpdf hp]
          refine ⟨?_, fun hn => (hn hp).elim⟩
          intro j hj
          have hj' : j.2 ∈ Finset.range (18 * [a, c, G.pair b].length + 1) := by
            simpa only [J, Finset.mem_product, Finset.mem_univ, true_and, hp, ite_true, hhs] using hj
          have hI : Integrable (fun ℓ => (GE.cutJac t ℓ : ℂ) *
              GE.splitPiece t [a, c, G.pair b] j (GE.assembleD t 0 0 ℓ 0) 0) := by
            rw [htbase]
            rw [htbase] at hab ha heik hla hqa hlc hqc
            exact integrable_born_exact_piece hD hborn _
              R (spacelikeQuarkTarget_collinearScaling th.nf f)
              (CtGraphs.disKin_q_plus_neg ren.ct _ i Q μr x.2.1) rfl f a b c j₀ vT hfind
              hab (hta ▸ (hvT vT).mpr rfl) (htb ▸ (hvT vT).mpr rfl) hCL hpc hCR hcut hcs
              hsa hsb hloop hreps ha heik hla hqa hlc hqc j hj'
          refine (hI.const_mul (((2 * Real.pi : ℂ) ^ (4 * G.loops))⁻¹)).congr (ae_of_all _ fun ℓ => ?_)
          simp only [F, piece, hp, ite_true, hhs, hmap, Complex.ofReal_one, one_mul, mul_assoc]
        · let u := { t with pairProj := [] }
          obtain ⟨a, b, c, j₀, _, hab, haf, hbf, hsa, hsb, hta, htb, hCL, hCR, hpc, hcut, hcs,
              hloop, hreps, ha, heik, hla, hqa, hlc, hqc, hchain⟩ :=
            GE.born_witness_cut_data hD hborn u f ((hvT vT).mpr rfl) hlegs
          have hA (r' : Region (⟨G, s⟩ : CutGraph th.nf)) : r'.A = {vT} := by
            ext v
            rw [Finset.mem_singleton]
            constructor
            · intro hv
              by_contra hne
              have hnt := fun h => hne ((hvT v).mp h)
              obtain ⟨g, hg⟩ := GE.order_zero_current hD hborn hnt
              exact r'.property.current_not_mem v g hg hv
            · intro hv
              exact hv ▸ r'.property.target_mem vT ((hvT vT).mpr rfl)
          have hAttach (e : Fin G.nH) (side : Bool) (he : e ∈ quarkAttach _ r.A side) :
              e ∈ [a, b] ∧ s (G.vtx (G.pair e)) = side := by
            simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
              true_and, hA r, Finset.mem_singleton] at he
            exact ⟨hab ▸ GE.mem_targetFactorEdges_of_vtx u vT he.1.1, he.1.2.2⟩
          have hleft : hL = a := by
            obtain ⟨hm, hside⟩ := hAttach _ _ hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · rfl
            · exact (Bool.noConfusion (hsb.symm.trans hside))
          have hright : hR' = b := by
            obtain ⟨hm, hside⟩ := hAttach _ _ hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact (Bool.noConfusion (hsa.symm.trans hside))
            · rfl
          rw [hleft, hright] at hpair
          have hOpen : GE.openChain u = some [a, c, G.pair b] := hchain hpdf rfl
          have hOn : GE.pairOnTargets [a, c, G.pair b] t.pairProj = true := by
            simp [GE.pairOnTargets, hpair, G.pair_invol]
          have hPairChain : GE.pairChain t = some [a, c, G.pair b] := by
            unfold GE.pairChain
            have hne : t.pairProj.isEmpty = false := by rw [hpair]; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            rw [show GE.openChain { t with pairProj := [] } = some [a, c, G.pair b] from hOpen]
            simp only [hOn, Bool.true_or, ↓reduceIte]
          let T := spacelikeQuarkTarget th.nf f
          let b₀ := GE.Term.base (GE.disKin th ren.ct T i x Q μr) R
          let b₁ := addPair (.quark a b) (kGluonsExcept {vT} ∅ (onShellHard (momProj {vT} b₀)))
          have heq (r' : Region (⟨G, s⟩ : CutGraph th.nf)) : r' = r :=
            Subtype.ext ((hA r').trans (hA r).symm)
          have hAttL : quarkAttach _ r.A true = {a} := by
            obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp (quarkAttach_card_one_lowOrder hD
              (horder ▸ hk) r true)
            have hm : a ∈ quarkAttach _ r.A true := hleft ▸ hl
            rw [ha'] at hm
            rw [ha', Finset.mem_singleton.mp hm]
          have hAttR : quarkAttach _ r.A false = {b} := by
            obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp (quarkAttach_card_one_lowOrder hD
              (horder ▸ hk) r false)
            have hm : b ∈ quarkAttach _ r.A false := hright ▸ hr
            rw [hb'] at hm
            rw [hb', Finset.mem_singleton.mp hm]
          have hbaseExpr : GE.disExpr th ren.ct T _ i x Q μr = Finsupp.single b₀ 1 := by
            have hbaseUV : { b₀ with uvSub := GE.uvSubsOf R } = b₀ := by rw [huv]; rfl
            simpa only [GE.disExpr, hR, b₀] using congrArg (fun u => Finsupp.single u (1 : ℂ)) hbaseUV
          have hprojExpr : approxTerm r.A b₀ = Finsupp.single b₁ 1 := by
            simp only [approxTerm, hAttL, hAttR, Finset.toList_singleton, b₁]
            rw [hA r]
          have htproj : t = b₁ := by
            have hTop : IsTop r := fun r' => (heq r').le
            have hMin : IsMin r := fun r' _ => (heq r').symm.le
            have hne : t ≠ b₀ := by
              intro he
              have hn : t.pairProj ≠ [] := by rw [hpair]; exact List.cons_ne_nil _ _
              exact hn (congrArg GE.Term.pairProj he)
            by_contra ht'
            unfold regionRemainderExpr at ht
            rw [Subtraction.remainder_eq_of_isTop _ _ hTop,
              Subtraction.beforeRegion_eq_of_isMin _ _ hMin, hbaseExpr] at ht
            change t ∈ (Finsupp.single b₀ 1 - approx T _ r x Q (Finsupp.single b₀ 1)).support at ht
            rw [approx_single, one_smul, hprojExpr, Finsupp.mem_support_iff, Finsupp.sub_apply] at ht
            exact ht (by simp [Finsupp.single_apply_eq_zero.mpr, hne, ht'])
          have hfind : ((List.finRange G.nV).find? fun w => G.kind w == .target) = some vT := by
            cases he : ((List.finRange G.nV).find? fun w => G.kind w == .target) with
            | none =>
              have hn := List.find?_eq_none.mp he vT (List.mem_finRange _)
              exact (by simpa using hn : G.kind vT ≠ .target).elim ((hvT vT).mpr rfl)
            | some w => exact congrArg some ((hvT w).mp (by simpa using List.find?_some he))
          have hIns : t.ins = fun _ => 1 := by rw [htproj]; rfl
          have hRes : ∀ e, t.res e = none := fun e => by rw [htproj]; rfl
          have hne : a ≠ b := by intro e; rw [e, hbf] at haf; cases haf
          have hmode L d pm := GE.ppModeD_born_eq_trace hD hborn t f a b c vT
            (by rw [hta, (hvT vT).mpr rfl]) (by rw [htb, (hvT vT).mpr rfl]) haf hne
            hCL hpc hCR hcut hcs hsb hIns hRes hpair hPairChain hfind L 0 d pm
          have hlegs' : GE.targetFactorEdges t vT = [a, b] := hab
          have hroute : t.route = R := by rw [htproj]; rfl
          have hk' : t.kin = b₀.kin := by rw [htproj]; rfl
          rw [hroute] at ha heik hla hqa hlc hqc
          have hq0 : R.qCoeff a = 0 :=
            GE.routing_qAvoids_regionUnion hD (hlow.trans (by decide : 1 ≤ 2)) R hR a
              ((CutGraph.mem_regionUnion _).mpr ⟨r, by rw [hta, hA r]; simp⟩)
          have hq1 : R.qCoeff c = 1 := by omega
          have hkt := born_projected_cut_kinematics b₀.kin R a b c vT j₀
            ((hvT vT).mpr rfl) hta htb
            (fun he => hD.wf.no_target_selfloop a (hta ▸ (hvT vT).mpr rfl) (he ▸ (hvT vT).mpr rfl))
            (fun he => by rw [he, (hvT vT).mpr rfl] at hCL; cases hCL)
            (fun he => hpc (he ▸ (hvT vT).mpr rfl))
            hloop hreps ha heik hla hqa hlc hq0 hq1 rfl rfl
          have hkine (ℓ) :
              let L := (GE.hardMap t 0 0 ℓ 0).1
              let p := GE.lfMom R b₀.kin.q c ℓ
              let q := CtGraphs.factorKin b₀.kin |>.q
              let K : LC := ⟨-q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ - b₀.kin.q.minus, p.2⟩
              t.vertexMom a L = K ∧ t.vertexMom b L = GE.lcNeg K ∧
                t.factorTerm.propMom c L = ⟨0, q.minus, 0⟩ ∧ GE.cutJac t ℓ = 1 ∧
                (GE.hardMap t 0 0 ℓ 0).2 =
                  Real.pi * (if 0 < q.minus then 1 else 0) / |q.minus| *
                    |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| := by
            rw [htproj]
            exact hkt ℓ
          have hqmem := CtGraphs.factorKin_neg_q_plus_mem b₀.kin x.2.1 x.2.2
          have hI (σ : GE.Assign (⟨G, s⟩ : CutGraph th.nf)) :=
            integrable_born_projected_target t b₀.kin R hk'
              (spacelikeQuarkTarget_collinearScaling th.nf f) a b c j₀ vT hlegs'
              (by rw [htproj]; rfl) hsa hsb hloop (by rcases ha with h | h <;> simp [h])
              hqmem.1 hqmem.2 (fun ℓ => ⟨(hkine ℓ).1, (hkine ℓ).2.1⟩) σ
          have hn : t.pairProj ≠ [] := by rw [hpair]; exact List.cons_ne_nil _ _
          refine ⟨?_, ?_⟩
          · intro j _
            let q := (CtGraphs.factorKin b₀.kin).q
            let pm : GE.PhotonMode := if j.1 then .momenta else .metric
            let S (ℓ : LoopMomenta (⟨G, s⟩ : CutGraph th.nf)) :=
              let p := GE.lfMom R b₀.kin.q c ℓ
              |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)|
            let C := Real.pi * (if 0 < q.minus then 1 else 0) / |q.minus|
            let gp := (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)
            let gm := (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)
            let W (m : ℕ) (σ : GE.Assign (⟨G, s⟩ : CutGraph th.nf)) :=
              let k := t.factorTerm.kin
              let M := (k.charge f : ℂ) ^ 2 • CtGraphs.photonChainMat m (GE.cvec k.projectorP)
                (GE.cvec ⟨0, q.minus, 0⟩) pm
              (1 / ((Nat.factorial G.nV : ℂ) * (Nat.factorial G.nH : ℂ))) *
                (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := ⟨G, s⟩) *
                (GE.colorFactorD t.factorTerm σ *
                  (Matrix.trace (M * gm) * gp (GE.spinOf σ b) (GE.spinOf σ a)))
            have hInt := integrable_born_projected_piece t vT j S C W
              (fun ℓ => (hkine ℓ).2.2.2.2) hI (fun m ℓ => by
                rw [hmode]
                simp only [(hkine ℓ).2.2.1, Finset.mul_sum]
                exact Finset.sum_congr rfl fun σ _ => by dsimp only [W, gp, gm, pm]; ring)
            refine (hInt.const_mul (((2 * Real.pi : ℂ) ^ (4 * G.loops))⁻¹)).congr (ae_of_all _ fun ℓ => ?_)
            simp only [F, piece, hn, ite_false, (hkine ℓ).2.2.2.1, Complex.ofReal_one, mul_one]
          · intro _ ℓ η
            refine termEvalDAt_zero_eq_termEvalPlusAt t (fun L η => ?_) ℓ η
            have hta' : G.kind (G.vtx a) = .target := hta ▸ (hvT vT).mpr rfl
            have htb' : G.kind (G.vtx b) = .target := htb ▸ (hvT vT).mpr rfl
            have hnp : a ≠ G.pair b := fun he => hD.wf.no_target_selfloop b htb' (he ▸ hta')
            have hqA : (G.field a).quarkLike := by
              change G.field a = .quark f at haf
              simp [haf, FieldKind.quarkLike]
            have hqB : (G.field b).quarkLike := by
              change G.field b = .antiquark f at hbf
              simp [hbf, FieldKind.quarkLike]
            let uF := { t.factorTerm with pairProj := [] }
            have hoc : GE.openChain uF = some [a, c, G.pair b] := hOpen
            obtain ⟨hss, he⟩ := GE.openChains_of_lowOrder hD hlow hbub uF rfl hpdf
            have hchains : GE.openChains uF = some [[a, c, G.pair b]] :=
              he.trans (congrArg some (GE.openChains_eq_single_of_openChain hD hlow he hoc))
            have hmodeη (pm : GE.PhotonMode) :
                GE.ppModeD t ⟨0, L, 0, true⟩ η pm 4 = GE.ppModeD t ⟨0, L, 0, true⟩ 0 pm 4 := by
              have eqMode (n : ℝ) := GE.ppModeD_born_eq_trace hD hborn t f a b c vT hta' htb'
                haf hne hCL hpc hCR hcut hcs hsb hIns hRes hpair hPairChain hfind L n 4 pm
              exact (eqMode η).trans (eqMode 0).symm
            rw [GE.preIntegrandD_eq_PPD t hpdf hn, GE.preIntegrandPPD_eq_modes t hn,
              GE.preIntegrand_eq_colorSplit_pair hD hlow t hpdf hpair hqA hqB hne hnp hfind,
              hmodeη .metric, hmodeη .momenta, hmode L 4 .metric, hmode L 4 .momenta]
            dsimp only
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            by_cases hc : GE.colorFactorD t.factorTerm σ = 0
            · simp [hc]
            · rw [GE.born_projected_dirac_sum hD hborn hbub t.factorTerm f a b c
                hchains hta' htb' haf hbf hCL hCR hcut hcs hsb hIns hRes hpair σ
                (Finset.mem_filter.mp hσ).2 hc L η]
              have hQF : t.factorTerm.kin.Q = t.kin.Q := by rw [htproj]; rfl
              have hiF : t.factorTerm.kin.i = t.kin.i := by rw [htproj]; rfl
              rw [hQF, hiF]
              have hscalar (p a b c x u v w : ℂ) :
                  -a * (p * (c * x * (u * w))) + b * (p * (c * x * (v * w))) =
                    p * (c * x * (-a * (u * w) + b * (v * w))) := by ring
              exact hscalar _ _ _ _ _ _ _ _
      have hb : ∀ ℓ η, GE.termEvalDAt t false 0 0 ℓ η 0 = GE.termEvalPlusAt t ℓ η := by
        by_cases hp : t.pairProj = []
        · exact hb_exact hp
        · exact hb_proj hp
      have hcv := GE.born_change_variables hD hborn t f ((hvT vT).mpr rfl) hlegs hpdf
        (huvS.trans huv) hpct hhas hos (by rw [hkin]; rfl)
      exact tendsto_term_of_remainder_tree_decomp radialDimReg ren.ct _ i x Q μr hR hhas huv htree
        hμr.ne' ht hos hb hcv J
        (c := GE.splitCoeff t) (F := fun j ℓ _ => F j ℓ) (F0 := F)
        (Eventually.of_forall fun ε η _ ℓ => ((hη ε).2.1 ℓ η).trans (hdec ε ℓ))
        (fun j _ => GE.continuousAt_splitCoeff t j) (fun j hj => (hF j hj).norm)
        (fun j hj => Eventually.of_forall fun _ => (hF j hj).aestronglyMeasurable)
        (fun _ _ => Eventually.of_forall fun _ _ => le_rfl)
        (fun _ _ => ae_of_all _ fun _ => tendsto_const_nhds)
  · exact tendsto_spacelikeWitness_zero_term ren.ct f hD i x Q μr ht fun hT v hv σ L => by
      have he := (hvT v).mp hv
      subst v
      exact GE.targetFactor_spacelike_eq_zero_of_legs t f hT σ L vT hlegs

/-- **[P5.V.d1]** The H5 clause `dimReg` at `gPower ≤ 1` for the spacelike
quark-only witness [H3.1.d4]. The target satisfies H3 by [H3.1.h]. The pointwise spacelike
support [H3.1.i] and the absence of gluon target amplitudes specialize the claims needed for
the two limits in [R.15c.1.h14]. Approved by the lead on 2026-12-17, B77 (C). -/
theorem dimRegContinuity_spacelikeWitness_lowOrder (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (f : Fin th.nf) (hfin : ren.FiniteFor (spacelikeQuarkTarget th.nf f) 2)
    (hLR : LeadingRegions.InclusiveDIS ren (spacelikeQuarkTarget th.nf f))
    {k : ℕ} (hk : k ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    {G : FGraph th.nf} (hG : G ∈ forwardGraphs th.nf k)
    (hrem : ∀ᶠ Q in atTop, Integrable (sumCuts k G fun Γ =>
      regionRemainder th ren.ct (spacelikeQuarkTarget th.nf f) Γ i x Q μr) (fwdMeasure G)) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G :=
  dimRegContinuity_spacelikeWitness_lowOrder_of_forwardGraph ren f hk i x hμr hG

/-- **[P5.V.d1]** Remainder terms that can contribute for the witness: the target legs
match its flavour and cut sides, and the term is not an on-shell insertion, except for a
struck-line self-energy [GE.E27s]. Old → new (B93 (A), project lead 2026-12-22): old: no on-shell
insertion at all, as their value was `0`. -/
noncomputable def spacelikeWitnessSupportedTerms {nf : ℕ} {Γ : CutGraph nf} (f : Fin nf)
    (e : GE.GraphExpr Γ) : Finset (GE.Term Γ) := by
  classical
  exact e.support.filter fun t => (GE.onShellInsertion t = false ∨ (GE.struckSE t).isSome) ∧
    ∃ v, Γ.g.kind v = .target ∧
      (GE.targetFactorEdges t v).map (fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) =
        [(.quark f, true), (.antiquark f, false)]

/-- **[P5.V.d1]** Discarding unsupported and on-shell terms preserves the full remainder of
each cut in four dimensions and with UV-subtracted dim reg. The surviving terms can be estimated
together, as needed for the order-two virtual endpoint cancellations. -/
theorem spacelikeWitness_remainder_eq_supported_sum (ct : CounterTerms th.nf) (f : Fin th.nf)
    {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (i : StructFn) (x Q μr : ℝ) :
    let T := spacelikeQuarkTarget th.nf f
    let e := regionRemainderExpr th ct T Γ i x Q μr
    (∀ ℓ, regionRemainder th ct T Γ i x Q μr ℓ =
      ∑ t ∈ spacelikeWitnessSupportedTerms f e, e t * GE.termEval t ℓ) ∧
    ∀ ε, remainderValueDExt radialDimReg th ct T Γ i x Q μr ε =
      ∑ t ∈ spacelikeWitnessSupportedTerms f e,
        e t * (GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε) := by
  classical
  intro T e
  have hsubset : spacelikeWitnessSupportedTerms f e ⊆ e.support :=
    Finset.filter_subset _ _
  have hzero (t : GE.Term Γ) (ht : t ∈ e.support) (hn : t ∉ spacelikeWitnessSupportedTerms f e) :
      GE.termEval t = 0 ∧
        ∀ ε, GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0 := by
    have hlegs (hos : GE.onShellInsertion t = false ∨ (GE.struckSE t).isSome) :=
      spacelikeWitness_zero_term_values ct f hD i x Q μr ht fun hT v hv σ L =>
        GE.targetFactor_spacelike_eq_zero_of_legs t f hT σ L v fun hlegs =>
          hn (Finset.mem_filter.mpr ⟨ht, hos, v, hv, hlegs⟩)
    cases hos : GE.onShellInsertion t with
    | true =>
      cases hse : GE.struckSE t with
      | some t' => exact hlegs (Or.inr (by simp [hse]))
      | none =>
        refine ⟨funext fun ℓ => by simp [GE.termEval, hos, GE.struckEval_of_none t hse], fun ε => ?_⟩
        cases hct : GE.hasCt (Γ := Γ) with
        | true => rw [termUVValueD_of_hasCt radialDimReg hct, sub_self]
        | false =>
          cases hpc : t.pdfCt with
          | some p => simp [termUVValueD, hpc]
          | none =>
            have hd : GE.termEvalD radialDimReg t ε = 0 := by
              simp [GE.termEvalD, GE.termEvalDBare, hpc, hos,
                GE.struckValueD_of_none t (GE.struckCt_of_hasCt_eq_false t hct)]
            simp [termUVValueD, hd, hos, struckUVValueD, hse]
    | false => exact hlegs (Or.inl hos)
  constructor
  · intro ℓ
    change GE.eval e ℓ = _
    simp only [GE.eval, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    symm
    refine Finset.sum_subset hsubset fun t ht hn => ?_
    rw [(hzero t ht hn).1, Pi.zero_apply, mul_zero]
  · intro ε
    change GE.evalD radialDimReg e ε -
      (Finsupp.linearCombination ℂ (termUVValueD (th := th) radialDimReg) e) ε = _
    simp only [GE.evalD, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    symm
    refine Finset.sum_subset hsubset fun t ht hn => ?_
    rw [(hzero t ht hn).2, mul_zero]

/-- **[P5.V.d1]** The witness clause for one forward graph follows from the limit
of the sum over supported terms and cuts. In particular, the real and virtual cuts of
a quark-initiated order-two graph can be kept in the same sum. -/
theorem dimRegContinuity_spacelikeWitness_of_supported_sum
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf) :
    let e := fun (s : Fin G.nV → Bool) Q =>
      regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr
    (∀ᶠ Q in atTop,
        Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f (e s Q),
          e s Q t * (GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε))
          (𝓝[≠] 0)
          (𝓝 (∫ ℓ, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f (e s Q),
            e s Q t * GE.termEval t ℓ ∂fwdMeasure G))) →
      DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  intro e h
  have hcut (s) (hs : s ∈ cutsOf th.nf k G) : (⟨G, s⟩ : CutGraph th.nf).IsDIS := by
    have hΓ : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf k := by
      simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
    exact hΓ.1
  have hfour (Q : ℝ) (ℓ : FwdLoop G) :
      sumCuts k G
          (fun Γ => regionRemainder th ren.ct (spacelikeQuarkTarget th.nf f) Γ i x Q μr) ℓ =
        ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f (e s Q),
          e s Q t * GE.termEval t ℓ := by
    exact Finset.sum_congr rfl fun s hs =>
      (spacelikeWitness_remainder_eq_supported_sum ren.ct f (hcut s hs) i x Q μr).1 ℓ
  have hdim (Q : ℝ) (ε : ℂ) :
      (∑ s ∈ cutsOf th.nf k G,
          remainderValueDExt radialDimReg th ren.ct (spacelikeQuarkTarget th.nf f)
            ⟨G, s⟩ i x Q μr ε) =
        ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f (e s Q),
          e s Q t * (GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε) := by
    exact Finset.sum_congr rfl fun s hs =>
      (spacelikeWitness_remainder_eq_supported_sum ren.ct f (hcut s hs) i x Q μr).2 ε
  refine dimRegContinuityAt_of_tendsto (h.mono fun Q hQ => ?_)
  simpa only [hfour, hdim] using hQ

/-- **[P5.V.d1]** A forward graph without a target quark of the witness flavour has
dim-reg continuity by vanishing of every supported sum. This also applies to
quark-initiated order-two graphs of other flavours. -/
theorem dimRegContinuity_spacelikeWitness_of_no_target_quark
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (hG : ¬ ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .quark f) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  classical
  apply dimRegContinuity_spacelikeWitness_of_supported_sum ren f k i x μr G
  have hnone (s : Fin G.nV → Bool) (e : GE.GraphExpr (⟨G, s⟩ : CutGraph th.nf)) :
      spacelikeWitnessSupportedTerms f e = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    obtain ⟨_, _, v, hv, hlegs⟩ := Finset.mem_filter.mp ht
    have hq : (.quark f, true) ∈ (GE.targetFactorEdges t v).map
        (fun e => (G.field e, s (G.vtx (G.pair e)))) := by
      rw [hlegs]
      simp
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hq
    have hvtx : G.vtx h = v := by
      simpa [GE.hList] using (GE.mem_targetFactorEdges t v h).1 hh
    exact hG ⟨h, hvtx ▸ hv, congrArg Prod.fst he⟩
  exact Eventually.of_forall fun Q => by
    simpa only [hnone, Finset.sum_empty, Finset.sum_const_zero, integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 0))

/-- **[P5.V.d1]** On a common plus interval, the signed sum of the dimensionally continued
endpoint values equals the ordinary integral when the combined kernel is integrable.
Only the sum needs interval integrability; each term needs endpoint data at the given dimension. -/
theorem endpointDR_sum_eq_integral_of_spacelikeWitness_group
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → ℂ → ℝ → ℂ) {L : ℝ}
    (hL : 0 < L) (ε : ℂ) (hg : ∀ t ∈ s, Nonempty (DR.EndpointData (g t ε) L))
    (hi : IntervalIntegrable (fun x => ∑ t ∈ s, c t * g t ε x) volume 0 L) :
    (∑ t ∈ s, c t * DR.endpointDR (g t) L ε) =
      ∫ x in (0 : ℝ)..L, ∑ t ∈ s, c t * g t ε x := by
  classical
  let E : DR.IRExpansion (fun _ => (0 : ℂ)) :=
    ⟨[], 0, by
      simp only [DR.powerSum, List.map_nil, List.sum_nil, sub_zero]
      exact Asymptotics.isBigO_zero _ _⟩
  have hsum : ∃ D : DR.EndpointData (fun x => ∑ t ∈ s, c t * g t ε x) L,
      DR.endpointRegAny (fun x => ∑ t ∈ s, c t * g t ε x) L =
        ∑ t ∈ s, c t * DR.endpointRegAny (g t ε) L := by
    clear hi
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨⟨hL, continuousOn_const, E, by norm_num [E], E, by norm_num [E]⟩,
        DR.endpointRegAny_zero_fun L⟩
    | @insert t s ht ih =>
      obtain ⟨Dt⟩ := hg t (Finset.mem_insert_self _ _)
      obtain ⟨Ds, hDs⟩ := ih (fun u hu => hg u (Finset.mem_insert_of_mem hu))
      have hfun : (fun x => ∑ u ∈ insert t s, c u * g u ε x) =
          fun x => c t * g t ε x + ∑ u ∈ s, c u * g u ε x :=
        funext fun _ => Finset.sum_insert ht
      rw [hfun, Finset.sum_insert ht]
      refine ⟨(Dt.smul (c t)).add Ds, ?_⟩
      rw [DR.endpointRegAny_add (Dt.smul (c t)) Ds, DR.endpointRegAny_smul Dt, hDs]
  obtain ⟨D, hD⟩ := hsum
  simp only [DR.endpointDR]
  rw [← hD, DR.endpointRegAny_eq D]
  exact DR.endpointReg_eq_integral D ⟨by linarith, by linarith⟩ hi

end DISFact
