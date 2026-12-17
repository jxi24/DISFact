import DISFact.Assembly.DimRegTermLimit
import DISFact.Assembly.DimRegTreeLimit
import DISFact.Assembly.LowOrderChainBridge
import DISFact.Assembly.DimRegTreePole
import DISFact.Assembly.UVCancelNonCt
import DISFact.Assembly.PartnerIdentityIntegrable
import DISFact.Assembly.PartnerIdentityProjectedDecay
import DISFact.Graphs.LowOrderBubble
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
private theorem mem_targetFactorEdges (t : Term Γ) (v : Fin Γ.g.nV) {h : Fin Γ.g.nH}
    (hv : Γ.g.vtx h = v) : h ∈ targetFactorEdges t v := by
  have hh : h ∈ hList Γ v := by simp [hList, hv]
  dsimp only [targetFactorEdges]
  split
  · cases hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp [hh, hs]
  · exact hh

/-- **[P5.V.d1]** The witness factor vanishes outside its leg list in the evaluator's
left-before-right order. -/
private theorem targetFactor_spacelike_eq_zero_of_legs (t : Term Γ) (f : Fin nf)
    (hT : t.kin.T = spacelikeQuarkTarget nf f) (σ : Assign Γ) (L : FullLoop Γ)
    (v : Fin Γ.g.nV)
    (hlegs : (targetFactorEdges t v).map (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) ≠
      [(.quark f, true), (.antiquark f, false)]) : targetFactor t σ L v = 0 := by
  by_contra hn
  unfold targetFactor targetFactorOn at hn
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
    List.mem_map.mpr ⟨h, mem_targetFactorEdges t v hv, rfl⟩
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

/-- **[P5.V.d1]** When a Born graph matches the witness leg list, the two target lines
and the one cut line form a triangle. Its cut fixes the sole loop's minus component. -/
private theorem born_witness_cut_and_chain (hD : Γ.IsDIS) (horder : Γ.g.gPower = 0)
    (t : Term Γ) (f : Fin nf) {vT : Fin Γ.g.nV} (hvT : Γ.g.kind vT = .target)
    (hlegs : (targetFactorEdges t vT).map
      (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) =
        [(.quark f, true), (.antiquark f, false)]) :
    IsEmpty (FreeLoop t) ∧ (t.kin.pdf = none → t.pairProj = [] → ∃ hs, openChain t = some hs) := by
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
      simpa [hab] using mem_targetFactorEdges t vT he
    · intro he
      have hm : e ∈ targetFactorEdges t vT := by simpa [hab] using he
      dsimp only [targetFactorEdges] at hm
      split at hm
      · simp only [List.mem_append, List.mem_filter] at hm
        simpa [hList] using hm.elim And.left And.left
      · simpa [hList] using hm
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
  refine ⟨⟨fun i => by simpa [cutLoop, hsolve, hj i.1] using i.2⟩, ?_⟩
  intro hpdf hpp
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
  refine ⟨[a, c, Γ.g.pair b], ?_⟩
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
  simp only [preIntegrandD, hpdf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    preIntegrandMCD, preIntegrandPPD, preIntegrandPPT, preIntegrandPPN, multiChainAmpD,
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
      cases hp : pairChain t <;> simp [preIntegrandPPD, hv, hp, hppt, hppn]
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
  obtain ⟨C, hC, hdecay⟩ := CtGraphs.exists_handbagAmp_proj_bound k hT f hA j
  exact CtGraphs.integrable_slope_slice_of_decay
    (G := fun m v => CtGraphs.handbagAmp k f ⟨A, m, v⟩ ⟨A, m, v⟩ j)
    (CtGraphs.continuous_handbagAmp_proj k hT f hA hAP j).measurable
    hA k.T.m_pos.ne' hC hdecay c

/-- **[P5.V.d1]** A DIS remainder term with a vanishing witness factor has zero 4-d and
dim-reg values, including the UV subtractions. -/
private theorem tendsto_spacelikeWitness_zero_term (ct : CounterTerms th.nf) (f : Fin th.nf)
    {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (i : StructFn) (x Q μr : ℝ)
    {t : GE.Term Γ}
    (ht : t ∈ (regionRemainderExpr th ct (spacelikeQuarkTarget th.nf f) Γ i x Q μr).support)
    (hzero : t.kin.T = spacelikeQuarkTarget th.nf f → ∀ v, Γ.g.kind v = .target →
      ∀ σ L, GE.targetFactor t σ L v = 0) :
    Integrable (GE.termEval t) ∧
      Tendsto (fun ε => GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε)
        (𝓝[≠] 0) (𝓝 (∫ ℓ, GE.termEval t ℓ)) := by
  cases hR : GE.routing Γ with
  | none => simp [regionRemainderExpr_eq_zero_of_routing_none ct _ i x Q μr hR] at ht
  | some R =>
    obtain ⟨_, hkin, _, hpc⟩ := regionRemainderExpr_support_fields th ct _ Γ i x Q μr hR t ht
    have hpdf : t.kin.pdf = none := by rw [hkin]; rfl
    have hT : t.kin.T = spacelikeQuarkTarget th.nf f := by rw [hkin]; rfl
    obtain ⟨h4, hd⟩ := GE.preIntegrands_eq_zero_of_targetFactor hD t hpdf (hzero hT)
    have h0 : ∀ ℓ η, GE.termEvalAt t ℓ η = 0 := by
      intro ℓ η
      simp only [GE.termEvalAt, h4, mul_zero, LF.minusValue_zero]
    have hray : ∀ u ℓ v, GE.uvRayInput t u ℓ v = 0 := by
      intro u ℓ v
      simp only [GE.uvRayInput, h0]
      exact tendsto_const_nhds.limUnder_eq
    have hbar : ∀ u ℓ ε r, GE.uvBarInput t u ℓ ε r = 0 := by
      intro u ℓ ε r
      simp only [GE.uvBarInput, hd, mul_zero, LF.minusValue_zero]
      exact tendsto_const_nhds.limUnder_eq
    have hlead : uvLead (fun _ => 0) = 0 := tendsto_const_nhds.limUnder_eq
    have hlog : uvLogCoeff (fun _ => 0) = 0 := by
      simp only [uvLogCoeff, hlead, sub_zero, mul_zero]
      exact tendsto_const_nhds.limUnder_eq
    have hcomp : ∀ u ℓ, uvCompensator (GE.uvBarInput t u ℓ) = 0 := by
      intro u ℓ
      simp only [show GE.uvBarInput t u ℓ = fun _ _ => 0 from funext fun ε => funext (hbar u ℓ ε),
        uvCompensator, hlog, deriv_const]
    have hrl : ∀ u ℓ w, rayLead (GE.uvRayInput t u ℓ) w = 0 := by
      intro u ℓ w
      simp only [rayLead, hray]
      exact tendsto_const_nhds.limUnder_eq
    have hri : ∀ u ℓ w, rayLin (GE.uvRayInput t u ℓ) w = 0 := by
      intro u ℓ w
      simp only [rayLin, hray, hrl, sub_zero, mul_zero]
      exact tendsto_const_nhds.limUnder_eq
    have hrg : ∀ u ℓ w, rayLog (GE.uvRayInput t u ℓ) w = 0 := by
      intro u ℓ w
      simp only [rayLog, hray, hrl, hri, zero_div, sub_zero, mul_zero]
      exact tendsto_const_nhds.limUnder_eq
    have heval4 : GE.termEval t = 0 := by
      funext ℓ
      simp only [GE.termEval, h0, uvSubtractionRay, hrl, hri, hrg, hcomp, zero_div,
        add_zero, mul_zero, zero_mul, sub_zero, List.map_const', List.sum_replicate,
        nsmul_zero, Pi.zero_apply]
      split_ifs
      · rfl
      · exact tendsto_const_nhds.limUnder_eq
    have hevald : ∀ ε, GE.termEvalD radialDimReg t ε = 0 := by
      intro ε
      rw [GE.termEvalD_of_pdfCt_none _ _ hpc]
      exact GE.termEvalDBare_radial_eq_zero t hd ε
    have hsub : ∀ u ε, uvSubValueD radialDimReg t u ε = 0 := by
      intro u ε
      have hsub0 (ℓ) (r) : uvSubtraction (GE.uvBarInput t u ℓ) t.kin.μ ε r = 0 := by
        have hε : GE.uvBarInput t u ℓ ε = fun _ => 0 := funext (hbar u ℓ ε)
        simp [uvSubtraction, hε, hlead, hlog, hcomp]
      simp only [uvSubValueD, hsub0, show ∀ s, radialDimReg.integral s 0 (fun _ _ => 0) = 0 from
        fun s => congrFun (DR.splitDR_zero_fun 0) s, integral_zero, mul_zero]
    refine ⟨heval4 ▸ integrable_zero _ _ _, ?_⟩
    simp only [heval4, hevald, termUVValueD, hsub, List.map_const', List.sum_replicate,
      nsmul_zero, mul_zero, ite_self, sub_zero, Pi.zero_apply, integral_zero]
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

/-- **[P5.V.d1]** Witness case of [R.15c.3]: the gluon-initiated order-two cuts vanish,
including the UV contributions. -/
theorem dimRegContinuity_spacelikeWitness_order_two_gluon (ren : MSbarScheme th radialDimReg)
    (f : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) {G : FGraph th.nf}
    (_hG : G ∈ forwardGraphs th.nf 2)
    (hg : ∃ h, G.kind (G.vtx h) = .target ∧ G.field h = .gluon) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) 2 i x μr G :=
  dimRegContinuity_spacelikeWitness_gluon ren f i x μr hg

/-- **[P5.V.d1] (TODO)** The H5 clause `dimReg` at `gPower ≤ 1` for the spacelike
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
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  by_cases hk1 : k = 1
  · subst k
    exact dimRegContinuity_spacelikeWitness_order_one ren f i x μr hG
  have hk0 : k = 0 := by omega
  refine dimRegContinuityAt_of_terms ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrem] with Q hQ hint s hs t ht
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
      obtain ⟨_, hkin, _, _⟩ := regionRemainderExpr_support_fields th ren.ct _ _ i x Q μr hR t ht
      have hpdf : t.kin.pdf = none := by rw [hkin]; rfl
      have hborn := horder.trans hk0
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
      have hb_exact (hp : t.pairProj = []) (ℓ) :
          GE.termEvalDAt t false 0 0 ℓ 0 0 = GE.termEvalAt t ℓ 0 := by
        obtain ⟨_, hchains⟩ := GE.openChains_of_lowOrder hD (horder ▸ hk) hbub t hp hpdf
        exact termEvalDAt_zero_eq_termEvalAt t
          (GE.preIntegrandD_four_eq_of_openChains hD (horder ▸ hk) hbub t hpdf hp hchains) ℓ 0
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
            ∀ᵐ ℓ, GE.termEvalDAt t false 0 0 ℓ 0 0 = GE.termEvalAt t ℓ 0) := by
        -- Identify the fixed pieces with integrable cut-coordinate functions and
        -- match the projected evaluator at d = 4.
        sorry
      have hb : ∀ᵐ ℓ, GE.termEvalDAt t false 0 0 ℓ 0 0 = GE.termEvalAt t ℓ 0 := by
        by_cases hp : t.pairProj = []
        · exact ae_of_all _ (hb_exact hp)
        · exact hb_proj hp
      obtain ⟨hB, hm, hbound, hlimη, hlimε⟩ := dominated_hyps_of_decomp J
        (g := fun ℓ η ε => GE.termEvalDAt t false 0 0 ℓ η ε)
        (c := GE.splitCoeff t) (F := fun j ℓ _ => F j ℓ) (F0 := F)
        (Eventually.of_forall fun ε η _ ℓ => ((hη ε).2.1 ℓ η).trans (hdec ε ℓ))
        (fun j _ => GE.continuousAt_splitCoeff t j) (fun j hj => (hF j hj).norm)
        (fun j hj => Eventually.of_forall fun _ => (hF j hj).aestronglyMeasurable)
        (fun _ _ => Eventually.of_forall fun _ _ => le_rfl)
        (fun _ _ => ae_of_all _ fun _ => tendsto_const_nhds)
      refine tendsto_term_of_remainder_tree radialDimReg ren.ct _ i x Q μr hR hhas huv htree
        hμr.ne' ht hos hB hm hbound hlimη ?_
      filter_upwards [hb, hlimε] with ℓ hℓ hlim
      rwa [((hη 0).1 ℓ).limUnder_eq, ← hℓ, hdec 0 ℓ]
  · exact tendsto_spacelikeWitness_zero_term ren.ct f hD i x Q μr ht fun hT v hv σ L => by
      have he := (hvT v).mp hv
      subst v
      exact GE.targetFactor_spacelike_eq_zero_of_legs t f hT σ L vT hlegs

end DISFact
