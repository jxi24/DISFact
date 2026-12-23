import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.CtClassifyLegs
import DISFact.Assembly.CtHandbagRelabelRegion

/-! Order-zero DIS graphs that contribute to the Born region sum. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h7.h78]** A vertex of an order-zero DIS graph is the target or a current. -/
private theorem born_vertex_kind {Γ : CutGraph nf} (hD : Γ.IsDIS) (h0 : Γ.g.gPower = 0)
    (v : Fin Γ.g.nV) : Γ.g.kind v = .target ∨ ∃ f, Γ.g.kind v = .current f := by
  have hp := Γ.g.gPower_kind_le v
  rw [h0, Nat.le_zero] at hp
  have hct := hD.wf.ct_pos v
  have hpdf := hD.no_pdfOp v
  cases hk : Γ.g.kind v <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]

/-- **[P4.h7.h79]** At a current, the two incident half-edges carry opposite quark species. -/
private theorem born_current_partner {Γ : CutGraph nf} (hD : Γ.IsDIS) {f : Fin nf}
    (x : Fin Γ.g.nH) (hx : Γ.g.kind (Γ.g.vtx x) = .current f) :
    ∃ y, Γ.g.vtx y = Γ.g.vtx x ∧ y ≠ x ∧ Γ.g.field y = (Γ.g.field x).dual ∧
      (∀ z, Γ.g.vtx z = Γ.g.vtx x → z = x ∨ z = y) ∧
      (Γ.g.field x = .quark f ∨ Γ.g.field x = .antiquark f) := by
  classical
  have hsig : (Γ.g.kind (Γ.g.vtx x)).signature = some {.quark f, .antiquark f} := by
    rw [hx]
    rfl
  rcases hD.wf.signature _ _ hsig with hmap | ⟨a, ha, _⟩
  · rw [Multiset.insert_eq_cons, ← Multiset.map_eq_cons] at hmap
    obtain ⟨q, hq, hfq, hrest⟩ := hmap
    obtain ⟨a, ha, hfa⟩ := Multiset.map_eq_singleton.mp hrest
    have hlegs : (Γ.g.halfEdgesAt (Γ.g.vtx x)).val = q ::ₘ {a} := by
      rw [← ha, Multiset.cons_erase hq]
    have hat (z : Fin Γ.g.nH) : Γ.g.vtx z = Γ.g.vtx x ↔ z = q ∨ z = a := by
      have : z ∈ (Γ.g.halfEdgesAt (Γ.g.vtx x)).val ↔ z ∈ q ::ₘ {a} := by rw [hlegs]
      simpa [FGraph.halfEdgesAt] using this
    have hne : q ≠ a := by rintro rfl; rw [hfq] at hfa; cases hfa
    rcases (hat x).1 rfl with h | h
    · refine ⟨a, (hat a).2 (.inr rfl), by simpa [h] using hne.symm,
        by rw [h, hfq, hfa]; rfl, fun z hz => ?_, .inl (by rw [h, hfq])⟩
      simpa only [h] using (hat z).1 hz
    · refine ⟨q, (hat q).2 (.inl rfl), by simpa [h] using hne,
        by rw [h, hfq, hfa]; rfl, fun z hz => ?_, .inr (by rw [h, hfa])⟩
      simpa only [h] using ((hat z).1 hz).symm
  · exact absurd ha (hD.no_pdfOp _ a)

/-- **[P4.h7.h80]** With one target leg on each side, an order-zero DIS graph is a
labelling of the quark or antiquark handbag. -/
private theorem born_labellings_of_targetLegs {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (h0 : Γ.g.gPower = 0) (hlegs : ∀ s, (Γ.targetLegs s).card = 1) :
    ∃ f, Γ ∈ labellings (handbag f) ∨ Γ ∈ labellings (antiHandbagB f) := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have ht (w : Fin Γ.g.nV) : Γ.g.kind w = .target ↔ w = u := by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut := (ht u).2 rfl
  have hus := hD.target_side u hut
  obtain ⟨f, g, p, q, hpq, hp, hq, hps, hqs, hcurr⟩ := hD.currents
  have hcurrent {v : Fin Γ.g.nV} {j : Fin nf}
      (hv : (Γ.g.kind v).photonFlavor = some j) : Γ.g.kind v = .current j := by
    rcases born_vertex_kind hD h0 v with h | ⟨k, h⟩
    · simp [h, VertexKind.photonFlavor] at hv
    · simpa [h, VertexKind.photonFlavor] using hv
  have kp := hcurrent hp
  have kq := hcurrent hq
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have cover (w : Fin Γ.g.nV) : w = u ∨ w = p ∨ w = q := by
    rcases born_vertex_kind hD h0 w with h | ⟨j, h⟩
    · exact .inl ((ht w).1 h)
    · exact .inr (hcurr w j (by rw [h]; rfl))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hlegs true)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hlegs false)
  have hmem (s : Bool) (e : Fin Γ.g.nH) : e ∈ Γ.targetLegs s ↔
      Γ.g.vtx e = u ∧ Γ.side (Γ.g.vtx (Γ.g.pair e)) = s := by
    simp [CutGraph.targetLegs, ht]
  obtain ⟨hva, hsa⟩ := (hmem true a).1 (ha.symm ▸ Finset.mem_singleton_self a)
  obtain ⟨hvb, hsb⟩ := (hmem false b).1 (hb.symm ▸ Finset.mem_singleton_self b)
  have hat (e : Fin Γ.g.nH) (he : Γ.g.vtx e = u) : e = a ∨ e = b := by
    cases hs : Γ.side (Γ.g.vtx (Γ.g.pair e))
    · exact .inr (Finset.mem_singleton.mp (hb ▸ (hmem false e).2 ⟨he, hs⟩))
    · exact .inl (Finset.mem_singleton.mp (ha ▸ (hmem true e).2 ⟨he, hs⟩))
  have hpa : Γ.g.vtx (Γ.g.pair a) = p := by
    rcases cover (Γ.g.vtx (Γ.g.pair a)) with h | h | h
    · exact absurd ((ht _).2 h) (hD.wf.no_target_selfloop a ((ht _).2 hva))
    · exact h
    · simp [h, hqs] at hsa
  have hpb : Γ.g.vtx (Γ.g.pair b) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair b)) with h | h | h
    · exact absurd ((ht _).2 h) (hD.wf.no_target_selfloop b ((ht _).2 hvb))
    · simp [h, hps] at hsb
    · exact h
  obtain ⟨c, hc, hca, hcf, hcp, hfp⟩ := born_current_partner hD (Γ.g.pair a) (hpa ▸ kp)
  obtain ⟨d, hd, hdb, hdf, hdq, hfq⟩ := born_current_partner hD (Γ.g.pair b) (hpb ▸ kq)
  rw [hpa] at hc hcp
  rw [hpb] at hd hdq
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hpc : Γ.g.vtx (Γ.g.pair c) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h
    · rcases hat _ h with h' | h'
      · exact absurd (show c = Γ.g.pair a by rw [← h', pinv]) hca
      · have : c = Γ.g.pair b := by rw [← h', pinv]
        rw [this, hpb] at hc
        exact absurd hc.symm hpq
    · rcases hcp _ h with h' | h'
      · have he := pinj h'
        rw [he, hva] at hc
        exact absurd hc hup
      · exact absurd h' (hD.wf.no_external c)
    · exact h
  have hcd : Γ.g.pair c = d := by
    rcases hdq _ hpc with h | h
    · have he := pinj h
      rw [he, hvb] at hc
      exact absurd hc hup
    · exact h
  have hdc : Γ.g.pair d = c := by rw [← hcd, pinv]
  have hab : a ≠ b := by rintro rfl; rw [hpa] at hpb; exact hpq hpb
  have dual_dual (F : FieldKind nf) : F.dual.dual = F := by cases F <;> rfl
  have hfa : Γ.g.field a = (Γ.g.field (Γ.g.pair a)).dual := by
    rw [← hD.wf.dual (Γ.g.pair a), pinv]
  have hfd : Γ.g.field d = Γ.g.field (Γ.g.pair a) := by
    rw [← hcd, hD.wf.dual c, hcf, dual_dual]
  have hfpb : Γ.g.field (Γ.g.pair b) = (Γ.g.field (Γ.g.pair a)).dual := by
    rw [← hfd, hdf, dual_dual]
  have hfb : Γ.g.field b = Γ.g.field (Γ.g.pair a) := by
    calc
      Γ.g.field b = (Γ.g.field (Γ.g.pair b)).dual := by
        rw [← hD.wf.dual (Γ.g.pair b), pinv]
      _ = _ := by rw [hfpb, dual_dual]
  have hfg : f = g := by
    have he := hfpb
    rcases hfp with h | h <;> rcases hfq with h' | h' <;> rw [h, h'] at he <;>
      simp [FieldKind.dual] at he <;> exact he.symm
  subst g
  let V : Fin 3 → Fin Γ.g.nV := ![u, p, q]
  let H : Fin 6 → Fin Γ.g.nH := ![a, b, c, Γ.g.pair a, Γ.g.pair b, d]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hup hij | exact huq hij | exact hpq hij | exact hup hij.symm
        | exact huq hij.symm | exact hpq hij.symm
    · rcases cover w with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => ?_, fun x => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [H] at hij ⊢ <;>
        first
        | exact hab hij | exact hab hij.symm | exact hca hij | exact hca hij.symm
        | exact hdb hij | exact hdb hij.symm
        | (have h := congrArg Γ.g.vtx hij
           simp only [hva, hvb, hc, hpa, hpb, hd] at h
           first
           | exact hup h | exact huq h | exact hpq h | exact hup h.symm
           | exact huq h.symm | exact hpq h.symm)
    · rcases cover (Γ.g.vtx x) with h | h | h
      · rcases hat x h with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · rcases hcp x h with rfl | rfl
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩]
      · rcases hdq x h with rfl | rfl
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
  refine ⟨f, ?_⟩
  rcases hfp with hF | hF
  · right
    exact mem_labellings_of_bijective V H hV hH
      (fun h => by fin_cases h <;> simp [H, V, hva, hvb, hc, hpa, hpb, hd])
      (fun v => by fin_cases v <;> simp [V, hut, kp, kq])
      (fun h => by fin_cases h <;> simp [H, pinv, hcd, hdc])
      (fun h => by fin_cases h <;> simp [H, hfa, hfb, hfd, hfpb, hcf, hF, FieldKind.dual])
      (fun v => by fin_cases v <;> simp [V, hus, hps, hqs])
  · left
    exact mem_labellings_of_bijective V H hV hH
      (fun h => by fin_cases h <;> simp [H, V, hva, hvb, hc, hpa, hpb, hd])
      (fun v => by fin_cases v <;> simp [V, hut, kp, kq])
      (fun h => by fin_cases h <;> simp [H, pinv, hcd, hdc])
      (fun h => by fin_cases h <;> simp [H, hfa, hfb, hfd, hfpb, hcf, hF, FieldKind.dual])
      (fun v => by fin_cases v <;> simp [V, hus, hps, hqs])

/-- **[P4.h7.h81]** Any order-zero DIS graph with a region belongs to a Born handbag
labelling class. All its target lines end at currents, so the region allows one on each side. -/
theorem born_labellings_of_region {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 0)
    (R : Region Γ) : ∃ f, Γ ∈ labellings (handbag f) ∨ Γ ∈ labellings (antiHandbagB f) := by
  classical
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hD, h0⟩ := hΓ
  apply born_labellings_of_targetLegs hD h0
  intro s
  have hq (e : Fin Γ.g.nH) (he : e ∈ Γ.targetLegs s) : CutGraph.isQuarkLike (Γ.g.field e) := by
    have htarget := (Finset.mem_filter.mp he).2.1
    rcases born_vertex_kind hD h0 (Γ.g.vtx (Γ.g.pair e)) with h | ⟨f, h⟩
    · exact absurd h (hD.wf.no_target_selfloop e htarget)
    · exact CutGraph.isQuarkLike_of_photon hD.wf (by rw [h]; rfl : _ = some f) rfl
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have htarget : Γ.g.kind u = .target := by
    have : u ∈ Γ.verticesOfKind .target := hu.symm ▸ Finset.mem_singleton_self u
    simpa [CutGraph.verticesOfKind] using this
  obtain ⟨e, he, hs⟩ := hD.target_cut u htarget s
  have hem : e ∈ Γ.targetLegs s := by simp [CutGraph.targetLegs, he, hs, htarget]
  exact Finset.card_eq_one.mpr ⟨e, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hem, fun z hz => R.2.target_one_quark s z hz e hem (hq z hz) (hq e hem)⟩⟩

/-- **[P4.h7.h82]** The partonic Born leg test gives exactly one target half-edge on
each side of the cut. -/
private theorem targetLegs_card_of_partonicTreeLegs {Γ : CutGraph nf} {a : Parton nf}
    (h : partonicTreeLegs Γ a) (s : Bool) : (Γ.targetLegs s).card = 1 := by
  classical
  let L : Multiset (Fin Γ.g.nH) :=
    ↑((List.finRange Γ.g.nH).filter fun e => Γ.g.kind (Γ.g.vtx e) == .target)
  change L.map (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) = _ at h
  rw [Multiset.insert_eq_cons, ← Multiset.map_eq_cons] at h
  obtain ⟨l, hl, hfl, hrest⟩ := h
  obtain ⟨r, hr, hfr⟩ := Multiset.map_eq_singleton.mp hrest
  have hL : L = l ::ₘ {r} := by rw [← hr, Multiset.cons_erase hl]
  have htarget (e : Fin Γ.g.nH) : Γ.g.kind (Γ.g.vtx e) = .target ↔ e = l ∨ e = r := by
    have : e ∈ L ↔ e ∈ l ::ₘ {r} := by rw [hL]
    simpa [L] using this
  have hls : Γ.side (Γ.g.vtx (Γ.g.pair l)) = true := congrArg Prod.snd hfl
  have hrs : Γ.side (Γ.g.vtx (Γ.g.pair r)) = false := congrArg Prod.snd hfr
  cases s
  · have : Γ.targetLegs false = {r} := by
      ext e
      simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, htarget]
      constructor
      · rintro ⟨rfl | rfl, he⟩
        · rw [hls] at he
          cases he
        · rfl
      · rintro rfl
        exact ⟨.inr rfl, hrs⟩
    simp [this]
  · have : Γ.targetLegs true = {l} := by
      ext e
      simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, htarget]
      constructor
      · rintro ⟨rfl | rfl, he⟩
        · rfl
        · rw [hrs] at he
          cases he
      · rintro rfl
        exact ⟨.inl rfl, hls⟩
    simp [this]

/-- **[P4.h7.h83]** The two Born labelling classes per flavor indexed by their incoming parton. -/
noncomputable def bornLabellings : Parton nf → Finset (CutGraph nf)
  | .quark f => labellings (handbag f)
  | .antiquark f => labellings (antiHandbagB f)
  | .gluon => ∅

/-- **[P4.h7.h84]** The canonical quark handbag passes only its own partonic leg test. -/
private theorem partonicTreeLegs_handbag_iff (f : Fin nf) (a : Parton nf) :
    partonicTreeLegs (handbag f) a ↔ a = .quark f := by
  constructor
  · intro h
    change ({(FieldKind.quark f, true), (.antiquark f, false)} :
      Multiset (FieldKind nf × Bool)) = _ at h
    have hm : (a.toField, true) ∈ ({(FieldKind.quark f, true), (.antiquark f, false)} :
        Multiset (FieldKind nf × Bool)) := by rw [h]; simp
    cases a <;> simp [Parton.toField] at hm ⊢
    exact hm
  · rintro rfl
    rfl

/-- **[P4.h7.h85]** The canonical antiquark handbag passes only its own partonic leg test. -/
private theorem partonicTreeLegs_antiHandbag_iff (f : Fin nf) (a : Parton nf) :
    partonicTreeLegs (antiHandbagB f) a ↔ a = .antiquark f := by
  constructor
  · intro h
    change ({(FieldKind.antiquark f, true), (.quark f, false)} :
      Multiset (FieldKind nf × Bool)) = _ at h
    have hm : (a.toField, true) ∈ ({(FieldKind.antiquark f, true), (.quark f, false)} :
        Multiset (FieldKind nf × Bool)) := by rw [h]; simp
    cases a <;> simp [Parton.toField] at hm ⊢
    exact hm
  · rintro rfl
    rfl

/-- **[P4.h7.h86]** Each Born labelling is an order-zero DIS graph. -/
theorem bornLabellings_subset (a : Parton nf) : bornLabellings a ⊆ disGraphs nf 0 := by
  classical
  have hsub {Γ₀ : CutGraph nf} (h₀ : Γ₀ ∈ disGraphs nf 0) :
      labellings Γ₀ ⊆ disGraphs nf 0 := by
    intro Γ hΓ
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
    exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩
  cases a with
  | quark f => exact hsub (handbag_mem_disGraphs f)
  | antiquark f => exact hsub (BornCheck.antiHandbag_mem_disGraphs f)
  | gluon => exact Finset.empty_subset _

/-- **[P4.h7.h87]** On the order-zero DIS graphs, the partonic leg test selects the Born
labelling class of its own parton. -/
theorem partonicTreeLegs_iff_mem_bornLabellings {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 0)
    (a : Parton nf) : partonicTreeLegs Γ a ↔ Γ ∈ bornLabellings a := by
  classical
  have key {Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) :
      partonicTreeLegs Γ a ↔ partonicTreeLegs Γ₀ a := by
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp h
    exact partonicTreeLegs_relabel a σV σH
  constructor
  · intro h
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
    obtain ⟨f, hf | hf⟩ := born_labellings_of_targetLegs hΓ.1 hΓ.2
      (targetLegs_card_of_partonicTreeLegs h)
    · obtain rfl := (partonicTreeLegs_handbag_iff f a).mp ((key hf).mp h)
      exact hf
    · obtain rfl := (partonicTreeLegs_antiHandbag_iff f a).mp ((key hf).mp h)
      exact hf
  · intro h
    cases a with
    | quark f => exact (key h).mpr rfl
    | antiquark f => exact (key h).mpr rfl
    | gluon => exact (Finset.notMem_empty _ h).elim

/-- **[P4.h7.h88]** Two Born labelling classes sharing a graph have the same incoming parton. -/
theorem eq_of_mem_bornLabellings {Γ : CutGraph nf} {a b : Parton nf}
    (ha : Γ ∈ bornLabellings a) (hb : Γ ∈ bornLabellings b) : a = b := by
  have hΓ := bornLabellings_subset a ha
  have h₁ := (partonicTreeLegs_iff_mem_bornLabellings hΓ a).mpr ha
  have h₂ := (partonicTreeLegs_iff_mem_bornLabellings hΓ b).mpr hb
  dsimp only [partonicTreeLegs] at h₁ h₂
  have he := h₁.symm.trans h₂
  have hm : (a.toField, true) ∈ ({(b.toField, true), (b.toField.dual, false)} :
      Multiset (FieldKind nf × Bool)) := by rw [← he]; simp
  cases a <;> cases b <;> simp [Parton.toField] at hm ⊢ <;> exact hm

/-- **[P4.h7.h89]** The partonic endpoint sum can be restricted to the Born labellings
of the specified parton. -/
theorem sum_disTree_eq_sum_bornLabellings (th : QCDTheory) (a : Parton th.nf) (i : StructFn) :
    ∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta =
      ∑ Γ ∈ bornLabellings a, (PartonicEval.disTree th a Γ i).delta := by
  classical
  symm
  apply Finset.sum_subset (bornLabellings_subset a)
  intro Γ hΓ hn
  rw [PartonicEval.disTree.eq_def,
    ite_eq_right fun h => hn ((partonicTreeLegs_iff_mem_bornLabellings hΓ a).mp h.2)]
  rfl

/-- **[P4.h7.h90]** Reversing the Born handbag's fermion flow preserves the target region.
The attachment species change to their duals and remain quark-like. -/
private theorem antiHandbag_isRegion (f : Fin nf) : (antiHandbagB f).IsRegion {0} := by
  have h := handbag_isRegion f
  have hT : (antiHandbagB f).attachments {0} true = {0} := by
    ext e
    fin_cases e <;> simp [CutGraph.attachments]
  have hF : (antiHandbagB f).attachments {0} false = {1} := by
    ext e
    fin_cases e <;> simp [CutGraph.attachments]
  have hLT : (antiHandbagB f).targetLegs true = {0} := by
    ext e
    fin_cases e <;> simp [CutGraph.targetLegs]
  have hLF : (antiHandbagB f).targetLegs false = {1} := by
    ext e
    fin_cases e <;> simp [CutGraph.targetLegs]
  exact {
    target_mem := h.target_mem
    current_not_mem := h.current_not_mem
    A_connected := h.A_connected
    H_connected := h.H_connected
    attach_nonempty := h.attach_nonempty
    attach_parton := by
      intro s e he
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at he <;> subst he <;> trivial
    attach_one_quark := by
      intro s e he e' he' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at he he' <;> rw [he, he']
    attach_not_cut := by
      intro s e he _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at he <;> subst he <;>
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s e he e' he' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at he he' <;> rw [he, he']
    target_no_ghost := by
      intro s e he
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at he <;> subst he <;>
        simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := h.no_target_selfEnergy
    H_photon := h.H_photon }

/-- **[P4.h7.h91]** In every order-zero DIS region the collinear vertex set consists of
the target alone. -/
theorem born_region_eq_target {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 0) (R : Region Γ) :
    R.A = Finset.univ.filter fun v => Γ.g.kind v = .target := by
  classical
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    rcases born_vertex_kind hΓ.1 hΓ.2 v with h | ⟨f, h⟩
    · exact h
    · exact (R.2.current_not_mem v f (by rw [h]; rfl) hv).elim
  · exact R.2.target_mem v

/-- **[P4.h7.h92]** Every relabelled Born handbag has a region, transported from its
canonical target region. -/
theorem nonempty_region_of_mem_bornLabellings {Γ : CutGraph nf} {a : Parton nf}
    (hΓ : Γ ∈ bornLabellings a) : Nonempty (Region Γ) := by
  classical
  have key {Γ₀ : CutGraph nf} {A : Finset (Fin Γ₀.g.nV)} (hA : Γ₀.IsRegion A)
      (h : Γ ∈ labellings Γ₀) : Nonempty (Region Γ) := by
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨A.map σV.toEmbedding, (CutGraph.relabelIso Γ₀ σV σH).isRegion_map hA⟩⟩
  cases a with
  | quark f => exact key (handbag_isRegion f) hΓ
  | antiquark f => exact key (antiHandbag_isRegion f) hΓ
  | gluon => exact (Finset.notMem_empty _ hΓ).elim

end DISFact
