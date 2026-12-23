import DISFact.Assembly.CtHandbagRelabelValue
import DISFact.Assembly.PartnerIdentityAnti

/-!
# Regions of relabelled graphs ([R.15a.3.p2i.r1] helpers)

A relabelling [GE.E33y] is a graph isomorphism; the region condition [RG.5] and the quark
attachments [RG.11.d9] transport along it. For a graph with a unique region `A₀`, the relabelled
graph has the unique region `A₀.map σV`, so its region sum [R.15a.3.p2k] is the value of the
single approximated expression `T_{σV A₀} Γ'`.
-/

namespace DISFact

namespace CutGraph

variable {nf : ℕ}

/-- **[R.15a.3.p2i.r1.h1] Isomorphism data of two cut graphs**: bijections of the vertices and
the half-edges that preserve incidence, pairing, vertex kinds, fields and sides. -/
structure RelabelIso (Γ Γ' : CutGraph nf) where
  eV : Fin Γ.g.nV ≃ Fin Γ'.g.nV
  eH : Fin Γ.g.nH ≃ Fin Γ'.g.nH
  vtx : ∀ h, Γ'.g.vtx (eH h) = eV (Γ.g.vtx h)
  pair : ∀ h, Γ'.g.pair (eH h) = eH (Γ.g.pair h)
  kind : ∀ v, Γ'.g.kind (eV v) = Γ.g.kind v
  field : ∀ h, Γ'.g.field (eH h) = Γ.g.field h
  side : ∀ v, Γ'.side (eV v) = Γ.side v

/-- **[R.15a.3.p2i.r1.h2]** A relabelling [GE.E33y] is an isomorphism onto the relabelled
graph. -/
def relabelIso (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : RelabelIso Γ (Γ.relabel σV σH) where
  eV := σV
  eH := σH
  vtx h := congrArg σV (congrArg Γ.g.vtx (σH.symm_apply_apply h))
  pair h := congrArg σH (congrArg Γ.g.pair (σH.symm_apply_apply h))
  kind v := congrArg Γ.g.kind (σV.symm_apply_apply v)
  field h := congrArg Γ.g.field (σH.symm_apply_apply h)
  side v := congrArg Γ.side (σV.symm_apply_apply v)

/-- **[R.15a.3.p2i.r1.h3]** The inverse isomorphism from the relabelled graph back to `Γ`. -/
def unrelabelIso (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : RelabelIso (Γ.relabel σV σH) Γ where
  eV := σV.symm
  eH := σH.symm
  vtx h := (σV.symm_apply_apply (Γ.g.vtx (σH.symm h))).symm
  pair h := (σH.symm_apply_apply (Γ.g.pair (σH.symm h))).symm
  kind v := rfl
  field h := rfl
  side v := rfl

namespace RelabelIso

variable {Γ Γ' : CutGraph nf} (e : RelabelIso Γ Γ')

/-- **[R.15a.3.p2i.r1.h4]** The cut test [G.15] transports along an isomorphism. -/
theorem isCut_iff (h : Fin Γ.g.nH) : Γ'.IsCut (e.eH h) ↔ Γ.IsCut h := by
  simp only [CutGraph.IsCut, e.vtx, e.pair, e.kind, e.side]

/-- **[R.15a.3.p2i.r1.h5]** Attachments [RG.2] transport along an isomorphism. -/
theorem attachments_map (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    Γ'.attachments (A.map e.eV.toEmbedding) s = (Γ.attachments A s).map e.eH.toEmbedding := by
  ext h'
  obtain ⟨h, rfl⟩ := e.eH.surjective h'
  simp [CutGraph.attachments, e.vtx, e.pair, e.side]

/-- **[R.15a.3.p2i.r1.h6]** Target legs [RG.4b] transport along an isomorphism. -/
theorem targetLegs_map (s : Bool) :
    Γ'.targetLegs s = (Γ.targetLegs s).map e.eH.toEmbedding := by
  ext h'
  obtain ⟨h, rfl⟩ := e.eH.surjective h'
  simp [CutGraph.targetLegs, e.vtx, e.pair, e.side, e.kind]

/-- **[R.15a.3.p2i.r1.h7]** The complement of a mapped vertex set. -/
theorem compl_map (A : Finset (Fin Γ.g.nV)) :
    (A.map e.eV.toEmbedding)ᶜ = Aᶜ.map e.eV.toEmbedding := by
  ext v'
  obtain ⟨v, rfl⟩ := e.eV.surjective v'
  simp

/-- **[R.15a.3.p2i.r1.h8]** Induced connectedness transports along an isomorphism. -/
theorem inducedConnected_map {S : Finset (Fin Γ.g.nV)} (hS : Γ.g.InducedConnected S) :
    Γ'.g.InducedConnected (S.map e.eV.toEmbedding) := by
  intro v' hv' w' hw'
  obtain ⟨v, rfl⟩ := e.eV.surjective v'
  obtain ⟨w, rfl⟩ := e.eV.surjective w'
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hv' hw'
  refine (hS v hv' w hw').lift e.eV fun a b ⟨ha, hb, h, h1, h2⟩ => ?_
  refine ⟨by simpa using ha, by simpa using hb, e.eH h, ?_, ?_⟩
  · rw [e.vtx, h1]
  · rw [e.pair, e.vtx, h2]

/-- **[R.15a.3.p2i.r1.h9]** The hard-part clause [RG.5a] transports along an isomorphism. -/
theorem noTargetSelfEnergy_map {A : Finset (Fin Γ.g.nV)} (hA : Γ.NoTargetSelfEnergy A) :
    Γ'.NoTargetSelfEnergy (A.map e.eV.toEmbedding) := by
  intro h' hv1 hv2 hcut W' hW' hhW hpW hcl
  obtain ⟨h, rfl⟩ := e.eH.surjective h'
  have hmem : ∀ a S, e.eV a ∈ Finset.map e.eV.toEmbedding S ↔ a ∈ S := fun a S => by simp
  have hW : ∀ a, a ∈ W'.map e.eV.symm.toEmbedding ↔ e.eV a ∈ W' := fun a => by simp
  rw [e.vtx, hmem] at hv1
  rw [e.pair, e.vtx, hmem] at hv2
  rw [e.isCut_iff] at hcut
  rw [e.vtx] at hhW
  rw [e.pair, e.vtx] at hpW
  have key := hA h hv1 hv2 hcut (W'.map e.eV.symm.toEmbedding) ?_ ((hW _).2 hhW)
    (fun hx => hpW ((hW _).1 hx)) ?_
  · rcases key with ⟨v, hv, hf⟩ | ⟨e₀, he1, he2, he3⟩
    · refine Or.inl ⟨e.eV v, (hW v).1 hv, ?_⟩
      rw [e.kind]; exact hf
    · refine Or.inr ⟨e.eH e₀, ?_, ?_, (e.isCut_iff e₀).2 he3⟩
      · rw [e.vtx]; exact (hW _).1 he1
      · rw [e.pair, e.vtx, hmem]; exact he2
  · intro a ha
    have h1 := hW' ((hW a).1 ha)
    rw [Finset.mem_compl, hmem] at h1
    exact Finset.mem_compl.2 h1
  · intro e₀ hne1 hne2 he hpe
    have := hcl (e.eH e₀) (fun hh => hne1 (e.eH.injective hh))
      (fun hh => hne2 (e.eH.injective (hh.trans (e.pair h)))) (by rw [e.vtx]; exact (hW _).1 he)
      (by rw [e.pair, e.vtx, hmem]; exact hpe)
    rw [e.pair, e.vtx] at this
    exact (hW _).2 this

/-- **[R.15a.3.p2i.r1.h9a]** The clause [RG.5b] transports along an isomorphism. -/
theorem hardPhoton_map {A : Finset (Fin Γ.g.nV)} (hA : Γ.HardPhoton A) :
    Γ'.HardPhoton (A.map e.eV.toEmbedding) := by
  intro v' hv'
  obtain ⟨v, rfl⟩ := e.eV.surjective v'
  have hmem : ∀ a, e.eV a ∈ Finset.map e.eV.toEmbedding A ↔ a ∈ A := fun a => by simp
  rw [hmem] at hv'
  obtain ⟨w, hw, hp⟩ := hA v hv'
  refine ⟨e.eV w, by rw [e.kind]; exact hw, hp.lift e.eV ?_⟩
  rintro a b ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, h, h1, h2⟩
  refine ⟨⟨by rwa [hmem], by rw [e.side, e.side, ha']⟩, ⟨by rwa [hmem], by rw [e.side, e.side, hb']⟩,
    e.eH h, ?_, ?_⟩
  · rw [e.vtx, h1]
  · rw [e.pair, e.vtx, h2]

/-- **[R.15a.3.p2i.r1.h10]** The region condition [RG.5] transports along an isomorphism. -/
theorem isRegion_map {A : Finset (Fin Γ.g.nV)} (hA : Γ.IsRegion A) :
    Γ'.IsRegion (A.map e.eV.toEmbedding) where
  target_mem v' hv' := by
    obtain ⟨v, rfl⟩ := e.eV.surjective v'
    rw [e.kind] at hv'
    simpa using hA.target_mem v hv'
  current_not_mem v' f hf := by
    obtain ⟨v, rfl⟩ := e.eV.surjective v'
    rw [e.kind] at hf
    simpa using hA.current_not_mem v f hf
  A_connected := e.inducedConnected_map hA.A_connected
  H_connected := by
    rw [e.compl_map]
    exact e.inducedConnected_map hA.H_connected
  attach_nonempty s := by
    rw [e.attachments_map]
    exact (hA.attach_nonempty s).map
  attach_parton s h' hh := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h'
    rw [e.attachments_map, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hh
    rw [e.field]
    exact hA.attach_parton s h hh
  attach_one_quark s h₁' hh₁ h₂' hh₂ q₁ q₂ := by
    obtain ⟨h₁, rfl⟩ := e.eH.surjective h₁'
    obtain ⟨h₂, rfl⟩ := e.eH.surjective h₂'
    rw [e.attachments_map, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hh₁ hh₂
    rw [e.field] at q₁ q₂
    rw [hA.attach_one_quark s h₁ hh₁ h₂ hh₂ q₁ q₂]
  attach_not_cut s h' hh q := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h'
    rw [e.attachments_map, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hh
    rw [e.field] at q
    rw [e.isCut_iff]
    exact hA.attach_not_cut s h hh q
  target_one_quark s h₁' hh₁ h₂' hh₂ q₁ q₂ := by
    obtain ⟨h₁, rfl⟩ := e.eH.surjective h₁'
    obtain ⟨h₂, rfl⟩ := e.eH.surjective h₂'
    rw [e.targetLegs_map, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hh₁ hh₂
    rw [e.field] at q₁ q₂
    rw [hA.target_one_quark s h₁ hh₁ h₂ hh₂ q₁ q₂]
  target_no_ghost s h' hh := by
    obtain ⟨h, rfl⟩ := e.eH.surjective h'
    rw [e.targetLegs_map, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hh
    rw [e.field]
    exact hA.target_no_ghost s h hh
  no_target_selfEnergy := e.noTargetSelfEnergy_map hA.no_target_selfEnergy
  H_photon := e.hardPhoton_map hA.H_photon

/-- **[R.15a.3.p2i.r1.h11]** Quark attachments [RG.11.d9] transport along an isomorphism. -/
theorem quarkAttach_map (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    quarkAttach Γ' (A.map e.eV.toEmbedding) s = (quarkAttach Γ A s).map e.eH.toEmbedding := by
  ext h'
  obtain ⟨h, rfl⟩ := e.eH.surjective h'
  simp only [quarkAttach, Finset.mem_filter, e.attachments_map, Finset.mem_map_equiv,
    Equiv.symm_apply_apply, e.field]

end RelabelIso

end CutGraph

namespace CtGraphs

open DISFact.GE

/-- **[R.15a.3.p2i.r1.h12] Region sum of a relabelled graph with a unique region**: if `A₀` is
the only region of `Γ`, then `A₀.map σV` is the only region of `Γ.relabel σV σH`, and the summed
region terms [R.15a.3.p2k] are the value of the single approximated expression. -/
theorem sum_regionTerm_relabel_of_unique {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) {A₀ : Finset (Fin Γ.g.nV)} (hA₀ : Γ.IsRegion A₀)
    (huniq : ∀ R : Region Γ, R.A = A₀) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (Γ.relabel σV σH) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := Γ.relabel σV σH) (A₀.map σV.toEmbedding))
        (disExpr th ct T (Γ.relabel σV σH) i x Q μr)) ε := by
  let r : Region (Γ.relabel σV σH) :=
    ⟨A₀.map σV.toEmbedding, (CutGraph.relabelIso Γ σV σH).isRegion_map hA₀⟩
  have hall : ∀ R : Region (Γ.relabel σV σH), R = r := fun R => by
    apply Subtype.ext
    have h1 := huniq ⟨Finset.map σV.symm.toEmbedding R.A,
      (CutGraph.unrelabelIso Γ σV σH).isRegion_map R.2⟩
    change R.A = A₀.map σV.toEmbedding
    rw [← h1]
    change R.A = (Finset.map σV.symm.toEmbedding R.A).map σV.toEmbedding
    ext v
    constructor
    · intro hv
      exact Finset.mem_map.2 ⟨σV.symm v, Finset.mem_map.2 ⟨v, hv, rfl⟩, σV.apply_symm_apply v⟩
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
      change σV (σV.symm u) ∈ R.A
      rw [σV.apply_symm_apply]
      exact hu
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rfl

/-- **[R.15a.3.p2i.r1.h13] Unique regions of the counterterm handbags**: each of the eight
handbags [R.15a.3.c1]–[c4], [c10]–[c13] has a region `A₀` ([R.15a.3.p2j.h126]–[h141],
[R.15a.3.p2m.h22]–[h25]) that every region equals. -/
theorem exists_unique_region_ctHandbag {nf : ℕ} (f : Fin nf) {Γ₀ : CutGraph nf}
    (h₀ : Γ₀ = ctCurrentLeft f ∨ Γ₀ = ctCurrentRight f ∨
      Γ₀ = ctQuarkLeft f ∨ Γ₀ = ctQuarkRight f ∨
      Γ₀ = antiCtCurrentLeft f ∨ Γ₀ = antiCtCurrentRight f ∨
      Γ₀ = antiCtQuarkLeft f ∨ Γ₀ = antiCtQuarkRight f) :
    ∃ A₀ : Finset (Fin Γ₀.g.nV), Γ₀.IsRegion A₀ ∧ ∀ R : Region Γ₀, R.A = A₀ := by
  rcases h₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, isRegion_ctCurrentLeft f, region_A_ctCurrentLeft f⟩
  · exact ⟨_, isRegion_ctCurrentRight f, region_A_ctCurrentRight f⟩
  · exact ⟨_, isRegion_ctQuarkLeft_pair f, region_A_ctQuarkLeft f⟩
  · exact ⟨_, isRegion_ctQuarkRight_pair f, region_A_ctQuarkRight f⟩
  · have hdual := CutGraph.isRegion_dual_fields (ctCurrentLeft f)
    exact ⟨_, (hdual _).mpr (isRegion_ctCurrentLeft f),
      fun R => region_A_ctCurrentLeft f ⟨R.1, (hdual R.1).mp R.2⟩⟩
  · have hdual := CutGraph.isRegion_dual_fields (ctCurrentRight f)
    exact ⟨_, (hdual _).mpr (isRegion_ctCurrentRight f),
      fun R => region_A_ctCurrentRight f ⟨R.1, (hdual R.1).mp R.2⟩⟩
  · have hdual := CutGraph.isRegion_dual_fields (ctQuarkLeft f)
    exact ⟨_, (hdual _).mpr (isRegion_ctQuarkLeft_pair f),
      fun R => region_A_ctQuarkLeft f ⟨R.1, (hdual R.1).mp R.2⟩⟩
  · have hdual := CutGraph.isRegion_dual_fields (ctQuarkRight f)
    exact ⟨_, (hdual _).mpr (isRegion_ctQuarkRight_pair f),
      fun R => region_A_ctQuarkRight f ⟨R.1, (hdual R.1).mp R.2⟩⟩

/-- **[R.15a.3.p2i.r1.h14] Region sums of a handbag and of its labellings**: with the unique
region `A₀` of [R.15a.3.p2i.r1.h13], both region sums [R.15a.3.p2k] are single approximated
expressions, `T_{A₀}Γ₀` and `T_{σV A₀}(Γ₀.relabel σV σH)`. What remains for [R.15a.3.p2i.r1] is
the equality of their dim-reg values. -/
theorem sum_regionTerm_ctHandbag_relabel {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) {Γ₀ : CutGraph th.nf}
    (h₀ : Γ₀ = ctCurrentLeft f ∨ Γ₀ = ctCurrentRight f ∨
      Γ₀ = ctQuarkLeft f ∨ Γ₀ = ctQuarkRight f ∨
      Γ₀ = antiCtCurrentLeft f ∨ Γ₀ = antiCtCurrentRight f ∨
      Γ₀ = antiCtQuarkLeft f ∨ Γ₀ = antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∃ A₀ : Finset (Fin Γ₀.g.nV), Γ₀.IsRegion A₀ ∧
      ∑ R, evalD D (regionTermExpr th ct T Γ₀ i x Q μr R) ε =
        evalD D (Finsupp.linearCombination ℂ (approxTerm A₀) (disExpr th ct T Γ₀ i x Q μr)) ε ∧
      ∑ R, evalD D (regionTermExpr th ct T (Γ₀.relabel σV σH) i x Q μr R) ε =
        evalD D (Finsupp.linearCombination ℂ
          (approxTerm (Γ := Γ₀.relabel σV σH) (A₀.map σV.toEmbedding))
          (disExpr th ct T (Γ₀.relabel σV σH) i x Q μr)) ε := by
  obtain ⟨A₀, hA₀, huniq⟩ := exists_unique_region_ctHandbag f h₀
  let r : Region Γ₀ := ⟨A₀, hA₀⟩
  have hall : ∀ R : Region Γ₀, R = r := fun R => Subtype.ext (huniq R)
  refine ⟨A₀, hA₀, ?_, sum_regionTerm_relabel_of_unique D ct T Γ₀ σV σH hA₀ huniq i x Q μr ε⟩
  rw [sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ r hall, LinearMap.toAddMonoidHom_coe]
  rfl

end CtGraphs

end DISFact
