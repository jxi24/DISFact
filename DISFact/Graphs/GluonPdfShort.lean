import DISFact.Graphs.GluonPdfMixed
import DISFact.Graphs.GluonPdfLookups

/-! # [G.38] Short target lists in the bare gluon PDF -/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** For fewer than three legs the only discrepancy possible
after left-first ordering is reversal of a same-side pair. -/
theorem short_target_order (t : Term Γ) (u : Term (Γ.relabel v e))
    (w : Fin Γ.g.nV) (h : (hList Γ w).length < 3) :
    targetFactorEdges u (v w) = (targetFactorEdges t w).map e ∨
    ∃ a b, hList Γ w = [a,b] ∧ hList (Γ.relabel v e) (v w) = [e b,e a] ∧
      Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b)) ∧
      targetFactorEdges t w = [a,b] ∧ targetFactorEdges u (v w) = [e b,e a] := by
  have hp := hList_relabel_perm Γ v e w
  cases hl : hList Γ w with
  | nil =>
    rw [hl] at hp
    have ht := List.perm_nil.mp hp
    left
    simp [targetFactorEdges,ht,hl]
    rfl
  | cons a xs =>
    cases xs with
    | nil =>
      erw [hl,List.map_cons,List.map_nil] at hp
      have ht := List.perm_singleton.mp hp
      left
      have singleton {Δ : CutGraph nf} (s : Term Δ) (z : Fin Δ.g.nV) (i : Fin Δ.g.nH)
          (hz : hList Δ z = [i]) : targetFactorEdges s z = [i] := by
        unfold targetFactorEdges
        rw [hz]
        cases hi : Δ.side (Δ.g.vtx (Δ.g.pair i)) <;> simp [hi]
      erw [singleton t _ _ hl,singleton u _ _ ht]
      rfl
    | cons b ys =>
      cases ys with
      | cons c zs => simp [hl] at h; omega
      | nil =>
        erw [hl,List.map_cons,List.map_cons,List.map_nil] at hp
        have desc {Δ : CutGraph nf} (s : Term Δ) (z : Fin Δ.g.nV) (i j : Fin Δ.g.nH)
            (hz : hList Δ z = [i,j]) :
            targetFactorEdges s z =
              if Δ.side (Δ.g.vtx (Δ.g.pair i)) = false ∧ Δ.side (Δ.g.vtx (Δ.g.pair j)) = true
              then [j,i] else [i,j] := by
          unfold targetFactorEdges
          rw [hz]
          cases hi : Δ.side (Δ.g.vtx (Δ.g.pair i)) <;> cases hj : Δ.side (Δ.g.vtx (Δ.g.pair j)) <;> simp [hi,hj]
        have side (i : Fin Γ.g.nH) :
            (Γ.relabel v e).side ((Γ.relabel v e).g.vtx ((Γ.relabel v e).g.pair (e i))) =
            Γ.side (Γ.g.vtx (Γ.g.pair i)) := by
          erw [relabel_pair,relabel_vtx,relabel_side]
        rcases List.perm_pair.mp hp with ht|ht
        · left
          erw [desc t w a b hl,desc u _ _ _ ht,side,side]
          split <;> rfl
        · erw [desc t w a b hl,desc u _ _ _ ht,side,side]
          by_cases eq : Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b))
          · right
            refine ⟨a,b,rfl,ht,eq,?_⟩
            rw [eq]
            cases Γ.side (Γ.g.vtx (Γ.g.pair b)) <;> simp <;> rfl
          · left
            cases ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) <;>
              cases hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) <;> simp_all <;> rfl

/-- **[G.38]** Short lists require an additional amplitude identity
only when the raw order of two unlike same-side slots is reversed. -/
theorem short_target_transport (t : Term Γ) (u : Term (Γ.relabel v e))
    (w : Fin Γ.g.nV) (h : (hList Γ w).length < 3)
    (hc : LegChainsComplete (Γ := Γ) w)
    (σ : Assign Γ) (τ : Assign (Γ.relabel v e)) (L : FullLoop Γ)
    (map : ∀ xs, targetFactorOn u τ L (xs.map e) = targetFactorOn t σ L xs)
    (extra : ∀ a b, hList Γ w = [a,b] → hList (Γ.relabel v e) (v w) = [e b,e a] →
      Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b)) →
      Γ.g.field a ≠ Γ.g.field b →
      targetFactorOn t σ L [b,a] = targetFactorOn t σ L [a,b]) :
    targetFactor u τ L (v w) = targetFactor t σ L w := by
  have len := (hList_relabel_perm Γ v e w).length_eq
  erw [List.length_map] at len
  rcases short_target_order v e t u w h with he|⟨a,b,ab,ba,side,ht,hu⟩
  · unfold targetFactor
    erw [fermionOrderSign_relabel v e t u w he,he]
    erw [map]
  by_cases eq : Γ.g.field a = Γ.g.field b
  · have key : targetLegOrderKey (Γ := Γ) a = targetLegOrderKey (Γ := Γ) b := by
      unfold targetLegOrderKey
      rw [eq,side]
    have swap := signedTargetFactorOn_swap t σ L hc [] [] a b (by rw [ab]; exact .refl _) key
    have image : targetFactorEdges u (v w) = [b,a].map e := hu
    unfold targetFactor fermionOrderSign
    rw [image,ht]
    erw [map,chainCrossings_perm _ (legChains_relabel_perm v e w)]
    exact (congrArg (fun n => (-1 : ℂ) ^ n * targetFactorOn t σ L [b,a])
      (chainCrossings_map e e.injective [b,a] (legChains w))).trans swap
  · erw [targetFactor_eq_on_of_length u τ L (v w) (len.trans_le (by omega)),
        targetFactor_eq_on_of_length t σ L _ (by omega),hu,ht]
    exact (map [b,a]).trans (extra a b ab ba side eq)

/-- **[G.38]** The ordering walk preserves the species of its initial port. -/
private theorem end_field (n : ℕ) (i : Fin Γ.g.nH) :
    Γ.g.field (signEnd (Γ := Γ) n i) = Γ.g.field i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [signEnd]
    cases hn : signNext (Γ := Γ) i with
    | none => rfl
    | some j =>
      have mem := List.mem_filter.mp (mem_of_uniqElem hn)
      have step := mem.2
      simp only [signStep,Bool.and_eq_true,decide_eq_true_eq] at step
      exact (ih j).trans step.2

/-- **[G.38]** A non-gluon target leg in the staged vertex scope must
be an endpoint of an open quark line. -/
private theorem target_species (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    {i : Fin Γ.g.nH} (ht : Γ.g.kind (Γ.g.vtx i) = .target) (ng : Γ.g.field i ≠ .gluon) :
    ∃ f, Γ.g.field i = .quark f ∨ Γ.g.field i = .antiquark f := by
  have ne : Γ.g.field i ≠ .eikonal := fun h => gluon_eikonal_not_target pdf i h ht
  have np := pdf.wf.no_target_selfloop i ht
  by_cases hq : ∃ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) = .qqg f
  · obtain ⟨f,hf⟩ := hq
    have mem := GluonCycles.incident (Γ := Γ) (i := Γ.g.pair i) rfl
    rw [GluonCycles.slots pdf.wf hf,pdf.wf.dual] at mem
    exact ⟨f,by cases h : Γ.g.field i <;> simp [h,FieldKind.dual] at mem ng ⊢ <;> tauto⟩
  · have mem := GluonCycles.nonQuarkFields pdf hk _ np (not_exists.mp hq)
    rw [pdf.wf.dual] at mem
    cases h : Γ.g.field i <;> simp [h,FieldKind.dual] at mem ng ne

/-- **[G.38]** Two unlike legs in the supported vertex scope are a
quark and an antiquark of the same flavour, in either order. -/
theorem unlike_target_pair (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    {w : Fin Γ.g.nV} (hw : Γ.g.kind w = .target) (hc : LegChainsComplete (Γ := Γ) w)
    {a b : Fin Γ.g.nH} (ab : hList Γ w = [a,b]) (ne : Γ.g.field a ≠ Γ.g.field b) :
    ∃ f, (Γ.g.field a = .quark f ∧ Γ.g.field b = .antiquark f) ∨
      (Γ.g.field b = .quark f ∧ Γ.g.field a = .antiquark f) := by
  obtain ⟨i,hi,ng⟩ : ∃ i ∈ hList Γ w, Γ.g.field i ≠ .gluon := by
    by_cases ha : Γ.g.field a = .gluon
    · exact ⟨b,by simp [ab],fun hb => ne (ha.trans hb.symm)⟩
    · exact ⟨a,by simp [ab],ha⟩
  have vi : Γ.g.vtx i = w := by simpa [hList] using hi
  obtain ⟨f,hf⟩ := target_species pdf hk (i := i) (vi.symm ▸ hw) ng
  obtain ⟨c,hm⟩ : ∃ c, c ∈ legChains (Γ := Γ) w := by
    rcases hf with h|h
    · obtain ⟨c,m,_⟩ := hc.start i f vi h
      exact ⟨c,m⟩
    · obtain ⟨c,m,_⟩ := hc.ret i f vi h
      exact ⟨c,m⟩
  obtain ⟨⟨_,g,hg⟩,he,_⟩ := mem_legChains.mp hm
  have anti : Γ.g.field c.2 = .antiquark g := by rw [he,pdf.wf.dual,end_field,hg]; rfl
  have legs := mem_hList_of_mem_legChains hm
  simp only [ab,List.mem_cons,List.not_mem_nil,or_false] at legs
  refine ⟨g,?_⟩
  rcases legs with ⟨ha|ha,hb|hb⟩ <;> rw [ha] at hg <;> rw [hb] at anti <;> grind

end DISFact.GE
