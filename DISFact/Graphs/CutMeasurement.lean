import DISFact.Graphs.CutGraph

/-!
# Cut incidence and measured sums (SF03)

Labels are retained in the sum. The cut predicate is independent of any weight
and does not use the assigned side of an excluded vertex.
-/

namespace DISFact.CutMeasurement

variable {V W : Type*} {nf : ℕ}

/-- **[G.18]** An edge crosses between two observed vertices on opposite sides. -/
def crosses (observe : V → Prop) (side : V → Bool) (u v : V) : Prop :=
  observe u ∧ observe v ∧ side u ≠ side v

/-- **[G.18]** Transport incidence through any vertex map preserving the two tests. -/
theorem crosses_map (p : V → Prop) (q : W → Prop) (s : V → Bool) (t : W → Bool)
    (e : V → W) (hp : ∀ i, q (e i) ↔ p i) (hs : ∀ i, t (e i) = s i) (u v : V) :
    crosses q t (e u) (e v) ↔ crosses p s u v := by
  simp only [crosses, hp, hs]

variable (Γ : CutGraph nf)

/-- **[G.18]** DIS excludes the target at either endpoint. -/
def physicalCrossing (h : Fin Γ.g.nH) : Prop :=
  crosses (fun v => Γ.g.kind v ≠ .target) Γ.side (Γ.g.vtx h) (Γ.g.vtx (Γ.g.pair h))

/-- **[G.18]** The specialized crossing agrees on every half-edge. -/
theorem crossing_iff (h : Fin Γ.g.nH) : physicalCrossing Γ h ↔ Γ.IsCut h := Iff.rfl

/-- **[G.21a]** An observed Wilson propagator also needs the eikonal field test. -/
theorem wilson_iff (h : Fin Γ.g.nH) :
    physicalCrossing Γ h ∧ Γ.g.field h = .eikonal ↔ Γ.IsCutEikonal h := Iff.rfl

/-- **[G.20]** The current pair, including current counterterms, is process data. -/
def currents : Prop :=
  ∃ f f' : Fin nf, ∃ v w : Fin Γ.g.nV, v ≠ w ∧ (Γ.g.kind v).photonFlavor = some f ∧
    (Γ.g.kind w).photonFlavor = some f' ∧ Γ.side v = true ∧ Γ.side w = false ∧
    ∀ u f'', (Γ.g.kind u).photonFlavor = some f'' → u = v ∨ u = w

/-- **[G.20]** DIS selection with an explicit current test and observed cut species. -/
def selected (currentTest : Prop) : Prop :=
  Γ.g.WellFormed ∧ (Γ.verticesOfKind .target).card = 1 ∧ currentTest ∧
  (∀ v, Γ.g.kind v ≠ .eikonalG) ∧ (∀ v a, Γ.g.kind v ≠ .pdfOp a) ∧
  (∀ h, physicalCrossing Γ h → CutGraph.cutSpeciesOK false (Γ.g.field h)) ∧
  (∀ v, Γ.g.kind v = .target → Γ.side v = true) ∧
  (∀ v, Γ.g.kind v = .target → ∀ s : Bool,
    ∃ h, Γ.g.vtx h = v ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = s) ∧
  (∀ v, Γ.g.kind v ≠ .target → ∃ w f, (Γ.g.kind w).photonFlavor = some f ∧
    Relation.ReflTransGen (fun a b => Γ.g.kind a ≠ .target ∧ Γ.g.kind b ≠ .target ∧
      ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v w) ∧ Γ.NoTargetLegCorrection

/-- **[G.20]** Both directions preserve Q-TLEG and the target side convention. -/
theorem selected_iff : selected Γ (currents Γ) ↔ Γ.IsDIS := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨⟨a,b,c,d,e,f,g,h,i⟩,j⟩
  · intro h
    exact ⟨h.wf, h.one_target, h.currents, h.no_eikonal, h.no_pdfOp, h.cut_ok,
      h.target_side, h.target_cut, h.photon_reach, h.no_target_leg⟩

open scoped Classical

/-- **[G.25]** Filtering a finite labelled sample by the specialized predicate. -/
theorem filter_dis (k : ℕ) (sample : Finset (CutGraph nf))
    (cover : ∀ g ∈ disGraphs nf k, g ∈ sample) :
    (sample.filter (fun g => selected g (currents g) ∧ g.g.gPower = k)) =
      disGraphs nf k := by
  classical
  ext g
  rw [Finset.mem_filter, selected_iff]
  have hm : g ∈ disGraphs nf k ↔ g.IsDIS ∧ g.g.gPower = k := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => hm.mpr h.2, fun h => ⟨cover g h, hm.mp h⟩⟩

/-- **[G.25]** Agreement for every measurement, retaining labelled amplitudes. -/
theorem measured_dis (k : ℕ) (sample : Finset (CutGraph nf))
    (cover : ∀ g ∈ disGraphs nf k, g ∈ sample) (weight value : CutGraph nf → ℂ) :
    (∑ g ∈ (sample.filter
      (fun g => selected g (currents g) ∧ g.g.gPower = k)),
      weight g * value g) = ∑ g ∈ disGraphs nf k, weight g * value g := by
  rw [filter_dis k sample cover]

/-- **[G.25]** A relabelling preserves a measured sum if it transports both factors. -/
theorem measured_relabel (s : Finset V) (t : Finset W) (e : V ≃ W)
    (mem : ∀ v, v ∈ s ↔ e v ∈ t) (w a : V → ℂ) (w' a' : W → ℂ)
    (hw : ∀ v ∈ s, w v = w' (e v)) (ha : ∀ v ∈ s, a v = a' (e v)) :
    ∑ v ∈ s, w v * a v = ∑ v ∈ t, w' v * a' v :=
  Finset.sum_equiv e mem fun v hv => congrArg₂ (· * ·) (hw v hv) (ha v hv)

/-- **[G.25]** Opposite contributions need not cancel for a distinguishing weight. -/
theorem distinguishing_weight :
    (1 : ℂ) * 1 + 1 * (-1) = 0 ∧ (1 : ℂ) * 1 + 2 * (-1) ≠ 0 := by norm_num

/-- **[G.20]** A physical DIS cut cannot be a Wilson cut. -/
theorem dis_cut_not_wilson (hΓ : Γ.IsDIS) (h : Fin Γ.g.nH)
    (cut : physicalCrossing Γ h) : Γ.g.field h ≠ .eikonal := by
  intro he
  have ok := hΓ.cut_ok h cut
  rw [he] at ok
  exact Bool.false_ne_true ok

/-- **[G.21]** A PDF eikonal slot reaches an observed Wilson crossing. -/
theorem pdf_wilson_crossing {a : Parton nf} (hΓ : Γ.IsPDF a) (h : Fin Γ.g.nH)
    (he : Γ.g.field h = .eikonal) :
    ∃ stop, physicalCrossing Γ stop ∧ Γ.g.field stop = .eikonal := by
  obtain ⟨_, _, stop, _, _, _, _, _, hc⟩ := hΓ.wilson_paths h he
  exact ⟨stop, hc⟩

end DISFact.CutMeasurement
