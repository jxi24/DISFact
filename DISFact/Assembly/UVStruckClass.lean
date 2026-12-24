import DISFact.Assembly.UVStruckCtSide
import DISFact.Assembly.UVStruckGraph
import DISFact.Assembly.VertexClassRegroup
import DISFact.Assembly.OrderOnePdf

/-!
# [R.15a.3.p3.s150]–[R.15a.3.p3.s166] The graphs of the struck class at `k = 2`

A `Keep` graph of the struck class with `gPower = 2` is a labelling of a cut-line `ctQuark` graph `ctStruck`, or of one of
the four virtual cuts of the struck-line self-energy, or has neither a counterterm vertex nor a `uvSub` entry (UV value `0`).
Uses: [R.15a.3.p3] at `k = 2` for `ξ ≠ 1`, and the class sum at `ξ = 1` as a sum over labelling classes.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs DISFact.OrderTwo MeasureTheory Filter Topology Set Asymptotics

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.s150]** The four virtual cuts of the struck-line self-energy, with the loop on side `left` and the flow
reversed for `anti` (labels as for `ctStruck` [P4.h10.a.d11]). -/
def seStruck (f : Fin nf) : Bool → Bool → CutGraph nf
  | true, false => selfEnergyCutLeft f
  | true, true => antiSelfEnergyCutLeft f
  | false, false => selfEnergyCutRight f
  | false, true => antiSelfEnergyCutRight f

/-- **[R.15a.3.p3.s151]** A half-edge at a vertex with a signature [G.7], not a PDF operator, has a field of the signature. -/
theorem field_mem_signature {Γ : CutGraph nf} (hD : Γ.IsDIS) (h : Fin Γ.g.nH) {sig : Multiset (FieldKind nf)}
    (hs : (Γ.g.kind (Γ.g.vtx h)).signature = some sig) : Γ.g.field h ∈ sig := by
  rcases hD.wf.signature _ sig hs with e | ⟨a, e, -⟩
  · rw [← e]
    exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt])
  · exact absurd e (hD.no_pdfOp _ a)

/-- **[R.15a.3.p3.s152]** No graph of the struck class at `k = 2` has a `ctGluon` or `ctGhost` vertex: its two legs could only
be joined to each other, and the graph is connected. -/
theorem no_ctGluon_ctGhost {Γ : CutGraph nf} (hD : Γ.IsDIS) (hs : StruckClass Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1) (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) : False := by
  have hcol : ∀ h, Γ.g.vtx h = v → Γ.g.field h = .gluon ∨ Γ.g.field h = .ghost ∨ Γ.g.field h = .antighost := by
    intro h hh
    rcases hv with hv | hv
    · have := field_mem_signature hD h (sig := {.gluon, .gluon}) (by rw [hh, hv]; rfl)
      simp at this
      exact .inl this
    · have := field_mem_signature hD h (sig := {.ghost, .antighost}) (by rw [hh, hv]; rfl)
      simp at this
      exact .inr this
  have hstay : ∀ h, Γ.g.vtx h = v → Γ.g.vtx (Γ.g.pair h) = v := by
    intro h hh
    by_contra hne
    have hd := hD.wf.dual h
    have h0 := hpow _ hne
    have hcur : ∀ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .current f := by
      intro f hf
      have hm := field_mem_signature hD (Γ.g.pair h) (sig := {.quark f, .antiquark f}) (by rw [hf]; rfl)
      rw [hd] at hm
      rcases hcol h hh with e | e | e <;> simp [e, FieldKind.dual] at hm
    have htar : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by
      intro ht
      obtain ⟨f, hf⟩ := hs _ ht
      rw [Γ.g.pair_invol, hh] at hf
      rcases hv with hv | hv <;> simp [hv] at hf
    have hct := hD.wf.ct_pos (Γ.g.vtx (Γ.g.pair h))
    have hop := hD.no_pdfOp (Γ.g.vtx (Γ.g.pair h))
    generalize Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = K at h0 hcur htar hct hop
    cases K <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have hut : Γ.g.kind u = .target := by
    have : u ∈ Γ.verticesOfKind .target := hu ▸ Finset.mem_singleton_self u
    simpa [CutGraph.verticesOfKind] using this
  have hreach : ∀ w, Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v w → w = v := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨h, h1, h2⟩ := hbc
      exact h2.symm.trans (hstay h (h1.trans ih))
  rw [hreach u (hD.wf.connected v u)] at hut
  rcases hv with hv | hv <;> simp [hv] at hut

/-- **[R.15a.3.p3.s153] The counterterm graphs of the struck class** at `k = 2` are the labellings of the cut-line `ctQuark`
graphs [P4.h10.a.d11] (hypothesis `h1` of [R.15a.3.p3.s126]; no region is assumed). -/
theorem struckClass_ct {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2) (hkeep : Keep Γ) (hs : StruckClass Γ)
    (hct : hasCt (Γ := Γ) = true) : ∃ f left anti, Γ ∈ labellings (ctStruck f left anti) := by
  obtain ⟨hD, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v, hv, hpow⟩ := ctVertex_of_mem_disGraphs_two hΓ hct
  rcases hv with ⟨f, hvc | hvq⟩ | hvg
  · exfalso
    have hf := mem_labellings_of_ctCurrent hD hkeep v f hvc hpow
    rcases hf with h | h | h | h
    · exact (ctCurrent_not_struckClass f).1 ((struckClass_of_mem_labellings h).1 hs)
    · exact (ctCurrent_not_struckClass f).2 ((struckClass_of_mem_labellings h).1 hs)
    · exact (antiCtCurrent_not_struckClass f).1 ((struckClass_of_mem_labellings h).1 hs)
    · exact (antiCtCurrent_not_struckClass f).2 ((struckClass_of_mem_labellings h).1 hs)
  · exact ⟨f, mem_labellings_ctStruck hD hkeep v f hvq hpow⟩
  · exact (no_ctGluon_ctGhost hD hs v hvg hpow).elim

/-- **[R.15a.3.p3.s154a]** Selection in the 12 classes of [R.15a.3.p3.h7w12] with the skeletons generalized (a hypothesis on
the labellings of a concrete skeleton is expensive to unfold): for a DIS graph of the struck class the classes outside the
struck class (`V₁`–`V₄`) and those with a target-leg correction (`G₁`–`G₄`) do not occur. -/
theorem struckClass_select {Γ V₁ V₂ V₃ V₄ G₁ G₂ G₃ G₄ : CutGraph nf} {F : Bool → Bool → CutGraph nf} {k : ℕ}
    (hΓ : Γ ∈ disGraphs nf k) (hs : StruckClass Γ)
    (v : ¬ StruckClass V₁ ∧ ¬ StruckClass V₂ ∧ ¬ StruckClass V₃ ∧ ¬ StruckClass V₄)
    (n : ¬ G₁.NoTargetLegCorrection ∧ ¬ G₂.NoTargetLegCorrection)
    (n' : ¬ G₃.NoTargetLegCorrection ∧ ¬ G₄.NoTargetLegCorrection)
    (h : (Γ ∈ labellings V₁ ∨ Γ ∈ labellings V₂ ∨ Γ ∈ labellings V₃ ∨ Γ ∈ labellings V₄) ∨
      (Γ ∈ labellings G₁ ∨ Γ ∈ labellings G₂ ∨ Γ ∈ labellings G₃ ∨ Γ ∈ labellings G₄ ∨
        Γ ∈ labellings (F true false) ∨ Γ ∈ labellings (F true true) ∨ Γ ∈ labellings (F false false) ∨
        Γ ∈ labellings (F false true))) : ∃ left anti, Γ ∈ labellings (F left anti) := by
  rcases h with (h | h | h | h) | (h | h | h | h | h | h | h | h)
  · exact (v.1 ((struckClass_of_mem_labellings h).1 hs)).elim
  · exact (v.2.1 ((struckClass_of_mem_labellings h).1 hs)).elim
  · exact (v.2.2.1 ((struckClass_of_mem_labellings h).1 hs)).elim
  · exact (v.2.2.2 ((struckClass_of_mem_labellings h).1 hs)).elim
  · exact (not_mem_disGraphs_of_mem_labellings n.1 h k hΓ).elim
  · exact (not_mem_disGraphs_of_mem_labellings n.2 h k hΓ).elim
  · exact (not_mem_disGraphs_of_mem_labellings n'.1 h k hΓ).elim
  · exact (not_mem_disGraphs_of_mem_labellings n'.2 h k hΓ).elim
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

/-- **[R.15a.3.p3.s154] The graphs of the struck class with a `uvSub` entry** and no counterterm vertex are, at `k = 2`, the
labellings of the four virtual cuts [R.15a.3.p3.s150] ([R.15a.3.p3.h7w12]; the vertex graphs have a target leg at a `qqg`
vertex, the target-leg self-energies are not DIS graphs, the real cut has no entry). -/
theorem struckClass_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2) (hkeep : Keep Γ) (hs : StruckClass Γ)
    (hct : hasCt (Γ := Γ) = false) (R : MomentumRouting Γ) (hR : uvSubsOf R ≠ []) :
    ∃ f left anti, Γ ∈ labellings (seStruck f left anti) := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hR
  have h2 : ((List.finRange Γ.g.nV).any fun v => (Γ.g.kind v).ctOrder.isSome) = false := hct
  have hct' : ∀ v, (Γ.g.kind v).ctOrder = none := fun v => by
    simpa using List.any_eq_false.mp h2 v (List.mem_finRange v)
  obtain ⟨f, h⟩ := CtGraphs.GE.entry_classify hΓ hct' hkeep R he (uvKind_cases e.kind)
  exact ⟨f, struckClass_select (F := seStruck f) hΓ hs (vertex_not_struckClass f) (selfEnergyLeft_not_noTargetLeg f)
    (selfEnergyRight_not_noTargetLeg f) h⟩

/-- **[R.15a.3.p3.s155]** Every term of a labelling of a virtual cut is an on-shell insertion [GE.E27b]. -/
theorem onShellInsertion_seStruck {f : Fin nf} {left anti : Bool} {Γ : CutGraph nf}
    (hΓ : Γ ∈ labellings (seStruck f left anti)) (R : MomentumRouting Γ) (k : Kin nf) :
    onShellInsertion (Term.base k R) = true := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  rw [onShellInsertion_unrelabel]
  cases left <;> cases anti
  · exact onShellInsertion_selfEnergyCutRight f _
  · exact onShellInsertion_antiSelfEnergyCutRight f _
  · exact onShellInsertion_selfEnergyCutLeft f _
  · exact onShellInsertion_antiSelfEnergyCutLeft f _

/-- **[R.15a.3.p3.s156] The class sum of [R.15a.3.p3] at `k = 2` and `ξ ≠ 1` is `0`** for every `ε`:
[R.15a.3.p3.s126] without its two hypotheses. -/
theorem sum_struckClass_eq_zero (hξ : th.gaugeParam ≠ 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = 0 := by
  refine sum_struckClass_eq_zero_of_gauge hξ ct T (fun Γ hΓ hc => ?_) (fun Γ hΓ hc R _ => ?_) i x Q μr ε
  · obtain ⟨h, hs⟩ := Finset.mem_filter.mp hΓ
    obtain ⟨hD, hk⟩ := Finset.mem_filter.mp h
    exact struckClass_ct hD hk hs hc
  · obtain ⟨h, hs⟩ := Finset.mem_filter.mp hΓ
    obtain ⟨hD, hk⟩ := Finset.mem_filter.mp h
    by_cases hR : uvSubsOf R = []
    · exact .inl hR
    · obtain ⟨f, left, anti, hm⟩ := struckClass_entry hD hk hs hc R hR
      exact .inr (onShellInsertion_seStruck hm R)

/-- **[R.15a.3.p3.s157] [R.15a.3.p3] at `k = 2` and `ξ ≠ 1`**, with `L = 0`. -/
theorem tendsto_sum_struckClass_of_gauge (hξ : th.gaugeParam ≠ 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) (x μr : ℝ) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
          (fun Γ => StruckClass Γ),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) :=
  ⟨fun _ => 0, ⟨1, one_pos, 0, isBigO_zero _ _⟩, Eventually.of_forall fun Q =>
    tendsto_const_nhds.congr fun ε => (sum_struckClass_eq_zero hξ ct T i x Q μr ε).symm⟩

end DISFact.CtStruck
