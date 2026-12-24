import DISFact.Assembly.RouteClass

/-!
# [R.15a.3.p2.v87] The class form of V6 on `vertexRightQ`

Mirror of [R.15a.3.p2.v84]: `{0, 3}` is a region of `vertexRightQ a f`, so every canonical routing
has `q` off it, and the class needs V9 at one routing for each of the four cases (shell centre
`κ ∈ {0, -1}`, orientation `±1`).
-/

namespace DISFact

open Filter Topology CtGraphs DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.p2.v85] `{0, 3}` (target and the gluon vertex `3`) is a region of `vertexRight`**
([RG.5]). -/
theorem vertexRight_isRegion_pair (f : Fin nf) :
    (vertexRight f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  have hT : (vertexRight f).attachments ({0, 3} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexRight f).attachments ({0, 3} : Finset (Fin 5)) false = {3, 4} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexRight f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 1, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩) ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh
      cases s
      · simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl <;> trivial
      · simp only [hT, Finset.mem_singleton] at hh; subst hh; trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s
      · simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hh hh'
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
          first | rfl | (simp [CutGraph.isQuarkLike] at hq; done) |
            (simp [CutGraph.isQuarkLike] at hq')
      · simp only [hT, Finset.mem_singleton] at hh hh'; rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s
      · simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl <;> simp [CutGraph.IsCut, CutGraph.isQuarkLike]
      · simp only [hT, Finset.mem_singleton] at hh; subst hh; simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p2.v85]** Both flavours (route (Q)): `{0, 3}` is a region of `vertexRightQ a f`
(the dual case by [R.15a.3.p2m] `CutGraph.isRegion_dual_fields`). -/
theorem vertexRightQ_isRegion_pair (a : Bool) (f : Fin nf) :
    (vertexRightQ a f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  cases a
  · exact vertexRight_isRegion_pair f
  · exact (CutGraph.isRegion_dual_fields (vertexRight f) _).2 (vertexRight_isRegion_pair f)

/-- **[R.15a.3.p2.v86]** The `q` search on a relabelled `vertexRightQ a f` reaches both currents. -/
theorem vertexRightQ_seenQ {nf : ℕ} (a : Bool) (f : Fin nf)
    (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH))
    (v : Fin (vertexRightQ a f).g.nV) (hv : GE.qSource (vertexRightQ a f) v ≠ 0) :
    SeenQ (vertexRightQ a f) σV σH 5 v := by
  have hn : ∀ v : Fin 5, v ∉ ({0, 3} : Finset (Fin 5)) → v ∉ (vertexRightQ a f).regionUnion :=
    fun v hv h => hv (vertexRightQ_regionUnion_subset a f h)
  have n1 := hn 1 (by decide)
  have n2 := hn 2 (by decide)
  have n4 := hn 4 (by decide)
  have up : ∀ n w, SeenQ (vertexRightQ a f) σV σH n w → SeenQ (vertexRightQ a f) σV σH (n + 1) w :=
    fun n w h => Canon.bfsFrom_succ h
  have key : SeenQ (vertexRightQ a f) σV σH 5 (1 : Fin 5) ∧
      SeenQ (vertexRightQ a f) σV σH 5 (2 : Fin 5) := by
    obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := vertexRightQ a f) (σV := σV) (σH := σH)
      (u := (1 : Fin 5)) rfl
    have h0 : SeenQ (vertexRightQ a f) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first
        | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h4 : SeenQ (vertexRightQ a f) σV σH 1 (4 : Fin 5) :=
        SeenQ.step (Γ := vertexRightQ a f) (n := 0) (8 : Fin 12) n4 n1 h0
      have h2 : SeenQ (vertexRightQ a f) σV σH 2 (2 : Fin 5) :=
        SeenQ.step (Γ := vertexRightQ a f) (n := 1) (11 : Fin 12) n2 n4 h4
      exact ⟨up _ _ (up _ _ (up _ _ (up _ _ (up _ _ h0)))), up _ _ (up _ _ (up _ _ h2))⟩
    · have h4 : SeenQ (vertexRightQ a f) σV σH 1 (4 : Fin 5) :=
        SeenQ.step (Γ := vertexRightQ a f) (n := 0) (7 : Fin 12) n4 n2 h0
      have h1 : SeenQ (vertexRightQ a f) σV σH 2 (1 : Fin 5) :=
        SeenQ.step (Γ := vertexRightQ a f) (n := 1) (5 : Fin 12) n1 n4 h4
      exact ⟨up _ _ (up _ _ (up _ _ h1)), up _ _ (up _ _ (up _ _ (up _ _ (up _ _ h0))))⟩
  have hv' : v = (1 : Fin 5) ∨ v = (2 : Fin 5) := by
    fin_cases v <;> first
      | exact Or.inl rfl | exact Or.inr rfl
      | exact absurd hv (by simp [GE.qSource, VertexKind.photonFlavor])
  rcases hv' with rfl | rfl
  · exact key.1
  · exact key.2

/-- **[R.15a.3.p2.v87] V6 on `vertexRightQ a f`, class form up to `o(1)`:** if for each orientation
`s = ±1` of the UV loop V9 gives the asymptotic form `G` at one routing with the shell centre `κ = −1`
(gluon chord) and `q` off the target and vertex `3`, every labelling has the asymptotic form `G`.
Old → new (V9.0): the hypothesis for both centres `κ ∈ {0, −1}` → for `κ = −1` only, as `κ = 0` does
not occur ([R.15a.3.p2.v90]). -/
theorem vertexRightQ_labellings_tendsto (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (G : ℂ → ℂ)
    (hV9 : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∃ (R : GE.MomentumRouting (vertexRightQ a f)) (o u : Fin (vertexRightQ a f).g.loops),
        GE.Centre (vertexRightQFrame a f) R (-1) o u ∧ R.loopCoeff (3 : Fin 12) u = s ∧
        R.QAvoids {0, 3} ∧ Tendsto (fun ε =>
          remainderUVValueDAt D th ct T (vertexRightQ a f) i x Q μr R ε - G ε) (𝓝[≠] 0) (𝓝 0)) :
    ∀ Γ ∈ labellings (vertexRightQ a f),
      Tendsto (fun ε => remainderUVValueD D th ct T Γ i x Q μr ε - G ε) (𝓝[≠] 0) (𝓝 0) := by
  have hI := vertexRightQ_isDIS a f
  have hW := GE.Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase
  have hV : 0 < (vertexRightQ a f).g.nV := Nat.succ_pos 4
  have hq : ∑ v, GE.qSource (vertexRightQ a f) v = 0 := by
    refine (Fin.sum_univ_five _).trans ?_
    simp [GE.qSource, VertexKind.photonFlavor]
  have hU : ∀ v : Fin 5, v ∈ (vertexRightQ a f).regionUnion ↔ v ∈ ({0, 3} : Finset (Fin 5)) := by
    intro v
    constructor
    · exact fun h => GE.vertexRightQ_regionUnion_subset a f h
    · rw [CutGraph.mem_regionUnion]
      intro hv
      exact ⟨⟨{0, 3}, vertexRightQ_isRegion_pair a f⟩, hv⟩
  refine remainderUVValueD_labellings_tendsto_one D th ct T hI.1.wf hV hq hW i x Q μr
    (vertexRightQ_remainderUVValueDAt_unrelabel D th ct T a f · · i x Q μr ·) G ?_
  intro σV σH R' hR'
  have hS := vertexRightQ_seenQ a f σV σH
  obtain ⟨hcan, hQ⟩ := GE.canonical_of_routing_relabel hI.1.wf hV hq hW hS hR'
  obtain ⟨o, u, hC⟩ := vertexRightQ_centre_neg_one a f hcan
  obtain ⟨R, o₁, u₁, hC₁, hs, hQ₁, hlim⟩ := hV9 _ hC.tu
  rw [vertexRightQ_remainderUVValueDAt_eq D th ct T a f hC₁ hC hs.symm hQ₁
    (fun h hh => hQ h ((hU _).mpr hh)) i x Q μr]
  exact hlim

end DISFact
