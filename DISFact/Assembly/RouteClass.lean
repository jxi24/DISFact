import DISFact.Assembly.RouteAvoid
import DISFact.Assembly.RouteClassLimit
import DISFact.Assembly.RouteGluonChord

/-!
# [R.15a.3.p2.v84] The class form of V6 on the vertex skeletons

The routing [GE.7] of every labelling of a vertex skeleton is the canonical one with `q` off the
collinear lines, so the gluon is the chord of the UV loop: one shell centre ([R.15a.3.p2.v90]) and one
of two orientations of the UV loop. By the exact routing change [R.15a.3.p2.v80] the class needs V9 at
one routing for each orientation.
-/

namespace DISFact

open Filter Topology CtGraphs DISFact.GE

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v84a]** The union of the collinear subgraphs [RG.D8] transports. -/
theorem mem_regionUnion_relabel (w : Fin Γ.g.nV) :
    σV w ∈ (Γ.relabel σV σH).regionUnion ↔ w ∈ Γ.regionUnion := by
  refine (CutGraph.mem_regionUnion (Γ := Γ.relabel σV σH) (σV w)).trans
    (Iff.trans ?_ (CutGraph.mem_regionUnion w).symm)
  let e := (CutGraph.relabelIso Γ σV σH).regionIso
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨R, rfl⟩ := e.surjective R
    exact ⟨R, (Finset.mem_map' σV.toEmbedding).mp hR⟩
  · rintro ⟨R, hR⟩
    exact ⟨e R, (Finset.mem_map' σV.toEmbedding).mpr hR⟩

/-- **[R.15a.3.p2.v84b]** The `q` search off the collinear subgraphs of a relabelled graph, at an old
vertex. -/
def SeenQ (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (n : ℕ)
    (w : Fin Γ.g.nV) : Prop :=
  Canon.bfsFrom (Γ.relabel σV σH) (fun h =>
    decide ((Γ.relabel σV σH).g.vtx h ∉ (Γ.relabel σV σH).regionUnion) &&
      decide ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair h) ∉
        (Γ.relabel σV σH).regionUnion)) (Canon.rootInit (Γ.relabel σV σH)) n (σV w) ≠ none

/-- **[R.15a.3.p2.v84b]** One more sweep of the `q` search. -/
theorem SeenQ.step {n : ℕ} (h : Fin Γ.g.nH) (h1 : Γ.g.vtx h ∉ Γ.regionUnion)
    (h2 : Γ.g.vtx (Γ.g.pair h) ∉ Γ.regionUnion)
    (hp : SeenQ Γ σV σH n (Γ.g.vtx (Γ.g.pair h))) : SeenQ Γ σV σH (n + 1) (Γ.g.vtx h) := by
  have e1 : (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := relabel_vtx Γ σV σH h
  have e2 : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) =
      σV (Γ.g.vtx (Γ.g.pair h)) := by rw [relabel_pair, relabel_vtx]
  have k1 : (Γ.relabel σV σH).g.vtx (σH h) ∉ (Γ.relabel σV σH).regionUnion := fun hh =>
    h1 ((mem_regionUnion_relabel (σH := σH) _).mp ((congrArg (fun v =>
      v ∈ (Γ.relabel σV σH).regionUnion) e1).mp hh))
  have k2 : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) ∉
      (Γ.relabel σV σH).regionUnion := fun hh =>
    h2 ((mem_regionUnion_relabel (σH := σH) _).mp ((congrArg (fun v =>
      v ∈ (Γ.relabel σV σH).regionUnion) e2).mp hh))
  have h3 := Canon.bfsFrom_step (Γ := Γ.relabel σV σH) (allowed := fun h =>
    decide ((Γ.relabel σV σH).g.vtx h ∉ (Γ.relabel σV σH).regionUnion) &&
      decide ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair h) ∉
        (Γ.relabel σV σH).regionUnion)) (init := Canon.rootInit (Γ.relabel σV σH)) (n := n) (σH h)
    ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true k1, decide_eq_true k2⟩)
    (by rw [e2]; exact hp)
  rw [e1] at h3
  exact h3

/-- **[R.15a.3.p2.v84c] The routing [GE.7] of a relabelled graph is the canonical one off the
collinear subgraphs**, if the `q` search reaches the `q` sources; its `q` is off them. -/
theorem canonical_of_routing_relabel (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV)
    (hq : ∑ v, qSource Γ v = 0) (hW : Canon.hasCutWilson Γ = false)
    (hS : ∀ w, qSource Γ w ≠ 0 → SeenQ Γ σV σH Γ.g.nV w)
    {R' : MomentumRouting (Γ.relabel σV σH)} (hR : routing (Γ.relabel σV σH) = some R') :
    canonicalRoutingAvoiding (Γ.relabel σV σH) (Γ.relabel σV σH).regionUnion = some R' ∧
      R'.unrelabel.QAvoids Γ.regionUnion := by
  have hwf' := CutGraph.wellFormed_relabel hwf σV σH
  have hW' : Canon.hasCutWilson (Γ.relabel σV σH) = false := by
    unfold Canon.hasCutWilson at hW ⊢
    rw [List.any_eq_false] at hW ⊢
    intro x _
    obtain ⟨h, rfl⟩ := σH.surjective x
    rw [Canon.cutWilson_relabel]
    exact hW h (List.mem_finRange h)
  have hq' : ∑ v, qSource (Γ.relabel σV σH) v = 0 := by
    rw [← hq]
    exact Fintype.sum_equiv σV.symm _ _ fun v => rfl
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ.relabel σV σH) hV
  have hlen := Canon.chords_length hwf' hV r (Canon.up_isTree hwf' r hr)
  have hc : Canon.Checks (Γ.relabel σV σH).regionUnion hlen := by
    refine Canon.checks_avoiding hwf' hV hq' _ (fun v hv => ?_) hlen
    obtain ⟨w, rfl⟩ := σV.surjective v
    refine hS w fun h => hv ?_
    rw [← h]
    change qSource Γ (σV.symm (σV w)) = _
    rw [σV.symm_apply_apply]
  have hcan : ∃ R, canonicalRoutingAvoiding (Γ.relabel σV σH) (Γ.relabel σV σH).regionUnion =
      some R := by
    unfold canonicalRoutingAvoiding
    rw [dite_eq_left hlen, dite_eq_left hc]
    exact ⟨_, rfl⟩
  obtain ⟨R, hR1⟩ := hcan
  have hRR : R = R' := by
    unfold routing at hR
    rw [hW', hR1] at hR
    simpa using hR
  subst hRR
  refine ⟨hR1, fun h hh => ?_⟩
  refine canonicalRoutingAvoiding_qAvoids _ _ R hR1 (σH h) ?_
  exact (congrArg (fun v => v ∈ (Γ.relabel σV σH).regionUnion) (relabel_vtx Γ σV σH h)).mpr
    ((mem_regionUnion_relabel (σH := σH) _).mpr hh)

end GE

/-- **[R.15a.3.p2.v84d]** The `q` search on a relabelled `vertexLeftQ a f` reaches both currents. -/
theorem vertexLeftQ_seenQ {nf : ℕ} (a : Bool) (f : Fin nf)
    (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH))
    (v : Fin (vertexLeftQ a f).g.nV) (hv : GE.qSource (vertexLeftQ a f) v ≠ 0) :
    SeenQ (vertexLeftQ a f) σV σH 5 v := by
  have hn : ∀ v : Fin 5, v ∉ ({0, 3} : Finset (Fin 5)) → v ∉ (vertexLeftQ a f).regionUnion :=
    fun v hv h => hv (vertexLeftQ_regionUnion_subset a f h)
  have n1 := hn 1 (by decide)
  have n2 := hn 2 (by decide)
  have n4 := hn 4 (by decide)
  have up : ∀ n w, SeenQ (vertexLeftQ a f) σV σH n w → SeenQ (vertexLeftQ a f) σV σH (n + 1) w :=
    fun n w h => Canon.bfsFrom_succ h
  have key : SeenQ (vertexLeftQ a f) σV σH 5 (1 : Fin 5) ∧
      SeenQ (vertexLeftQ a f) σV σH 5 (2 : Fin 5) := by
    obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := vertexLeftQ a f) (σV := σV) (σH := σH)
      (u := (1 : Fin 5)) rfl
    have h0 : SeenQ (vertexLeftQ a f) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first
        | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h4 : SeenQ (vertexLeftQ a f) σV σH 1 (4 : Fin 5) :=
        SeenQ.step (Γ := vertexLeftQ a f) (n := 0) (8 : Fin 12) n4 n1 h0
      have h2 : SeenQ (vertexLeftQ a f) σV σH 2 (2 : Fin 5) :=
        SeenQ.step (Γ := vertexLeftQ a f) (n := 1) (11 : Fin 12) n2 n4 h4
      exact ⟨up _ _ (up _ _ (up _ _ (up _ _ (up _ _ h0)))), up _ _ (up _ _ (up _ _ h2))⟩
    · have h4 : SeenQ (vertexLeftQ a f) σV σH 1 (4 : Fin 5) :=
        SeenQ.step (Γ := vertexLeftQ a f) (n := 0) (7 : Fin 12) n4 n2 h0
      have h1 : SeenQ (vertexLeftQ a f) σV σH 2 (1 : Fin 5) :=
        SeenQ.step (Γ := vertexLeftQ a f) (n := 1) (5 : Fin 12) n1 n4 h4
      exact ⟨up _ _ (up _ _ (up _ _ h1)), up _ _ (up _ _ (up _ _ (up _ _ (up _ _ h0))))⟩
  have hv' : v = (1 : Fin 5) ∨ v = (2 : Fin 5) := by
    fin_cases v <;> first
      | exact Or.inl rfl | exact Or.inr rfl
      | exact absurd hv (by simp [GE.qSource, VertexKind.photonFlavor])
  rcases hv' with rfl | rfl
  · exact key.1
  · exact key.2

/-- **[R.15a.3.p2.v84] V6 on `vertexLeftQ a f`, class form up to `o(1)`:** if for each orientation
`s = ±1` of the UV loop V9 gives the asymptotic form `G` at one routing with the shell centre `κ = 1`
(gluon chord) and `q` off the target and vertex `3`, every labelling has the asymptotic form `G`.
Old → new (V9.0): the hypothesis for both centres `κ ∈ {0, 1}` → for `κ = 1` only, as `κ = 0` does not
occur ([R.15a.3.p2.v90]). -/
theorem vertexLeftQ_labellings_tendsto (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (G : ℂ → ℂ)
    (hV9 : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∃ (R : GE.MomentumRouting (vertexLeftQ a f)) (o u : Fin (vertexLeftQ a f).g.loops),
        GE.Centre (vertexLeftQFrame a f) R 1 o u ∧ R.loopCoeff (2 : Fin 12) u = s ∧
        R.QAvoids {0, 3} ∧ Tendsto (fun ε =>
          remainderUVValueDAt D th ct T (vertexLeftQ a f) i x Q μr R ε - G ε) (𝓝[≠] 0) (𝓝 0)) :
    ∀ Γ ∈ labellings (vertexLeftQ a f),
      Tendsto (fun ε => remainderUVValueD D th ct T Γ i x Q μr ε - G ε) (𝓝[≠] 0) (𝓝 0) := by
  have hI := vertexLeftQ_isDIS a f
  have hW := GE.Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase
  have hV : 0 < (vertexLeftQ a f).g.nV := Nat.succ_pos 4
  have hq : ∑ v, GE.qSource (vertexLeftQ a f) v = 0 := by
    refine (Fin.sum_univ_five _).trans ?_
    simp [GE.qSource, VertexKind.photonFlavor]
  have hU : ∀ v : Fin 5, v ∈ (vertexLeftQ a f).regionUnion ↔ v ∈ ({0, 3} : Finset (Fin 5)) := by
    intro v
    rw [CutGraph.mem_regionUnion]
    constructor
    · rintro ⟨R, hR⟩
      rcases (vertexLeftQ_regions a f).2 R with rfl | rfl
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hR))
      · exact hR
    · intro hv
      exact ⟨vertexLeftQR₁ a f, hv⟩
  refine remainderUVValueD_labellings_tendsto_one D th ct T hI.1.wf hV hq hW i x Q μr
    (vertexLeftQ_remainderUVValueDAt_unrelabel D th ct T a f · · i x Q μr ·) G ?_
  intro σV σH R' hR'
  have hS := vertexLeftQ_seenQ a f σV σH
  obtain ⟨hcan, hQ⟩ := GE.canonical_of_routing_relabel hI.1.wf hV hq hW hS hR'
  obtain ⟨o, u, hC⟩ := vertexLeftQ_centre_one a f hcan
  obtain ⟨R, o₁, u₁, hC₁, hs, hQ₁, hlim⟩ := hV9 _ hC.tu
  rw [vertexLeftQ_remainderUVValueDAt_eq D th ct T a f hC₁ hC hs.symm hQ₁
    (fun h hh => hQ h ((hU _).mpr hh)) i x Q μr]
  exact hlim

end DISFact
