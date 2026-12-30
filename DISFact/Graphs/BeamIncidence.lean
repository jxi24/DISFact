import DISFact.Graphs.FeynmanRules

/-!
# External beam labels for target vertices

The vertex predicate is a parameter so incidence can be checked independently
of the cut. Direction labels carry no momentum or pole prescription.
-/

namespace DISFact

/-- **[G.22]** A finite family of incoming targets indexed independently of cut sides.
Every target site is assigned to exactly one beam. -/
structure BeamIncidence (nf : ℕ) (B D V : Type) [Finite B] (site : V → Prop) where
  /-- **[G.29]** Full target data for each incoming label. -/
  data : B → TargetSubgraph nf
  /-- **[G.22]** External direction label. -/
  direction : B → D
  /-- **[G.22]** Assigned target vertex. -/
  vertex : B → V
  /-- **[G.22]** Distinct incoming labels cannot share one target vertex. -/
  distinct : Function.Injective vertex
  /-- **[G.22]** The assigned vertices are precisely the designated sites. -/
  covers : ∀ v, site v ↔ ∃ b, vertex b = v

namespace BeamIncidence

variable {nf : ℕ} {B C D V : Type} [Finite B] [Finite C] {site : V → Prop}

/-- **[G.22]** Reindex a family along a bijection from new labels to old labels. -/
def reindex (A : BeamIncidence nf B D V site) (e : C ≃ B) :
    BeamIncidence nf C D V site where
  data c := A.data (e c)
  direction c := A.direction (e c)
  vertex c := A.vertex (e c)
  distinct := fun _ _ h => e.injective (A.distinct h)
  covers v := by
    rw [A.covers]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, by simpa only [e.apply_symm_apply] using hb⟩
    · rintro ⟨c, hc⟩
      exact ⟨e c, hc⟩

/-- **[G.22]** Vertex incidence and all associated beam data travel together. -/
theorem reindex_incidence (A : BeamIncidence nf B D V site) (e : C ≃ B) (c : C) (v : V) :
    ((A.reindex e).vertex c = v ↔ A.vertex (e c) = v) ∧
    (A.reindex e).data c = A.data (e c) ∧
    (A.reindex e).direction c = A.direction (e c) := ⟨Iff.rfl, rfl, rfl⟩

/-- **[G.22]** Exchanging two beam labels twice restores the entire assignment. -/
theorem exchange_twice [DecidableEq B] (A : BeamIncidence nf B D V site) (i j : B) :
    (A.reindex (Equiv.swap i j)).reindex (Equiv.swap i j) = A := by
  cases A
  simp only [reindex, Equiv.swap_apply_self]

/-- **[G.22]** Attach an existing target to the unique target vertex of a DIS or PDF graph. -/
noncomputable def singleton (Γ : CutGraph nf) (h : (Γ.verticesOfKind .target).card = 1)
    (T : TargetSubgraph nf) (d : D) :
    BeamIncidence nf Unit D (Fin Γ.g.nV) (fun v => Γ.g.kind v = .target) where
  data _ := T
  direction _ := d
  vertex _ := Γ.targetVertex h
  distinct := fun _ _ _ => Subsingleton.elim _ _
  covers v := by
    have hs : Γ.verticesOfKind .target = {Γ.targetVertex h} :=
      (Finset.card_eq_one.mp h).choose_spec
    have hv : Γ.g.kind v = .target ↔ v ∈ Γ.verticesOfKind .target := by
      simp [CutGraph.verticesOfKind]
    rw [hv, hs, Finset.mem_singleton]
    exact ⟨fun he => ⟨(), he.symm⟩, fun ⟨_, he⟩ => he.symm⟩

/-- **[G.20]** The DIS specialization preserves the target, direction and its exact leg set. -/
theorem singleton_dis {Γ : CutGraph nf} (h : Γ.IsDIS) (T : TargetSubgraph nf) (d : D) :
    (singleton Γ h.one_target T d).data () = T ∧
    (singleton Γ h.one_target T d).direction () = d ∧
    Γ.g.halfEdgesAt ((singleton Γ h.one_target T d).vertex ()) =
      Γ.g.halfEdgesAt (Γ.targetVertex h.one_target) := ⟨rfl, rfl, rfl⟩

/-- **[G.21]** The PDF specialization keeps the same target and target vertex. -/
theorem singleton_pdf {Γ : CutGraph nf} {a : Parton nf} (h : Γ.IsPDF a)
    (T : TargetSubgraph nf) (d : D) :
    (singleton Γ h.one_target T d).data () = T ∧
    (singleton Γ h.one_target T d).vertex () = Γ.targetVertex h.one_target := ⟨rfl, rfl⟩

/-- **[G.22]** Two abstract target sites with independently supplied target amplitudes and
directions. The site type only lists targets, without specifying the rest of a graph. -/
def twoSites (T U : TargetSubgraph nf) (d e : D) :
    BeamIncidence nf (Fin 2) D (Fin 2) (fun _ => True) where
  data b := if b = 0 then T else U
  direction b := if b = 0 then d else e
  vertex := id
  distinct := fun _ _ h => h
  covers v := ⟨fun _ => ⟨v, rfl⟩, fun _ => trivial⟩

/-- **[G.22]** Beam exchange moves both independently chosen targets and their directions. -/
theorem twoSites_exchange (T U : TargetSubgraph nf) (d e : D) :
    let A := (twoSites T U d e).reindex (Equiv.swap (0 : Fin 2) 1)
    A.data 0 = U ∧ A.data 1 = T ∧ A.direction 0 = e ∧ A.direction 1 = d ∧
      A.vertex 0 = 1 ∧ A.vertex 1 = 0 := by
  simp [twoSites, reindex]

/-- **[G.22]** No assignment can give both incoming labels the same vertex. -/
theorem no_alias (A : BeamIncidence nf (Fin 2) D V site) : A.vertex 0 ≠ A.vertex 1 :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (A.distinct h)

end BeamIncidence

end DISFact
