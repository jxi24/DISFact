import DISFact.Graphs.LowOrderBubble

/-!
# Vertex sets joined to the target by one gluon line are off the open quark chains ([GE.CZ3])

Let `S` be a set of non-target vertices that no quark line leaves (`hcl`: a quark half-edge at a
vertex of `S` is paired into `S`). A quark walk [GE.E12a] that enters `S` stays in `S`, so a walk
that returns to the target never meets `S` ([GE.CZ3.h2]). The chain scopes [GE.E24], [GE.E24n],
[GE.E24u] need every non-target vertex on such a walk, so they fail if `S` is non-empty; [GE.E24g1]
also admits `ggg` vertices with two lines to the target, which is excluded if at most one half-edge
leaves `S`. Hence the pre-integrand [GE.E26] is `0` ([GE.CZ3.h7]). No colour sum and no
well-formedness of the graph is used.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.CZ3.h1]** A step of the quark walk [GE.E12] ends on a quark half-edge at the vertex of
`pair h`. -/
theorem nextQuark_quark (h k : Fin Γ.g.nH) (hk : nextQuark h = some k) :
    Γ.g.vtx k = Γ.g.vtx (Γ.g.pair h) ∧ ∃ f, Γ.g.field k = .quark f := by
  by_cases hnt : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
  · simp [nextQuark, hnt] at hk
  · cases hf : Γ.g.field h <;> simp [nextQuark, hnt, hf] at hk
    exact ⟨(findField_spec' _ _ _ hk).1, _, (findField_spec' _ _ _ hk).2⟩

/-- **[GE.CZ3.h2] A quark walk that ends outside `S` never meets `S`**, if no quark line leaves
`S`: the walk [GE.E12a] from a quark half-edge `h`, whose last line ends outside `S`. -/
theorem walkQuark_notMem_of_last (S : Finset (Fin Γ.g.nV))
    (hcl : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S) :
    ∀ (n : ℕ) (h : Fin Γ.g.nH), (∃ f, Γ.g.field h = .quark f) →
      ∀ hk, (h :: walkQuark n h).getLast? = some hk → Γ.g.vtx (Γ.g.pair hk) ∉ S →
        ∀ k ∈ h :: walkQuark n h, Γ.g.vtx k ∉ S := by
  have base : ∀ h : Fin Γ.g.nH, (∃ f, Γ.g.field h = .quark f) →
      ∀ hk, [h].getLast? = some hk → Γ.g.vtx (Γ.g.pair hk) ∉ S →
        ∀ k ∈ [h], Γ.g.vtx k ∉ S := by
    rintro h ⟨f, hf⟩ hk hl hS k hm hkS
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    rw [List.mem_singleton] at hm
    subst hl hm
    exact hS (hcl _ f hf hkS)
  intro n
  induction n with
  | zero => simpa only [walkQuark] using base
  | succ n ih =>
    intro h hq hk
    cases he : nextQuark h with
    | none => simpa only [walkQuark, he] using base h hq hk
    | some r =>
      simp only [walkQuark, he, List.getLast?_cons_cons]
      intro hl hS k hm
      obtain ⟨hv, hr⟩ := nextQuark_quark h r he
      have hw := ih r hr hk hl hS
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨f, hf⟩ := hq
        exact fun hkS => hw r List.mem_cons_self (hv ▸ hcl _ f hf hkS)
      · exact hw k hm

/-- **[GE.CZ3.h3]** A vertex set `S` of non-target vertices, not empty, that no quark line leaves,
puts a term outside the single-chain scope [GE.E24]. -/
theorem openChain_eq_none_of_noQuarkExit (t : Term Γ) (S : Finset (Fin Γ.g.nV))
    (hcl : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S)
    (hT : ∀ v ∈ S, Γ.g.kind v ≠ .target) (N : Fin Γ.g.nV) (hN : N ∈ S) :
    openChain t = none := by
  unfold openChain
  split
  · rfl
  · split
    · rfl
    · rename_i h0 hh0
      rw [ite_eq_right_iff]
      intro h
      exfalso
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨-, hlast⟩, hall⟩ := h
      have hq : ∃ f, Γ.g.field h0 = .quark f := by
        have := List.find?_some hh0
        split at this
        · exact ⟨_, by assumption⟩
        · simp at this
      split at hlast
      · rename_i hk hl
        have hw := walkQuark_notMem_of_last S hcl _ h0 hq hk hl
          (fun hm => hT _ hm (by simpa using hlast))
        have hNa := List.all_eq_true.mp hall N (List.mem_finRange N)
        simp [hT N hN] at hNa
        obtain ⟨⟨k, hk, hkN⟩, -⟩ := hNa
        exact hw k (List.mem_cons_of_mem _ hk) (hkN ▸ hN)
      · simp at hlast

/-- **[GE.CZ3.h4]** As [GE.CZ3.h3] for the several-chain scope [GE.E24n]. -/
theorem openChains_eq_none_of_noQuarkExit (t : Term Γ) (S : Finset (Fin Γ.g.nV))
    (hcl : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S)
    (hT : ∀ v ∈ S, Γ.g.kind v ≠ .target) (N : Fin Γ.g.nV) (hN : N ∈ S) :
    openChains t = none := by
  unfold openChains
  split
  · rfl
  · rw [ite_eq_right_iff]
    intro h
    exfalso
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, hlast⟩, -⟩, hall⟩ := h
    have hNa := List.all_eq_true.mp hall N (List.mem_finRange N)
    simp only [beq_eq_false_iff_ne.mpr (hT N hN), Bool.false_or, Bool.and_eq_true,
      List.any_eq_true] at hNa
    obtain ⟨⟨hs, hhs, k, hk, hkN⟩, -⟩ := hNa
    have hl1 := List.all_eq_true.mp hlast hs hhs
    obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hhs
    have hq : ∃ f, Γ.g.field h0 = .quark f := by
      have := (List.mem_filter.mp hh0).2
      split at this
      · exact ⟨_, by assumption⟩
      · simp at this
    split at hl1
    · rename_i hk' hl
      exact walkQuark_notMem_of_last S hcl _ h0 hq hk' hl
        (fun hm => hT _ hm (by simpa using hl1)) k (List.mem_cons_of_mem _ hk)
        ((by simpa using hkN : Γ.g.vtx k = N) ▸ hN)
    · simp at hl1

/-- **[GE.CZ3.h5]** As [GE.CZ3.h3] for the pair-projected scope [GE.E24u]. -/
theorem pairChain_eq_none_of_noQuarkExit (t : Term Γ) (S : Finset (Fin Γ.g.nV))
    (hcl : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S)
    (hT : ∀ v ∈ S, Γ.g.kind v ≠ .target) (N : Fin Γ.g.nV) (hN : N ∈ S) :
    pairChain t = none := by
  have hc := openChain_eq_none_of_noQuarkExit { t with pairProj := [] } S hcl hT N hN
  unfold pairChain
  split
  · rfl
  · rw [hc]

/-- **[GE.CZ3.h6]** As [GE.CZ3.h3] for the scope [GE.E24g1], if at most one half-edge leaves `S`:
a target-fed `ggg` vertex in `S` would have two half-edges paired with the target. -/
theorem openChainG_eq_none_of_noQuarkExit (t : Term Γ) (S : Finset (Fin Γ.g.nV))
    (hcl : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S)
    (hT : ∀ v ∈ S, Γ.g.kind v ≠ .target) (N : Fin Γ.g.nV) (hN : N ∈ S) (e : Fin Γ.g.nH)
    (he : ∀ h, Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∉ S → h = e) :
    openChainG t = none := by
  unfold openChainG
  split
  · rfl
  · split
    · rfl
    · rename_i h0 hh0
      rw [ite_eq_right_iff]
      intro h
      exfalso
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨-, hlast⟩, -⟩, hall⟩ := h
      have hq : ∃ f, Γ.g.field h0 = .quark f := by
        have := List.find?_some hh0
        split at this
        · exact ⟨_, by assumption⟩
        · simp at this
      have hNa := List.all_eq_true.mp hall N (List.mem_finRange N)
      rw [beq_eq_false_iff_ne.mpr (hT N hN), Bool.false_or, Bool.or_eq_true] at hNa
      rcases hNa with hNa | hNa
      · split at hlast
        · rename_i hk hl
          have hw := walkQuark_notMem_of_last S hcl _ h0 hq hk hl
            (fun hm => hT _ hm (by simpa using hlast))
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hNa
          obtain ⟨⟨k, hk, hkN⟩, -⟩ := hNa
          exact hw k (List.mem_cons_of_mem _ hk) (hkN ▸ hN)
        · simp at hlast
      · simp only [gggTargetFed, Bool.and_eq_true, beq_iff_eq] at hNa
        obtain ⟨⟨-, h2⟩, -⟩ := hNa
        have hnd : ((hList Γ N).filter fun h =>
            Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target).Nodup :=
          ((List.nodup_finRange _).filter _).filter _
        have hle := (hnd.subperm (l₂ := [e]) fun x hx => by
          obtain ⟨hxN, hxT⟩ := List.mem_filter.mp hx
          have hxv : Γ.g.vtx x = N := by simpa [hList] using hxN
          exact List.mem_singleton.mpr (he x (hxv ▸ hN)
            fun hm => hT _ hm (by simpa using hxT))).length_le
        rw [h2] at hle
        simp at hle

/-- **[GE.CZ3.h7]** The `d`-dimensional pre-integrand [GE.E26] of a DIS term is `0` if the graph
has a non-empty set `S` of non-target vertices that at most one half-edge `e` leaves, `e` not of
quark field. -/
theorem preIntegrandD_eq_zero_of_noQuarkExit (t : Term Γ) (hpdf : t.kin.pdf = none)
    (S : Finset (Fin Γ.g.nV)) (hT : ∀ v ∈ S, Γ.g.kind v ≠ .target) (N : Fin Γ.g.nV) (hN : N ∈ S)
    (e : Fin Γ.g.nH) (heq : ∀ f, Γ.g.field e ≠ .quark f)
    (he : ∀ h, Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∉ S → h = e)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = 0 := by
  have hcl : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∈ S :=
    fun h f hf hh => by
      by_contra hn
      exact heq f (he h hh hn ▸ hf)
  rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_noQuarkExit t S hcl hT N hN)]
  simp [preIntegrandMCD, openChains_eq_none_of_noQuarkExit t S hcl hT N hN,
    preIntegrandPPD_of_pairChain_none t (pairChain_eq_none_of_noQuarkExit t S hcl hT N hN)
      (openChainG_eq_none_of_noQuarkExit t S hcl hT N hN e he)]

end GE

end DISFact
