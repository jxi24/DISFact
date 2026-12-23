import DISFact.Assembly.VertexClass
import DISFact.Assembly.CtGraphsRegroup

/-!
# [R.15a.3.p2] at `k = 2`: the vertex labelling classes are disjoint (ladder V8 of B62)

The four vertex skeletons of a flavor are told apart by their `qqg` target leg (side and field),
and from the `ctCurrent` handbags by its kind, as [R.15a.3.p2f.h26]. Then the regrouping of the p2 sum
into the 8 class sums per flavor (V8, v27–v29, as [R.15a.3.p2f.h29]) and the labelling count of the
vertex skeletons (V7, v30–v33, as [R.15a.3.p2j.h3]).
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2.v18]** The four vertex skeletons of flavor `f`. -/
def repVtx (f : Fin nf) : Fin 4 → CutGraph nf
  | 0 => vertexLeft f
  | 1 => antiVertexLeft f
  | 2 => vertexRight f
  | 3 => antiVertexRight f

/-- **[R.15a.3.p2.v18]** The side of the `qqg` target leg of `repVtx f c`. -/
def vSide : Fin 4 → Bool
  | 0 | 1 => true
  | 2 | 3 => false

/-- **[R.15a.3.p2.v18]** The field of the `qqg` vertex's half-edge paired to the target in
`repVtx f c`. -/
def vField (f : Fin nf) : Fin 4 → FieldKind nf
  | 0 | 3 => .antiquark f
  | 1 | 2 => .quark f

/-- **[R.15a.3.p2.v19]** Each vertex skeleton has its `qqg` target leg. -/
theorem hasCtLeg_repVtx (f : Fin nf) (c : Fin 4) :
    HasCtLeg (repVtx f c) (.qqg f) (vSide c) (vField f c) := by
  match c with
  | 0 => exact ⟨(3 : Fin 12), rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨(3 : Fin 12), rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨(2 : Fin 12), rfl, rfl, rfl, rfl⟩
  | 3 => exact ⟨(2 : Fin 12), rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v20]** The only `qqg` target leg of a vertex skeleton is its own. -/
theorem hasCtLeg_repVtx_qqg {f g : Fin nf} {c : Fin 4} {s : Bool} {a : FieldKind nf}
    (h : HasCtLeg (repVtx f c) (.qqg g) s a) : g = f ∧ s = vSide c ∧ a = vField f c := by
  obtain ⟨e, he, rfl, ht, rfl⟩ := h
  match c with
  | 0 | 1 | 2 | 3 =>
    fin_cases e <;> simp_all [repVtx, vSide, vField, FieldKind.dual]

/-- **[R.15a.3.p2.v21]** The `ctCurrent` (and `ctQuark`) handbags have no `qqg` target leg. -/
theorem not_hasCtLeg_repAll_qqg {f g : Fin nf} {c : Fin 8} {s : Bool} {a : FieldKind nf} :
    ¬ HasCtLeg (repAll f c) (.qqg g) s a := by
  rintro ⟨e, he, -, -, -⟩
  match c with
  | 0 | 1 | 4 | 5 => fin_cases e <;> simp_all [repAll]
  | 2 | 3 | 6 | 7 => fin_cases e <;> simp_all [repAll]

/-- **[R.15a.3.p2.v22]** `HasCtLeg` transports to the labellings. -/
theorem hasCtLeg_of_mem_labellings {Γ₀ Γ : CutGraph nf} (hΓ : Γ ∈ labellings Γ₀)
    (k : VertexKind nf) (s : Bool) (a : FieldKind nf) : HasCtLeg Γ k s a ↔ HasCtLeg Γ₀ k s a := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact hasCtLeg_relabel _ _ _ k s a

/-- **[R.15a.3.p2.v23]** Labelling classes of different vertex skeletons are disjoint. -/
theorem eq_of_mem_labellings_repVtx {Γ : CutGraph nf} {f f' : Fin nf} {c c' : Fin 4}
    (h : Γ ∈ labellings (repVtx f c)) (h' : Γ ∈ labellings (repVtx f' c')) :
    f' = f ∧ c' = c := by
  obtain ⟨h1, h2, h3⟩ := hasCtLeg_repVtx_qqg ((hasCtLeg_of_mem_labellings h' _ _ _).mp
    ((hasCtLeg_of_mem_labellings h _ _ _).mpr (hasCtLeg_repVtx f c)))
  refine ⟨h1.symm, ?_⟩
  subst h1
  fin_cases c <;> fin_cases c' <;> simp_all [vSide, vField]

/-- **[R.15a.3.p2.v24]** A vertex labelling class is disjoint from the counterterm handbags'
classes. -/
theorem not_mem_labellings_repAll_of_repVtx {Γ : CutGraph nf} {f f' : Fin nf} {c : Fin 4}
    {c' : Fin 8} (h : Γ ∈ labellings (repVtx f c)) : Γ ∉ labellings (repAll f' c') := fun h' =>
  not_hasCtLeg_repAll_qqg ((hasCtLeg_of_mem_labellings h' _ _ _).mp
    ((hasCtLeg_of_mem_labellings h _ _ _).mpr (hasCtLeg_repVtx f c)))

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2.v25]** The four vertex skeletons satisfy `Keep` (as [R.15a.3.keep.h3a]). -/
theorem keep_repVtx (f : Fin nf) (c : Fin 4) : Keep (repVtx f c) := by
  rw [keep_iff]
  fin_cases c <;> simp only [Fin.isValue, repVtx] <;>
    (intro s a ha b hb
     fin_cases a <;> simp at ha <;> fin_cases b <;> simp at hb <;> simp_all)

/-- **[R.15a.3.p2.v26]** The labellings of a vertex skeleton lie in the summation set of
[R.15a.3.p2]: DIS graphs with `gPower = 2`, `Keep`, outside the struck-line class. -/
theorem labellings_repVtx_subset (f : Fin nf) (c : Fin 4) :
    labellings (repVtx f c) ⊆
      ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => ¬ StruckClass Γ := by
  classical
  intro Γ hΓ
  have hmem : repVtx f c ∈ disGraphs nf 2 := by
    match c with
    | 0 => exact vertexLeft_mem_disGraphs f
    | 1 => exact antiVertexLeft_mem_disGraphs f
    | 2 => exact vertexRight_mem_disGraphs f
    | 3 => exact antiVertexRight_mem_disGraphs f
  have hns : ¬ StruckClass (repVtx f c) := by
    match c with
    | 0 => exact (vertex_not_struckClass f).1
    | 1 => exact (vertex_not_struckClass f).2.1
    | 2 => exact (vertex_not_struckClass f).2.2.1
    | 3 => exact (vertex_not_struckClass f).2.2.2
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨?_, (keep_relabel _ _ _).2 (keep_repVtx f c)⟩,
    fun h => hns ((struckClass_relabel _ _ _).1 h)⟩
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem ⊢
  exact ⟨hmem.1.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact hmem.2⟩

/-- **[R.15a.3.p2.v27]** The `ctCurrent` labelling classes lie in the summation set of
[R.15a.3.p2]. -/
theorem labellings_repAll_subset (f : Fin nf) {c : Fin 8} (hc : c ∈ curIdx) :
    labellings (repAll f c) ⊆
      ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => ¬ StruckClass Γ := by
  classical
  intro Γ hΓ
  have hns : ¬ StruckClass (repAll f c) := by
    match c with
    | 0 => exact (ctCurrent_not_struckClass f).1
    | 1 => exact (ctCurrent_not_struckClass f).2
    | 4 => exact (antiCtCurrent_not_struckClass f).1
    | 5 => exact (antiCtCurrent_not_struckClass f).2
    | 2 | 3 | 6 | 7 => exact absurd hc (by decide)
  have hD := (Finset.mem_filter.mp
    (labellings_subset_filter (repAll_mem_disGraphs f hc) (hasCt_repAll f c) hΓ)).1
  have hK := keep_of_mem_labellings_repAll hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, hK⟩,
    fun h => hns ((struckClass_relabel _ _ _).1 h)⟩

/-- **[R.15a.3.p2.v28] (V8) Regrouping by the 8 classes per flavor**: a function on the summation
set of [R.15a.3.p2] that vanishes outside the labelling classes of the four vertex skeletons and
of the four `ctCurrent` handbags sums to the sum of its class sums (as [R.15a.3.p2f.h29]). -/
theorem sum_keep_eq_sum_vertexClass (V : CutGraph nf → ℂ)
    (hzero : ∀ Γ ∈ ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => ¬ StruckClass Γ,
      (∀ f c, Γ ∉ labellings (repVtx f c)) →
      (∀ f, ∀ c ∈ curIdx, Γ ∉ labellings (repAll f c)) → V Γ = 0) :
    ∑ Γ ∈ ((disGraphs nf 2).filter fun Γ => Keep Γ).filter (fun Γ => ¬ StruckClass Γ), V Γ =
      (∑ p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ (Finset.univ : Finset (Fin 4)),
        ∑ Γ ∈ labellings (repVtx p.1 p.2), V Γ) +
      ∑ p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ curIdx, ∑ Γ ∈ labellings (repAll p.1 p.2), V Γ := by
  classical
  set S := ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => ¬ StruckClass Γ
  set P1 := (Finset.univ : Finset (Fin nf)) ×ˢ (Finset.univ : Finset (Fin 4))
  set P2 := (Finset.univ : Finset (Fin nf)) ×ˢ curIdx
  have hsplit : ∀ Γ ∈ S, V Γ =
      (∑ p ∈ P1, if Γ ∈ labellings (repVtx p.1 p.2) then V Γ else 0) +
        ∑ p ∈ P2, if Γ ∈ labellings (repAll p.1 p.2) then V Γ else 0 := by
    intro Γ hΓ
    by_cases h1 : ∃ p ∈ P1, Γ ∈ labellings (repVtx p.1 p.2)
    · obtain ⟨p, hpS, hp⟩ := h1
      rw [Finset.sum_eq_zero (s := P2) fun q _ => if_neg (not_mem_labellings_repAll_of_repVtx hp),
        add_zero, Finset.sum_eq_single_of_mem p hpS, if_pos hp]
      intro q _ hqp
      rw [if_neg]
      intro hq
      obtain ⟨h1, h2⟩ := eq_of_mem_labellings_repVtx hp hq
      exact hqp (Prod.ext h1 h2)
    by_cases h2 : ∃ p ∈ P2, Γ ∈ labellings (repAll p.1 p.2)
    · obtain ⟨p, hpS, hp⟩ := h2
      rw [Finset.sum_eq_zero (s := P1) fun q hq => if_neg fun h => h1 ⟨q, hq, h⟩,
        zero_add, Finset.sum_eq_single_of_mem p hpS, if_pos hp]
      intro q _ hqp
      rw [if_neg]
      intro hq
      obtain ⟨h1, h2⟩ := eq_of_mem_labellings_repAll hp hq
      exact hqp (Prod.ext h1 h2)
    push_neg at h1 h2
    rw [hzero Γ hΓ (fun f c => h1 (f, c) (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
      (fun f c hc => h2 (f, c) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩)),
      Finset.sum_eq_zero fun p hp => if_neg (h1 p hp),
      Finset.sum_eq_zero fun p hp => if_neg (h2 p hp), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (labellings_repVtx_subset p.1 p.2)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (labellings_repAll_subset p.1 (Finset.mem_product.mp hp).2)]

/-- **[R.15a.3.p2.v29] (V8)** [R.15a.3.p2.v28] for a function constant on each class: the sum is
`∑ |class| × value(representative)` over the 8 classes per flavor. -/
theorem sum_keep_eq_sum_card_vertexClass (V : CutGraph nf → ℂ)
    (hzero : ∀ Γ ∈ ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => ¬ StruckClass Γ,
      (∀ f c, Γ ∉ labellings (repVtx f c)) →
      (∀ f, ∀ c ∈ curIdx, Γ ∉ labellings (repAll f c)) → V Γ = 0)
    (hvtx : ∀ f c, ∀ Γ ∈ labellings (repVtx f c), V Γ = V (repVtx f c))
    (hcur : ∀ f, ∀ c ∈ curIdx, ∀ Γ ∈ labellings (repAll f c), V Γ = V (repAll f c)) :
    ∑ Γ ∈ ((disGraphs nf 2).filter fun Γ => Keep Γ).filter (fun Γ => ¬ StruckClass Γ), V Γ =
      (∑ p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ (Finset.univ : Finset (Fin 4)),
        ((labellings (repVtx p.1 p.2)).card : ℂ) * V (repVtx p.1 p.2)) +
      ∑ p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ curIdx,
        ((labellings (repAll p.1 p.2)).card : ℂ) * V (repAll p.1 p.2) := by
  rw [sum_keep_eq_sum_vertexClass V hzero]
  congr 1 <;> refine Finset.sum_congr rfl fun p hp => ?_
  · rw [Finset.sum_congr rfl (hvtx p.1 p.2), Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (hcur p.1 p.2 (Finset.mem_product.mp hp).2), Finset.sum_const,
      nsmul_eq_mul]

/-- **[R.15a.3.p2.v30]** A graph whose vertices are told apart by (kind, side) and the
(species, far-end kind) of their half-edges, and whose half-edges by both endpoints and species,
has `nV! · nH!` labellings (as [P4.h8.h3], with the weaker vertex hypothesis: the two `qqg`
vertices of a vertex skeleton differ by their neighbours). -/
theorem card_labellings_of_rigid_nbr (Γ₀ : CutGraph nf)
    (hV : ∀ v w, Γ₀.g.kind v = Γ₀.g.kind w → Γ₀.side v = Γ₀.side w →
      (∀ a, Γ₀.g.vtx a = v → ∃ b, Γ₀.g.vtx b = w ∧ Γ₀.g.field b = Γ₀.g.field a ∧
        Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair b)) = Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair a))) → v = w)
    (hH : ∀ a b, Γ₀.g.vtx a = Γ₀.g.vtx b →
      Γ₀.g.vtx (Γ₀.g.pair a) = Γ₀.g.vtx (Γ₀.g.pair b) → Γ₀.g.field a = Γ₀.g.field b → a = b) :
    (labellings Γ₀).card = Nat.factorial Γ₀.g.nV * Nat.factorial Γ₀.g.nH := by
  classical
  have inj : Function.Injective
      fun σ : Equiv.Perm (Fin Γ₀.g.nV) × Equiv.Perm (Fin Γ₀.g.nH) => Γ₀.relabel σ.1 σ.2 := by
    rintro ⟨σV, σH⟩ ⟨τV, τH⟩ heq
    simp only at heq
    have hv := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nV then some (Γ'.g.kind ⟨n, h⟩, Γ'.side ⟨n, h⟩) else none) heq
    have hh := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nH then some ((Γ'.g.vtx ⟨n, h⟩ : ℕ), (Γ'.g.pair ⟨n, h⟩ : ℕ),
        (Γ'.g.vtx (Γ'.g.pair ⟨n, h⟩) : ℕ), Γ'.g.field ⟨n, h⟩) else none) heq
    have hk : ∀ u : Fin Γ₀.g.nV, Γ₀.g.kind (σV.symm u) = Γ₀.g.kind (τV.symm u) ∧
        Γ₀.side (σV.symm u) = Γ₀.side (τV.symm u) := by
      intro u
      have hu : (u : ℕ) < Γ₀.g.nV := u.isLt
      have := congrFun hv u.val
      simp only [CutGraph.relabel, hu, ↓reduceDIte, Option.some.injEq,
        Prod.mk.injEq] at this
      exact this
    have hE : ∀ h : Fin Γ₀.g.nH, σV (Γ₀.g.vtx (σH.symm h)) = τV (Γ₀.g.vtx (τH.symm h)) ∧
        σH (Γ₀.g.pair (σH.symm h)) = τH (Γ₀.g.pair (τH.symm h)) ∧
        σV (Γ₀.g.vtx (Γ₀.g.pair (σH.symm h))) = τV (Γ₀.g.vtx (Γ₀.g.pair (τH.symm h))) ∧
        Γ₀.g.field (σH.symm h) = Γ₀.g.field (τH.symm h) := by
      intro h
      have hu : (h : ℕ) < Γ₀.g.nH := h.isLt
      have := congrFun hh h.val
      simp only [CutGraph.relabel, hu, ↓reduceDIte, Option.some.injEq,
        Prod.mk.injEq, Equiv.symm_apply_apply, Fin.val_inj] at this
      exact this
    have hs : σV.symm = τV.symm := by
      ext1 u
      refine hV _ _ (hk u).1 (hk u).2 fun a ha => ⟨τH.symm (σH a), ?_, ?_, ?_⟩
      · have h1 := (hE (σH a)).1
        rw [Equiv.symm_apply_apply, ha, Equiv.apply_symm_apply] at h1
        rw [h1, Equiv.symm_apply_apply]
      · have h3 := (hE (σH a)).2.2.2
        rw [Equiv.symm_apply_apply] at h3
        exact h3.symm
      · have h2 := (hE (σH a)).2.2.1
        rw [Equiv.symm_apply_apply] at h2
        have h4 := (hk (σV (Γ₀.g.vtx (Γ₀.g.pair a)))).1
        rw [Equiv.symm_apply_apply, h2, Equiv.symm_apply_apply] at h4
        exact h4.symm
    have hσV : σV = τV := by
      rw [← σV.symm_symm, hs, τV.symm_symm]
    subst hσV
    have hH' : σH.symm = τH.symm := by
      ext1 h
      obtain ⟨h1, -, h3, h4⟩ := hE h
      exact hH _ _ (σV.injective h1) (σV.injective h3) h4
    have hσH : σH = τH := by
      rw [← σH.symm_symm, hH', τH.symm_symm]
    rw [hσH]
  rw [labellings, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- **[R.15a.3.p2.v31]** Tactic for the vertex hypothesis of [R.15a.3.p2.v30] on a vertex skeleton:
distinct vertices differ in kind, side or the (species, far-end kind) of one half-edge. -/
local macro "vtx_rigid_tac" : tactic => `(tactic| (
  intro v w hk hs hn
  fin_cases v <;> fin_cases w <;>
    first
    | rfl
    | (exfalso; simp [repVtx] at hk; done)
    | (exfalso; simp [repVtx] at hs; done)
    | (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (0 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (1 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (2 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (3 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (4 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (5 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (6 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (7 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (8 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (9 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (10 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done) |
      (exfalso; obtain ⟨b, hb, hf, hk'⟩ := hn (11 : Fin 12) rfl; fin_cases b <;> simp_all [repVtx, FieldKind.dual]; done)))

set_option maxHeartbeats 4000000 in
/-- **[R.15a.3.p2.v32] (V7)** Each vertex skeleton has `nV! · nH!` labellings (no nontrivial
automorphism: the two `qqg` vertices differ by their target/current neighbours). -/
theorem card_labellings_repVtx (f : Fin nf) (c : Fin 4) :
    (labellings (repVtx f c)).card =
      Nat.factorial (repVtx f c).g.nV * Nat.factorial (repVtx f c).g.nH := by
  apply card_labellings_of_rigid_nbr
  · match c with
    | 0 => vtx_rigid_tac
    | 1 => vtx_rigid_tac
    | 2 => vtx_rigid_tac
    | 3 => vtx_rigid_tac
  · match c with
    | 0 => intro a b; fin_cases a <;> fin_cases b <;> simp [repVtx]
    | 1 => intro a b; fin_cases a <;> fin_cases b <;> simp [repVtx]
    | 2 => intro a b; fin_cases a <;> fin_cases b <;> simp [repVtx]
    | 3 => intro a b; fin_cases a <;> fin_cases b <;> simp [repVtx]

/-- **[R.15a.3.p2.v33] (V7)** With the label factor `1/(nV! nH!)` of the evaluator, each vertex
labelling class counts once (as [R.15a.3.p2j.h3]). -/
theorem card_labellings_repVtx_mul_label (f : Fin nf) (c : Fin 4) :
    ((labellings (repVtx f c)).card : ℂ) *
      (1 / ((Nat.factorial (repVtx f c).g.nV : ℂ) * (Nat.factorial (repVtx f c).g.nH : ℂ))) = 1 := by
  rw [card_labellings_repVtx]
  push_cast
  have h1 : (Nat.factorial (repVtx f c).g.nV : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (Nat.factorial (repVtx f c).g.nH : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end DISFact.CtGraphs
