import DISFact.Assembly.WilsonTwoDisPre
import DISFact.Assembly.OrderOneRelabelPre

/-!
# [P4.h12.b] Graphs with two target gluon lines: entries of the chain and relabelling

The two gluon entries of the hard line may come in either order; the vertex lines and the hard matrix do not depend on it, and they
transport along relabellings. Model: [P4.h8.r1.h19].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne CutGraph

variable {nf : ℕ}

/-- **[P4.h12.b.t.d1]** The gluon lines of the graph are `a₁ b₁` and `a₂ b₂`, with `aᵢ` at the target and `bᵢ` in the hard part. -/
structure TwoTargetGluons (Γ : CutGraph nf) (a₁ b₁ a₂ b₂ : Fin Γ.g.nH) : Prop where
  /-- first line -/
  pair₁ : Γ.g.pair a₁ = b₁
  /-- second line -/
  pair₂ : Γ.g.pair a₂ = b₂
  /-- distinct lines -/
  ne : a₁ ≠ a₂
  /-- the gluon half-edges -/
  gluon : ∀ h, Γ.g.field h = .gluon ↔ h = a₁ ∨ h = b₁ ∨ h = a₂ ∨ h = b₂
  /-- target end -/
  target₁ : Γ.g.kind (Γ.g.vtx a₁) = .target
  /-- target end -/
  target₂ : Γ.g.kind (Γ.g.vtx a₂) = .target
  /-- hard end -/
  off₁ : Γ.g.kind (Γ.g.vtx b₁) ≠ .target
  /-- hard end -/
  off₂ : Γ.g.kind (Γ.g.vtx b₂) ≠ .target

section Two

variable {Γ : CutGraph nf} {a₁ b₁ a₂ b₂ : Fin Γ.g.nH}

/-- **[P4.h12.b.t.h1]** The data of [P4.h12.b.t.d1] are relabelling covariant. -/
theorem TwoTargetGluons.relabel (h : TwoTargetGluons Γ a₁ b₁ a₂ b₂) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    TwoTargetGluons (Γ.relabel σV σH) (σH a₁) (σH b₁) (σH a₂) (σH b₂) where
  pair₁ := by erw [relabel_pair, h.pair₁]
  pair₂ := by erw [relabel_pair, h.pair₂]
  ne := σH.injective.ne h.ne
  gluon x := by
    obtain ⟨a, rfl⟩ := σH.surjective x
    erw [relabel_field, h.gluon a]
    exact or_congr σH.injective.eq_iff.symm (or_congr σH.injective.eq_iff.symm
      (or_congr σH.injective.eq_iff.symm σH.injective.eq_iff.symm))
  target₁ := by erw [relabel_vtx, relabel_kind]; exact h.target₁
  target₂ := by erw [relabel_vtx, relabel_kind]; exact h.target₂
  off₁ := by erw [relabel_vtx, relabel_kind]; exact h.off₁
  off₂ := by erw [relabel_vtx, relabel_kind]; exact h.off₂

/-- **[P4.h12.b.t.h2]** The four half-edges are distinct, and the pairing in both directions. -/
theorem TwoTargetGluons.facts (h : TwoTargetGluons Γ a₁ b₁ a₂ b₂) :
    Γ.g.pair b₁ = a₁ ∧ Γ.g.pair b₂ = a₂ ∧ a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ b₁ ≠ b₂ := by
  refine ⟨by rw [← h.pair₁, Γ.g.pair_invol], by rw [← h.pair₂, Γ.g.pair_invol], ?_, ?_, ?_, ?_, ?_⟩
  · intro e; exact h.off₁ (e ▸ h.target₁)
  · intro e; exact h.off₂ (e ▸ h.target₂)
  · intro e; exact h.off₂ (e ▸ h.target₁)
  · intro e; exact h.off₁ (e ▸ h.target₂)
  · intro e
    refine h.ne ?_
    have h1 : Γ.g.pair b₁ = Γ.g.pair b₂ := congrArg _ e
    rwa [← h.pair₁, ← h.pair₂, Γ.g.pair_invol, Γ.g.pair_invol] at h1

/-- **[P4.h12.b.t.d2]** The representative of a line. -/
def lineRep {n : ℕ} (a b : Fin n) : Fin n := if a < b then a else b

/-- **[P4.h12.b.t.h3]** The gluon representatives: the two lines, in one of the two orders. No inner gluon. -/
theorem tgtGluonReps_of_two (h : TwoTargetGluons Γ a₁ b₁ a₂ b₂) :
    (tgtGluonReps (Γ := Γ) = [lineRep a₁ b₁, lineRep a₂ b₂] ∨ tgtGluonReps (Γ := Γ) = [lineRep a₂ b₂, lineRep a₁ b₁]) ∧
      innerGluonReps (Γ := Γ) = [] := by
  obtain ⟨p1, p2, n1, n2, n3, n4, n5⟩ := h.facts
  have hrep : ∀ x, x ∈ gluonReps (Γ := Γ) ↔ x = lineRep a₁ b₁ ∨ x = lineRep a₂ b₂ := by
    intro x
    simp only [gluonReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨hx, hg⟩
      rcases (h.gluon x).1 hg with rfl | rfl | rfl | rfl
      · rw [h.pair₁] at hx; exact Or.inl (by simp [lineRep, hx])
      · rw [p1] at hx; exact Or.inl (by simp [lineRep, not_lt.2 hx.le])
      · rw [h.pair₂] at hx; exact Or.inr (by simp [lineRep, hx])
      · rw [p2] at hx; exact Or.inr (by simp [lineRep, not_lt.2 hx.le])
    · rintro (rfl | rfl) <;> unfold lineRep <;> split_ifs with hlt
      · exact ⟨by rw [h.pair₁]; exact hlt, (h.gluon _).2 (Or.inl rfl)⟩
      · exact ⟨by rw [p1]; exact lt_of_le_of_ne (not_lt.1 hlt) n1.symm, (h.gluon _).2 (Or.inr (Or.inl rfl))⟩
      · exact ⟨by rw [h.pair₂]; exact hlt, (h.gluon _).2 (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨by rw [p2]; exact lt_of_le_of_ne (not_lt.1 hlt) n2.symm, (h.gluon _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
  have htg : ∀ x ∈ gluonReps (Γ := Γ), (Γ.g.kind (Γ.g.vtx x) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) == .target) = true := by
    intro x hx
    rcases (hrep x).1 hx with rfl | rfl <;> unfold lineRep <;> split_ifs <;>
      simp [h.pair₁, h.pair₂, p1, p2, h.target₁, h.target₂]
  have hne : lineRep a₁ b₁ ≠ lineRep a₂ b₂ := by
    unfold lineRep
    split_ifs
    · exact h.ne
    · exact n3
    · exact n4.symm
    · exact n5
  have hG : tgtGluonReps (Γ := Γ) = gluonReps (Γ := Γ) := List.filter_eq_self.2 htg
  refine ⟨?_, ?_⟩
  · have hnd : (gluonReps (Γ := Γ)).Nodup := (List.nodup_finRange _).filter _
    have hp : (gluonReps (Γ := Γ)).Perm [lineRep a₁ b₁, lineRep a₂ b₂] :=
      (List.perm_ext_iff_of_nodup hnd (by simp [hne])).2 fun x => by simp [hrep x]
    rw [hG]
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 (hp.length_eq.trans rfl)
    rw [hxy] at hp hnd ⊢
    have hx := (hp.mem_iff (a := x)).1 (by simp)
    have hy := (hp.mem_iff (a := y)).1 (by simp)
    have hn : x ≠ y := by simpa using hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hn
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hn
  · unfold innerGluonReps
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [htg x hx]

/-- **[P4.h12.b.t.d3]** Entry of the line `a b` with the ends `eT` at `a` and `eH` at `b`. -/
noncomputable def lineEntry {n : ℕ} (a b : Fin n) (E : ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ))) :
    Fin n × (ℂ × GEnd × GEnd) :=
  if a < b then (a, (E.1, .lin E.2.1, .lin E.2.2)) else (b, (E.1, .lin E.2.2, .lin E.2.1))

/-- **[P4.h12.b.t.h4]** [GE.E24m] at the representative of a target gluon line, in terms of [P4.h8.r1.d3]. -/
theorem tgtGluonKEntry_lineRep {a b : Fin Γ.g.nH} (hp : Γ.g.pair a = b) (hT : Γ.g.kind (Γ.g.vtx a) = .target)
    (hO : Γ.g.kind (Γ.g.vtx b) ≠ .target) (t : Term Γ) (H : HardSplit Γ) (μT : Fin Γ.g.nH → Fin 4) :
    tgtGluonKEntry t H μT (lineRep a b) = lineEntry a b (tgtEnds t H.loops b (μT a)) := by
  have hp' : Γ.g.pair b = a := by rw [← hp, Γ.g.pair_invol]
  have hk : (Γ.g.kind (Γ.g.vtx b) == VertexKind.target) = false := by simp [hO]
  have hk' : (Γ.g.kind (Γ.g.vtx a) == VertexKind.target) = true := by simp [hT]
  unfold lineRep lineEntry
  split_ifs with hlt
  · unfold tgtGluonKEntry tgtEnds
    simp only [hk', ite_true, hp]
    cases t.gnum b <;> simp [tgtGluonEntry, hk']
  · unfold tgtGluonKEntry tgtEnds
    simp only [hk, Bool.false_eq_true, ite_false, hp']
    cases t.gnum b <;> simp [tgtGluonEntry, hk, hp']

/-- **[P4.h12.b.t.d4]** Flat line of a vertex [GE.E24c] with the ends of two target gluon lines. -/
noncomputable def twoVertexLine (t : Term Γ) (pm : PhotonMode) (E₁ E₂ : ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ)))
    (a₁ b₁ a₂ : Fin Γ.g.nH) (v : Fin Γ.g.nV) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  fsmul (vertexCoupling t.kin (Γ.side v) (Γ.g.kind v)) (match Γ.g.kind v with
    | .current _ =>
      match pm with
      | .metric => [(1, [Chain.Atom.idx Γ.g.nH])]
      | .momenta => [(1, [Chain.Atom.vec (cvec t.kin.projectorP)])]
    | _ =>
      match findField Γ v .gluon 0 with
      | none => []
      | some hg => if hg = a₁ then E₁.2.1 else if hg = b₁ then E₁.2.2 else if hg = a₂ then E₂.2.1 else E₂.2.2)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.t.h5]** [GE.E24c] with the entries of the two lines, in either order. -/
theorem vertexLineD_of_two (h : TwoTargetGluons Γ a₁ b₁ a₂ b₂) (t : Term Γ) (pm : PhotonMode)
    (E₁ E₂ : ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ))) {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    (hch : ch = [lineEntry a₁ b₁ E₁, lineEntry a₂ b₂ E₂] ∨ ch = [lineEntry a₂ b₂ E₂, lineEntry a₁ b₁ E₁]) (v : Fin Γ.g.nV) :
    vertexLineD t pm ch v = twoVertexLine t pm E₁ E₂ a₁ b₁ a₂ v := by
  obtain ⟨p1, p2, n1, n2, n3, n4, n5⟩ := h.facts
  have hf : ∀ hg, findField Γ v .gluon 0 = some hg → hg = a₁ ∨ hg = b₁ ∨ hg = a₂ ∨ hg = b₂ := by
    intro hg he
    unfold findField at he
    have := List.mem_of_getElem? he
    exact (h.gluon hg).1 (by simpa using (List.mem_filter.1 this).2)
  -- the entry seen by a gluon half-edge
  have key : ∀ hg, hg = a₁ ∨ hg = b₁ ∨ hg = a₂ ∨ hg = b₂ →
      (match ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
        | none => ([] : List (Chain.FTerm (Fin 4 → ℂ)))
        | some (r, (_, e1, e2)) =>
          match (if r == hg then e1 else e2) with
          | .label =>
            if Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .eikonalG then
              [(1, [Chain.Atom.vec (cvec wilsonDir)])]
            else [(1, [Chain.Atom.idx (r : ℕ)])]
          | .lin ts => ts) =
        if hg = a₁ then E₁.2.1 else if hg = b₁ then E₁.2.2 else if hg = a₂ then E₂.2.1 else E₂.2.2 := by
    intro hg hc
    have ne := h.ne
    rcases hch with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> unfold lineEntry <;> split_ifs <;>
      simp_all [h.pair₁, h.pair₂, Ne.symm]
  unfold vertexLineD twoVertexLine
  dsimp only
  refine congrArg₂ fsmul rfl ?_
  cases hv : Γ.g.kind v <;> try rfl
  all_goals
    simp only
    cases he : findField Γ v .gluon 0 with
    | none => rfl
    | some hg => exact key hg (hf hg he)

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)} (t₀ : Term Γ) (tR : Term (Γ.relabel σV σH))

/-- **[P4.h12.b.t.h6]** [P4.h12.b.t.d4] transports along a relabelling, off the target. -/
theorem twoVertexLine_relabel (hkin : tR.kin = t₀.kin) (pm : PhotonMode)
    (E₁ E₂ : ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ))) (v : Fin Γ.g.nV)
    (hu : ((hList Γ v).filter fun h => Γ.g.field h = .gluon).length ≤ 1) :
    twoVertexLine tR pm E₁ E₂ (σH a₁) (σH b₁) (σH a₂) (σV v) = twoVertexLine t₀ pm E₁ E₂ a₁ b₁ a₂ v := by
  have hf := findField_relabel (σV := σV) (σH := σH) v .gluon hu
  have he : ∀ hg : Fin Γ.g.nH, (if σH hg = σH a₁ then E₁.2.1 else if σH hg = σH b₁ then E₁.2.2 else
      if σH hg = σH a₂ then E₂.2.1 else E₂.2.2) =
      if hg = a₁ then E₁.2.1 else if hg = b₁ then E₁.2.2 else if hg = a₂ then E₂.2.1 else E₂.2.2 := fun hg => by
    simp only [σH.injective.eq_iff]
  unfold twoVertexLine
  simp only [relabel_kind, relabel_side, hkin]
  refine congrArg₂ fsmul rfl ?_
  erw [hf]
  cases findField Γ v .gluon 0 with
  | none => cases Γ.g.kind v <;> rfl
  | some hg => cases Γ.g.kind v <;> first | rfl | exact he hg

/-- **[P4.h12.b.t.h7]** Chain factors [GE.E24f] transport when the vertex lines on the chain do ([P4.h8.r1.h18] for the vertices of the
chain only). -/
theorem chainElemsD_relabel_on (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h) (hr₀ : ∀ h, t₀.res h = none) (hrR : ∀ h, tR.res h = none)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) (ch' ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH)) (hV : ∀ h ∈ rest, vertexLineD tR pm ch' (σV (Γ.g.vtx h)) = vertexLineD t₀ pm ch (Γ.g.vtx h)) :
    chainElemsD tR H η pm ((h0 :: rest).map σH) ch' = chainElemsD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm (h0 :: rest) ch := by
  change chainElemsD tR H η pm (σH h0 :: rest.map σH) ch' = _
  simp only [chainElemsD]
  erw [← List.map_reverse, List.flatMap_map]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun x hx => ?_) ?_
  · have hx' : x ∈ rest := List.mem_reverse.1 hx
    simp only [quarkLineD_unrelabel_of t₀ tR hp hins hr₀ hrR, ctVertexLineD_unrelabel_of t₀ tR hkin hp hv, relabel_vtx, hV x hx']
  · simp only [quarkLineD_unrelabel_of t₀ tR hp hins hr₀ hrR]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.t.h8]** The hard matrix [GE.E24x] with two target gluon lines transports along a relabelling. -/
theorem pairHardMatD_relabel_of_two (h2 : TwoTargetGluons Γ a₁ b₁ a₂ b₂) (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h) (hr₀ : ∀ h, t₀.res h = none) (hrR : ∀ h, tR.res h = none)
    (hg₁ : tR.gnum (σH b₁) = t₀.gnum b₁) (hg₂ : tR.gnum (σH b₂) = t₀.gnum b₂)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (hu : ∀ h ∈ rest, ((hList Γ (Γ.g.vtx h)).filter fun h => Γ.g.field h = .gluon).length ≤ 1)
    (μT' μT : Fin Γ.g.nH → Fin 4) (hμ : ∀ h, μT' (σH h) = μT h) :
    pairHardMatD tR H η d pm ((h0 :: rest).map σH) μT' =
      pairHardMatD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm (h0 :: rest) μT := by
  have h2' := h2.relabel σV σH
  let E₁ := tgtEnds t₀ H.loops b₁ (μT a₁)
  let E₂ := tgtEnds t₀ H.loops b₂ (μT a₂)
  have hE₁ : tgtEnds tR H.loops (σH b₁) (μT' (σH a₁)) = E₁ := by
    simp only [E₁]; unfold tgtEnds; rw [hg₁, hμ, hv b₁ H.loops]
  have hE₂ : tgtEnds tR H.loops (σH b₂) (μT' (σH a₂)) = E₂ := by
    simp only [E₂]; unfold tgtEnds; rw [hg₂, hμ, hv b₂ H.loops]
  have hc : ∀ {n : ℕ} (a b : Fin n) (E : ℂ × List (Chain.FTerm (Fin 4 → ℂ)) × List (Chain.FTerm (Fin 4 → ℂ))),
      (lineEntry a b E).2.1 = E.1 := by intro n a b E; unfold lineEntry; split_ifs <;> rfl
  -- the entries of either graph, in one of the two orders
  have lst : ∀ {G : CutGraph nf} {a b a' b' : Fin G.g.nH} (hG : TwoTargetGluons G a b a' b') (t : Term G) (HG : HardSplit G)
      (μ : Fin G.g.nH → Fin 4),
      (tgtGluonReps (Γ := G)).map (tgtGluonKEntry t HG μ) =
          [lineEntry a b (tgtEnds t HG.loops b (μ a)), lineEntry a' b' (tgtEnds t HG.loops b' (μ a'))] ∨
        (tgtGluonReps (Γ := G)).map (tgtGluonKEntry t HG μ) =
          [lineEntry a' b' (tgtEnds t HG.loops b' (μ a')), lineEntry a b (tgtEnds t HG.loops b (μ a))] := by
    intro G a b a' b' hG t HG μ
    have x1 := tgtGluonKEntry_lineRep hG.pair₁ hG.target₁ hG.off₁ t HG μ
    have x2 := tgtGluonKEntry_lineRep hG.pair₂ hG.target₂ hG.off₂ t HG μ
    rcases (tgtGluonReps_of_two hG).1 with h | h <;> rw [h]
    · left; simp only [List.map_cons, List.map_nil, x1, x2]
    · right; simp only [List.map_cons, List.map_nil, x1, x2]
  have l₀ := lst h2 t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ μT
  have lR := lst h2' tR H μT'
  erw [hE₁, hE₂] at lR
  change _ = [lineEntry a₁ b₁ E₁, lineEntry a₂ b₂ E₂] ∨ _ = [lineEntry a₂ b₂ E₂, lineEntry a₁ b₁ E₁] at l₀
  have prod₀ : ∀ {n : ℕ} {a b a' b' : Fin n} {ch : List (Fin n × (ℂ × GEnd × GEnd))},
      ch = [lineEntry a b E₁, lineEntry a' b' E₂] ∨ ch = [lineEntry a' b' E₂, lineEntry a b E₁] →
      (ch.map fun e => e.2.1).prod = E₁.1 * E₂.1 := by
    intro n a b a' b' ch h
    rcases h with rfl | rfl <;> simp [hc, mul_comm]
  have key : pairHardLineD tR H η pm ((h0 :: rest).map σH) ((tgtGluonReps (Γ := Γ.relabel σV σH)).map (tgtGluonKEntry tR H μT')) =
      pairHardLineD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonKEntry t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ μT)) := by
    unfold pairHardLineD
    refine congrArg₂ fsmul ((prod₀ lR).trans (prod₀ l₀).symm) ?_
    refine congrArg (fun e : List (List (Chain.FTerm (Fin 4 → ℂ))) => ((e.drop 1).dropLast).foldr fmul fone)
      (chainElemsD_relabel_on t₀ tR hkin hp hv hins hr₀ hrR H η pm _ _ h0 rest fun h hh => ?_)
    refine (vertexLineD_of_two h2' tR pm E₁ E₂ lR _).trans (Eq.trans ?_ (vertexLineD_of_two h2 t₀ pm E₁ E₂ l₀ _).symm)
    exact twoVertexLine_relabel t₀ tR hkin pm E₁ E₂ _ (hu h hh)
  unfold pairHardMatD
  rw [(tgtGluonReps_of_two h2).2]
  erw [(tgtGluonReps_of_two h2').2]
  simp only [List.map_nil, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  erw [key]
  rfl

end Two

/-! ### The graph `wilD` -/

/-- **[P4.h12.b.t.h9]** The gluon lines of `wilD`. -/
theorem twoTargetGluons_wilD (f : Fin nf) (anti sx sy : Bool) :
    TwoTargetGluons (wilD f anti sx sy) (12 : Fin 14) (8 : Fin 14) (13 : Fin 14) (11 : Fin 14) where
  pair₁ := rfl
  pair₂ := rfl
  ne := (by decide : (12 : Fin 14) ≠ 13)
  gluon h := by cases anti <;> fin_cases h <;> simp [FieldKind.dual]
  target₁ := rfl
  target₂ := rfl
  off₁ := by simp
  off₂ := by simp

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.t.h10]** Species are distinct at the vertices off the target, and quark species at every vertex. -/
theorem slots_wilD (f : Fin nf) (anti sx sy : Bool) (v : Fin 5) (g : FieldKind nf) (hv : v ≠ 0 ∨ ∃ f', g = .quark f') :
    ((hList (wilD f anti sx sy) v).filter fun h => (wilD f anti sx sy).g.field h = g).length ≤ 1 := by
  by_cases h0 : v = 0
  · obtain ⟨f', rfl⟩ := hv.resolve_left fun h => h h0
    subst h0
    by_cases hf : f = f'
    · subst hf
      cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, List.filter]
    · cases anti <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, List.filter, hf]
  · have hn : ((hList (wilD f anti sx sy) v).map (wilD f anti sx sy).g.field).Nodup := by
      cases anti <;> fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual] at h0 ⊢
    have h := List.nodup_iff_count_le_one.mp hn g
    rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
    exact (congrArg List.length (List.filter_congr fun a _ => by
      first | exact (beq_eq_decide _ _).symm | exact beq_eq_decide _ _ | rfl)).le.trans h

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.t.h11]** The colour factor of `wilD` transports along a relabelling. -/
theorem colorFactorD_wilD_relabel (f : Fin nf) (anti sx sy : Bool) (σV : Equiv.Perm (Fin (wilD f anti sx sy).g.nV))
    (σH : Equiv.Perm (Fin (wilD f anti sx sy).g.nH)) (t : Term (wilD f anti sx sy)) (t' : Term ((wilD f anti sx sy).relabel σV σH))
    (hkin : t'.kin = t.kin) (σ : Assign (wilD f anti sx sy)) :
    colorFactorD t' (fun e => σ (σH.symm e) : Assign ((wilD f anti sx sy).relabel σV σH)) = colorFactorD t σ := by
  have hfix : ∀ h, (wilD f anti sx sy).g.pair h ≠ h := by intro h; fin_cases h <;> simp (config := {decide := true})
  have hpair : ∀ h, pairColorFactor σ ((wilD f anti sx sy).g.pair h) = pairColorFactor σ h := by
    intro h
    unfold pairColorFactor
    cases anti <;> fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  have h0 : ∀ (G : CutGraph nf) (t : Term G) (τ : Assign G) (w : Fin G.g.nV), G.g.kind w = .target → vertexColorFactor t τ w = 1 := by
    intro G t τ w hw
    unfold vertexColorFactor
    simp only [hw, ite_true]
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix hpair]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  by_cases hv : v = (0 : Fin 5)
  · subst hv
    exact (h0 _ t σ _ rfl).trans (h0 _ t' _ _ (relabel_kind ..)).symm
  · exact (vertexColorFactor_unrelabel t t' hkin σ v (by fin_cases v <;> simp [isPdfOp])
      (by fin_cases v <;> simp) fun g => slots_wilD f anti sx sy v g (Or.inl hv)).symm

end OrderTwo

end DISFact
