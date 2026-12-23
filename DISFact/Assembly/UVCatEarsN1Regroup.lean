import DISFact.Assembly.UVCatEarsN1Integral
import DISFact.Assembly.UVCatEarsN4NotDIS

/-!
# [R.15a.3.E.h2n16] N1g, conditional on a [GE.19a] entry on every labelling

The ordinary part of the h2n sum regrouped over the labellings of the N1 skeletons, and the limit of the whole sum,
under the hypothesis `N1Entry`: the chosen routing of every labelling of an N1 skeleton has one [GE.19a] entry, a
vertex entry. **With the present root rule [GE.7a'] `N1Entry` is false** (the entry is missing on `19/60` of the
labellings, B67); the statements here do not claim it, and [R.15a.3.E.h2n] is not proved.
-/

namespace DISFact.CtGraphs

open DISFact.GE DISFact.CatEarsResidue MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n16a]** The two N1 skeletons: vertex correction on the left (`false`) or right (`true`) side. -/
def n1Rep (f g : Fin nf) : Bool → CutGraph nf
  | false => catEarsVertexLeftFG f g
  | true => catEarsVertexRightFG f g

/-- **[R.15a.3.E.h2n16b] The entry hypothesis:** on every labelling of an N1 skeleton the chosen routing has exactly
one [GE.19a] entry, a vertex entry. It is **false for the present [GE.7a']** (B67: `19/60` of the labellings have no
entry), so results that assume it say nothing about [R.15a.3.E.h2n] until the root rule is decided. -/
def N1Entry (nf : ℕ) : Prop :=
  ∀ (f g : Fin nf) (b : Bool), ∀ Γ ∈ labellings (n1Rep f g b),
    ∃ (R : MomentumRouting Γ) (u : Fin Γ.g.loops), GE.routing Γ = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩]

/-- **[R.15a.3.E.h2n16c]** Vertices of N1, vertex `L`: `qqg f` on the left, `current g` on the right. -/
theorem n1L_vertices (f g a : Fin nf) (v : Fin 5) :
    ((catEarsVertexLeftFG f g).g.kind v = .qqg a → a = f ∧ (catEarsVertexLeftFG f g).side v = true) ∧
      ((catEarsVertexLeftFG f g).g.kind v = .current a → (catEarsVertexLeftFG f g).side v = false → a = g) := by
  constructor
  · intro hv
    fin_cases v <;> simp at hv ⊢ <;> exact hv.symm
  · intro hv hs
    fin_cases v <;> simp at hv hs ⊢ <;> exact hv.symm

/-- **[R.15a.3.E.h2n16c]** Vertices of N1, vertex `R`: `qqg f` on the right, `current g` on the left. -/
theorem n1R_vertices (f g a : Fin nf) (v : Fin 5) :
    ((catEarsVertexRightFG f g).g.kind v = .qqg a → a = f ∧ (catEarsVertexRightFG f g).side v = false) ∧
      ((catEarsVertexRightFG f g).g.kind v = .current a → (catEarsVertexRightFG f g).side v = true → a = g) := by
  constructor
  · intro hv
    fin_cases v <;> simp at hv ⊢ <;> exact hv.symm
  · intro hv hs
    fin_cases v <;> simp at hv hs ⊢ <;> exact hv.symm

/-- **[R.15a.3.E.h2n16c]** The `qqg` vertices of an N1 skeleton have the flavour `f` and lie on the side of the
correction. -/
theorem hasVtx_n1Rep_qqg {f g a : Fin nf} {b s : Bool} (hv : HasVtx (n1Rep f g b) (.qqg a) s) : a = f ∧ s = !b := by
  obtain ⟨v, hv, rfl⟩ := hv
  match b, v, hv with
  | false, v, hv => exact (n1L_vertices f g a v).1 hv
  | true, v, hv => exact (n1R_vertices f g a v).1 hv

/-- **[R.15a.3.E.h2n16c]** The current vertex of an N1 skeleton on the other side has the flavour `g`. -/
theorem hasVtx_n1Rep_current {f g a : Fin nf} {b : Bool} (hv : HasVtx (n1Rep f g b) (.current a) b) : a = g := by
  obtain ⟨v, hv, hs⟩ := hv
  match b, v, hv, hs with
  | false, v, hv, hs => exact (n1L_vertices f g a v).2 hv hs
  | true, v, hv, hs => exact (n1R_vertices f g a v).2 hv hs

/-- **[R.15a.3.E.h2n16c]** Labelling classes of different N1 skeletons are disjoint (also at `f = g`). -/
theorem eq_of_mem_labellings_n1Rep {Γ : CutGraph nf} {f g f' g' : Fin nf} {b b' : Bool}
    (h : Γ ∈ labellings (n1Rep f g b)) (h' : Γ ∈ labellings (n1Rep f' g' b')) : f' = f ∧ g' = g ∧ b' = b := by
  classical
  have keyV : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → ∀ k s, HasVtx Γ k s ↔ HasVtx Γ₀ k s := by
    intro Γ₀ hΓ k s
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact hasVtx_relabel _ _ _ k s
  have q' : HasVtx (n1Rep f' g' b') (.qqg f') (!b') := by
    match b' with
    | false => exact ⟨(3 : Fin 5), rfl, rfl⟩
    | true => exact ⟨(3 : Fin 5), rfl, rfl⟩
  have c' : HasVtx (n1Rep f' g' b') (.current g') b' := by
    match b' with
    | false => exact ⟨(2 : Fin 5), rfl, rfl⟩
    | true => exact ⟨(1 : Fin 5), rfl, rfl⟩
  obtain ⟨e1, e2⟩ := hasVtx_n1Rep_qqg ((keyV h _ _).mp ((keyV h' _ _).mpr q'))
  have e3 : b' = b := by simpa using e2
  refine ⟨e1, ?_, e3⟩
  subst e3
  exact hasVtx_n1Rep_current ((keyV h _ _).mp ((keyV h' _ _).mpr c'))

/-- **[R.15a.3.E.h2n16d]** Rigidity through legs: if every vertex has a half-edge whose species and end kinds and sides
determine it, and half-edges are determined by both ends and the species, there are `nV! · nH!` labellings (two
vertices may have the same kind and side, cf. [P4.h8.h3]). -/
theorem card_labellings_of_rigid_legs (Γ₀ : CutGraph nf)
    (hV : ∀ v, ∃ h, Γ₀.g.vtx h = v ∧ ∀ h', Γ₀.g.field h' = Γ₀.g.field h →
      Γ₀.g.kind (Γ₀.g.vtx h') = Γ₀.g.kind (Γ₀.g.vtx h) →
      Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair h')) = Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair h)) → Γ₀.g.vtx h' = v)
    (hH : ∀ a b, Γ₀.g.vtx a = Γ₀.g.vtx b →
      Γ₀.g.vtx (Γ₀.g.pair a) = Γ₀.g.vtx (Γ₀.g.pair b) → Γ₀.g.field a = Γ₀.g.field b → a = b) :
    (labellings Γ₀).card = Nat.factorial Γ₀.g.nV * Nat.factorial Γ₀.g.nH := by
  classical
  have inj : Function.Injective
      fun σ : Equiv.Perm (Fin Γ₀.g.nV) × Equiv.Perm (Fin Γ₀.g.nH) => Γ₀.relabel σ.1 σ.2 := by
    rintro ⟨σV, σH⟩ ⟨τV, τH⟩ heq
    simp only at heq
    have hh := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nH then some ((Γ'.g.vtx ⟨n, h⟩ : ℕ), (Γ'.g.vtx (Γ'.g.pair ⟨n, h⟩) : ℕ), Γ'.g.field ⟨n, h⟩,
        Γ'.g.kind (Γ'.g.vtx ⟨n, h⟩), Γ'.g.kind (Γ'.g.vtx (Γ'.g.pair ⟨n, h⟩))) else none) heq
    have H : ∀ e : Fin Γ₀.g.nH, σV (Γ₀.g.vtx (σH.symm e)) = τV (Γ₀.g.vtx (τH.symm e)) ∧
        σV (Γ₀.g.vtx (Γ₀.g.pair (σH.symm e))) = τV (Γ₀.g.vtx (Γ₀.g.pair (τH.symm e))) ∧
        Γ₀.g.field (σH.symm e) = Γ₀.g.field (τH.symm e) ∧
        Γ₀.g.kind (Γ₀.g.vtx (σH.symm e)) = Γ₀.g.kind (Γ₀.g.vtx (τH.symm e)) ∧
        Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair (σH.symm e))) = Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair (τH.symm e))) := fun e => by
      have hu : (e : ℕ) < Γ₀.g.nH := e.isLt
      have := congrFun hh e.val
      simpa only [CutGraph.relabel, hu, ↓reduceDIte, Fin.eta, Option.some.injEq, Prod.mk.injEq,
        Equiv.symm_apply_apply, Fin.val_inj] using this
    have hσV : σV = τV := Equiv.ext fun v => by
      obtain ⟨h, hv, hd⟩ := hV v
      obtain ⟨a1, -, a3, a4, a5⟩ := H (σH h)
      rw [Equiv.symm_apply_apply] at a1 a3 a4 a5
      rw [hv, hd _ a3.symm a4.symm a5.symm] at a1
      exact a1
    subst hσV
    have hσH : σH.symm = τH.symm := Equiv.ext fun e => by
      obtain ⟨a1, a2, a3, -⟩ := H e
      exact hH _ _ (σV.injective a1) (σV.injective a2) a3
    rw [← σH.symm_symm, hσH, τH.symm_symm]
  rw [labellings, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- **[R.15a.3.E.h2n16d]** N1, vertex `L`, has `5! · 14!` labellings (also at `f = g`). -/
theorem card_labellings_n1L (f g : Fin nf) :
    (labellings (catEarsVertexLeftFG f g)).card = Nat.factorial 5 * Nat.factorial 14 := by
  refine card_labellings_of_rigid_legs (catEarsVertexLeftFG f g) (fun v => ?_) fun a b => ?_
  · refine ⟨(![0, 4, 6, 9, 11] : Fin 5 → Fin 14) v, by fin_cases v <;> rfl, fun h => ?_⟩
    fin_cases v <;> fin_cases h <;> simp
  · fin_cases a <;> fin_cases b <;> simp

/-- **[R.15a.3.E.h2n16d]** N1, vertex `R`, has `5! · 14!` labellings (also at `f = g`). -/
theorem card_labellings_n1R (f g : Fin nf) :
    (labellings (catEarsVertexRightFG f g)).card = Nat.factorial 5 * Nat.factorial 14 := by
  refine card_labellings_of_rigid_legs (catEarsVertexRightFG f g) (fun v => ?_) fun a b => ?_
  · refine ⟨(![0, 4, 6, 9, 11] : Fin 5 → Fin 14) v, by fin_cases v <;> rfl, fun h => ?_⟩
    fin_cases v <;> fin_cases h <;> simp
  · fin_cases a <;> fin_cases b <;> simp

/-- **[R.15a.3.E.h2n16d]** Each N1 skeleton has `5! · 14!` labellings (also at `f = g`). -/
theorem card_labellings_n1Rep (f g : Fin nf) (b : Bool) :
    (labellings (n1Rep f g b)).card = Nat.factorial 5 * Nat.factorial 14 := by
  match b with
  | false => exact card_labellings_n1L f g
  | true => exact card_labellings_n1R f g

/-- **[R.15a.3.E.h2n16e]** The gluon line of an N1 skeleton has no end at the target. -/
theorem exists_gluon_n1Rep (f g : Fin nf) (b : Bool) : ∃ h, (n1Rep f g b).g.field h = .gluon ∧
    (n1Rep f g b).g.kind ((n1Rep f g b).g.vtx h) ≠ .target ∧
      (n1Rep f g b).g.kind ((n1Rep f g b).g.vtx ((n1Rep f g b).g.pair h)) ≠ .target := by
  match b with
  | false =>
    have h : (catEarsVertexLeftFG f g).g.field (10 : Fin 14) = .gluon ∧
      (catEarsVertexLeftFG f g).g.kind ((catEarsVertexLeftFG f g).g.vtx (10 : Fin 14)) ≠ .target ∧
      (catEarsVertexLeftFG f g).g.kind ((catEarsVertexLeftFG f g).g.vtx
        ((catEarsVertexLeftFG f g).g.pair (10 : Fin 14))) ≠ .target := by simp
    exact ⟨(10 : Fin 14), h⟩
  | true =>
    have h : (catEarsVertexRightFG f g).g.field (10 : Fin 14) = .gluon ∧
      (catEarsVertexRightFG f g).g.kind ((catEarsVertexRightFG f g).g.vtx (10 : Fin 14)) ≠ .target ∧
      (catEarsVertexRightFG f g).g.kind ((catEarsVertexRightFG f g).g.vtx
        ((catEarsVertexRightFG f g).g.pair (10 : Fin 14))) ≠ .target := by simp
    exact ⟨(10 : Fin 14), h⟩

/-- **[R.15a.3.E.h2n16e]** Two families whose gluon lines all end at the target. -/
theorem gluon_target_of_families {Γ : CutGraph nf} (A B : Fin nf → Fin nf → CutGraph nf)
    (hA : ∀ f g h, (A f g).g.field h = .gluon →
      (A f g).g.kind ((A f g).g.vtx h) = .target ∨ (A f g).g.kind ((A f g).g.vtx ((A f g).g.pair h)) = .target)
    (hB : ∀ f g h, (B f g).g.field h = .gluon →
      (B f g).g.kind ((B f g).g.vtx h) = .target ∨ (B f g).g.kind ((B f g).g.vtx ((B f g).g.pair h)) = .target)
    (h : ∃ f g : Fin nf, Γ ∈ labellings (A f g) ∨ Γ ∈ labellings (B f g)) :
    ∀ h, Γ.g.field h = .gluon → Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
  obtain ⟨f, g, h | h⟩ := h
  · exact gluon_target_of_mem_labellings h (hA f g)
  · exact gluon_target_of_mem_labellings h (hB f g)

/-- **[R.15a.3.E.h2n16e]** No N1 labelling is an N2 labelling: its gluon line has no end at the target. -/
theorem not_catEarsN2_of_n1Rep {Γ : CutGraph nf} {f g : Fin nf} {b : Bool} (h : Γ ∈ labellings (n1Rep f g b)) :
    ¬ catEarsN2 Γ := by
  classical
  intro h2
  have hΓ := gluon_target_of_families catEarsTriangleLeftFG catEarsTriangleRightFG
    gluon_target_catEarsTriangleLeftFG gluon_target_catEarsTriangleRightFG h2
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.1 h
  have hback : n1Rep f g b ∈ labellings ((n1Rep f g b).relabel σV σH) :=
    Finset.mem_image.2 ⟨(σV.symm, σH.symm), Finset.mem_univ _, relabel_symm_relabel _ σV σH⟩
  obtain ⟨e, e1, e2, e3⟩ := exists_gluon_n1Rep f g b
  exact (gluon_target_of_mem_labellings hback hΓ e e1).elim e2 e3

/-- **[R.15a.3.E.h2n16f]** A property of the relabellings with an entry holds on the whole class, if all have one. -/
theorem forall_labellings_of_entry {Γ₀ : CutGraph nf} (P : CutGraph nf → Prop)
    (hP : ∀ σV σH (R : MomentumRouting (Γ₀.relabel σV σH)) (u : Fin (Γ₀.relabel σV σH).g.loops),
      GE.routing (Γ₀.relabel σV σH) = some R → GE.uvSubsOf R = [⟨u, .vertex⟩] → P (Γ₀.relabel σV σH))
    (hent : ∀ Γ ∈ labellings Γ₀, ∃ (R : MomentumRouting Γ) (u : Fin Γ.g.loops),
      GE.routing Γ = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩]) : ∀ Γ ∈ labellings Γ₀, P Γ := by
  classical
  intro Γ hΓ
  obtain ⟨R, u, hR, huv⟩ := hent Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.1 hΓ
  exact hP σV σH R u hR huv

/-- **[R.15a.3.E.h2n16f]** The UV value near `ε = 0` on every labelling of N1, vertex `L`, if all have an entry
(not true with the present [GE.7a'], B67). -/
theorem n1L_labellings_eventually {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr) (f g : Fin th.nf)
    (hent : ∀ Γ ∈ labellings (catEarsVertexLeftFG f g), ∃ (R : MomentumRouting Γ) (u : Fin Γ.g.loops),
      GE.routing Γ = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩]) :
    ∀ Γ ∈ labellings (catEarsVertexLeftFG f g), ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = poleFactor ε / ε * n1Residue th ct T f g i x Q μr :=
  forall_labellings_of_entry _
    (fun σV σH _ _ hR huv => n1L_remainderUVValueD_eventually hξ ct T hT f g i hx0 hx1 hQ hμ σV σH hR huv) hent

/-- **[R.15a.3.E.h2n16f]** The UV value near `ε = 0` on every labelling of N1, vertex `R`, if all have an entry
(not true with the present [GE.7a'], B67). -/
theorem n1R_labellings_eventually {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr) (f g : Fin th.nf)
    (hent : ∀ Γ ∈ labellings (catEarsVertexRightFG f g), ∃ (R : MomentumRouting Γ) (u : Fin Γ.g.loops),
      GE.routing Γ = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩]) :
    ∀ Γ ∈ labellings (catEarsVertexRightFG f g), ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = poleFactor ε / ε * n1Residue th ct T g f i x Q μr :=
  forall_labellings_of_entry _
    (fun σV σH _ _ hR huv => n1R_remainderUVValueD_eventually hξ ct T hT f g i hx0 hx1 hQ hμ σV σH hR huv) hent

/-- **[R.15a.3.E.h2n16f]** The residue on the class of `p = (f, g, b)`. -/
noncomputable def n1ClassResidue (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) (x Q μr : ℝ) (f g : Fin th.nf) : Bool → ℂ
  | false => n1Residue th ct T f g i x Q μr
  | true => n1Residue th ct T g f i x Q μr

/-- **[R.15a.3.E.h2n16f]** The UV value of every N1 labelling near `ε = 0`, under [R.15a.3.E.h2n16b]. -/
theorem n1Rep_remainderUVValueD_eventually {th : QCDTheory} (hent : N1Entry th.nf) (hξ : th.gaugeParam = 1)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr) (f g : Fin th.nf) (b : Bool) :
    ∀ Γ ∈ labellings (n1Rep f g b), ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
        poleFactor ε / ε * n1ClassResidue th ct T i x Q μr f g b := by
  match b with
  | false => exact n1L_labellings_eventually hξ ct T hT i hx0 hx1 hQ hμ f g (hent f g false)
  | true => exact n1R_labellings_eventually hξ ct T hT i hx0 hx1 hQ hμ f g (hent f g true)

/-- **[R.15a.3.E.h2n16g]** The N1 skeletons are in the h2n sum and have no counterterm vertex. -/
theorem n1Rep_mem (f g : Fin nf) (b : Bool) :
    n1Rep f g b ∈ disGraphs nf 2 ∧ ¬ Keep (n1Rep f g b) ∧ GE.hasCt (Γ := n1Rep f g b) = false := by
  have hL : GE.hasCt (Γ := catEarsVertexLeftFG f g) = false := by
    rw [GE.hasCt, List.any_eq_false]
    intro v _
    fin_cases v <;> simp [VertexKind.ctOrder]
  have hR : GE.hasCt (Γ := catEarsVertexRightFG f g) = false := by
    rw [GE.hasCt, List.any_eq_false]
    intro v _
    fin_cases v <;> simp [VertexKind.ctOrder]
  match b with
  | false => exact ⟨(catEarsVertexLeftFG_mem_disGraphs f g).1, (catEarsVertexLeftFG_mem_disGraphs f g).2, hL⟩
  | true => exact ⟨(catEarsVertexRightFG_mem_disGraphs f g).1, (catEarsVertexRightFG_mem_disGraphs f g).2, hR⟩

/-- **[R.15a.3.E.h2n16g]** Two families indexed by `Bool`. -/
theorem exists_class_of_or {Γ : CutGraph nf} (rep : Fin nf → Fin nf → Bool → CutGraph nf) {C : Prop} (hC : ¬ C)
    (h : (∃ f g, Γ ∈ labellings (rep f g false) ∨ Γ ∈ labellings (rep f g true)) ∨ C) :
    ∃ p : Fin nf × Fin nf × Bool, Γ ∈ labellings (rep p.1 p.2.1 p.2.2) := by
  rcases h with ⟨f, g, h | h⟩ | h
  · exact ⟨(f, g, false), h⟩
  · exact ⟨(f, g, true), h⟩
  · exact absurd h hC

open Classical in
/-- **[R.15a.3.E.h2n16g]** Under [R.15a.3.E.h2n16b] the ordinary non-N2 graphs of the h2n sum are exactly the N1
labellings: N4 is not DIS ([R.15a.3.E.h2n15b]). -/
theorem mem_ordinary_iff {th : QCDTheory} (hent : N1Entry th.nf) (Γ : CutGraph th.nf) :
    Γ ∈ (((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => GE.hasCt (Γ := Γ) = false ∧
          ((GE.routing Γ).any fun R => !(GE.uvSubsOf R).isEmpty) = true)).filter (fun Γ => ¬ catEarsN2 Γ) ↔
      ∃ p : Fin th.nf × Fin th.nf × Bool, Γ ∈ labellings (n1Rep p.1 p.2.1 p.2.2) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    have hD : Γ.IsDIS := by
      have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h3
      exact h3.1
    exact exists_class_of_or n1Rep (fun h => not_isDIS_of_catEarsN4 h hD) (catEarsN1_or_N4_of_not_catEarsN2 h1 h2)
  · rintro ⟨⟨f, g, b⟩, h⟩
    obtain ⟨R, u, hR, huv⟩ := hent f g b Γ h
    obtain ⟨hD, hk, hc⟩ := n1Rep_mem f g b
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩,
      not_catEarsN2_of_n1Rep h⟩
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD ⊢
      exact ⟨hD.1.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact hD.2⟩
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
      rw [keep_relabel]; exact hk
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
      rw [GE.hasCt_relabel]; exact hc
    · simp [hR, huv]

/-- **[R.15a.3.E.h2n16h]** Regrouping over the N1 labelling classes: a function with value `v p` on the class of `p`
sums to `Σ_p 5!14! · v p`. -/
theorem sum_n1Rep (S : Finset (CutGraph nf))
    (hS : ∀ Γ, Γ ∈ S ↔ ∃ p : Fin nf × Fin nf × Bool, Γ ∈ labellings (n1Rep p.1 p.2.1 p.2.2))
    (V : CutGraph nf → ℂ) (v : Fin nf × Fin nf × Bool → ℂ)
    (hV : ∀ p, ∀ Γ ∈ labellings (n1Rep p.1 p.2.1 p.2.2), V Γ = v p) :
    ∑ Γ ∈ S, V Γ = ∑ p, ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) * v p := by
  classical
  have e : S = Finset.univ.biUnion fun p : Fin nf × Fin nf × Bool => labellings (n1Rep p.1 p.2.1 p.2.2) := by
    ext Γ; simp only [hS, Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [e, Finset.sum_biUnion fun p _ q _ hpq => Finset.disjoint_left.mpr fun Γ h1 h2 => hpq (by
    obtain ⟨a, b, c⟩ := eq_of_mem_labellings_n1Rep h1 h2
    exact (Prod.ext a (Prod.ext b c)).symm)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl (hV p), Finset.sum_const, card_labellings_n1Rep, nsmul_eq_mul]

/-- **[R.15a.3.E.h2n16i]** The slope of the S8 value at `ε = 0`: `V₁` for `F1`, `r V₁` for `F2`. -/
theorem hasDerivAt_s8Value (i : StructFn) (r V₁ V₂ : ℂ) :
    HasDerivAt (fun ε => s8Value i r ε V₁ V₂) ((match i with | .F1 => 1 | .F2 => r) * V₁) 0 := by
  have h1 : HasDerivAt (fun ε : ℂ => (4 - 2 * ε) - 2) (-2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 4).sub_const 2
  have h2 : HasDerivAt (fun ε : ℂ => 2 / ((4 - 2 * ε) - 2)) 1 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (2 : ℂ)).div h1 (by norm_num)
    convert h using 1
    norm_num
  match i with
  | .F1 => exact h2.mul_const V₁
  | .F2 =>
    have h := (((h2.sub_const 1).const_mul r).mul_const V₁).add_const V₂
    simpa [s8Value] using h

open Classical in
/-- **[R.15a.3.E.h2n16] N1g, conditional:** if on every labelling of the N1 skeletons the chosen routing has its
[GE.19a] entry (`hent`, [R.15a.3.E.h2n16b]), the poles of the order-two non-`Keep` UV values cancel and the sum tends to
`−C_F · 3!8! · c_i Σ_{f,g} V_fg^{F1}`, `c_{F1} = 1`, `c_{F2} = r` ([R.15a.3.E.h2w82]). **The hypothesis `hent` fails on
`19/60` of the labellings with the present [GE.7a']** (B67), so this does not prove [R.15a.3.E.h2n]; it shows that
the entry on every labelling is all that is missing for the limit. -/
theorem tendsto_sum_notKeep_of_n1Entry {th : QCDTheory} (hent : N1Entry th.nf) (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0)
    (hμ : 0 < μr) :
    Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0)
      (𝓝 (-FR.CF * ∑ f : Fin th.nf, ∑ g : Fin th.nf, ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
        ((match i with | .F1 => 1 | .F2 => f2Ratio (disKin th ren.ct T .F1 x Q μr)) *
          catEarsTreeValueFG th ren.ct T f g .F1 x Q μr))) := by
  set r := f2Ratio (disKin th ren.ct T .F1 x Q μr) with hr
  let N : ℂ := ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ)
  let V : Fin th.nf → Fin th.nf → StructFn → ℂ := fun f g j => catEarsTreeValueFG th ren.ct T f g j x Q μr
  let W : ℂ → ℂ := fun ε => ∑ f : Fin th.nf, ∑ g : Fin th.nf, N * s8Value i r ε (V f g .F1) (V f g .F2)
  let v : Fin th.nf × Fin th.nf × Bool → ℂ := fun p =>
    n1ClassResidue th ren.ct T i x Q μr p.1 p.2.1 p.2.2
  let a : ℂ := ∑ p, ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) * v p
  have hW : HasDerivAt W (∑ f : Fin th.nf, ∑ g : Fin th.nf, N *
      ((match i with | .F1 => 1 | .F2 => r) * V f g .F1)) 0 :=
    HasDerivAt.fun_sum fun f _ => HasDerivAt.fun_sum fun g _ => (hasDerivAt_s8Value i r _ _).const_mul N
  have hW0 : W 0 = ∑ f : Fin th.nf, ∑ g : Fin th.nf, N * V f g i := by
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    match i with
    | .F1 =>
      change N * (2 / ((4 - 2 * (0 : ℂ)) - 2) * V f g .F1) = N * V f g .F1
      norm_num
    | .F2 =>
      change N * (r * (2 / ((4 - 2 * (0 : ℂ)) - 2) - 1) * V f g .F1 + V f g .F2) = N * V f g .F2
      norm_num
  have hres : (Real.pi : ℂ) * a = ((1 : ℝ) : ℂ) * FR.CF * W 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have h5 : ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    simp only [a, hW0, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [Fintype.sum_bool, v, n1ClassResidue, n1Residue, V, N]
    rw [catEarsTreeValueFG_eq_cut_add_cut th ren.ct T hT f g i hx0 hx1 Q μr]
    generalize ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ) = M at *
    generalize ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) = M'
    push_cast
    field_simp
    ring
  have hlim := tendsto_pair 1 a hW.differentiableAt hres
  rw [hW.deriv] at hlim
  have hord : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Fin th.nf × Bool, ∀ Γ ∈ labellings (n1Rep p.1 p.2.1 p.2.2),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε = poleFactor ε / ε * v p :=
    Filter.eventually_all.2 fun p => (Filter.eventually_all_finset _).2 fun Γ hΓ =>
      n1Rep_remainderUVValueD_eventually hent hξ ren.ct T hT i hx0 hx1 hQ hμ p.1 p.2.1 p.2.2 Γ hΓ
  have hct : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf, ren.ct (.ctCurrent f 1) ε = SE.msbarDelta2 1 ε :=
    Filter.eventually_all.2 fun f => (ct_oneLoop_eq_msbarDelta2 ren hren hfin f).mono fun ε h => by
      rw [h.1, hξ]
  refine Tendsto.congr' ?_ (by simpa [N, V] using hlim)
  filter_upwards [eventually_sum_notKeep_remainderUVValueD_two_eq ren.ct T hT i hx0 hx1 Q μr, hord, hct]
    with ε h1 h2 h3
  rw [h1, sum_n1Rep _ (mem_ordinary_iff hent) _ (fun p => poleFactor ε / ε * v p) h2, add_comm]
  congr 1
  · simp only [W, Finset.mul_sum, h3]
    rfl
  · simp only [a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

end DISFact.CtGraphs
