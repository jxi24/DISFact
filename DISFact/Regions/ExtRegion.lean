import DISFact.Regions.Approximator
import DISFact.Regions.RegionDec
import DISFact.Graphs.GraphExprExamples

/-!
# Chapter 5 — Regions: labels with soft and several collinear directions

A region of a cut graph [RG.6] has one collinear subgraph `A` and one hard subgraph `H`. The full
picture has a soft subgraph `S` and one collinear subgraph for every direction (Collins 2011, §8.1.2,
p. 245). This file gives the labels for it, issue #378:

* `RegionRole ι`: soft, collinear to the direction `i : ι`, or hard, ordered by `S < coll i < H`;
  distinct directions are not comparable. The index type `ι` is a parameter: inclusive DIS uses
  {target, struck jet} ([ER.10]), other processes use more directions.
* `ExtLabel G ι`: a role for every vertex of a **forward** graph, so all cuts share it, with the
  pointwise order. This is the order `R ≤ R'` iff `A(R') ⊆ A(R)` of [RG.8] on labels without soft
  vertices and with one direction: [ER.7] proves that the existing regions embed.
* Whether a direction is *anchored* (its subgraph contains a target or a detected hadron) is separate
  data [ER.8]. It is not part of the role.

A label is only bookkeeping. No condition here says that a label is a leading region, and nothing here
changes `Region` or the approximator. The order is provisional for several jets
(`NOTES/plan-soft-jet-regions.md` D3).
-/

namespace DISFact

variable {nf : ℕ} {ι : Type*}

/-- **[ER.1] Role of a vertex:** soft, collinear to the direction `i`, or hard. -/
inductive RegionRole (ι : Type*) where
  /-- soft subgraph -/
  | soft : RegionRole ι
  /-- subgraph collinear to the direction `i` -/
  | coll (i : ι) : RegionRole ι
  /-- hard subgraph -/
  | hard : RegionRole ι
  deriving DecidableEq

namespace RegionRole

/-- **[ER.2] Order of roles:** `S < coll i < H`, and distinct directions are not comparable. A smaller
role has a smaller pinch surface and is subtracted first, as in [RG.8]. -/
instance : PartialOrder (RegionRole ι) where
  le r r' := r = r' ∨ r = soft ∨ r' = hard
  le_refl _ := .inl rfl
  le_trans a b c := by rintro (rfl | rfl | rfl) (rfl | h | rfl) <;> simp_all
  le_antisymm a b := by rintro (rfl | rfl | rfl) (h | h | h) <;> simp_all

/-- **[ER.2a]** Unfolding the order of roles. -/
theorem le_iff {r r' : RegionRole ι} : r ≤ r' ↔ r = r' ∨ r = soft ∨ r' = hard := Iff.rfl

/-- **[ER.2b]** The order of roles is decidable. -/
instance [DecidableEq ι] (r r' : RegionRole ι) : Decidable (r ≤ r') :=
  decidable_of_iff _ le_iff.symm

/-- **[ER.2c]** Soft is the smallest role. -/
instance : OrderBot (RegionRole ι) where
  bot := soft
  bot_le _ := .inr (.inl rfl)

/-- **[ER.2d]** Hard is the largest role. -/
instance : OrderTop (RegionRole ι) where
  top := hard
  le_top _ := .inr (.inr rfl)

/-- **[ER.2e]** Soft is below every direction. -/
theorem soft_lt_coll (i : ι) : (soft : RegionRole ι) < coll i :=
  lt_of_le_of_ne (.inr (.inl rfl)) (by simp)

/-- **[ER.2f]** Every direction is below hard. -/
theorem coll_lt_hard (i : ι) : (coll i : RegionRole ι) < hard :=
  lt_of_le_of_ne (.inr (.inr rfl)) (by simp)

/-- **[ER.2g]** Two directions are comparable only if they are equal. -/
theorem coll_le_coll_iff {i j : ι} : (coll i : RegionRole ι) ≤ coll j ↔ i = j := by
  simp [le_iff]

/-- **[ER.3] Role of an internal line from the roles of its two ends.**
Equal roles: the common role. A line with a hard end has the role of the other end (a collinear line
entering the hard part is collinear). A line with a soft end is soft. A line between two **different**
collinear directions is soft: this is a soft gluon exchanged between two jets, or between the target
and a jet (Collins 2011, §5.5.10). -/
def line [DecidableEq ι] : RegionRole ι → RegionRole ι → RegionRole ι
  | hard, r => r
  | r, hard => r
  | coll i, coll j => if i = j then coll i else soft
  | _, _ => soft

/-- **[ER.3a]** The role of a line does not depend on the order of its ends. -/
theorem line_comm [DecidableEq ι] (r r' : RegionRole ι) : line r r' = line r' r := by
  cases r <;> cases r' <;> simp only [line]
  split_ifs <;> simp_all

/-- **[ER.3b]** A line between two different collinear directions is soft. -/
theorem line_coll_coll [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    line (coll i) (coll j) = soft := by simp [line, h]

/-- **[ER.3c] The role of a line is the greatest lower bound of the roles of its ends.** This fixes the
rule [ER.3] by the order [ER.2]: the line has the largest role that is not above either end. -/
theorem isGLB_line [DecidableEq ι] (r r' : RegionRole ι) : IsGLB {r, r'} (line r r') := by
  have hl : line r r' ≤ r ∧ line r r' ≤ r' := by
    cases r <;> cases r' <;> simp only [line, le_iff] <;> (try split_ifs) <;> simp_all
  refine ⟨?_, fun x hx => ?_⟩
  · rintro y (rfl | rfl)
    exacts [hl.1, hl.2]
  · have h1 : x ≤ r := hx (by simp)
    have h2 : x ≤ r' := hx (by simp)
    clear hx hl
    revert h1 h2
    cases r <;> cases r' <;> cases x <;> simp only [line, le_iff] <;> (try split_ifs) <;>
      simp_all

end RegionRole

/-- **[ER.4] Extended label** of a forward graph: a role for every vertex, with the pointwise order.
The label does not refer to a cut. -/
abbrev ExtLabel (G : FGraph nf) (ι : Type*) : Type _ := Fin G.nV → RegionRole ι

namespace ExtLabel

variable {G : FGraph nf}

/-- **[ER.4a]** The vertices of a given role. -/
def part [DecidableEq ι] (L : ExtLabel G ι) (r : RegionRole ι) : Finset (Fin G.nV) :=
  Finset.univ.filter fun v => L v = r

/-- **[ER.4b]** Membership in the part of a given role. -/
theorem mem_part [DecidableEq ι] (L : ExtLabel G ι) (r : RegionRole ι) (v : Fin G.nV) :
    v ∈ L.part r ↔ L v = r := by simp [part]

/-- **[ER.5] Role of the line** through the half-edge `h`, from the roles of its two ends [ER.3]. -/
def lineRole [DecidableEq ι] (L : ExtLabel G ι) (h : Fin G.nH) : RegionRole ι :=
  RegionRole.line (L (G.vtx h)) (L (G.vtx (G.pair h)))

/-- **[ER.5a]** Both half-edges of a line give the same role. -/
theorem lineRole_pair [DecidableEq ι] (L : ExtLabel G ι) (h : Fin G.nH) :
    L.lineRole (G.pair h) = L.lineRole h := by
  rw [lineRole, lineRole, G.pair_invol, RegionRole.line_comm]

end ExtLabel

namespace Region

variable {Γ : CutGraph nf}

/-- **[ER.6] Label of an existing region:** the vertices of `A(R)` are collinear to the direction
`t`, all others are hard. -/
def toExt (t : ι) (R : Region Γ) : ExtLabel Γ.g ι := fun v => if v ∈ R.A then .coll t else .hard

/-- **[ER.6a]** The label recovers the collinear subgraph. -/
theorem part_toExt [DecidableEq ι] (t : ι) (R : Region Γ) : (R.toExt t).part (.coll t) = R.A := by
  ext v
  rw [ExtLabel.mem_part, toExt]
  split_ifs with h <;> simp [h]

/-- **[ER.7a]** The order of labels is the region order [RG.8]: `R ≤ R'` iff `A(R') ⊆ A(R)`. -/
theorem toExt_le_iff (t : ι) (R R' : Region Γ) : R.toExt t ≤ R'.toExt t ↔ R ≤ R' := by
  rw [Region.le_iff, Pi.le_def]
  refine forall_congr' fun v => ?_
  simp only [toExt]
  split_ifs with h h' h' <;> simp [RegionRole.le_iff, h, h']

/-- **[ER.7] The regions of a cut graph embed into the extended labels** of its forward graph, with
their order. There is no condition on the graph or the region. -/
def toExtEmbedding (t : ι) : Region Γ ↪o ExtLabel Γ.g ι :=
  OrderEmbedding.ofMapLEIff (toExt t) (toExt_le_iff t)

/-- **[ER.7b]** The label of an existing region has no soft vertex and no direction other than `t`. -/
theorem toExt_eq_or (t : ι) (R : Region Γ) (v : Fin Γ.g.nV) :
    R.toExt t v = .coll t ∨ R.toExt t v = .hard := by
  unfold toExt; split_ifs <;> simp

/-- **[ER.7c]** An existing region has no soft line. -/
theorem lineRole_toExt_ne_soft [DecidableEq ι] (t : ι) (R : Region Γ) (h : Fin Γ.g.nH) :
    (R.toExt t).lineRole h ≠ .soft := by
  unfold ExtLabel.lineRole
  rcases R.toExt_eq_or t (Γ.g.vtx h) with h1 | h1 <;>
    rcases R.toExt_eq_or t (Γ.g.vtx (Γ.g.pair h)) with h2 | h2 <;>
    simp [h1, h2, RegionRole.line]

/-- **[ER.7d]** An attachment of `A(R)` to the hard part [RG.2] is a line collinear to `t`. -/
theorem lineRole_toExt_attachment [DecidableEq ι] (t : ι) (R : Region Γ) {s : Bool}
    {h : Fin Γ.g.nH} (hh : h ∈ Γ.attachments R.A s) : (R.toExt t).lineRole h = .coll t := by
  simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and] at hh
  simp [ExtLabel.lineRole, toExt, hh.1, hh.2.1, RegionRole.line]

end Region

/-- **[ER.8] Anchored directions.** `site v` says that the vertex `v` is a target or a detected
hadron; `anchored i` that the direction `i` contains one. The two are independent data; this structure
says that they fit together for the label `L`: every site lies in an anchored direction, and every
anchored direction contains a site. A cancellation in the sum over cuts may be stated only for
directions that are not anchored (Collins 2011, §12.7). -/
structure ExtLabel.AnchoredBy {G : FGraph nf} (L : ExtLabel G ι) (site : Fin G.nV → Prop)
    (anchored : ι → Prop) : Prop where
  /-- every target or detected hadron lies in an anchored direction -/
  site_mem : ∀ v, site v → ∃ i, anchored i ∧ L v = .coll i
  /-- every anchored direction contains a target or detected hadron -/
  exists_site : ∀ i, anchored i → ∃ v, site v ∧ L v = .coll i

/-- **[ER.8a]** For the label of an existing region with a target vertex, the anchored direction is
the target direction `t`, and only it. -/
theorem Region.toExt_anchoredBy {Γ : CutGraph nf} (t : ι) (R : Region Γ)
    (hT : ∃ v, Γ.g.kind v = .target) :
    (R.toExt t).AnchoredBy (fun v => Γ.g.kind v = .target) (fun i => i = t) where
  site_mem v hv := ⟨t, rfl, ite_eq_left (R.2.target_mem v hv)⟩
  exists_site i hi := by
    obtain ⟨v, hv⟩ := hT
    exact ⟨v, hv, by rw [hi]; exact ite_eq_left (R.2.target_mem v hv)⟩

/-! ### Inclusive DIS: the vertex graph -/

/-- **[ER.10] Collinear directions of inclusive DIS:** the target and the struck jet. -/
inductive DISDirection where
  /-- collinear to the target -/
  | target
  /-- collinear to the struck quark -/
  | struck
  deriving DecidableEq

/-- **[ER.10a]** In inclusive DIS only the target direction is anchored. -/
def DISDirection.anchored (i : DISDirection) : Prop := i = .target

namespace GE

/-- **[ER.11] Real cut of the vertex graph:** the forward graph of [GE.25] with the struck-side
vertex `4` on the right, so that the struck quark `1`–`4` and the gluon `3`–`4` are cut. The cut of
[GE.25] is the virtual one, where only the struck quark `4`–`2` is cut. -/
abbrev vertexCorrReal (f : Fin nf) : CutGraph nf :=
  ⟨(vertexCorrLeft f).g, ![true, true, false, true, false]⟩

/-- **[ER.11a]** The real cut is a DIS cut graph. -/
theorem vertexCorrReal_isDIS (f : Fin nf) : (vertexCorrReal f).IsDIS where
  wf := (vertexCorrLeft_isDIS f).wf
  one_target := (vertexCorrLeft_isDIS f).one_target
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all⟩
  no_eikonal := by intro v; fin_cases v <;> simp
  no_pdfOp := by intro v a; fin_cases v <;> simp
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  target_cut := by
    intro v hv s; fin_cases v <;> simp at hv
    cases s; exacts [⟨4, rfl, rfl⟩, ⟨2, rfl, rfl⟩]
  photon_reach := by
    intro v hv; fin_cases v
    · simp at hv
    · exact ⟨1, f, rfl, .refl⟩
    · exact ⟨2, f, rfl, .refl⟩
    · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 0, rfl, rfl⟩⟩
    · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩
  no_target_leg := CutGraph.noTargetLegCorrection_of_rung _ (x := (3 : Fin 5)) (y := (4 : Fin 5))
    (l := (0 : Fin 12)) (l' := (9 : Fin 12)) (m := (10 : Fin 12)) (by simp)
    (by intro v hv; fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢) (by simp) (by simp)
    rfl rfl rfl rfl (by simp) (by simp) (by simp [CutGraph.LegVertexOK])
    (by simp [CutGraph.LegVertexOK])

/-- **[ER.11b]** The real cut is in `disGraphs nf 2`. -/
theorem vertexCorrReal_mem_disGraphs (f : Fin nf) : vertexCorrReal f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨vertexCorrReal_isDIS f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[ER.11c]** Membership in the cuts of a forward graph [RG.12c]. -/
theorem side_mem_cutsOf {k : ℕ} {Γ : CutGraph nf} (h : Γ ∈ disGraphs nf k) :
    Γ.side ∈ cutsOf nf k Γ.g := by
  classical
  simpa [cutsOf] using h

/-- **[ER.11d]** The virtual and the real cut are two different cuts [RG.12c] of one forward graph. -/
theorem vertexCorr_cuts (f : Fin nf) :
    (vertexCorrLeft f).side ∈ cutsOf nf 2 (vertexCorrLeft f).g ∧
      (vertexCorrReal f).side ∈ cutsOf nf 2 (vertexCorrLeft f).g ∧
      (vertexCorrLeft f).side ≠ (vertexCorrReal f).side :=
  ⟨side_mem_cutsOf (vertexCorrLeft_mem_disGraphs f),
    side_mem_cutsOf (vertexCorrReal_mem_disGraphs f),
    fun h => by simpa using congrFun h (4 : Fin 5)⟩

/-- **[ER.12] Labels of the vertex graph** [GE.25]: the target vertex `0` is target-collinear, the
photon vertices `1`, `2` are hard, and the two ends of the gluon, `3` (target side) and `4` (struck
side), have the roles `a` and `b`. -/
def vertexLabel (f : Fin nf) (a b : RegionRole DISDirection) :
    ExtLabel (vertexCorrLeft f).g DISDirection :=
  ![.coll .target, .hard, .hard, a, b]

/-- **[ER.12S]** Soft gluon: vertex `3` target-collinear, vertex `4` in the struck jet. -/
def vertexSoft (f : Fin nf) := vertexLabel f (.coll .target) (.coll .struck)

/-- **[ER.12A]** Gluon collinear to the target. -/
def vertexTarget (f : Fin nf) := vertexLabel f (.coll .target) .hard

/-- **[ER.12J]** Gluon collinear to the struck quark. -/
def vertexJet (f : Fin nf) := vertexLabel f .hard (.coll .struck)

/-- **[ER.12H]** Hard gluon. -/
def vertexHard (f : Fin nf) := vertexLabel f .hard .hard

/-- **[ER.12a]** The labels of the vertex graph are ordered as the roles of the two gluon ends. -/
theorem vertexLabel_le_iff (f : Fin nf) (a b a' b' : RegionRole DISDirection) :
    vertexLabel f a b ≤ vertexLabel f a' b' ↔ a ≤ a' ∧ b ≤ b' := by
  constructor
  · intro h; exact ⟨h (3 : Fin 5), h (4 : Fin 5)⟩
  · rintro ⟨h1, h2⟩ v
    fin_cases v
    exacts [le_rfl, le_rfl, le_rfl, h1, h2]

/-- **[ER.13] Order of the four labels:** `S < A < H`, `S < J < H`, and `A`, `J` are not comparable
(the hierarchy of the Sudakov form factor, Collins 2011, §10.3.3). -/
theorem vertex_order (f : Fin nf) :
    vertexSoft f < vertexTarget f ∧ vertexSoft f < vertexJet f ∧ vertexTarget f < vertexHard f ∧
      vertexJet f < vertexHard f ∧ ¬ vertexTarget f ≤ vertexJet f ∧
      ¬ vertexJet f ≤ vertexTarget f := by
  have key : ∀ a b a' b', vertexLabel f a b < vertexLabel f a' b' ↔
      (a ≤ a' ∧ b ≤ b') ∧ ¬ (a' ≤ a ∧ b' ≤ b) := fun a b a' b' => by
    rw [lt_iff_le_not_ge]
    exact and_congr (vertexLabel_le_iff f _ _ _ _) (not_congr (vertexLabel_le_iff f _ _ _ _))
  exact ⟨(key _ _ _ _).2 (by decide), (key _ _ _ _).2 (by decide), (key _ _ _ _).2 (by decide),
    (key _ _ _ _).2 (by decide), fun h => absurd ((vertexLabel_le_iff f _ _ _ _).1 h) (by decide),
    fun h => absurd ((vertexLabel_le_iff f _ _ _ _).1 h) (by decide)⟩

/-- **[ER.14] Role of the gluon** `3`–`4` for the four labels: soft, target-collinear,
struck-collinear, hard. The soft gluon has no soft vertex: it runs between two directions. -/
theorem vertex_gluon_role (f : Fin nf) :
    (vertexSoft f).lineRole (10 : Fin 12) = .soft ∧
      (vertexTarget f).lineRole (10 : Fin 12) = .coll .target ∧
      (vertexJet f).lineRole (10 : Fin 12) = .coll .struck ∧
      (vertexHard f).lineRole (10 : Fin 12) = .hard := ⟨rfl, rfl, rfl, rfl⟩

/-- **[ER.14a]** For each of the four labels only the target direction is anchored. -/
theorem vertexLabel_anchoredBy (f : Fin nf) (a b : RegionRole DISDirection) :
    (vertexLabel f a b).AnchoredBy (fun v => (vertexCorrLeft f).g.kind v = .target)
      DISDirection.anchored where
  site_mem v hv := by
    refine ⟨.target, rfl, ?_⟩
    fin_cases v <;> simp at hv
    rfl
  exists_site i hi := ⟨(0 : Fin 5), rfl, by rw [show i = .target from hi]; rfl⟩

/-- **[ER.15a]** `{target, 3}` is a region of the virtual cut. -/
theorem vertexCorrLeft_isRegion_target (f : Fin nf) :
    (vertexCorrLeft f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  have hT : (vertexCorrLeft f).attachments ({0, 3} : Finset (Fin 5)) true = {0, 10} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexCorrLeft f).attachments ({0, 3} : Finset (Fin 5)) false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexCorrLeft f).targetLegs true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexCorrLeft f).targetLegs false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩)
          ⟨by simp, by simp, 8, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        simp_all [CutGraph.isQuarkLike]
    attach_not_cut := by
      intro s h hh hq
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> simp_all [CutGraph.IsCut, CutGraph.isQuarkLike]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[ER.15b]** `{target}` is a region of the real cut. -/
theorem vertexCorrReal_isRegion (f : Fin nf) :
    (vertexCorrReal f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (vertexCorrReal f).attachments ({0} : Finset (Fin 5)) true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexCorrReal f).attachments ({0} : Finset (Fin 5)) false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexCorrReal f).targetLegs true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexCorrReal f).targetLegs false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩)
          ⟨by simp, by simp, 8, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 6, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        simp_all [CutGraph.isQuarkLike]
    attach_not_cut := by
      intro s h hh hq
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> simp_all [CutGraph.IsCut, CutGraph.isQuarkLike]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[ER.15c]** `{target, 3}` is a region of the real cut. The gluon is a cut line from `A` to `H`, which
[RG.5] allows (B29 (a)). -/
theorem vertexCorrReal_isRegion_target (f : Fin nf) :
    (vertexCorrReal f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  have hT : (vertexCorrReal f).attachments ({0, 3} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexCorrReal f).attachments ({0, 3} : Finset (Fin 5)) false = {4, 10} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexCorrReal f).targetLegs true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexCorrReal f).targetLegs false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩)
          ⟨by simp, by simp, 8, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        simp_all [CutGraph.isQuarkLike]
    attach_not_cut := by
      intro s h hh hq
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> simp_all [CutGraph.IsCut, CutGraph.isQuarkLike]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[ER.15] The existing regions on both cuts are the labels `H` and `A`.** `{target}` gives `H` and
`{target, 3}` gives `A`, with the same label on the virtual and the real cut. -/
theorem vertex_toExt (f : Fin nf) :
    Region.toExt DISDirection.target (⟨_, vertexCorrLeft_isRegion f⟩ : Region (vertexCorrLeft f)) =
        vertexHard f ∧
      Region.toExt DISDirection.target
        (⟨_, vertexCorrLeft_isRegion_target f⟩ : Region (vertexCorrLeft f)) = vertexTarget f ∧
      Region.toExt DISDirection.target
        (⟨_, vertexCorrReal_isRegion f⟩ : Region (vertexCorrReal f)) = vertexHard f ∧
      Region.toExt DISDirection.target
        (⟨_, vertexCorrReal_isRegion_target f⟩ : Region (vertexCorrReal f)) = vertexTarget f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext v; fin_cases v <;> rfl

/-- **[ER.16] The labels `S` and `J` are new:** no existing region of a cut of the vertex graph has
one of them. -/
theorem vertex_soft_jet_new (f : Fin nf) (s : Fin 5 → Bool)
    (R : Region (⟨(vertexCorrLeft f).g, s⟩ : CutGraph nf)) :
    R.toExt DISDirection.target ≠ vertexSoft f ∧ R.toExt DISDirection.target ≠ vertexJet f := by
  constructor <;> intro h <;>
  · have h4 := congrFun h (4 : Fin 5)
    rcases R.toExt_eq_or DISDirection.target (4 : Fin 5) with h' | h' <;> rw [h'] at h4 <;>
      simp [vertexSoft, vertexJet, vertexLabel] at h4

end GE

end DISFact
