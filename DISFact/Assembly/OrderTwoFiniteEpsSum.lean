import DISFact.Assembly.OrderTwoFiniteEps
import DISFact.Assembly.OrderTwoAntiLadderSum
import DISFact.Assembly.OrderTwoAntiRealSum
import DISFact.Assembly.OrderTwoLadderSum
import DISFact.Assembly.HardKernelRegionCt
import DISFact.Assembly.HardKernelVertexNestedSum
import DISFact.Assembly.PdfTwoSum
import DISFact.Assembly.WilsonOneReal

/-!
# [P4.h15] The finite-`ε` identity at order two, from the class sums

`sum_regionTermValue_two_finiteEps`: the sum of all region values at order two is the weighted Born sum with the regulated PDF plus
the hard kernel on the tree PDF, near `ε = 0`. The class sums that are proved are used directly. Those still open are hypotheses
(`NOTES/prep-270-h15.md`):
* `RegionXClass` for the vertices (both flows) and the antiquark interference (#264);
* `RegionWClass`, two target gluons (#265).
-/

namespace DISFact.FiniteEps

open Filter Topology _root_.DISFact.GE _root_.DISFact.OrderTwo _root_.DISFact.CtGraphs _root_.DISFact.PartonicEval
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal _root_.DISFact.RegionLim _root_.DISFact.PdfTwo

variable {th : QCDTheory}

attribute [local irreducible] CtGraphs.labellings

/-! ### The regions of a class -/

section Regions

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h15.r1]** The target set of a graph with a skeleton is the region with empty content. -/
theorem targetSet_skel {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5} {J : Bool} {s : Fin 5 → Bool}
    (H : HasSkel Γ V F n J s) : (Finset.univ.filter fun v => Γ.g.kind v = .target) = skelSet V (false, false) := by
  ext v
  obtain ⟨j, rfl⟩ := H.bij.surjective v
  rw [mem_skelSet H.bij.injective, Finset.mem_filter, H.kind]
  refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rfl
    · exact absurd h.2 (skelKind_succ_ne F k)
  · fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- **[P4.h15.r2]** The number of collinear vertices of a content. -/
theorem card_skelSet {V : Fin 5 → Fin Γ.g.nV} (hV : Function.Injective V) (c : Bool × Bool) :
    (skelSet V c).card = 1 + (if c.1 then 1 else 0) + if c.2 then 1 else 0 := by
  have h : skelSet V c = (Finset.univ.filter fun j => contentSet c.1 c.2 j = true).map ⟨V, hV⟩ := by
    ext v
    simp only [skelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨j, h1, h2⟩ => ⟨j, h2, h1⟩, fun ⟨j, h1, h2⟩ => ⟨j, h2, h1⟩⟩
  rw [h, Finset.card_map]
  clear h
  revert c
  decide

/-- **[P4.h15.r3]** The content of a region. -/
theorem exists_content (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf} {S : OrderTwoShape} {anti : Bool}
    (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2]) (R : Region Γ) :
    ∃ c ∈ S.contents, R.A = skelSet V c := by
  obtain ⟨c, rfl⟩ := (skelRegion_bijective hD H).2 R
  exact ⟨c.1, c.2, rfl⟩

open Classical in
/-- **[P4.h15.r4]** The regions of a class graph by the number of collinear vertices: the target alone, two, or three. -/
theorem sum_region_split (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf} {S : OrderTwoShape} {anti : Bool}
    (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2]) (F : Region Γ → ℂ) :
    ∑ R, F R = (∑ R : Region Γ with R.A = Finset.univ.filter fun v => Γ.g.kind v = .target, F R) +
      (∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2), F R) +
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3), F R := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  obtain ⟨c, -, hR⟩ := exists_content hD H R
  have hc := card_skelSet H.bij.injective c
  have h0 := card_skelSet H.bij.injective (false, false)
  rw [targetSet_skel H, hR]
  rcases c with ⟨_ | _, _ | _⟩
  · rw [ite_eq_left rfl, ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc]; decide), add_zero, add_zero]
  all_goals
    rw [ite_eq_right (fun h => absurd (hc.symm.trans ((congrArg Finset.card h).trans h0)) (by decide)), hc]
    simp

end Regions

/-! ### The class sums -/

section Classes

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P4.h15.c.d1]** The region terms of all labellings of `Γ₀`. -/
noncomputable def regionSum (Γ₀ : CutGraph th.nf) (ε : ℂ) : ℂ :=
  ∑ Γ ∈ labellings Γ₀, ∑ R : Region Γ, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε

/-- **[P4.h15.c.d2]** The region terms with `n` collinear vertices, of all labellings of `Γ₀`. -/
noncomputable def regionCardSum (n : ℕ) (Γ₀ : CutGraph th.nf) (ε : ℂ) : ℂ :=
  ∑ Γ ∈ labellings Γ₀, ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = n),
    evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε

/-- **[P4.h15.c.h1]** A labelling of a representative is a DIS graph. -/
theorem isDIS_of_mem {S : OrderTwoShape} {f : Fin th.nf} {anti : Bool} {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (S.graph f f anti)) : Γ.IsDIS :=
  ((Set.Finite.mem_toFinset _).mp (labellings_subset (S.graph_mem_disGraphs f f anti) hΓ)).1

/-- **[P4.h15.c.h2]** A class sum by the number of collinear vertices. -/
theorem regionSum_eq (S : OrderTwoShape) (f : Fin th.nf) (anti : Bool) (ε : ℂ) :
    regionSum ct T i x Q μ (S.graph f f anti) ε =
      (∑ Γ ∈ labellings (S.graph f f anti), targetRegionD ct T i x Q μ Γ ε) +
        regionCardSum ct T i x Q μ 2 (S.graph f f anti) ε + regionCardSum ct T i x Q μ 3 (S.graph f f anti) ε := by
  unfold regionSum regionCardSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  refine (sum_region_split (isDIS_of_mem hΓ) H _).trans ?_
  unfold targetRegionD
  rfl

/-- **[P4.h15.c.h3]** Interference and vertex graphs have no region with three collinear vertices. -/
theorem regionCardSum_outer (m s : Bool) (f : Fin th.nf) (anti : Bool) (ε : ℂ) :
    regionCardSum ct T i x Q μ 3 ((OrderTwoShape.outer m s).graph f f anti) ε = 0 := by
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro R _ h3
  obtain ⟨c, hc, hR⟩ := exists_content (isDIS_of_mem hΓ) H R
  rw [hR, card_skelSet H.bij.injective] at h3
  simp only [OrderTwoShape.contents, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact absurd h3 (by decide)

/-- **[P4.h15.c.h4]** A class whose graphs have the region `{T}` only: the region sum is that of `T_{T} Γ`. -/
theorem regionSum_eq_targetTermD {S : OrderTwoShape} (hS : S.contents = [(false, false)]) (f : Fin th.nf) (anti : Bool) (ε : ℂ) :
    regionSum ct T i x Q μ (S.graph f f anti) ε = ∑ Γ ∈ labellings (S.graph f f anti), targetTermD ct T i x Q μ Γ ε := by
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  have hD := isDIS_of_mem hΓ
  have hu : ∀ R : Region Γ, R.A = Finset.univ.filter fun v => Γ.g.kind v = .target := fun R => by
    obtain ⟨c, hc, hR⟩ := exists_content hD H R
    rw [hS, List.mem_singleton] at hc
    rw [hR, hc, targetSet_skel H]
  let R₀ : Region Γ := skelRegion hD.wf H ⟨(false, false), by rw [hS]; exact List.mem_singleton.2 rfl⟩
  rw [Fintype.sum_eq_single R₀ fun R h => absurd (Subtype.ext ((hu R).trans (hu R₀).symm)) h]
  exact RegionCt.evalD_regionTermExpr_of_unique ct T hu i x Q μ R₀ ε

/-- **[P4.h15.c.h5]** The region terms `{T, x}`, `{T, y}` of the rung sum to `0`, both flows. -/
theorem regionCardSum_ladder (f : Fin th.nf) (anti : Bool) (ε : ℂ) :
    regionCardSum ct T i x Q μ 2 (OrderTwoShape.ladder.graph f f anti) ε = 0 := by
  obtain ⟨-, sx, sy, -⟩ := skelSet_id
  have key : ∀ {Γ : CutGraph th.nf}, Γ.IsDIS → ∀ {V : Fin 5 → Fin Γ.g.nV}, HasSkel Γ V (OrderTwoShape.ladder.flav f f)
      (OrderTwoShape.ladder.next anti) OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] → ∀ R : Region Γ, R.A.card = 2 →
      R.A = skelSet V (true, false) ∨ R.A = skelSet V (false, true) := fun hD V H R h2 => by
    obtain ⟨⟨a, b⟩, -, hR⟩ := exists_content hD H R
    rw [hR, card_skelSet H.bij.injective] at h2
    cases a <;> cases b
    exacts [absurd h2 (by decide), .inr hR, .inl hR, absurd h2 (by decide)]
  refine Finset.sum_eq_zero fun Γ hΓ => Finset.sum_eq_zero fun R hR => ?_
  have h2 := (Finset.mem_filter.1 hR).2
  cases anti
  · rw [show OrderTwoShape.ladder.graph f f false = ladderG f from (graph_eq f f).1] at hΓ
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    have h := key ((isDIS_real f).1.relabel σV σH) ((ladderG_hasSkel f).map (CutGraph.relabelIso (ladderG f) σV σH)) R h2
    refine evalD_regionTerm_rung_xy f σV σH ct T i x Q μ R ?_ ε
    rw [← sx, ← sy]
    exact h.imp (fun h => h.trans (skelSet_relabel f σV σH _)) fun h => h.trans (skelSet_relabel f σV σH _)
  · rw [show OrderTwoShape.ladder.graph f f true = (ladderG f).rev from ladderRep_true_eq f] at hΓ
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    have h := key ((isDIS_real f).1.rev.relabel σV σH) ((rev_hasSkel f).map (CutGraph.relabelIso (ladderG f).rev σV σH)) R h2
    refine evalD_regionTerm_rung_xy_anti ct T i x Q μ f σV σH R ?_ ε
    rw [← sx, ← sy]
    exact h.imp (fun h => h.trans (skelSet_relabel f σV σH _)) fun h => h.trans (skelSet_relabel f σV σH _)

/-- **[P4.h15.c.h6]** The antiquark representatives are the reversed quark ones ([P4.h13.anti.l.b1] for the rung). -/
theorem graph_true_eq_rev {nf : ℕ} (f : Fin nf) (S : OrderTwoShape) (hS : S.joined = true ∧ S.live = true) :
    S.graph f f true = (S.graph f f false).rev := by
  have key : ∀ (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool),
      repGraph p hp ![.quark f, .antiquark f] (fun _ => f) true sx sy =
        (repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy).rev := by
    intro p hp sx sy
    have hF : repField ![.quark f, .antiquark f] (fun _ => f) true =
        fun h => (repField ![.quark f, .antiquark f] (fun _ => f) false h).dual := by
      funext h; fin_cases h <;> rfl
    have : ∀ F F' : Fin 12 → FieldKind nf, F = F' →
        ({ (repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy) with
          g := { (repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy).g with field := F } } : CutGraph nf) =
        { (repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy) with
          g := { (repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy).g with field := F' } } := by
      rintro F _ rfl; rfl
    exact this _ _ hF
  rcases S with _ | ⟨_ | _, s⟩ | (_ | b) | c | ⟨_ | _⟩ | _ | _
  · exact key ..
  · exact key ..
  · exact key ..
  · exact key ..
  · exact absurd hS.2 (by decide +revert)
  · exact absurd hS.1 (by decide +revert)
  · exact absurd hS.2 (by decide)
  · exact absurd hS.2 (by decide)
  · exact absurd hS.2 (by decide)
  · exact absurd hS.2 (by decide)

end Classes

/-! ### The open classes -/

section Open

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P4.h15.c.d3]** The class value of the region terms `{T, x}` of an interference (`m ≠ s`) or vertex graph (`m = s`): `weight(x)`
times Born times the PDF class `mixed m s` [P4.h10.c.d42]. The form of [P4.h12.a2.l]. -/
def RegionXClass (f : Fin th.nf) (anti m s : Bool) : Prop :=
  ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
    (∑ Γ ∈ labellings ((OrderTwoShape.outer m s).graph f f anti),
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ labellings (mixG f anti m s), pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε

/-- **[P4.h15.c.d4]** The class value of the region term `T_{T} Γ` of the graphs with two target gluons: `weight(x)` times Born times the
PDF class `wilson c` [P4.h10.c.d43]. -/
def RegionWClass (f : Fin th.nf) (anti : Bool) (c : Option Bool) : Prop :=
  ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
    (∑ Γ ∈ labellings ((OrderTwoShape.wilson c).graph f f anti), targetTermD ct T i x Q μ Γ ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ labellings (wilG f anti c), pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε

variable {ct T i x Q μ} in
/-- **[P4.h15.c.h7]** [P4.h15.c.d3] with the names of the sums. -/
theorem RegionXClass.named {f : Fin th.nf} {anti m s : Bool} (h : RegionXClass ct T i x Q μ f anti m s) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), regionCardSum ct T i x Q μ 2 ((OrderTwoShape.outer m s).graph f f anti) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i) *
        classSum ct T (ladderParton f anti) ((PdfTwoShape.mixed m s).graph f anti) x μ ε := h

variable {ct T i x Q μ} in
/-- **[P4.h15.c.h8]** [P4.h15.c.d4] with the names of the sums. -/
theorem RegionWClass.named {f : Fin th.nf} {anti : Bool} {c : Option Bool} (h : RegionWClass ct T i x Q μ f anti c) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (∑ Γ ∈ labellings ((OrderTwoShape.wilson c).graph f f anti), targetTermD ct T i x Q μ Γ ε) =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i) *
        classSum ct T (ladderParton f anti) ((PdfTwoShape.wilson c).graph f anti) x μ ε := h

/-- **[P4.h15.c.h9]** [P4.h11.c] with the names of the sums. -/
theorem ladder_top_named (hG : th.gaugeParam = 1) (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : 0 < Q) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), regionCardSum ct T i x Q μ 3 (OrderTwoShape.ladder.graph f f anti) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i) *
        classSum ct T (ladderParton f anti) (PdfTwoShape.ladder.graph f anti) x μ ε :=
  sum_ladder_top_eq_pdfLadder ct hG T hT f anti i ⟨x, hx, hx1⟩ μ hQ.ne'

/-- **[P4.h15.c.d5]** The class values of the region terms `C_{T} Γ` for the antiquark flow of the interference graphs, the struck line and
the vertices: the statements [P4.h13.anti.s.l6], [P4.h13.anti.s.r6], [P4.h13.anti.s.t6], [P4.h13.anti.s.v2]. -/
structure AntiTargetClasses (f0 : ℂ → ℝ → ℂ) (f : Fin th.nf) : Prop where
  /-- interference, gluon from the left target leg -/
  outerLeft : (fun ε => ∑ Γ ∈ labellings (outerLeftG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
    ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerLeftG f).rev i Q μ ε) (f0 ε) x)
  /-- interference, gluon from the right target leg -/
  outerRight : (fun ε => ∑ Γ ∈ labellings (outerRightG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
    ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerRightG f).rev i Q μ ε) (f0 ε) x)
  /-- the struck line -/
  struck : (fun ε => ∑ Γ ∈ labellings (struckG f).rev, targetTermD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
    ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (struckG f).rev i Q μ ε) (f0 ε) x)
  /-- the two vertices -/
  vertex : (fun ε => (∑ Γ ∈ labellings (vertexG f).rev, targetRegionD ct T i x Q μ Γ ε) +
      ∑ Γ ∈ labellings (vertexRG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
    (i.weight x : ℂ) * (if i = .F1 then 1 / 2 else 1) *
      (2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) * f0 ε x

end Open

/-! ### One flavour and flow -/

section Flow

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P4.h15.f.h1]** The live shapes, written out. -/
theorem sum_liveShapes (g : OrderTwoShape → ℂ) :
    ∑ S ∈ liveShapes, g S = g .ladder + (g (.outer true false) + g (.outer false true)) +
      (g (.outer true true) + g (.outer false false)) + g (.struck none) +
      (g (.wilson (some true)) + g (.wilson none) + g (.wilson (some false))) := by
  have : liveShapes = {.ladder, .outer true false, .outer false true, .outer true true, .outer false false, .struck none,
      .wilson (some true), .wilson none, .wilson (some false)} := by decide
  rw [this]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- **[P4.h15.f.d1]** The four real kernels on a density. -/
noncomputable def realConv (f : Fin th.nf) (φ : ℝ → ℂ) (ε : ℂ) : ℂ :=
  conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) φ x +
    conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε) φ x +
    conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε) φ x +
    conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε) φ x

/-- **[P4.h15.f.d2]** The region terms of the classes without counterterm, one flavour and flow: Born times the order-two PDF graphs,
plus the real kernels and the vertices on the tree PDF. -/
def FlowValue (f0 : ℂ → ℝ → ℂ) (f : Fin th.nf) (anti : Bool) : Prop :=
  ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∑ S ∈ liveShapes, regionSum ct T i x Q μ (S.graph f f anti) ε =
    (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i *
        (∑ S : PdfTwoShape, classSum ct T (ladderParton f anti) (S.graph f anti) x μ ε) +
      (((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * realConv ct i x Q μ f (f0 ε) ε +
        (th.charge f : ℂ) ^ 2 * bornFactor i * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) * f0 ε x))

/-- **[P4.h15.f.h0]** The algebra of [P4.h15.f.h2], with one variable for each class sum: `s` region sums, `t` target terms, `q` PDF classes. -/
theorem flow_algebra {w B k1 k2 k3 k4 v n s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 q0 q1 q2 q3 q4 q6 q7 q8 : ℂ}
    (e0 : s0 = t0 + w * B * q0) (e1 : s1 = t1 + w * B * q1) (e2 : s2 = t2 + w * B * q2) (e3 : s3 = t3 + w * B * q3)
    (e4 : s4 = t4 + w * B * q4) (e5 : s5 = t5) (e6 : s6 = w * B * q6) (e7 : s7 = w * B * q7) (e8 : s8 = w * B * q8)
    (h0 : t0 = n * (w * k1)) (h1 : t1 = n * (w * k2)) (h2 : t2 = n * (w * k3)) (h5 : t5 = n * (w * k4))
    (h3 : t3 + t4 = w * v) :
    s0 + (s1 + s2) + (s3 + s4) + s5 + (s6 + s7 + s8) =
      w * (B * (q0 + (q1 + q2) + (q3 + q4) + (q6 + q7 + q8)) + (n * (k1 + k2 + k3 + k4) + v)) := by
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, h0, h1, h2, h5]
  linear_combination h3

/-- **[P4.h15.f.h2]** One flavour and flow at one `ε`, from the values of the class sums; `C` names the values of the PDF classes. -/
theorem flow_point (f : Fin th.nf) (anti : Bool) (ε : ℂ) (C : PdfTwoShape → ℂ) {k1 k2 k3 k4 e b V φ : ℂ} {n5 n12 : ℕ}
    (hx : ∀ m s, regionCardSum ct T i x Q μ 2 ((OrderTwoShape.outer m s).graph f f anti) ε = (i.weight x : ℂ) * (e * b) * C (.mixed m s))
    (hw : ∀ c, ∑ Γ ∈ labellings ((OrderTwoShape.wilson c).graph f f anti), targetTermD ct T i x Q μ Γ ε =
      (i.weight x : ℂ) * (e * b) * C (.wilson c))
    (top : regionCardSum ct T i x Q μ 3 (OrderTwoShape.ladder.graph f f anti) ε = (i.weight x : ℂ) * (e * b) * C .ladder)
    (l : ∑ Γ ∈ labellings (OrderTwoShape.ladder.graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      ((n5 * n12 : ℕ) : ℂ) * ((i.weight x : ℂ) * k1))
    (o : ∑ Γ ∈ labellings ((OrderTwoShape.outer true false).graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      ((n5 * n12 : ℕ) : ℂ) * ((i.weight x : ℂ) * k2))
    (r : ∑ Γ ∈ labellings ((OrderTwoShape.outer false true).graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      ((n5 * n12 : ℕ) : ℂ) * ((i.weight x : ℂ) * k3))
    (s : ∑ Γ ∈ labellings ((OrderTwoShape.struck none).graph f f anti), targetTermD ct T i x Q μ Γ ε =
      ((n5 * n12 : ℕ) : ℂ) * ((i.weight x : ℂ) * k4))
    (v : (∑ Γ ∈ labellings ((OrderTwoShape.outer true true).graph f f anti), targetRegionD ct T i x Q μ Γ ε) +
        ∑ Γ ∈ labellings ((OrderTwoShape.outer false false).graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      (i.weight x : ℂ) * b * (2 * (e * V)) * φ) :
    ∑ S ∈ liveShapes, regionSum ct T i x Q μ (S.graph f f anti) ε = (i.weight x : ℂ) * (e * b * (∑ S, C S) +
      ((n5 : ℂ) * (n12 : ℂ) * (k1 + k2 + k3 + k4) + e * b * (2 * V) * φ)) := by
  have eO : ∀ m s, regionSum ct T i x Q μ ((OrderTwoShape.outer m s).graph f f anti) ε =
      (∑ Γ ∈ labellings ((OrderTwoShape.outer m s).graph f f anti), targetRegionD ct T i x Q μ Γ ε) +
        (i.weight x : ℂ) * (e * b) * C (.mixed m s) := fun m s => by
    rw [regionSum_eq, regionCardSum_outer, hx, add_zero]
  have eL : regionSum ct T i x Q μ (OrderTwoShape.ladder.graph f f anti) ε =
      (∑ Γ ∈ labellings (OrderTwoShape.ladder.graph f f anti), targetRegionD ct T i x Q μ Γ ε) +
        (i.weight x : ℂ) * (e * b) * C .ladder := by
    rw [regionSum_eq, regionCardSum_ladder, top, add_zero]
  have eS := regionSum_eq_targetTermD ct T i x Q μ (S := .struck none) rfl f anti ε
  have eW : ∀ c, regionSum ct T i x Q μ ((OrderTwoShape.wilson c).graph f f anti) ε = (i.weight x : ℂ) * (e * b) * C (.wilson c) :=
    fun c => (regionSum_eq_targetTermD ct T i x Q μ (S := .wilson c) rfl f anti ε).trans (hw c)
  have v' := v.trans (show _ = (i.weight x : ℂ) * (e * b * (2 * V) * φ) by ring)
  rw [Nat.cast_mul] at l o r s
  obtain ⟨G, hG⟩ : ∃ G : OrderTwoShape → ℂ, ∀ S : OrderTwoShape, regionSum ct T i x Q μ (S.graph f f anti) ε = G S :=
    ⟨_, fun _ => rfl⟩
  rw [Finset.sum_congr rfl fun S _ => hG S, sum_liveShapes, sum_shapes]
  rw [hG] at eL eS
  simp only [hG] at eO eW
  exact flow_algebra eL (eO _ _) (eO _ _) (eO _ _) (eO _ _) eS (eW _) (eW _) (eW _) l o r s v'

/-- **[P4.h15.f.h3]** [P4.h15.f.d2] from the class sums, for either flow. -/
theorem flowValue_of_classes (hG : th.gaugeParam = 1) (hT : T.CollinearScaling) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (f0 : ℂ → ℝ → ℂ) (f : Fin th.nf) (anti : Bool)
    (hX : ∀ m s, RegionXClass ct T i x Q μ f anti m s) (hW : ∀ c, RegionWClass ct T i x Q μ f anti c)
    (tL : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∑ Γ ∈ labellings (OrderTwoShape.ladder.graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) (f0 ε) x))
    (tO : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∑ Γ ∈ labellings ((OrderTwoShape.outer true false).graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε) (f0 ε) x))
    (tR : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∑ Γ ∈ labellings ((OrderTwoShape.outer false true).graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε) (f0 ε) x))
    (tS : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∑ Γ ∈ labellings ((OrderTwoShape.struck none).graph f f anti), targetTermD ct T i x Q μ Γ ε =
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε) (f0 ε) x))
    (tV : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (∑ Γ ∈ labellings ((OrderTwoShape.outer true true).graph f f anti), targetRegionD ct T i x Q μ Γ ε) +
        ∑ Γ ∈ labellings ((OrderTwoShape.outer false false).graph f f anti), targetRegionD ct T i x Q μ Γ ε =
      (i.weight x : ℂ) * bornFactor i *
        (2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) * f0 ε x) :
    FlowValue ct T i x Q μ f0 f anti := by
  have hC : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ c, ∑ Γ ∈ labellings ((OrderTwoShape.wilson c).graph f f anti), targetTermD ct T i x Q μ Γ ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i) *
        classSum ct T (ladderParton f anti) ((PdfTwoShape.wilson c).graph f anti) x μ ε :=
    Filter.eventually_all.2 fun c => (hW c).named
  have hM : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ m s, regionCardSum ct T i x Q μ 2 ((OrderTwoShape.outer m s).graph f f anti) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i) *
        classSum ct T (ladderParton f anti) ((PdfTwoShape.mixed m s).graph f anti) x μ ε :=
    Filter.eventually_all.2 fun m => Filter.eventually_all.2 fun s => (hX m s).named
  refine (hM.and (hC.and ((ladder_top_named ct T i μ hG hT f anti hx hx1 hQ).and
    (tL.and (tO.and (tR.and (tS.and tV))))))).mono fun ε h => ?_
  obtain ⟨C, hC⟩ : ∃ C : PdfTwoShape → ℂ, ∀ S : PdfTwoShape, classSum ct T (ladderParton f anti) (S.graph f anti) x μ ε = C S :=
    ⟨_, fun _ => rfl⟩
  simp only [hC] at h
  rw [Finset.sum_congr rfl fun S _ => hC S]
  exact flow_point ct T i x Q μ f anti ε C
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

end Flow

/-! ### The two flows -/

section Flows

variable (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn) {x Q μ : ℝ}

/-- **[P4.h15.f.q]** The quark flow: only the vertices `{T, x}` and the graphs with two target gluons are assumed. -/
theorem flowValue_quark (hG : th.gaugeParam = 1) (hT : T.CollinearScaling) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (f : Fin th.nf) (hV : ∀ s, RegionXClass ren.ct T i x Q μ f false s s) (hW : ∀ c, RegionWClass ren.ct T i x Q μ f false c) :
    FlowValue ren.ct T i x Q μ (fun ε => ren.pdfBare T 0 (.quark f) μ ε) f false := by
  obtain ⟨g1, g2, g3, g4⟩ := graph_eq f f
  obtain ⟨g5, g6, -, -⟩ := graph_virt f f
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp))
  refine flowValue_of_classes ren.ct T i x Q μ hG hT hx hx1 hQ _ f false (fun m s => ?_) hW ?_ ?_ ?_ ?_ ?_
  · cases m <;> cases s
    · exact hV false
    · exact h1.mono fun ε hε => WilsonOne.sum_region_interference_right i ren.ct T hT μ hx hQ f hε
    · exact h1.mono fun ε hε => WilsonOne.sum_region_interference_left i ren.ct T hT μ hx hQ f hε
    · exact hV true
  · rw [g1]
    exact sum_targetRegionD_ladder i ren ren.ct T hT hx hx1 hQ hμ μ f
  · rw [g2]
    exact sum_targetRegionD_outerLeft i ren ren.ct T hT hx hx1 hQ hμ μ f
  · rw [g3]
    exact sum_targetRegionD_outerRight i ren ren.ct T hT hx hx1 hQ hμ μ f
  · rw [g4]
    exact sum_targetTermD_of_relabel (card_labellings_real f).2.2.2 fun σV σH =>
      evalD_struck_relabel_all i ren ren.ct T hT hx hx1 hQ hμ μ f σV σH
  · rw [g5, g6]
    exact sum_targetRegionD_vertex_pdfBare ren hG ren.ct T hT i hx hx1 hQ hμ μ f

/-- **[P4.h15.f.a]** The antiquark flow, from the open classes [P4.h15.c.d3]–[P4.h15.c.d5]; the rung is proved. -/
theorem flowValue_antiquark (hG : th.gaugeParam = 1) (hT : T.CollinearScaling) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (f : Fin th.nf) (hX : ∀ m s, RegionXClass ren.ct T i x Q μ f true m s) (hW : ∀ c, RegionWClass ren.ct T i x Q μ f true c)
    (hA : AntiTargetClasses ren.ct T i x Q μ (fun ε => ren.pdfBare T 0 (.antiquark f) μ ε) f) :
    FlowValue ren.ct T i x Q μ (fun ε => ren.pdfBare T 0 (.antiquark f) μ ε) f true := by
  obtain ⟨g1, g2, g3, g4⟩ := graph_eq f f
  obtain ⟨g5, g6, -, -⟩ := graph_virt f f
  have hr := fun (Γ : CutGraph th.nf) (h : Γ.g.gPower = 2) (ε : ℂ) => disOneLoop_rev th radialDimReg ren.ct hG f Γ h i Q μ ε
  have e1 := hr (ladderG f) (gPower_ladder f)
  have e2 := hr (outerLeftG f) ((Fin.sum_univ_five _).trans rfl)
  have e3 := hr (outerRightG f) ((Fin.sum_univ_five _).trans rfl)
  have e4 := hr (struckG f) ((Fin.sum_univ_five _).trans rfl)
  obtain ⟨a2, a3, a4, a5⟩ := hA
  have a1 := sum_targetRegionD_ladder_anti hG i ren ren.ct T hT hx hx1 hQ hμ μ f
  simp only [e1] at a1
  simp only [e2] at a2
  simp only [e3] at a3
  simp only [e4] at a4
  refine flowValue_of_classes ren.ct T i x Q μ hG hT hx hx1 hQ _ f true hX hW ?_ ?_ ?_ ?_ ?_
  · rw [graph_true_eq_rev f _ ⟨rfl, rfl⟩, g1]
    exact a1
  · rw [graph_true_eq_rev f _ ⟨rfl, rfl⟩, g2]
    exact a2
  · rw [graph_true_eq_rev f _ ⟨rfl, rfl⟩, g3]
    exact a3
  · rw [graph_true_eq_rev f _ ⟨rfl, rfl⟩, g4]
    exact a4
  · rw [graph_true_eq_rev f _ ⟨rfl, rfl⟩, graph_true_eq_rev f _ ⟨rfl, rfl⟩, g5, g6]
    exact a5

end Flows

/-! ### The identity -/

section Main

variable (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)

/-- **[P4.h15.t]** The counterterm classes at an `ε` with `δ₁ = δ₂`: `δ₂` times Born times the tree PDF, for each flavour and flow. -/
theorem sum_ct_classes (hG : th.gaugeParam = 1) (hT : T.CollinearScaling) (x : Set.Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : 0 < Q) (μ : ℝ)
    {ε : ℂ} (hε : ε ≠ 1) (hw : ∀ f : Fin th.nf, ren.ct (.ctCurrent f 1) ε = ren.ct (.ctQuark f 1) ε) :
    (∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ CtGraphs.curIdx, regionSum ren.ct T i x Q μ (CtGraphs.repAll p.1 p.2) ε) +
      ∑ p : Fin th.nf × Bool × Bool, regionSum ren.ct T i x Q μ (ctStruck p.1 p.2.1 p.2.2) ε =
    ∑ p : Fin th.nf × Bool, ren.ct (.ctQuark p.1 1) ε * ((i.weight x : ℂ) * ((th.charge p.1 : ℂ) ^ 2 * bornFactor i) *
      ren.pdfBare T 0 (HardKernel.fermion p.2 p.1) μ ε x) := by
  have h1 := (RegionCt.sum_regionTerm_ct_eq_classes ren T i x Q μ ε).symm.trans
    (RegionCt.sum_regionTerm_ct ren T hT hG i x hQ.ne' μ hε)
  have hb : ∀ (a : Bool) (f : Fin th.nf), RegionCt.bornValue T a f i x = (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * bornFactor i) *
      ren.pdfBare T 0 (HardKernel.fermion a f) μ ε x := fun a f => RegionCt.bornValue_eq_pdfBare ren T a f i μ x ε
  rw [Finset.sum_product, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  refine h1.trans (Finset.sum_congr rfl fun f _ => ?_)
  rw [hw f, hb, hb, Fintype.sum_bool]
  ring

/-- **[P4.h15.g]** One flavour and flow of the identity, at one `ε`, as algebra: `P` PDF graphs, `B2`, `R2` the bare and the regulated
PDF, `φ` the tree PDF, `δ` the quark field counterterm. -/
theorem point_algebra {w e b P δ φ B2 R2 z K r v L : ℂ} (hL : L = w * (e * b * P + (r + v)))
    (hB : B2 = P + δ * φ) (hR : R2 = B2 + z) (hK : r + v = e * b * z + e * K) :
    L + δ * (w * (e * b) * φ) = w * (e * b * R2 + e * K) := by
  rw [hL, hR, hB, hK]
  ring

/-- **[P4.h15.c.h10]** The four `{T}` class sums of the antiquark flow ([P4.h13.anti.s]). -/
theorem antiTargetClasses (hG : th.gaugeParam = 1) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (hμ : 0 < μ) (f : Fin th.nf) : AntiTargetClasses ren.ct T i x Q μ (fun ε => ren.pdfBare T 0 (.antiquark f) μ ε) f where
  outerLeft := sum_targetRegionD_outerLeft_anti hG i ren ren.ct T hT hx hx1 hQ hμ μ f
  outerRight := sum_targetRegionD_outerRight_anti hG i ren ren.ct T hT hx hx1 hQ hμ μ f
  struck := sum_targetTermD_struck_anti hG i ren ren.ct T hT hx hx1 hQ hμ μ f
  vertex := sum_targetRegionD_vertex_pdfBare_anti ren hG ren.ct T hT i hx hx1 hQ hμ μ f

/-- **[P4.h15] The finite-`ε` identity at order two**, for `0 < Q`, `0 < μ_r`, `x ∈ (0, 1)` in Feynman gauge: near `ε = 0` the region
values of the order-two DIS graphs sum to `weight(x)` times the Born sum with the regulated order-two PDF, plus `e_f²` times the hard
kernel [P4.h14.e7] on the bare tree PDF. Hypotheses beyond [H2], [H3]: the class sums still open, `hX` (#264) and `hW` (#265). -/
theorem sum_regionTermValue_two_finiteEps (hren : ren.Valid) (hG : th.gaugeParam = 1) (hT : T.CollinearScaling)
    (x : Set.Ioo (0 : ℝ) 1) {Q μr : ℝ} (hQ : 0 < Q) (hμr : 0 < μr) (μf : ℝ)
    (hX : ∀ (f : Fin th.nf) (anti m s : Bool), anti = true ∨ m = s → RegionXClass ren.ct T i x Q μr f anti m s)
    (hW : ∀ (f : Fin th.nf) (anti : Bool) (c : Option Bool), RegionWClass ren.ct T i x Q μr f anti c) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ disGraphs th.nf 2, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε =
        (i.weight x : ℂ) *
          (∑ a, (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) * ren.pdfRenEps T 2 a μf μr ε x +
            ∑ p : Fin th.nf × Bool, (th.charge p.1 : ℂ) ^ 2 *
              conv (HardKernel.hardKernel i μr μf (Q ^ 2) ε)
                (ren.pdfBare T 0 (if p.2 then .antiquark p.1 else .quark p.1) μr ε) x) := by
  have hF : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Bool,
      ∑ S ∈ liveShapes, regionSum ren.ct T i x Q μr (S.graph p.1 p.1 p.2) ε =
        (i.weight x : ℂ) * ((th.charge p.1 : ℂ) ^ 2 * bornFactor i *
            (∑ S : PdfTwoShape, classSum ren.ct T (HardKernel.fermion p.2 p.1) (S.graph p.1 p.2) x μr ε) +
          (((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
              realConv ren.ct i x Q μr p.1 (ren.pdfBare T 0 (HardKernel.fermion p.2 p.1) μr ε) ε +
            (th.charge p.1 : ℂ) ^ 2 * bornFactor i * (2 * PartonicV.vertexFormFactor radialDimReg μr (Q ^ 2) ε) *
              ren.pdfBare T 0 (HardKernel.fermion p.2 p.1) μr ε x)) := by
    refine Filter.eventually_all.2 fun ⟨f, a⟩ => ?_
    cases a
    · exact flowValue_quark ren T i hG hT x.2.1 x.2.2 hQ hμr f (fun s => hX f false s s (.inr rfl)) (hW f false)
    · exact flowValue_antiquark ren T i hG hT x.2.1 x.2.2 hQ hμr f (fun m s => hX f true m s (.inl rfl)) (hW f true)
        (antiTargetClasses ren T i hG hT x.2.1 x.2.2 hQ hμr f)
  obtain ⟨α, hα, hH⟩ := exists_pdfBare_holderAt ren T hT
  have hα' : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < α :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hα))
  have hne : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 1 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1))
  have hw : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf, ren.ct (.ctCurrent f 1) ε = ren.ct (.ctQuark f 1) ε :=
    Filter.eventually_all.2 fun f => hren.ct_ward f
  filter_upwards [hF, hα', hne, hw, eventually_pdfRenEps_two_fermion ren hren, self_mem_nhdsWithin] with ε hF hεα hε1 hw hP hε0
  have h1 : (∑ p ∈ liveShapes ×ˢ (Finset.univ : Finset (Fin th.nf × Bool)),
      regionSum ren.ct T i x Q μr (p.1.graph p.2.1 p.2.1 p.2.2) ε) =
      ∑ p : Fin th.nf × Bool, ∑ S ∈ liveShapes, regionSum ren.ct T i x Q μr (S.graph p.1 p.1 p.2) ε := Finset.sum_product_right ..
  refine ((sum_regionTermValue_two_eq ren T i x Q μr μf ε).trans (sum_regionTerm_two_eq_classes ren.ct T i x Q μr ε)).trans ?_
  refine (congrArg₂ (· + ·) h1 (sum_ct_classes ren T i hG hT x hQ μr hε1 hw)).trans ?_
  rw [sum_disTree_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨F, L, H⟩ := hH p.2 p.1 μr ε x x.2
  refine point_algebra (hF p) ?_ (hP T p.2 p.1 μf μr x) (sum_conv_real_add_vertex i th ren.ct p.1 hQ hμr hε0 H hεα μf |>.trans ?_)
  · rw [ren.pdfBare_two]
    refine congrArg₂ (· + ·) (sum_pdfGraphs_two_eq_classSum ren.ct hG T hT p.1 p.2 x.2.1 μr ε) (congrArg (· * _) ?_)
    obtain ⟨f, a⟩ := p
    cases a <;> rfl
  · rfl

end Main

end DISFact.FiniteEps
