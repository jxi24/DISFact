import DISFact.Assembly.WilsonOnePdfMatch
import DISFact.Assembly.WilsonOnePdfReal
import DISFact.Assembly.PdfTwoSum

/-!
# [P4.h12.a] The region terms with one target gluon, by classes

The class `outer m s` of DIS graphs (gluon between the quark line at the target on the side `m` and the struck line on the side `s`) has the partner
`mixed m s` among the PDF graphs [P4.h10.c]: vertex cuts `m = s` for both flows, interference cuts `m ≠ s` for the quark flow. For the antiquark
flow of the interference cuts the PDF side is evaluated here ([P4.h12.a.w]), the DIS side is open.
-/

namespace DISFact.WilsonOne

open _root_.DISFact.GE _root_.DISFact.OrderTwo _root_.DISFact.CtGraphs _root_.DISFact.HardKernelReal CutGraph _root_.DISFact.DR
  _root_.DISFact.RegionReal

/-- **[P4.h12.a.c.h1b]** Graphs that are relabellings of each other have the same class. -/
theorem labellings_eq_of_both {nf : ℕ} {Γ Γ₀ : CutGraph nf} (h1 : ∃ σV σH, Γ = Γ₀.relabel σV σH) (h2 : ∃ σV σH, Γ₀ = Γ.relabel σV σH) :
    labellings Γ = labellings Γ₀ := by
  have mem : ∀ {A B : CutGraph nf}, (∃ σV σH, A = B.relabel σV σH) → A ∈ labellings B := by
    classical
    rintro A B ⟨σV, σH, rfl⟩
    exact Finset.mem_image.2 ⟨(σV, σH), Finset.mem_univ _, rfl⟩
  exact Finset.Subset.antisymm (labellings_subset_of_mem (mem h1)) (labellings_subset_of_mem (mem h2))

attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h12.a.c.h1]** The half-edge maps between `outer s s` and `vertexLeft`, `vertexRight` are bijective. -/
theorem bij_outer_vertex : Function.Bijective (![0, 1, 6, 7, 8, 2, 3, 9, 10, 11, 4, 5] : Fin 12 → Fin 12) :=
  Finite.injective_iff_bijective.1 (by decide +kernel)

/-- **[P4.h12.a.c.d0]** The antiquark graphs `realG` with dual fields. -/
abbrev realA {nf : ℕ} (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool) : CutGraph nf :=
  ⟨{ (realG f p hp sx sy).g with field := fun h => ((realG f p hp sx sy).g.field h).dual }, (realG f p hp sx sy).side⟩

set_option maxRecDepth 16384 in
/-- **[P4.h12.a.c.h1a]** The antiquark representatives `outer s s` have the explicit form. -/
theorem graph_anti {nf : ℕ} (f : Fin nf) :
    (OrderTwoShape.outer true true).graph f f true = realA f (vertexG f).g.pair (vertexG f).g.pair_invol true true ∧
      (OrderTwoShape.outer false false).graph f f true = realA f (vertexRG f).g.pair (vertexRG f).g.pair_invol false false := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) true = fun h : Fin 12 =>
      ((![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] : Fin 12 → FieldKind nf) h).dual := by
    funext h; fin_cases h <;> rfl
  have key : ∀ (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool),
      repGraph p hp ![.quark f, .antiquark f] (fun _ => f) true sx sy = realA f p hp sx sy := fun p hp sx sy =>
    congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := p
          pair_invol := hp
          field := F }
      side := ![true, true, false, sx, sy] } : CutGraph nf)) hF
  exact ⟨key _ _ _ _, key _ _ _ _⟩

/-- **[P4.h12.a.c.h1c]** The antiquark vertex graphs in the two numberings, left of the cut. -/
theorem anti_vertex_left {nf : ℕ} (f : Fin nf) : (∃ σV σH, vertexLeftQ true f = (realA f (vertexG f).g.pair (vertexG f).g.pair_invol true true).relabel σV σH) ∧
    ∃ σV σH, realA f (vertexG f).g.pair (vertexG f).g.pair_invol true true = (vertexLeftQ true f).relabel σV σH := by
  constructor
  · exact exists_relabel_of_bijective (Γ₀ := realA f (vertexG f).g.pair (vertexG f).g.pair_invol true true) (Γ := vertexLeftQ true f) (id : Fin 5 → Fin 5)
      (![0, 1, 5, 6, 10, 11, 2, 3, 4, 7, 8, 9] : Fin 12 → Fin 12) Function.bijective_id bij_vertexSkeleton
      (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
      (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])
  · exact exists_relabel_of_bijective (Γ₀ := vertexLeftQ true f) (Γ := realA f (vertexG f).g.pair (vertexG f).g.pair_invol true true) (id : Fin 5 → Fin 5)
      (![0, 1, 6, 7, 8, 2, 3, 9, 10, 11, 4, 5] : Fin 12 → Fin 12) Function.bijective_id bij_outer_vertex
      (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
      (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])

/-- **[P4.h12.a.c.h1c]** The antiquark vertex graphs in the two numberings, right of the cut. -/
theorem anti_vertex_right {nf : ℕ} (f : Fin nf) : (∃ σV σH, vertexRightQ true f = (realA f (vertexRG f).g.pair (vertexRG f).g.pair_invol false false).relabel σV σH) ∧
    ∃ σV σH, realA f (vertexRG f).g.pair (vertexRG f).g.pair_invol false false = (vertexRightQ true f).relabel σV σH := by
  constructor
  · exact exists_relabel_of_bijective (Γ₀ := realA f (vertexRG f).g.pair (vertexRG f).g.pair_invol false false) (Γ := vertexRightQ true f) (id : Fin 5 → Fin 5)
      (![0, 1, 5, 6, 10, 11, 2, 3, 4, 7, 8, 9] : Fin 12 → Fin 12) Function.bijective_id bij_vertexSkeleton
      (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
      (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])
  · exact exists_relabel_of_bijective (Γ₀ := vertexRightQ true f) (Γ := realA f (vertexRG f).g.pair (vertexRG f).g.pair_invol false false) (id : Fin 5 → Fin 5)
      (![0, 1, 6, 7, 8, 2, 3, 9, 10, 11, 4, 5] : Fin 12 → Fin 12) Function.bijective_id bij_outer_vertex
      (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual]) (fun h : Fin 12 => by fin_cases h <;> simp [FieldKind.dual])
      (fun h : Fin 5 => by fin_cases h <;> simp [FieldKind.dual])

/-- **[P4.h12.a.c.h2]** The class `outer s s` is that of the vertex graph, both flows. -/
theorem labellings_outer_vertex {nf : ℕ} (a : Bool) (f : Fin nf) :
    labellings ((OrderTwoShape.outer true true).graph f f a) = labellings (vertexLeftQ a f) ∧
      labellings ((OrderTwoShape.outer false false).graph f f a) = labellings (vertexRightQ a f) := by
  cases a
  · rw [(graph_virt f f).1, (graph_virt f f).2.1]
    exact labellings_vertexG_eq f
  · rw [(graph_anti f).1, (graph_anti f).2]
    exact ⟨labellings_eq_of_both (anti_vertex_left f).2 (anti_vertex_left f).1,
      labellings_eq_of_both (anti_vertex_right f).2 (anti_vertex_right f).1⟩

variable {th : QCDTheory}

/-- **[P4.h12.a.c.d1]** The region terms with two collinear vertices, summed over the labellings of `Γ₀`. -/
noncomputable def regionTwoSum (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ₀ : CutGraph th.nf) (x Q μ : ℝ)
    (ε : ℂ) : ℂ :=
  ∑ Γ ∈ labellings Γ₀, ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
    evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε

/-- **[P4.h12.a.c.d2]** The Born factor of the region terms. -/
noncomputable def bornW (th : QCDTheory) (i : StructFn) (x : ℝ) (f : Fin th.nf) : ℂ :=
  (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))

/-- **[P4.h12.a.c.v] Vertex cuts, both flows:** the region terms are Born times the virtual PDF class on the same side of the cut. -/
theorem regionTwoSum_vertex (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) (a s : Bool) {ε : ℂ}
    (hε : ‖ε‖ < 1) :
    regionTwoSum i ct T ((OrderTwoShape.outer s s).graph f f a) x Q μ ε =
      bornW th i x f * PdfTwo.classSum ct T (ladderParton f a) ((PdfTwo.PdfTwoShape.mixed s s).graph f a) x μ ε := by
  have hF : PreForm a f s := by
    cases a
    exacts [preForm_quark f s, preForm_antiquark f s]
  have hc : (labellings (vG a f s)).card = Nat.factorial 5 * Nat.factorial 12 := PdfTwo.PdfTwoShape.card_labellings f a (.mixed s s)
  have hv := fun τV τH => pdfGraphValue_vG ct hg T hT hF τV τH hx hx1 μ hε
  unfold regionTwoSum PdfTwo.classSum bornW
  cases s
  · rw [(labellings_outer_vertex a f).2]
    exact sum_labellings_eq_of_value ((card_labellings_vertexQ a f).2.trans hc.symm)
      (F := fun Γ => ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε)
      (G := fun Γ => pdfGraphValue th radialDimReg ct T (ladderParton f a) Γ x μ ε)
      (fun σV σH => sum_region_virRight_relabel i ct T hT μ hx hx1 hQ a f σV σH hε) hv
  · rw [(labellings_outer_vertex a f).1]
    exact sum_labellings_eq_of_value ((card_labellings_vertexQ a f).1.trans hc.symm)
      (F := fun Γ => ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε)
      (G := fun Γ => pdfGraphValue th radialDimReg ct T (ladderParton f a) Γ x μ ε)
      (fun σV σH => sum_region_virLeft_relabel i ct T hT μ hx hx1 hQ a f σV σH hε) hv

/-- **[P4.h12.a.c.q] All cuts, quark flow:** the class `outer m s` is Born times the PDF class `mixed m s`. -/
theorem regionTwoSum_quark (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) (m s : Bool) {ε : ℂ}
    (hε : ‖ε‖ < 1) :
    regionTwoSum i ct T ((OrderTwoShape.outer m s).graph f f false) x Q μ ε =
      bornW th i x f * PdfTwo.classSum ct T (ladderParton f false) ((PdfTwo.PdfTwoShape.mixed m s).graph f false) x μ ε := by
  cases m <;> cases s
  · exact regionTwoSum_vertex i ct hg T hT μ hx hx1 hQ f false false hε
  · exact sum_region_interference_right i ct T hT μ hx hQ f hε
  · exact sum_region_interference_left i ct T hT μ hx hQ f hε
  · exact regionTwoSum_vertex i ct hg T hT μ hx hx1 hQ f false true hε

/-- **[P4.h12.a] One target gluon, quark flow:** the region terms `{T, x}` of the four classes `outer m s` sum to Born times the four PDF
classes with one gluon between quark line and Wilson line, i.e. the `mixed` part of [P4.h10.c.5]. -/
theorem sum_regionTwoSum_quark (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) {ε : ℂ} (hε : ‖ε‖ < 1) :
    ∑ m : Bool, ∑ s : Bool, regionTwoSum i ct T ((OrderTwoShape.outer m s).graph f f false) x Q μ ε =
      bornW th i x f * ∑ m : Bool, ∑ s : Bool,
        PdfTwo.classSum ct T (ladderParton f false) ((PdfTwo.PdfTwoShape.mixed m s).graph f false) x μ ε := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ =>
    regionTwoSum_quark i ct hg T hT μ hx hx1 hQ f m s hε

/-- **[P4.h12.a.c.r]** The PDF classes `mixed b (!b)` of both flows in closed form: the partner that the antiquark interference cuts need. -/
theorem classSum_real (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x : ℝ} (μ : ℝ) (hx : 0 < x) (f : Fin th.nf) (a b : Bool) {ε : ℂ} (hε : ‖ε‖ < 1) :
    PdfTwo.classSum ct T (ladderParton f a) ((PdfTwo.PdfTwoShape.mixed b (!b)).graph f a) x μ ε =
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) *
        (FR.couplingFactor μ ε 2 * limCont (wilU b (x * T.Pplus) (densA a T f) (wilConst b)) ε) := by
  have hc : (labellings (rG a f b)).card = Nat.factorial 5 * Nat.factorial 12 := PdfTwo.PdfTwoShape.card_labellings f a (.mixed b (!b))
  unfold PdfTwo.classSum
  refine (Finset.sum_congr rfl (g := fun _ => FR.couplingFactor μ ε 2 * limCont (wilU b (x * T.Pplus) (densA a T f) (wilConst b)) ε)
    fun Γ hΓ => ?_).trans ?_
  · obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact pdfGraphValue_rG ct hg T hT a f b σV σH hx μ hε
  · rw [Finset.sum_const, show (labellings ((PdfTwo.PdfTwoShape.mixed b (!b)).graph f a)).card = _ from hc, nsmul_eq_mul]

end DISFact.WilsonOne
