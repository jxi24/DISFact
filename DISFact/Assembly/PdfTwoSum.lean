import DISFact.Assembly.PdfTwoGraphs
import DISFact.Assembly.OrderOnePdf

/-!
# [P4.h10.c] The order-two sum over PDF graphs

The sum of `pdfGraphValue` over the quark (or antiquark) PDF graphs with `gPower = 2` is the sum over the labellings
of the eight representatives [P4.h10.c.d44]. Every other graph has value `0`: it is outside the scope of the quark
chain [GE.E32], or its target legs are on one side of the cut, or a line crosses the cut with negative plus momentum,
or a gluon joins two Wilson-line vertices (Feynman gauge).
-/

namespace DISFact

namespace PdfTwo

open CutGraph DISFact.GE OrderTwo

attribute [local irreducible] CtGraphs.labellings

variable {th : QCDTheory}

/-- **[P4.h10.c.s1]** The side of the target legs, from a pattern. -/
theorem Frame.legs_side {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {anti : Bool} {V : Fin 5 → Fin Γ.g.nV}
    {N : Fin 10 → Fin Γ.g.nH} {K0 K1 : Option (Fin nf)} {s0 s1 : Bool} {P : Pat}
    (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) (hwf : Γ.g.WellFormed) {s : Bool}
    (hs : ∀ i, P i = none → sdv s0 s1 (nvtx i) = s) :
    ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → Γ.side (Γ.g.vtx (Γ.g.pair h)) = s := by
  intro h ht
  obtain ⟨i, hi⟩ := F.cover _ (hwf.no_target_selfloop h ht)
  rw [hi, F.vtx, F.side]
  refine hs i ?_
  cases hp : P i with
  | none => rfl
  | some j =>
    have := H.some i j hp
    rw [← hi, Γ.g.pair_invol] at this
    exact absurd (this ▸ ht) (F.not_target j)

/-- **[P4.h10.c.2] Zeros:** for a quark or antiquark operator, an order-two PDF graph that is not a labelling of a
representative [P4.h10.c.d44] has value `0`, at every `ε`. -/
theorem pdfGraphValue_two_eq_zero_of_not_class (ct : CounterTerms th.nf) (hξ : th.gaugeParam = 1)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (ladderParton f anti) 2)
    (hn : ∀ S : PdfTwoShape, Γ ∉ CtGraphs.labellings (S.graph f anti)) {x : ℝ} (hx : 0 < x) (μ : ℝ) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε = 0 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h2⟩ := hΓ
  by_cases hc : ∃ t : Term Γ, pdfChain t ≠ none
  swap
  · refine pdfGraphValue_eq_zero_of_pre ct T _ Γ x μ (fun R r H η d => pre_eq_zero_of_chain _ ?_ H η d) ε
    by_contra h
    exact hc ⟨_, h⟩
  obtain ⟨t, hc⟩ := hc
  obtain ⟨S, V, N, s0, s1, F, H, hs⟩ := exists_std hP h2 hc
  rcases S with _ | m | J
  · -- the ladder shape
    cases s0
    · have hat : ∀ z, Γ.g.vtx z = V 1 → z = N 0 ∨ z = N 1 := by
        intro z hz
        obtain ⟨i, rfl, hi⟩ := F.at_vtx hz (by decide)
        have : ∀ i, nvtx i = 1 → i = 0 ∨ i = 1 := by decide
        rcases this i hi with rfl | rfl
        exacts [.inl rfl, .inr rfl]
      have p0 : Γ.g.pair (N 0) = N 4 := H.some 0 4 rfl
      have p1 : Γ.g.pair (N 1) = N 3 := H.some 1 3 rfl
      have side : ∀ i, Γ.side (Γ.g.vtx (N i)) = sdv false s1 (nvtx i) := fun i => by rw [F.vtx, F.side]
      have fe : ∀ i, Γ.g.field (N i) = .eikonal → i = 1 ∨ i = 3 := by
        intro i hi
        have h := F.code i
        rw [hi] at h
        have : ∀ i, nsp false false i = 2 → i = 1 ∨ i = 3 := by decide
        exact this i h.symm
      refine pdfGraphValue_eq_zero_of_op_cut ct T hP hx μ (v := V 1) (y := N 0) (c := N 1) (F.vtx 0) (F.vtx 1)
        (F.side 1) hat ?_ (fun h => ?_) ⟨?_, F.field 1⟩ (fun e he => ?_) ε
      · refine ⟨F.not_target 0, by rw [p0]; exact F.not_target 4, ?_⟩
        rw [p0, side, side]; simp [sdv, nvtx]
      · rcases fe 0 h with h | h <;> exact absurd h (by decide)
      · refine ⟨F.not_target 1, by rw [p1]; exact F.not_target 3, ?_⟩
        rw [p1, side, side]; simp [sdv, nvtx]
      · obtain ⟨i, rfl⟩ := F.cover e he.1.1
        rcases fe i he.2 with rfl | rfl
        exacts [.inl rfl, .inr p1.symm]
    · cases s1
      · obtain ⟨V₀, N₀, F₀, H₀⟩ := ladder_frame f anti
        exact absurd (mem_labellings_of_frame (pdfLadder_isPDF f anti).wf hP.wf F₀ H₀ F H) (hn .ladder)
      · exact pdfGraphValue_eq_zero_of_side ct T hT _ Γ x μ true (F.legs_side H hP.wf (by decide)) ε
  · -- one gluon between the quark line and the Wilson line
    by_cases hm : s1 = m
    · subst hm
      obtain ⟨V₀, N₀, F₀, H₀⟩ := mixG_frame f anti s1 s0
      exact absurd (mem_labellings_of_frame (mixG_isPDF f anti s1 s0).wf hP.wf F₀ H₀ F H) (hn (.mixed s1 s0))
    · have key : ∀ m s0 s1 : Bool, s1 ≠ m → ∀ i, (Std.mix m).pat i = none → sdv s0 s1 (nvtx i) = s1 := by decide
      exact pdfGraphValue_eq_zero_of_side ct T hT _ Γ x μ s1 (F.legs_side H hP.wf (key m s0 s1 hm)) ε
  · cases J
    · -- two target gluons on the Wilson line
      obtain ⟨c, rfl, rfl⟩ : ∃ c : Option Bool, s0 = c.getD true ∧ s1 = c.getD false := by
        have := hs rfl
        revert this
        cases s0 <;> cases s1 <;> intro h
        exacts [⟨some false, rfl, rfl⟩, absurd ⟨rfl, rfl⟩ h, ⟨none, rfl, rfl⟩, ⟨some true, rfl, rfl⟩]
      obtain ⟨V₀, N₀, F₀, H₀⟩ := wilG_frame f anti c
      exact absurd (mem_labellings_of_frame (wilG_isPDF f anti c).wf hP.wf F₀ H₀ F H) (hn (.wilson c))
    · -- a gluon between two Wilson-line vertices
      have p6 : Γ.g.pair (N 6) = N 9 := H.some 6 9 rfl
      refine pdfGraphValue_eq_zero_of_eikonal_gluon hξ ct T _ Γ x μ (x := V 3) (g := N 6) (F.kind 3) (F.vtx 6)
        (F.field 6) (fun h hv hf => ?_) (by rw [p6, F.vtx]; exact F.kind 4) ε
      obtain ⟨i, rfl, hi⟩ := F.at_vtx hv (by decide)
      have h := F.code i
      rw [hf] at h
      have : ∀ i, nvtx i = 3 → nsp true true i = 3 → i = 6 := by decide
      rw [this i hi h.symm]

/-- **[P4.h10.c] The order-two PDF sum over classes:** for a quark or antiquark operator, the sum of the values over
all PDF graphs with `gPower = 2` is the sum over the labellings of the eight representatives [P4.h10.c.d44] (each
class has `5! 12!` or `5! 14!` labellings, [P4.h10.c.r19]), at every `ε`, in Feynman gauge. -/
theorem sum_pdfGraphs_two_eq_classes (ct : CounterTerms th.nf) (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool) {x : ℝ} (hx : 0 < x) (μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ pdfGraphs th.nf (ladderParton f anti) 2,
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε =
      ∑ S : PdfTwoShape, ∑ Γ ∈ CtGraphs.labellings (S.graph f anti),
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε :=
  sum_eq_sum_sum_of_disjoint_of_zero (pdfGraphs th.nf (ladderParton f anti) 2)
    (fun S : PdfTwoShape => CtGraphs.labellings (S.graph f anti))
    (fun Γ => pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε)
    (fun _ _ _ hi hj => PdfTwoShape.eq_of_mem_labellings hi hj) (fun S => S.labellings_subset f anti)
    fun _ hΓ hn => pdfGraphValue_two_eq_zero_of_not_class ct hξ T hT f anti hΓ hn hx μ ε

/-- **[P4.h10.c.d49]** The sum of the PDF values over the labellings of `Γ₀`. -/
noncomputable def classSum (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf)
    (Γ₀ : CutGraph th.nf) (x μ : ℝ) (ε : ℂ) : ℂ :=
  ∑ Γ ∈ CtGraphs.labellings Γ₀, pdfGraphValue th radialDimReg ct T a Γ x μ ε

/-- **[P4.h10.c.5]** [P4.h10.c] with the class sums [P4.h10.c.d49]. -/
theorem sum_pdfGraphs_two_eq_classSum (ct : CounterTerms th.nf) (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool) {x : ℝ} (hx : 0 < x) (μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ pdfGraphs th.nf (ladderParton f anti) 2,
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε =
      ∑ S : PdfTwoShape, classSum ct T (ladderParton f anti) (S.graph f anti) x μ ε := by
  unfold classSum
  exact sum_pdfGraphs_two_eq_classes ct hξ T hT f anti hx μ ε

/-- **[P4.h10.c.3]** The sum over a type of shapes, written out. -/
theorem sum_shapes (g : PdfTwoShape → ℂ) :
    ∑ S, g S = g .ladder + (g (.mixed true false) + g (.mixed false true)) +
      (g (.mixed true true) + g (.mixed false false)) +
      (g (.wilson (some true)) + g (.wilson none) + g (.wilson (some false))) := by
  have : (Finset.univ : Finset PdfTwoShape) = {.ladder, .mixed true false, .mixed false true, .mixed true true,
      .mixed false false, .wilson (some true), .wilson none, .wilson (some false)} := by decide
  rw [this]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- **[P4.h10.c.6]** The sum over the classes of the quark operator by named graphs, for any function of the graph. -/
theorem sum_graph_named {nf : ℕ} (f : Fin nf) (F : CutGraph nf → ℂ) :
    ∑ S : PdfTwoShape, F (S.graph f false) =
      F (pdfLadder f false) + (F (chainWilsonGraph f true) + F (chainWilsonMirror f)) +
        (F (chainWilsonGraph f false) + F (mixG f false false false)) +
        (F (twoEmissionLeft f) + F (twoEmissionBoth f) + F (wilG f false (some false))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := PdfTwoShape.graph_named f false
  have h7 : (PdfTwoShape.mixed false false).graph f false = mixG f false false false := rfl
  have h8 : (PdfTwoShape.wilson (some false)).graph f false = wilG f false (some false) := rfl
  rw [sum_shapes (fun S => F (S.graph f false)), h1, h2, h3, h4, h5, h6, h7, h8]

/-- **[P4.h10.c.7]** [P4.h10.c.5] by named graphs, with names for the operator, the class sums and their values (the
kernel then compares no sums of complex numbers by unfolding). -/
theorem sum_pdfGraphs_two_named (ct : CounterTerms th.nf) (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (f : Fin th.nf) {a : Parton th.nf} (ha : ladderParton f false = a) {x : ℝ} (hx : 0 < x)
    (μ : ℝ) (ε : ℂ) (F : CutGraph th.nf → ℂ) (hF : ∀ Γ₀, classSum ct T a Γ₀ x μ ε = F Γ₀)
    {v1 v2 v3 v4 v5 v6 v7 v8 : ℂ} (e1 : F (pdfLadder f false) = v1)
    (e2 : F (chainWilsonGraph f true) = v2)
    (e3 : F (chainWilsonMirror f) = v3)
    (e4 : F (chainWilsonGraph f false) = v4)
    (e5 : F (mixG f false false false) = v5)
    (e6 : F (twoEmissionLeft f) = v6)
    (e7 : F (twoEmissionBoth f) = v7)
    (e8 : F (wilG f false (some false)) = v8) :
    ∑ Γ ∈ pdfGraphs th.nf a 2, pdfGraphValue th radialDimReg ct T a Γ x μ ε =
      v1 + (v2 + v3) + (v4 + v5) + (v6 + v7 + v8) := by
  subst ha
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← sum_graph_named f F]
  exact (sum_pdfGraphs_two_eq_classSum ct hξ T hT f false hx μ ε).trans (Finset.sum_congr rfl fun S _ => hF _)

/-- **[P4.h10.c.4] The order-two quark PDF by named graphs:** the ladder [P4.h11.c], the two real graphs with a gluon
between quark and Wilson line (partners of the interference cuts, [P4.h13.reg.c.z.s]), the two virtual ones, and the
three graphs with two target gluons. -/
theorem sum_pdfGraphs_two_quark (ct : CounterTerms th.nf) (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (f : Fin th.nf) {x : ℝ} (hx : 0 < x) (μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ pdfGraphs th.nf (.quark f) 2, pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε =
      classSum ct T (.quark f) (pdfLadder f false) x μ ε +
        (classSum ct T (.quark f) (chainWilsonGraph f true) x μ ε +
          classSum ct T (.quark f) (chainWilsonMirror f) x μ ε) +
        (classSum ct T (.quark f) (chainWilsonGraph f false) x μ ε +
          classSum ct T (.quark f) (mixG f false false false) x μ ε) +
        (classSum ct T (.quark f) (twoEmissionLeft f) x μ ε + classSum ct T (.quark f) (twoEmissionBoth f) x μ ε +
          classSum ct T (.quark f) (wilG f false (some false)) x μ ε) := by
  exact sum_pdfGraphs_two_named ct hξ T hT f rfl hx μ ε (fun Γ₀ => classSum ct T (.quark f) Γ₀ x μ ε) (fun _ => rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl

end PdfTwo

end DISFact
