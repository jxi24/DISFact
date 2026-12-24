import DISFact.Assembly.OrderTwoRegionList

/-!
# [P4.h11] The ladder with collinear part `{T, x, y}`

The region of the ladder that contains both `qqg` vertices has no Wilson-line gluon. Its partner is the
PDF ladder: the same incidence data, with the cut quark line between the currents replaced by the cut
Wilson line between the operators. The matching of the values and the relabelling invariance of the two
sides are (TODO) lemmas at the end; the class sum follows from them.
-/

namespace DISFact

open Classical Filter Topology

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### The PDF ladder -/

/-- **[P4.h11.d1]** The parton of the ladder: `f`, or its antiquark for the reversed flow. -/
abbrev ladderParton (f : Fin nf) (anti : Bool) : Parton nf :=
  if anti then Parton.antiquark f else Parton.quark f

/-- **[P4.h11.d2] The PDF ladder:** the legs of the target go to the `qqg` vertices `x` (left) and `y`
(right), joined by a cut gluon; the quark line continues to the operators, joined by the cut Wilson line.
Vertices and pairing are those of the DIS ladder [P4.h10.a.d6]. -/
abbrev pdfLadder (f : Fin nf) (anti : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := repVtx
      kind := ![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .qqg f, .qqg f]
      pair := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]
      pair_invol := by decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .eikonal, .antiquark f, .quark f,
          .eikonal, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] :
            Fin 12 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, true, false]

/-- **[P4.h11.a1]** The DIS ladder and the PDF ladder have the same incidence data. -/
theorem pdfLadder_incidence (f f' : Fin nf) (anti : Bool) :
    (OrderTwoShape.ladder.graph f f' anti).g.vtx = (pdfLadder f anti).g.vtx ∧
      (OrderTwoShape.ladder.graph f f' anti).g.pair = (pdfLadder f anti).g.pair ∧
      (OrderTwoShape.ladder.graph f f' anti).side = (pdfLadder f anti).side :=
  ⟨rfl, rfl, rfl⟩

/-- **[P4.h11.a2]** Every eikonal half-edge of the PDF ladder is on an operator-to-cut path. -/
theorem pdfLadder_wilson_paths (f : Fin nf) (anti : Bool) :
    ∀ h, (pdfLadder f anti).g.field h = .eikonal →
      (pdfLadder f anti).OnWilsonPath (ladderParton f anti) h := by
  intro h hh
  have c : (pdfLadder f anti).IsCutEikonal (2 : Fin 12) :=
    ⟨by simp [CutGraph.IsCut, repVtx], by cases anti <;> rfl⟩
  have he : h = (2 : Fin 12) ∨ h = (5 : Fin 12) := by
    cases anti <;> fin_cases h <;> simp_all [FieldKind.dual]
  rcases he with rfl | rfl
  · exact ⟨(2 : Fin 12), (2 : Fin 12), (2 : Fin 12), rfl, by cases anti <;> rfl, .refl, .inl rfl,
      .refl, c⟩
  · exact ⟨(2 : Fin 12), (2 : Fin 12), (2 : Fin 12), rfl, by cases anti <;> rfl, .refl, .inr rfl,
      .refl, c⟩

/-- **[P4.h11.a3]** The PDF ladder is a PDF cut graph for its parton. -/
theorem pdfLadder_isPDF (f : Fin nf) (anti : Bool) :
    (pdfLadder f anti).IsPDF (ladderParton f anti) := by
  have hpath := pdfLadder_wilson_paths f anti
  have hleg : (pdfLadder f anti).NoTargetLegCorrection := by
    refine noTargetLegCorrection_of_rung _ (x := (3 : Fin 5)) (y := (4 : Fin 5))
      (l := (6 : Fin 12)) (l' := (10 : Fin 12)) (m := (8 : Fin 12))
      (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e)) ?_ (by simp) (by simp) rfl rfl rfl rfl
      (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e))
      (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e)) ?_ ?_
    · intro v hv
      fin_cases v <;> simp_all [CutGraph.LegVertexOK]
    · exact ⟨by simp [repVtx], fun h => h.2.2.1 _ rfl⟩
    · exact ⟨by simp [repVtx], fun h => h.2.2.1 _ rfl⟩
  cases anti
  all_goals exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp [repVtx]
          signature := by
            intro v sig hsig
            fin_cases v
            · cases hsig
            · first
                | exact .inr ⟨_, rfl, (show ({.eikonal, .antiquark f} : Multiset (FieldKind nf)) =
                    {.antiquark f, .eikonal} from Multiset.cons_swap _ _ _)⟩
                | exact .inr ⟨_, rfl, (show ({.eikonal, .quark f} : Multiset (FieldKind nf)) =
                    {.quark f, .eikonal} from Multiset.cons_swap _ _ _)⟩
            · cases hsig; exact .inl rfl
            · cases hsig
              first
                | exact .inl rfl
                | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                    from Multiset.cons_swap _ _ _)
            · cases hsig
              first
                | exact .inl rfl
                | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                    from Multiset.cons_swap _ _ _)
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ (0 : Fin 5) fun v => by
            fin_cases v
            · rfl
            · exact .head ⟨(0 : Fin 12), rfl, rfl⟩ (.single ⟨(6 : Fin 12), rfl, rfl⟩)
            · exact .head ⟨(1 : Fin 12), rfl, rfl⟩ (.single ⟨(10 : Fin 12), rfl, rfl⟩)
            · exact .single ⟨(0 : Fin 12), rfl, rfl⟩
            · exact .single ⟨(1 : Fin 12), rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨(0 : Fin 5), by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      ops := ⟨(1 : Fin 5), (2 : Fin 5),
        fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
        intro u b hu; fin_cases u <;> simp_all⟩
      no_current := by intro v; fin_cases v <;> rfl
      op_orient := by
        intro h hk he
        fin_cases h <;> first | rfl | exact absurd rfl he | cases hk
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      wilson_reach := by
        intro v t ht
        have h : t = (0 : Fin 5) := by fin_cases t <;> simp_all
        subst h
        fin_cases v
        · rfl
        · exact .head ⟨(3 : Fin 12), rfl, rfl, fun h => by
            simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩ (.single ⟨(7 : Fin 12), rfl, rfl,
              fun h => by simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩)
        · exact .head ⟨(4 : Fin 12), rfl, rfl, fun h => by
            simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩ (.single ⟨(9 : Fin 12), rfl, rfl,
              fun h => by simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩)
        · exact .single ⟨(7 : Fin 12), rfl, rfl, fun h => by
            simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩
        · exact .single ⟨(9 : Fin 12), rfl, rfl, fun h => by
            simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩
      wilson_paths := hpath
      no_target_leg := hleg }

/-- **[P4.h11.a4]** The PDF ladder is an order-two PDF graph. -/
theorem pdfLadder_mem_pdfGraphs (f : Fin nf) (anti : Bool) :
    pdfLadder f anti ∈ pdfGraphs nf (ladderParton f anti) 2 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨pdfLadder_isPDF f anti, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-! ### Number of labellings -/

/-- **[P4.h11.a5]** The PDF ladder has `5! · 12!` labellings. -/
theorem card_labellings_pdfLadder (f : Fin nf) (anti : Bool) :
    (CtGraphs.labellings (pdfLadder f anti)).card = Nat.factorial 5 * Nat.factorial 12 := by
  apply CtGraphs.card_labellings_of_rigid_incidence
  · intro v w
    fin_cases v <;> fin_cases w <;> simp
  · intro a b h1 h2 _
    exact (by decide : ∀ a b : Fin 12, repVtx a = repVtx b →
      repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) a) =
        repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) b) → a = b) a b h1 h2

/-- **[P4.h11.a6]** The DIS ladder has `5! · 12!` labellings. -/
theorem card_labellings_ladder (f f' : Fin nf) (anti : Bool) :
    (CtGraphs.labellings (OrderTwoShape.ladder.graph f f' anti)).card =
      Nat.factorial 5 * Nat.factorial 12 := by
  apply CtGraphs.card_labellings_of_rigid_incidence
  · have key : ∀ v w : Fin 5, skelKind (fun _ => f) v = skelKind (fun _ => f) w →
        (![true, true, false, true, false] : Fin 5 → Bool) v =
          (![true, true, false, true, false] : Fin 5 → Bool) w → v = w := by
      intro v w hk hs
      fin_cases v <;> fin_cases w <;> first | rfl | (cases hs; done) | (cases hk; done)
    exact key
  · intro a b h1 h2 _
    exact (by decide : ∀ a b : Fin 12, repVtx a = repVtx b →
      repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) a) =
        repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12) b) → a = b) a b h1 h2

/-! ### The region `{T, x, y}` -/

/-- **[P4.h11.b1]** The number of vertices of the content `c`. -/
theorem card_skelSet {N : ℕ} {V : Fin 5 → Fin N} (hV : Function.Injective V) (c : Bool × Bool) :
    (skelSet V c).card = 1 + (bif c.1 then 1 else 0) + (bif c.2 then 1 else 0) := by
  have h : skelSet V c =
      ((Finset.univ : Finset (Fin 5)).filter fun i => contentSet c.1 c.2 i = true).map ⟨V, hV⟩ := by
    ext v
    simp only [skelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩
  rw [h, Finset.card_map]
  obtain ⟨c, d⟩ := c
  cases c <;> cases d <;>
    first | decide | simp [Finset.card_filter, Fin.sum_univ_five, contentSet]

/-- **[P4.h11.b2]** In a graph with the skeleton of the ladder, the region `{T, x, y}` is the only one
with three vertices. -/
theorem sum_region_card_three {M : Type*} [AddCommMonoid M] (hD : Γ.IsDIS)
    {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf} {anti : Bool}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f') (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (g : Region Γ → M) :
    ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3), g R =
      g (skelRegion hD.wf H ⟨(true, true), by decide⟩) := by
  have h : (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3) =
      {skelRegion hD.wf H ⟨(true, true), by decide⟩} := by
    ext R
    obtain ⟨⟨c, hc⟩, rfl⟩ := (skelRegion_bijective hD H).surjective R
    rw [Finset.mem_filter, Finset.mem_singleton, (skelRegion_bijective hD H).injective.eq_iff]
    have hcard : (skelRegion hD.wf H ⟨c, hc⟩).A.card =
        1 + (bif c.1 then 1 else 0) + (bif c.2 then 1 else 0) :=
      card_skelSet H.bij.injective c
    rw [hcard, Subtype.mk.injEq]
    obtain ⟨c, d⟩ := c
    cases c <;> cases d <;> simp
  rw [h, Finset.sum_singleton]

/-- **[P4.h11.b3]** For a minimal region in the order [RG.8] (no region has a larger collinear part)
nothing is subtracted: `C_R Γ = T_R Γ`. -/
theorem regionTermExpr_of_isMin (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ)
    (hR : ∀ R' : Region Γ, ¬ R' < R) :
    regionTermExpr th ct T Γ i x Q μr R = approx T Γ R x Q (GE.disExpr th ct T Γ i x Q μr) := by
  have h : Subtraction.beforeRegion (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
      (GE.disExpr th ct T Γ i x Q μr) R = GE.disExpr th ct T Γ i x Q μr := by
    rw [Subtraction.beforeRegion, Finset.sum_eq_zero, sub_zero]
    intro R' hR'
    exact absurd (Finset.mem_filter.1 hR').2 (hR R')
  rw [regionTermExpr, Subtraction.subtractionTerm_eq, h]
  rfl

/-- **[P4.h11.b4]** `{T, x, y}` is minimal in the ladder, so its region term is `T_R Γ`. -/
theorem regionTermExpr_ladder_top {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV}
    {f f' : Fin th.nf} {anti : Bool}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f') (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x Q μr : ℝ) :
    regionTermExpr th ct T Γ i x Q μr (skelRegion hD.wf H ⟨(true, true), by decide⟩) =
      Finsupp.linearCombination ℂ (approxTerm (skelSet V (true, true)))
        (GE.disExpr th ct T Γ i x Q μr) := by
  refine regionTermExpr_of_isMin th ct T Γ i x Q μr _ fun R' hR' => ?_
  have h1 : (skelRegion hD.wf H ⟨(true, true), by decide⟩).A ⊂ R'.A := hR'
  have h2 := Finset.card_lt_card h1
  obtain ⟨⟨c, hc⟩, rfl⟩ := (skelRegion_bijective hD H).surjective R'
  have h3 : (skelSet V (true, true)).card < (skelSet V c).card := h2
  rw [card_skelSet H.bij.injective, card_skelSet H.bij.injective] at h3
  obtain ⟨c, d⟩ := c
  cases c <;> cases d <;> simp at h3

/-! ### Comparison of continued limits -/

/-- **[P4.h11.b5a]** One direction of [P4.h11.b5]: a continuation of `w` gives one of `C w`. -/
theorem isLimCont_mul {v w : ℝ → ℂ → ℂ} {C G : ℂ → ℂ} {r s : ℝ}
    (hC : AnalyticOnNhd ℂ C (Metric.ball 0 r)) (hC0 : ∀ z ∈ Metric.ball (0 : ℂ) r, C z ≠ 0)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), v η z = C z * w η z) (hG : DR.IsLimCont w G s) :
    DR.IsLimCont v (C * G) (min r s) := by
  have hr : Metric.ball (0 : ℂ) (min r s) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hs : Metric.ball (0 : ℂ) (min r s) ⊆ Metric.ball 0 s :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨fun z hz => (meromorphicNFAt_mul_iff_right (hC z (hr hz)) (hC0 z (hr hz))).2
    (hG.1 (hs hz)), fun z hz hre => ?_⟩
  exact ((hG.2 z (hs hz) hre).const_mul (C z)).congr'
    ((h z (hr hz) hre).mono fun η hη => hη.symm)

/-- **[P4.h11.b5]** The continued limit [P0.d41] is fixed by the values at `Re ε < 0`: if `v = C w`
there, with `C` analytic and without zeros near `0`, then `limCont v = C · limCont w` near `0`. No
continuation has to exist. Used to compare the integrals of a region term and of its PDF graph. -/
theorem limCont_eq_mul {v w : ℝ → ℂ → ℂ} {C : ℂ → ℂ} {r : ℝ}
    (hC : AnalyticOnNhd ℂ C (Metric.ball 0 r)) (hC0 : ∀ z ∈ Metric.ball (0 : ℂ) r, C z ≠ 0)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), v η z = C z * w η z) {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) r) :
    DR.limCont v ε = C ε * DR.limCont w ε := by
  have hεr : ‖ε‖ < r := mem_ball_zero_iff.1 hε
  by_cases hw : ∃ p : (ℂ → ℂ) × ℝ, ‖ε‖ < p.2 ∧ DR.IsLimCont w p.1 p.2
  · obtain ⟨⟨G, s⟩, hs, hG⟩ := hw
    rw [DR.limCont_eq (isLimCont_mul hC hC0 h hG) (lt_min hεr hs), DR.limCont_eq hG hs,
      Pi.mul_apply]
  · have hv : ¬ ∃ p : (ℂ → ℂ) × ℝ, ‖ε‖ < p.2 ∧ DR.IsLimCont v p.1 p.2 := by
      rintro ⟨⟨G, s⟩, hs, hG⟩
      have h' : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re < 0 →
          ∀ᶠ η in 𝓝[>] (0 : ℝ), w η z = C⁻¹ z * v η z := fun z hz hre =>
        (h z hz hre).mono fun η hη => by
          rw [hη, Pi.inv_apply, inv_mul_cancel_left₀ (hC0 z hz)]
      exact hw ⟨(C⁻¹ * G, min r s), lt_min hεr hs,
        isLimCont_mul (fun z hz => (hC z hz).inv (hC0 z hz))
          (fun z hz => inv_ne_zero (hC0 z hz)) h' hG⟩
    rw [DR.limCont, DR.limCont, dif_neg hv, dif_neg hw, mul_zero]

/-! ### Values: the open lemmas -/

/-- **[P4.h11.c1] (TODO) Relabelling invariance of the region term `T_{T,x,y}` of the ladder.** Two
labellings have the same value near `ε = 0`. True because the spanning tree [GE.7b6] first follows the
quark line `x c c' y` off the target, so for every labelling the loop variables are the target leg `p` and
the gluon `l`, up to signs and order; the change of variables has determinant `±1` and keeps the outer
`(p⁻, p_T)` and the inner `(l⁺, l_T)` of [GE.E29n]. The photon momentum runs through the line `c c'` only
([GE.7c'], a path of length one), so the cut gluon does not carry it and the choice of B126 does not
matter here. Model at `k = 1`: [P4.h8.r1]. -/
theorem evalD_ladder_top_relabel {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {Γ Γ₀ : CutGraph th.nf} (f : Fin th.nf) (anti : Bool) (hD : Γ.IsDIS) (hD₀ : Γ₀.IsDIS)
    {V : Fin 5 → Fin Γ.g.nV} {V₀ : Fin 5 → Fin Γ₀.g.nV}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (H₀ : HasSkel Γ₀ V₀ (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V (true, true)))
        (GE.disExpr th ct T Γ i x Q μ)) ε =
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V₀ (true, true)))
        (GE.disExpr th ct T Γ₀ i x Q μ)) ε := by
  sorry

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c2] (TODO) Relabelling invariance of the PDF ladder.** For every labelling the loop
variables are the cut Wilson line, pinned at `ξP⁺`, and either a target leg or the gluon; [GE.E29m] moves
the second one so that the target leg is fixed, hence the value is the same integral. Model at `k = 1`:
[P4.h8.r2]. -/
theorem pdfGraphValue_ladder_relabel {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ CtGraphs.labellings (pdfLadder f anti)) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε =
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε := by
  sorry

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c3] (TODO) Matching of the representatives:** `T_{T,x,y}` of the DIS ladder is
`i.weight x ×` the Born coefficient `×` the PDF ladder. True because, for `Re ε < 0` and each `η > 0`,
both sides are the same integral over the target leg `p` and the gluon `l`: the hard factor is that of the
Born term [P4.h7.h13], evaluated at `p⁺ − l⁺ = xP⁺`, which is the pin [GE.E31]; the cut gluon gives
`π θ(l⁺)/l⁺`, both graphs have two loops, `gPower = 2`, the label factor `1/(5! 12!)`, and the chain
`γ^α k̸ (γ⁺/2) k̸ γ_α` with `k = p − l`. The DIS side has `p⁻, p_T` outside and `l⁺, l_T` inside
[GE.E29n], the PDF side `p⁺, p_T` outside and `p⁻, l_T` inside, so Fubini is needed, with the continued
`l_T` integral ([P0.d41] uses only `Re ε < 0`). Details: `NOTES/design-p4-k2-class.md`, section 5. -/
theorem evalD_ladder_top_eq_pdfLadder {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {V₀ : Fin 5 → Fin (OrderTwoShape.ladder.graph f f anti).g.nV}
    (H₀ : HasSkel (OrderTwoShape.ladder.graph f f anti) V₀ (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (skelSet V₀ (true, true)))
        (GE.disExpr th ct T (OrderTwoShape.ladder.graph f f anti) i x Q μ)) ε =
      (i.weight x : ℂ) * (((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε) := by
  sorry

/-! ### The class sum -/

/-- **[P4.h11.b6]** A relabelling of a representative [P4.h10.a.d6] is a DIS graph. -/
theorem isDIS_of_mem_labellings {S : OrderTwoShape} {f f' : Fin nf} {anti : Bool}
    (h : Γ ∈ CtGraphs.labellings (S.graph f f' anti)) : Γ.IsDIS :=
  ((Set.Finite.mem_toFinset _).mp
    (labellings_subset (S.graph_mem_disGraphs f f' anti) h)).1

/-- **[P4.h11.b7]** Two classes of equal size with constant values `C b` and `b`. -/
theorem sum_eq_mul_sum_of_const {α β : Type*} (s : Finset α) (t : Finset β) (hst : s.card = t.card)
    (u : α → ℂ) (v : β → ℂ) {a b C : ℂ} (hu : ∀ y ∈ s, u y = a) (hv : ∀ y ∈ t, v y = b)
    (h : a = C * b) : ∑ y ∈ s, u y = C * ∑ y ∈ t, v y := by
  rw [Finset.sum_congr rfl hu, Finset.sum_congr rfl hv, Finset.sum_const, Finset.sum_const, hst, h,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **[P4.h11.b8]** The DIS ladder and the PDF ladder have the same number of labellings. -/
theorem card_labellings_ladder_eq (f f' : Fin nf) (anti : Bool) :
    (CtGraphs.labellings (OrderTwoShape.ladder.graph f f' anti)).card =
      (CtGraphs.labellings (pdfLadder f anti)).card :=
  (card_labellings_ladder f f' anti).trans (card_labellings_pdfLadder f anti).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c4]** The region terms `{T, x, y}` of all labellings of the DIS ladder have the value of the
representative. Rests on [P4.h11.c1]. -/
theorem ladder_top_class {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {V₀ : Fin 5 → Fin (OrderTwoShape.ladder.graph f f anti).g.nV}
    (H₀ : HasSkel (OrderTwoShape.ladder.graph f f anti) V₀ (OrderTwoShape.ladder.flav f f)
      (OrderTwoShape.ladder.next anti) OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∀ Γ ∈ CtGraphs.labellings (OrderTwoShape.ladder.graph f f anti),
        (∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3),
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
        GE.evalD radialDimReg (Finsupp.linearCombination ℂ
          (approxTerm (skelSet V₀ (true, true)))
          (GE.disExpr th ct T (OrderTwoShape.ladder.graph f f anti) i x Q μ)) ε := by
  have hD₀ : (OrderTwoShape.ladder.graph f f anti).IsDIS :=
    ((Set.Finite.mem_toFinset _).mp (OrderTwoShape.ladder.graph_mem_disGraphs f f anti)).1
  refine (Filter.eventually_all_finset _).2 fun Γ hΓ => ?_
  have hD : Γ.IsDIS := isDIS_of_mem_labellings hΓ
  obtain ⟨V, H⟩ := hasSkel_of_mem_labellings hΓ
  filter_upwards [evalD_ladder_top_relabel ct hξ T hT f anti hD hD₀ H H₀ i x μ hQ] with ε hε
  rw [sum_region_card_three hD H, regionTermExpr_ladder_top ct T hD H i x Q μ, hε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P4.h11.c] Matching of the ladder class:** the region terms `{T, x, y}` of all labellings of the
DIS ladder sum to `i.weight x ×` Born `×` the sum over the labellings of the PDF ladder. Rests on the
(TODO) lemmas [P4.h11.c1], [P4.h11.c2], [P4.h11.c3]. -/
theorem sum_ladder_top_eq_pdfLadder {th : QCDTheory} (ct : CounterTerms th.nf)
    (hξ : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ CtGraphs.labellings (OrderTwoShape.ladder.graph f f anti),
        ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3),
          GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        ∑ Γ ∈ CtGraphs.labellings (pdfLadder f anti),
          pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε := by
  obtain ⟨-, V₀, H₀⟩ := OrderTwoShape.ladder.graph_spec f f anti
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ Γ ∈ CtGraphs.labellings (pdfLadder f anti),
      pdfGraphValue th radialDimReg ct T (ladderParton f anti) Γ x μ ε =
        pdfGraphValue th radialDimReg ct T (ladderParton f anti) (pdfLadder f anti) x μ ε :=
    (Filter.eventually_all_finset _).2 fun Γ hΓ =>
      pdfGraphValue_ladder_relabel ct hξ T hT f anti hΓ x μ
  filter_upwards [ladder_top_class ct hξ T hT f anti H₀ i x μ hQ, h2,
    evalD_ladder_top_eq_pdfLadder ct hξ T hT f anti H₀ i x μ hQ] with ε h1 h2 h3
  exact sum_eq_mul_sum_of_const _ _ (card_labellings_ladder_eq f f anti) _ _ h1 h2
    (h3.trans (mul_assoc _ _ _).symm)

end OrderTwo

end DISFact
