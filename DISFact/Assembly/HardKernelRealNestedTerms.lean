import DISFact.Assembly.OrderTwoLadder

/-!
# [P4.h13.reg.c.n] The region terms of the rung and of the interference cuts as sums of approximated terms

The recursion [RG.13.d1] `C_R Γ = T_R(Γ − ∑_{R' < R} C_{R'} Γ)` written out on every graph with the skeleton of the rung or
of an interference cut, for every region. This holds before any evaluation. The interference has the regions `{T}`,
`{T, x}`, the rung has `{T}`, `{T, x}`, `{T, y}`, `{T, x, y}`.
-/

namespace DISFact.OrderTwo

open CutGraph

variable {th : QCDTheory} {Γ : CutGraph th.nf}

/-- **[P4.h13.reg.c.n.d1]** The approximator for the content `c` of a skeleton numbering, `T_{c}`. -/
noncomputable abbrev skelApprox (V : Fin 5 → Fin Γ.g.nV) (c : Bool × Bool) : GE.GraphExpr Γ →ₗ[ℂ] GE.GraphExpr Γ :=
  Finsupp.linearCombination ℂ (approxTerm (skelSet V c))

/-- **[P4.h13.reg.c.n1]** The recursion [RG.13.d1] with the approximator applied to each term. -/
theorem regionTermExpr_eq_sub_sum (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)
    (R : Region Γ) :
    regionTermExpr th ct T Γ i x Q μ R =
      Finsupp.linearCombination ℂ (approxTerm R.A) (GE.disExpr th ct T Γ i x Q μ) -
        ∑ R' : Region Γ, open Classical in if R' < R then
          Finsupp.linearCombination ℂ (approxTerm R.A) (regionTermExpr th ct T Γ i x Q μ R') else 0 := by
  classical
  have h : regionTermExpr th ct T Γ i x Q μ R = Finsupp.linearCombination ℂ (approxTerm R.A)
      (Subtraction.beforeRegion (fun R' => (approx T Γ R' x Q).toAddMonoidHom) (GE.disExpr th ct T Γ i x Q μ) R) := by
    conv_lhs => rw [regionTermExpr, Subtraction.subtractionTerm_eq]
    rfl
  rw [h, Subtraction.beforeRegion, map_sub, map_sum, Finset.sum_filter]
  congr 1

/-- **[P4.h13.reg.c.n2]** The order [RG.8] of the listed regions: the smaller region has the larger content. -/
theorem skelRegion_lt_iff (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin th.nf} {S : OrderTwoShape}
    {anti : Bool} (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2])
    (c c' : {c // c ∈ S.contents}) :
    skelRegion hwf H c < skelRegion hwf H c' ↔
      ((c'.1.1 = true → c.1.1 = true) ∧ (c'.1.2 = true → c.1.2 = true)) ∧ c.1 ≠ c'.1 := by
  have hle : ∀ a b : {c // c ∈ S.contents}, skelRegion hwf H a ≤ skelRegion hwf H b ↔
      ((b.1.1 = true → a.1.1 = true) ∧ (b.1.2 = true → a.1.2 = true)) := by
    intro a b
    have hm := fun (c : Bool × Bool) i => mem_skelSet H.bij.injective c i
    rw [Region.le_iff]
    change skelSet V b.1 ⊆ skelSet V a.1 ↔ _
    constructor
    · intro h
      exact ⟨fun hb => (hm a.1 3).1 (h ((hm b.1 3).2 hb)), fun hb => (hm a.1 4).1 (h ((hm b.1 4).2 hb))⟩
    · rintro ⟨h3, h4⟩ v hv
      obtain ⟨j, rfl⟩ := H.bij.surjective v
      rw [hm] at hv ⊢
      fin_cases j
      · rfl
      · exact hv
      · exact hv
      · exact h3 hv
      · exact h4 hv
  rw [lt_iff_le_not_ge, hle, hle]
  obtain ⟨⟨a, b⟩, _⟩ := c
  obtain ⟨⟨a', b'⟩, _⟩ := c'
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp

/-- **[P4.h13.reg.c.n3]** The recursion over the listed contents of a shape. -/
theorem regionTermExpr_skel (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin th.nf} {S : OrderTwoShape}
    {anti : Bool} (H : HasSkel Γ V (S.flav f f') (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2])
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (c : {c // c ∈ S.contents}) :
    regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H c) =
      skelApprox V c.1 (GE.disExpr th ct T Γ i x Q μ) -
        ∑ c' : {c // c ∈ S.contents},
          if ((c.1.1 = true → c'.1.1 = true) ∧ (c.1.2 = true → c'.1.2 = true)) ∧ c'.1 ≠ c.1 then
            skelApprox V c.1 (regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H c')) else 0 := by
  classical
  rw [regionTermExpr_eq_sub_sum, sum_region_eq_contents hD H]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun c' _ => ?_)
  exact if_congr (skelRegion_lt_iff hD.wf H c' c) rfl rfl

section Outer

variable {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin th.nf} {m n anti : Bool}
  (H : HasSkel Γ V ((OrderTwoShape.outer m n).flav f f') ((OrderTwoShape.outer m n).next anti) (OrderTwoShape.outer m n).joined
    ![true, true, false, (OrderTwoShape.outer m n).sides.1, (OrderTwoShape.outer m n).sides.2])

/-- **[P4.h13.reg.c.n4]** Interference and vertex, `{T, x}`: `C_{T,x} Γ = T_{T,x} Γ`. -/
theorem regionTermExpr_outer_x (hD : Γ.IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H ⟨(true, false), by simp [OrderTwoShape.contents]⟩) =
      skelApprox V (true, false) (GE.disExpr th ct T Γ i x Q μ) := by
  rw [regionTermExpr_skel hD H, Finset.sum_eq_zero, sub_zero]
  rintro ⟨c, hc⟩ -
  refine ite_eq_right ?_
  simp only [OrderTwoShape.contents, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp

/-- **[P4.h13.reg.c.n5]** Interference and vertex, `{T}`: `C_{T} Γ = T_{T} Γ − T_{T} T_{T,x} Γ`. -/
theorem regionTermExpr_outer_target (hD : Γ.IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H ⟨(false, false), by simp [OrderTwoShape.contents]⟩) =
      skelApprox V (false, false) (GE.disExpr th ct T Γ i x Q μ) -
        skelApprox V (false, false) (skelApprox V (true, false) (GE.disExpr th ct T Γ i x Q μ)) := by
  rw [regionTermExpr_skel hD H, Finset.sum_eq_single ⟨(true, false), by simp [OrderTwoShape.contents]⟩,
    regionTermExpr_outer_x H hD]
  · simp
  · rintro ⟨c, hc⟩ - hne
    refine ite_eq_right ?_
    simp only [OrderTwoShape.contents, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp
    · exact absurd rfl hne
  · exact fun h => absurd (Finset.mem_univ _) h

end Outer

section Ladder

variable {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin th.nf} {anti : Bool}
  (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f') (OrderTwoShape.ladder.next anti) OrderTwoShape.ladder.joined
    ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])

/-- **[P4.h13.reg.c.n6]** The contents of the rung. -/
theorem sum_ladder_contents {M : Type*} [AddCommMonoid M] (g : {c // c ∈ OrderTwoShape.ladder.contents} → M) :
    ∑ c, g c = g ⟨(false, false), by decide⟩ + (g ⟨(true, false), by decide⟩ + (g ⟨(false, true), by decide⟩ +
      g ⟨(true, true), by decide⟩)) := by
  have h : (Finset.univ : Finset {c // c ∈ OrderTwoShape.ladder.contents}) =
      {⟨(false, false), by decide⟩, ⟨(true, false), by decide⟩, ⟨(false, true), by decide⟩, ⟨(true, true), by decide⟩} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **[P4.h13.reg.c.n7]** The rung, `{T, x}`: `C_{T,x} Γ = T_{T,x} Γ − T_{T,x} T_{T,x,y} Γ`. -/
theorem regionTermExpr_ladder_x (hD : Γ.IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H ⟨(true, false), by decide⟩) =
      skelApprox V (true, false) (GE.disExpr th ct T Γ i x Q μ) -
        skelApprox V (true, false) (skelApprox V (true, true) (GE.disExpr th ct T Γ i x Q μ)) := by
  rw [regionTermExpr_skel hD H, sum_ladder_contents, regionTermExpr_ladder_top ct T hD H]
  simp

/-- **[P4.h13.reg.c.n8]** The rung, `{T, y}`: `C_{T,y} Γ = T_{T,y} Γ − T_{T,y} T_{T,x,y} Γ`. -/
theorem regionTermExpr_ladder_y (hD : Γ.IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H ⟨(false, true), by decide⟩) =
      skelApprox V (false, true) (GE.disExpr th ct T Γ i x Q μ) -
        skelApprox V (false, true) (skelApprox V (true, true) (GE.disExpr th ct T Γ i x Q μ)) := by
  rw [regionTermExpr_skel hD H, sum_ladder_contents, regionTermExpr_ladder_top ct T hD H]
  simp

/-- **[P4.h13.reg.c.n9]** The rung, `{T}`: the first term, three terms with one nested approximator and two with two. -/
theorem regionTermExpr_ladder_target (hD : Γ.IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    regionTermExpr th ct T Γ i x Q μ (skelRegion hD.wf H ⟨(false, false), by decide⟩) =
      skelApprox V (false, false) (GE.disExpr th ct T Γ i x Q μ) -
        (skelApprox V (false, false) (skelApprox V (true, false) (GE.disExpr th ct T Γ i x Q μ)) -
            skelApprox V (false, false) (skelApprox V (true, false) (skelApprox V (true, true) (GE.disExpr th ct T Γ i x Q μ))) +
          (skelApprox V (false, false) (skelApprox V (false, true) (GE.disExpr th ct T Γ i x Q μ)) -
              skelApprox V (false, false) (skelApprox V (false, true) (skelApprox V (true, true) (GE.disExpr th ct T Γ i x Q μ))) +
            skelApprox V (false, false) (skelApprox V (true, true) (GE.disExpr th ct T Γ i x Q μ)))) := by
  rw [regionTermExpr_skel hD H, sum_ladder_contents, regionTermExpr_ladder_top ct T hD H, regionTermExpr_ladder_x H hD,
    regionTermExpr_ladder_y H hD]
  simp

end Ladder

end DISFact.OrderTwo
