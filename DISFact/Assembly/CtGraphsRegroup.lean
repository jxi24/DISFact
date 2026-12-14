import DISFact.Assembly.PartnerIdentityRegroup

/-!
# Regrouping over the eight counterterm handbags per flavor ([R.15a.3.p2f], B63)

B63 (decision (A), project lead 2026-12-14): besides the quark-flow handbags [R.15a.3.c1]–[c4],
the antiquark-flow handbags [R.15a.3.c10]–[c13] are labelling classes of their own. The regroup of
[R.15a.3.p2f.h14] therefore runs over eight classes per flavor. The classes are told apart by the
kind and side of the counterterm vertex and the field of its half-edge paired to the target.
-/

namespace DISFact

open Classical

variable {nf : ℕ}

namespace CtGraphs

/-- **[R.15a.3.p2f.h17]** The eight counterterm handbags of flavor `f`: `0`–`3` are
[R.15a.3.c1]–[c4], `4`–`7` their antiquark-flow duals [R.15a.3.c10]–[c13]. -/
def repAll (f : Fin nf) : Fin 8 → CutGraph nf
  | 0 => ctCurrentLeft f
  | 1 => ctCurrentRight f
  | 2 => ctQuarkLeft f
  | 3 => ctQuarkRight f
  | 4 => antiCtCurrentLeft f
  | 5 => antiCtCurrentRight f
  | 6 => antiCtQuarkLeft f
  | 7 => antiCtQuarkRight f

/-- **[R.15a.3.p2f.h18]** A graph has a half-edge at a vertex of kind `k` on side `s`, paired to the
target, with field `a`. -/
def HasCtLeg (Γ : CutGraph nf) (k : VertexKind nf) (s : Bool) (a : FieldKind nf) : Prop :=
  ∃ h, Γ.g.kind (Γ.g.vtx h) = k ∧ Γ.side (Γ.g.vtx h) = s ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∧ Γ.g.field h = a

/-- **[R.15a.3.p2f.h19]** `HasCtLeg` is invariant under relabelling. -/
theorem hasCtLeg_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : VertexKind nf) (s : Bool) (a : FieldKind nf) :
    HasCtLeg (Γ.relabel σV σH) k s a ↔ HasCtLeg Γ k s a := by
  constructor
  · rintro ⟨h, h1, h2, h3, h4⟩
    refine ⟨σH.symm h, ?_⟩
    simpa [CutGraph.relabel] using And.intro h1 (And.intro h2 (And.intro h3 h4))
  · rintro ⟨h, h1, h2, h3, h4⟩
    refine ⟨σH h, ?_⟩
    simpa [CutGraph.relabel] using And.intro h1 (And.intro h2 (And.intro h3 h4))

/-- **[R.15a.3.p2f.h20]** The counterterm vertex kind of `repAll f c`. -/
def legKind (f : Fin nf) : Fin 8 → VertexKind nf
  | 0 | 1 | 4 | 5 => .ctCurrent f 1
  | 2 | 3 | 6 | 7 => .ctQuark f 1

/-- **[R.15a.3.p2f.h21]** The side of the counterterm vertex of `repAll f c`. -/
def legSide : Fin 8 → Bool
  | 0 | 2 | 4 | 6 => true
  | 1 | 3 | 5 | 7 => false

/-- **[R.15a.3.p2f.h22]** The field of the counterterm vertex's half-edge paired to the target in
`repAll f c`. -/
def legField (f : Fin nf) : Fin 8 → FieldKind nf
  | 0 | 2 | 5 | 7 => .antiquark f
  | 1 | 3 | 4 | 6 => .quark f

/-- **[R.15a.3.p2f.h23]** Each handbag has its counterterm leg. -/
theorem hasCtLeg_repAll (f : Fin nf) (c : Fin 8) :
    HasCtLeg (repAll f c) (legKind f c) (legSide c) (legField f c) := by
  match c with
  | 0 => exact ⟨(3 : Fin 6), rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨(4 : Fin 6), rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨(7 : Fin 8), rfl, rfl, rfl, rfl⟩
  | 3 => exact ⟨(6 : Fin 8), rfl, rfl, rfl, rfl⟩
  | 4 => exact ⟨(3 : Fin 6), rfl, rfl, rfl, rfl⟩
  | 5 => exact ⟨(4 : Fin 6), rfl, rfl, rfl, rfl⟩
  | 6 => exact ⟨(7 : Fin 8), rfl, rfl, rfl, rfl⟩
  | 7 => exact ⟨(6 : Fin 8), rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p2f.h24]** The only counterterm leg of a handbag is its own. -/
theorem hasCtLeg_repAll_ct {f : Fin nf} {c : Fin 8} {k : VertexKind nf} {s : Bool}
    {a : FieldKind nf} (h : HasCtLeg (repAll f c) k s a) (hk : k.ctOrder.isSome) :
    k = legKind f c ∧ s = legSide c ∧ a = legField f c := by
  obtain ⟨e, rfl, rfl, ht, rfl⟩ := h
  match c with
  | 0 | 1 | 4 | 5 =>
    fin_cases e <;> simp_all [repAll, legKind, legSide, legField, VertexKind.ctOrder,
      FieldKind.dual]
  | 2 | 3 | 6 | 7 =>
    fin_cases e <;> simp_all [repAll, legKind, legSide, legField, VertexKind.ctOrder,
      FieldKind.dual]

/-- **[R.15a.3.p2f.h25]** The counterterm leg determines the handbag. -/
theorem eq_of_hasCtLeg_repAll {f f' : Fin nf} {c c' : Fin 8}
    (h : HasCtLeg (repAll f' c') (legKind f c) (legSide c) (legField f c)) : f' = f ∧ c' = c := by
  have hct : (legKind f c).ctOrder.isSome := by
    fin_cases c <;> simp [legKind, VertexKind.ctOrder]
  obtain ⟨h1, h2, h3⟩ := hasCtLeg_repAll_ct h hct
  fin_cases c <;> fin_cases c' <;> simp_all [legKind, legSide, legField]

/-- **[R.15a.3.p2f.h26]** Labelling classes of different handbags are disjoint. -/
theorem eq_of_mem_labellings_repAll {Γ : CutGraph nf} {f f' : Fin nf} {c c' : Fin 8}
    (h : Γ ∈ labellings (repAll f c)) (h' : Γ ∈ labellings (repAll f' c')) : f' = f ∧ c' = c := by
  have key : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → ∀ k s a,
      HasCtLeg Γ k s a ↔ HasCtLeg Γ₀ k s a := by
    intro Γ₀ hΓ k s a
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact hasCtLeg_relabel _ _ _ k s a
  exact eq_of_hasCtLeg_repAll ((key h' _ _ _).mp ((key h _ _ _).mpr (hasCtLeg_repAll f c)))

/-- **[R.15a.3.p2f.h27]** The eight handbags are DIS cut graphs with `gPower = 2`
([R.15a.3.c5]–[c8], [R.15a.3.c14]–[c17]). -/
theorem repAll_mem_disGraphs (f : Fin nf) (c : Fin 8) : repAll f c ∈ disGraphs nf 2 := by
  match c with
  | 0 => exact ctCurrentLeft_mem_disGraphs f
  | 1 => exact ctCurrentRight_mem_disGraphs f
  | 2 => exact ctQuarkLeft_mem_disGraphs f
  | 3 => exact ctQuarkRight_mem_disGraphs f
  | 4 => exact antiCtCurrentLeft_mem_disGraphs f
  | 5 => exact antiCtCurrentRight_mem_disGraphs f
  | 6 => exact antiCtQuarkLeft_mem_disGraphs f
  | 7 => exact antiCtQuarkRight_mem_disGraphs f

/-- **[R.15a.3.p2f.h28]** The eight handbags have a counterterm vertex. -/
theorem hasCt_repAll (f : Fin nf) (c : Fin 8) : GE.hasCt (Γ := repAll f c) = true := by
  obtain ⟨e, hk, -⟩ := hasCtLeg_repAll f c
  simp only [GE.hasCt, List.any_eq_true, List.mem_finRange, true_and]
  refine ⟨(repAll f c).g.vtx e, ?_⟩
  rw [hk]
  fin_cases c <;> rfl

/-- **[R.15a.3.p2f.h29] Regrouping by the eight labelling classes per flavor**: a function on the
DIS cut graphs with a counterterm vertex and `gPower = 2` that vanishes outside the labelling
classes of the eight handbags and is constant on each class sums to
`∑_f ∑_c |class| × value(repAll f c)`. -/
theorem sum_filter_eq_sum_labellings_repAll (V : CutGraph nf → ℂ)
    (hzero : ∀ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
      (∀ f c, Γ ∉ labellings (repAll f c)) → V Γ = 0)
    (hconst : ∀ f c, ∀ Γ ∈ labellings (repAll f c), V Γ = V (repAll f c)) :
    ∑ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true), V Γ =
      ∑ p : Fin nf × Fin 8, ((labellings (repAll p.1 p.2)).card : ℂ) * V (repAll p.1 p.2) := by
  set F := (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true)
  have hsplit : ∀ Γ ∈ F, V Γ =
      ∑ p : Fin nf × Fin 8, if Γ ∈ labellings (repAll p.1 p.2) then V Γ else 0 := by
    intro Γ hΓ
    by_cases hc : ∃ p : Fin nf × Fin 8, Γ ∈ labellings (repAll p.1 p.2)
    · obtain ⟨p, hp⟩ := hc
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _), if_pos hp]
      intro q _ hqp
      rw [if_neg]
      intro hq
      obtain ⟨h1, h2⟩ := eq_of_mem_labellings_repAll hp hq
      exact hqp (Prod.ext h1 h2)
    · push_neg at hc
      rw [hzero Γ hΓ fun f c => hc (f, c)]
      exact (Finset.sum_eq_zero fun p _ => if_neg (hc p)).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (labellings_subset_filter (repAll_mem_disGraphs p.1 p.2)
      (hasCt_repAll p.1 p.2)),
    Finset.sum_congr rfl (hconst p.1 p.2), Finset.sum_const, nsmul_eq_mul]

/-- **[R.15a.3.p2f.h30]** Each `repAll f c` is one of the eight handbags. -/
theorem repAll_cases (f : Fin nf) (c : Fin 8) :
    repAll f c = ctCurrentLeft f ∨ repAll f c = ctCurrentRight f ∨
      repAll f c = ctQuarkLeft f ∨ repAll f c = ctQuarkRight f ∨
      repAll f c = antiCtCurrentLeft f ∨ repAll f c = antiCtCurrentRight f ∨
      repAll f c = antiCtQuarkLeft f ∨ repAll f c = antiCtQuarkRight f := by
  match c with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- **[R.15a.3.p2f.h31] The partner pairs cancel the regrouped sum over eight classes**: under the
hypotheses of [R.15a.3.p2f.h29], if for every flavor each `ctCurrent` class and its `ctQuark`
partner class (same side, same fermion flow) have opposite summed values, the sum is `0`. -/
theorem sum_filter_eq_zero_of_pairs_repAll (V : CutGraph nf → ℂ)
    (hzero : ∀ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
      (∀ f c, Γ ∉ labellings (repAll f c)) → V Γ = 0)
    (hconst : ∀ f c, ∀ Γ ∈ labellings (repAll f c), V Γ = V (repAll f c))
    (hpair : ∀ f, (((labellings (repAll f 0)).card : ℂ) * V (repAll f 0) +
        ((labellings (repAll f 2)).card : ℂ) * V (repAll f 2) = 0 ∧
      ((labellings (repAll f 1)).card : ℂ) * V (repAll f 1) +
        ((labellings (repAll f 3)).card : ℂ) * V (repAll f 3) = 0) ∧
      (((labellings (repAll f 4)).card : ℂ) * V (repAll f 4) +
        ((labellings (repAll f 6)).card : ℂ) * V (repAll f 6) = 0 ∧
      ((labellings (repAll f 5)).card : ℂ) * V (repAll f 5) +
        ((labellings (repAll f 7)).card : ℂ) * V (repAll f 7) = 0)) :
    ∑ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true), V Γ = 0 := by
  rw [sum_filter_eq_sum_labellings_repAll V hzero hconst, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hpair f
  rw [Fin.sum_univ_eight]
  linear_combination h1 + h2 + h3 + h4

end CtGraphs

end DISFact
