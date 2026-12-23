import DISFact.Assembly.UVCatEarsCtRegroup
import DISFact.Assembly.PartnerIdentityRegroup

/-!
# [R.15a.3.E.h2s14] S3(c) over the two `ctCurrent` families (B67, after Q-TLEG)

After Q-TLEG the `ctQuark` cat's ears are corrections on a target leg [G.20c2], hence not DIS graphs.
So the counterterm part of the non-`Keep` `k = 2` sum regroups over the labelling classes of
`catEarsCtCurrentLeftFG f g` and `catEarsCtCurrentRightFG f g` only (all ordered pairs `f, g`,
including `f = g`), each with `3! · 8!` labellings.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2s14a]** The identity relabelling does nothing. -/
theorem relabel_refl_refl (Γ : CutGraph nf) :
    Γ.relabel (Equiv.refl _) (Equiv.refl _) = Γ := rfl

/-- **[R.15a.3.E.h2s14b]** Relabelling back. -/
theorem relabel_symm_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel σV σH).relabel σV.symm σH.symm = Γ := by
  obtain ⟨⟨nV, nH, vtx, kind, pair, hp, field⟩, side⟩ := Γ
  have a : ∀ v : Fin nV, σV.symm (σV v) = v := σV.symm_apply_apply
  have b : ∀ h : Fin nH, σH.symm (σH h) = h := σH.symm_apply_apply
  unfold CutGraph.relabel
  dsimp only
  congr 1
  · congr 1
    · exact funext fun h => (a _).trans (congrArg vtx (b h))
    · exact funext fun v => congrArg kind (a v)
    · exact funext fun h => (b _).trans (congrArg pair (b h))
    · exact funext fun h => congrArg field (b h)
  · exact funext fun v => congrArg side (a v)

/-- **[R.15a.3.E.h2s14c]** A graph with a correction on a target leg [G.20c2] has no DIS
labelling. -/
theorem not_isDIS_of_mem_labellings {Γ Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀)
    {X : Finset (Fin Γ₀.g.nV)} (hX : Γ₀.IsTargetLegCorrection X) : ¬ Γ.IsDIS := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  intro hD
  have h1 := hD.no_target_leg.relabel σ.1.symm σ.2.symm
  have h2 : Γ₀.NoTargetLegCorrection := by
    have e := relabel_symm_relabel Γ₀ σ.1 σ.2
    exact e ▸ h1
  exact h2 X hX

/-- **[R.15a.3.E.h2s14d]** The eight `ctQuark` skeletons have a correction on a target leg: the
`ctQuark` vertex `3` (one line to the target, one to a photon vertex). -/
theorem isTargetLegCorrection_catEarsCtRep (f g : Fin nf) (c : Fin 10) (h0 : c ≠ 0) (h1 : c ≠ 1) :
    ∃ X, (catEarsCtRep f g c).IsTargetLegCorrection X := by
  match c, h0, h1 with
  | 0, h0, _ => exact absurd rfl h0
  | 1, _, h1 => exact absurd rfl h1
  | 2, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkLeftFG f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (9 : Fin 10))
      (8 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 3, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkLeft'FG f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (8 : Fin 10))
      (9 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 4, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkRightFG f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (9 : Fin 10))
      (8 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 5, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkRight'FG f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (8 : Fin 10))
      (9 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 6, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkLeftCut f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (9 : Fin 10))
      (8 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 7, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkLeft'Cut f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (8 : Fin 10))
      (9 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 8, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkRightCut f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (9 : Fin 10))
      (8 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩
  | 9, _, _ =>
    exact ⟨_, CutGraph.isTargetLegCorrection_singleton (Γ := catEarsCtQuarkRight'Cut f g)
      (x := (3 : Fin 4)) (by simp [CutGraph.LegVertexOK, VertexKind.photonFlavor]) (t := (8 : Fin 10))
      (9 : Fin 10) rfl rfl (fun h hh => by fin_cases h <;> simp at hh ⊢)⟩

/-- **[R.15a.3.E.h2s14e]** The index of the `ctCurrent` families in [R.15a.3.E.h2s11a]: `false` is
the left one, `true` the right one. -/
def ctCurrentIdx (b : Bool) : Fin 10 := cond b 1 0

/-- **[R.15a.3.E.h2s14f]** Every graph of the counterterm part of the non-`Keep` `k = 2` sum is a
labelling of a `ctCurrent` skeleton ([R.15a.3.E.h2s12e], [R.15a.3.E.h2s14d]). -/
theorem mem_labellings_ctCurrentIdx {th : QCDTheory} {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)) :
    ∃ p : Fin th.nf × Fin th.nf × Bool,
      Γ ∈ labellings (catEarsCtRep p.1 p.2.1 (ctCurrentIdx p.2.2)) := by
  obtain ⟨⟨f, g, c⟩, h⟩ := mem_labellings_catEarsCtRep hΓ
  have hD : Γ.IsDIS :=
    ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hΓ).1).1).1
  by_cases h0 : c = 0
  · exact ⟨(f, g, false), by subst h0; exact h⟩
  by_cases h1 : c = 1
  · exact ⟨(f, g, true), by subst h1; exact h⟩
  obtain ⟨X, hX⟩ := isTargetLegCorrection_catEarsCtRep f g c h0 h1
  exact absurd hD (not_isDIS_of_mem_labellings h hX)

/-- **[R.15a.3.E.h2s14g]** A graph with a DIS, order-two, non-`Keep` form and a counterterm vertex has
all its labellings in the counterterm part of the non-`Keep` `k = 2` sum. -/
theorem labellings_subset_ct {Γ₀ : CutGraph nf} (h₀ : Γ₀ ∈ disGraphs nf 2) (hk₀ : ¬ Keep Γ₀)
    (v : Fin Γ₀.g.nV) (f : Fin nf) (hv : Γ₀.g.kind v = .ctCurrent f 1) :
    labellings Γ₀ ⊆ ((disGraphs nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) := by
  classical
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, σ.1 v, f, .inl ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨h₀.1.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact h₀.2⟩
  · rw [keep_relabel]; exact hk₀
  · simpa [CutGraph.relabel] using hv

/-- **[R.15a.3.E.h2s14h]** [R.15a.3.E.h2s14g] for the two `ctCurrent` skeletons. -/
theorem labellings_ctCurrentIdx_subset (f g : Fin nf) (b : Bool) :
    labellings (catEarsCtRep f g (ctCurrentIdx b)) ⊆
      ((disGraphs nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) := by
  match b with
  | false =>
    have h := catEarsCtCurrentLeftFG_mem_disGraphs f g
    exact labellings_subset_ct (Γ₀ := catEarsCtRep f g 0) h.1 h.2 (1 : Fin 3) f rfl
  | true =>
    have h := catEarsCtCurrentRightFG_mem_disGraphs f g
    exact labellings_subset_ct (Γ₀ := catEarsCtRep f g 1) h.1 h.2 (2 : Fin 3) f rfl

/-- **[R.15a.3.E.h2s14i] S3(c), abstract form:** a function constant on the labelling classes of the two
`ctCurrent` families sums over the counterterm part of the non-`Keep` `k = 2` sum to
`Σ_{f,g} |labellings| • value`, left plus right (ordered pairs, `f = g` included). -/
theorem sum_catEarsCtCurrent_eq_sum_labellings {th : QCDTheory} {M : Type*} [AddCommMonoid M]
    (V : CutGraph th.nf → M)
    (hconst : ∀ f g b, ∀ Γ ∈ labellings (catEarsCtRep f g (ctCurrentIdx b)),
      V Γ = V (catEarsCtRep f g (ctCurrentIdx b))) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1), V Γ =
      ∑ f : Fin th.nf, ∑ g : Fin th.nf,
        ((labellings (catEarsCtCurrentLeftFG f g)).card • V (catEarsCtCurrentLeftFG f g) +
          (labellings (catEarsCtCurrentRightFG f g)).card • V (catEarsCtCurrentRightFG f g)) := by
  classical
  have hsplit : ∀ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
      V Γ = ∑ p : Fin th.nf × Fin th.nf × Bool,
        if Γ ∈ labellings (catEarsCtRep p.1 p.2.1 (ctCurrentIdx p.2.2)) then V Γ else 0 := by
    intro Γ hΓ
    obtain ⟨p, hp⟩ := mem_labellings_ctCurrentIdx hΓ
    have hinj : ∀ b b', ctCurrentIdx b = ctCurrentIdx b' → b = b' := by decide
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun q _ hqp =>
      ite_eq_right_iff.mpr fun hq => (hqp (by
        obtain ⟨h1, h2, h3⟩ := eq_of_mem_labellings_catEarsCt hp hq
        exact Prod.ext h1 (Prod.ext h2 (hinj _ _ h3)))).elim]
    exact (ite_eq_left_iff.mpr fun h => (h hp).elim).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  have hterm : ∀ p : Fin th.nf × Fin th.nf × Bool,
      (∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        if Γ ∈ labellings (catEarsCtRep p.1 p.2.1 (ctCurrentIdx p.2.2)) then V Γ else 0) =
      (labellings (catEarsCtRep p.1 p.2.1 (ctCurrentIdx p.2.2))).card •
        V (catEarsCtRep p.1 p.2.1 (ctCurrentIdx p.2.2)) := fun p => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (labellings_ctCurrentIdx_subset p.1 p.2.1 p.2.2),
      Finset.sum_congr rfl (hconst p.1 p.2.1 p.2.2), Finset.sum_const]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- **[R.15a.3.E.h2s14] S3(c) over CL/CR** (B67): the dim-reg values of the counterterm part of the
non-`Keep` `k = 2` sum are `3! · 8!` times the values of the two `ctCurrent` skeletons, summed over
the ordered flavour pairs ([R.15a.3.E.h2s10a], [R.15a.3.E.h2s10b], [R.15a.3.E.h2s13]). -/
theorem sum_evalD_catEarsCtCurrent_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        evalD D (disExpr th ct T Γ i x Q μ) ε =
      ∑ f : Fin th.nf, ∑ g : Fin th.nf, ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
        (evalD D (disExpr th ct T (catEarsCtCurrentLeftFG f g) i x Q μ) ε +
          evalD D (disExpr th ct T (catEarsCtCurrentRightFG f g) i x Q μ) ε) := by
  rw [sum_catEarsCtCurrent_eq_sum_labellings
    (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε) fun f g b => by
      match b with
      | false => exact (evalD_disExpr_catEarsCtCurrentLeftFG_labellings D ct T f g i x Q μ ε).1
      | true => exact (evalD_disExpr_catEarsCtCurrentRightFG_labellings D ct T f g i x Q μ ε).1]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  have hL : (labellings (catEarsCtCurrentLeftFG f g)).card = Nat.factorial 3 * Nat.factorial 8 :=
    card_labellings_catEarsCtRep f g 0
  have hR : (labellings (catEarsCtCurrentRightFG f g)).card = Nat.factorial 3 * Nat.factorial 8 :=
    card_labellings_catEarsCtRep f g 1
  rw [hL, hR, nsmul_eq_mul, nsmul_eq_mul, mul_add]

end DISFact.CtGraphs
