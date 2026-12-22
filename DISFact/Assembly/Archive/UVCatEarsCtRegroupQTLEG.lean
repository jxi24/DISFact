-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCatEarsCtRegroup`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCatEarsCtRegroup

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2s12a]** Each skeleton is a DIS cut graph with `gPower = 2` failing `Keep`. -/
theorem catEarsCtRep_mem_disGraphs (f g : Fin nf) (c : Fin 10) :
    catEarsCtRep f g c ∈ disGraphs nf 2 ∧ ¬ Keep (catEarsCtRep f g c) := by
  match c with
  | 0 => exact catEarsCtCurrentLeftFG_mem_disGraphs f g
  | 1 => exact catEarsCtCurrentRightFG_mem_disGraphs f g
  | 2 => exact catEarsCtQuarkLeftFG_mem_disGraphs f g
  | 3 => exact catEarsCtQuarkLeft'FG_mem_disGraphs f g
  | 4 => exact catEarsCtQuarkRightFG_mem_disGraphs f g
  | 5 => exact catEarsCtQuarkRight'FG_mem_disGraphs f g
  | 6 => exact catEarsCtQuarkLeftCut_mem_disGraphs f g
  | 7 => exact catEarsCtQuarkLeft'Cut_mem_disGraphs f g
  | 8 => exact catEarsCtQuarkRightCut_mem_disGraphs f g
  | 9 => exact catEarsCtQuarkRight'Cut_mem_disGraphs f g

/-- **[R.15a.3.E.h2s12b]** The labellings of each skeleton lie in the counterterm part of the
non-`Keep` `k = 2` sum ([R.15a.3.E.h2n9]). -/
theorem labellings_catEarsCtRep_subset (f g : Fin nf) (c : Fin 10) :
    labellings (catEarsCtRep f g c) ⊆ ((disGraphs nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) := by
  classical
  obtain ⟨h₀, hk₀⟩ := catEarsCtRep_mem_disGraphs f g c
  obtain ⟨h, hk, -⟩ := hasLeg_catEarsCtRep f g c
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨h₀.1.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact h₀.2⟩
  · rw [keep_relabel]; exact hk₀
  · refine ⟨σ.1 ((catEarsCtRep f g c).g.vtx h), f, ?_⟩
    have e : ((catEarsCtRep f g c).relabel σ.1 σ.2).g.kind (σ.1 ((catEarsCtRep f g c).g.vtx h)) =
        (catEarsCtRep f g c).g.kind ((catEarsCtRep f g c).g.vtx h) := by
      simp [CutGraph.relabel]
    rw [e, hk]
    exact legSig_fst f g c

/-- **[R.15a.3.E.h2s12d] Regrouping of the dim-reg values of the counterterm cat's ears**
(S3(c), B67): the counterterm part of the non-`Keep` `k = 2` sum of `evalD ∘ disExpr` equals
`∑_(f,g,family) |labellings| • value(skeleton)`. The six FG families use [R.15a.3.E.h2s10a]–
[R.15a.3.E.h2s10f]; each `catEarsCtQuark…Cut` family enters only through its pre-integrand
transport `RelabelPre` (identical-fermion sign at `f = g` open with the project lead, B67). -/
theorem sum_evalD_catEarsCt_eq_sum_labellings {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hLc : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkLeftCut f g))
    (hL'c : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkLeft'Cut f g))
    (hRc : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkRightCut f g))
    (hR'c : ∀ f g : Fin th.nf, RelabelPre (catEarsCtQuarkRight'Cut f g)) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        evalD D (disExpr th ct T Γ i x Q μ) ε =
      ∑ p : Fin th.nf × Fin th.nf × Fin 10, (labellings (catEarsCtRep p.1 p.2.1 p.2.2)).card •
        evalD D (disExpr th ct T (catEarsCtRep p.1 p.2.1 p.2.2) i x Q μ) ε := by
  refine sum_catEarsCt_eq_sum_labellings (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε) ?_
  intro f g c
  match c with
  | 0 => exact (evalD_disExpr_catEarsCtCurrentLeftFG_labellings D ct T f g i x Q μ ε).1
  | 1 => exact (evalD_disExpr_catEarsCtCurrentRightFG_labellings D ct T f g i x Q μ ε).1
  | 2 => exact (evalD_disExpr_catEarsCtQuarkLeftFG_labellings D ct T f g i x Q μ ε).1
  | 3 => exact (evalD_disExpr_catEarsCtQuarkLeft'FG_labellings D ct T f g i x Q μ ε).1
  | 4 => exact (evalD_disExpr_catEarsCtQuarkRightFG_labellings D ct T f g i x Q μ ε).1
  | 5 => exact (evalD_disExpr_catEarsCtQuarkRight'FG_labellings D ct T f g i x Q μ ε).1
  | 6 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkLeftCut_relabel_eq D ct T f g σV σH
        (hLc f g σV σH) i x Q μ ε).1
  | 7 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkLeft'Cut_relabel_eq D ct T f g σV σH
        (hL'c f g σV σH) i x Q μ ε).1
  | 8 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkRightCut_relabel_eq D ct T f g σV σH
        (hRc f g σV σH) i x Q μ ε).1
  | 9 => exact (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_catEarsCtQuarkRight'Cut_relabel_eq D ct T f g σV σH
        (hR'c f g σV σH) i x Q μ ε).1

/-- **[R.15a.3.E.h2s12] Regrouping the counterterm cat's ears by labelling class** (S3(c), B67):
a function constant on each labelling class of the ten skeletons sums over the counterterm part
of the non-`Keep` `k = 2` sum ([R.15a.3.E.h2n9]) to `∑_(f,g,family) |labellings| • value`. -/
theorem sum_catEarsCt_eq_sum_labellings {th : QCDTheory} {M : Type*} [AddCommMonoid M]
    (V : CutGraph th.nf → M)
    (hconst : ∀ f g c, ∀ Γ ∈ labellings (catEarsCtRep f g c), V Γ = V (catEarsCtRep f g c)) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1), V Γ =
      ∑ p : Fin th.nf × Fin th.nf × Fin 10,
        (labellings (catEarsCtRep p.1 p.2.1 p.2.2)).card • V (catEarsCtRep p.1 p.2.1 p.2.2) := by
  classical
  set F := ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
    (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) with hF
  have hcover : ∀ Γ ∈ F, ∃ p : Fin th.nf × Fin th.nf × Fin 10,
      Γ ∈ labellings (catEarsCtRep p.1 p.2.1 p.2.2) := fun Γ hΓ => mem_labellings_catEarsCtRep hΓ
  have hsplit : ∀ Γ ∈ F, V Γ = ∑ p : Fin th.nf × Fin th.nf × Fin 10,
      if Γ ∈ labellings (catEarsCtRep p.1 p.2.1 p.2.2) then V Γ else 0 := by
    intro Γ hΓ
    obtain ⟨p, hp⟩ := hcover Γ hΓ
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun q _ hqp =>
      ite_eq_right_iff.mpr fun hq => (hqp (by
        obtain ⟨h1, h2, h3⟩ := eq_of_mem_labellings_catEarsCt hp hq
        exact Prod.ext h1 (Prod.ext h2 h3))).elim]
    exact (ite_eq_left_iff.mpr fun h => (h hp).elim).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (labellings_catEarsCtRep_subset p.1 p.2.1 p.2.2),
    Finset.sum_congr rfl (hconst p.1 p.2.1 p.2.2), Finset.sum_const]

