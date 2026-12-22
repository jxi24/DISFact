-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCancelCatEarsFamilies`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCancelCatEarsFamilies

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n4] A term with vanishing UV input has vanishing UV value** [R.15a.d1b]: for
a term without PDF counterterm, PDF kinematics or counterterm vertex, every [R.15a.d1a] summand
is `0` ([R.15a.3.E.h2m13l]). -/
-- Moved (not Q-TLEG): main's `termUVValueD` gained the `struckUVValueD` summand (struck-line self-energy);
-- the proof no longer closes (goal `onShellInsertion t = true → struckUVValueD radialDimReg t ε = 0`).
theorem termUVValueD_eq_zero_of_uvBarInput {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hp : t.pdfCt = none) (hk : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (h0 : ∀ u ℓ ε s, GE.uvBarInput t u ℓ ε s = 0) (ε : ℂ) :
    termUVValueD (th := th) radialDimReg t ε = 0 := by
  have hs : (t.uvSub.map fun u => uvSubValueD (th := th) radialDimReg t u.loop ε).sum = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    exact FurryUV.uvSubValueD_eq_zero_of t u.loop ε (h0 u.loop)
  simp [termUVValueD, hp, hk, hhas, hs]

/-- **[R.15a.3.E.h2n5] The N2 graphs give `0`** (the zero route, project lead 2026-12-22, B67):
an N2 labelling failing [R.15a.3.keep] without counterterm vertex has UV value [R.15a.d1] `0`,
since `uvBarInput` [GE.E30a] of a term with vanishing pre-integrand is `0` ([P5.V.d2]). -/
theorem remainderUVValueD_eq_zero_of_catEarsN2 (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hk : ¬ Keep Γ)
    (hhas : GE.hasCt (Γ := Γ) = false) (hN2 : catEarsN2 Γ)
    (i : StructFn) (x Q μr : ℝ) :
    remainderUVValueD radialDimReg th ct T Γ i x Q μr = 0 := by
  rw [remainderUVValueD_eq_of_not_keep radialDimReg ct T hk]
  unfold GE.disExpr
  cases hR : GE.routing Γ with
  | none => simp
  | some R =>
    simp only [Finsupp.linearCombination_single, one_smul]
    funext ε
    exact termUVValueD_eq_zero_of_uvBarInput _ rfl rfl hhas
      (fun u ℓ ε s => congrFun (congrFun (GE.uvBarInput_eq_zero_of_preIntegrandD _
        (fun H η d => preIntegrandD_catEarsN2 hN2 _ rfl
          (by simp [GE.pairChain, GE.Term.base]) H η d) u ℓ) ε) s) ε

open Classical in
/-- **[R.15a.3.E.h2n6] Family split of the order-two sum failing `Keep`** (B67, "E.h2 h2n
plan"): the UV values [R.15a.d1] summed over the DIS cut graphs with `gPower = 2` failing
[R.15a.3.keep] are the dim-reg values [GE.17] of the `ctCurrent`/`ctQuark` counterterm graphs
([R.15a.3.E.h2e], [R.15a.3.E.h2f]) plus the UV values of the ordinary graphs with a [GE.19a] entry
that are not N2 (the N2 ones give `0`, [R.15a.3.E.h2n5]; the rest are N1 or N4,
[R.15a.3.E.h2n7]). -/
theorem sum_notKeep_remainderUVValueD_two_families (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
        remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
          (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
          GE.evalD radialDimReg (GE.disExpr th ct T Γ i x Q μr) ε +
        ∑ Γ ∈ (((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
            (fun Γ => GE.hasCt (Γ := Γ) = false ∧
              ((GE.routing Γ).any fun R => !(GE.uvSubsOf R).isEmpty) = true)).filter
            (fun Γ => ¬ catEarsN2 Γ),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε := by
  rw [sum_notKeep_remainderUVValueD_two_split, sum_notKeep_ct_two_eq_sum_quarkCt]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun Γ => catEarsN2 Γ),
    Finset.sum_eq_zero (fun Γ hΓ => ?_), zero_add]
  obtain ⟨hΓ, hN2⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hΓ, hhas, -⟩ := Finset.mem_filter.mp hΓ
  exact congrFun (remainderUVValueD_eq_zero_of_catEarsN2 ct T (Finset.mem_filter.mp hΓ).2 hhas
    hN2 i x Q μr) ε

