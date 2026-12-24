import DISFact.Assembly.UVStruckCtValue

/-!
# [R.15a.3.p3.s123]–[R.15a.3.p3.s126] [R.15a.3.p3] at `k = 2` from the struck side (`ξ = 1`), and the case `ξ ≠ 1`
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs DISFact.OrderTwo MeasureTheory Filter Topology Set Asymptotics

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s123] The struck side of [R.15a.3.p3] at `k = 2`** (as [R.15a.3.p2.v138a]): for all large `Q` the graphs of
the struck class without a counterterm have the pole `a` with `π a = −C_F Σ_f 3! 6! ·` the subtracted Born value at `ε = 0`,
half of the residue of [R.15a.3.p2.v138a] with the opposite sign. -/
def StruckSide (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ) : Prop :=
  ∀ᶠ Q in atTop, ∃ a : ℂ,
    (Real.pi : ℂ) * a = -FR.CF * ∑ f, ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr 0 ∧
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        CatEarsResidue.poleFactor ε / ε * a +
          ∑ f, ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (ctStruck f left anti),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε

/-- **[R.15a.3.p3.s124] [R.15a.3.p3] at `k = 2`, `ξ = 1` from the struck side** [R.15a.3.p3.s123]: the limit is
`C_F Σ_f 3! 6! ·` the slope [R.15a.3.p2.v133b], and it is power suppressed ([R.15a.3.p2.v134]). -/
theorem tendsto_sum_struckClass_of_struckSide (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) (hPC : ApproximatorBounds ren T hLR) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) (hV : StruckSide ren T i x μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
          (fun Γ => StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  let M : ℂ := -((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ)
  refine ⟨fun Q => ∑ f, -FR.CF * M * bornSubSlope ren.ct T f i x Q μr,
    isBigO_sum_powerScale T.m_pos _ (fun f Q => -FR.CF * M * bornSubSlope ren.ct T f i x Q μr) fun f _ => ?_, ?_⟩
  · obtain ⟨p, hp, N, h⟩ := isBigO_bornSubSlope hT hPC f i x hμr
    exact ⟨p, hp, N, h.const_mul_left _⟩
  filter_upwards [hV, eventually_gt_atTop 0] with Q ⟨a, ha, hs⟩ hQ
  have hW : HasDerivAt (fun ε => ∑ f, M * bornSub ren.ct T f i x Q μr ε)
      (∑ f, M * bornSubSlope ren.ct T f i x Q μr) 0 :=
    HasDerivAt.fun_sum fun f _ => (hasDerivAt_bornSub ren.ct T hT f i x.2.1 x.2.2 hQ.ne' μr).const_mul M
  have ha' : (Real.pi : ℂ) * a = FR.CF * ∑ f, M * bornSub ren.ct T f i x Q μr 0 := by
    rw [ha, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by simp only [M]; ring
  have hlim := CatEarsResidue.tendsto_pair 1 a hW.differentiableAt (by rw [ha', Complex.ofReal_one, one_mul])
  rw [hW.deriv, Complex.ofReal_one, Finset.mul_sum] at hlim
  have hL : ∑ f, -(1 : ℂ) * FR.CF * (M * bornSubSlope ren.ct T f i x Q μr) =
      ∑ f, -FR.CF * M * bornSubSlope ren.ct T f i x Q μr := Finset.sum_congr rfl fun f _ => by ring
  rw [hL] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs, eventually_sum_ctStruck_eq hξ ren hren T hfin i x Q μr] with ε h1 h2
  rw [h1, h2, hξ]

/-- **[R.15a.3.p3.s125]** At `ξ ≠ 1` the UV-subtraction value of a graph without counterterm vertices is `0` if it has no UV
subgraph [GE.19a] or is an on-shell insertion [GE.E27b]: there [R.15a.d1r] is `0`. -/
theorem remainderUVValueD_eq_zero_of_gauge (hξ : th.gaugeParam ≠ 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hhas : hasCt (Γ := Γ) = false)
    (hR : ∀ R, routing Γ = some R → uvSubsOf R = [] ∨ ∀ k, onShellInsertion (Term.base k R) = true)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) : remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = 0 := by
  cases hr : routing Γ with
  | none => rw [remainderUVValueD, regionRemainderExpr_eq_zero_of_routing_none ct T i x Q μr hr, map_zero]; rfl
  | some R =>
    rw [remainderUVValueD_eq_sum_of_hasCt_false radialDimReg ct T i x Q μr hhas hr ε]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨h1, h2, -, -⟩ := regionRemainderExpr_support_fields th ct T Γ i x Q μr hr u hu
    have hg : u.kin.gaugeParam ≠ 1 := by rw [h2]; exact hξ
    rcases hR R hr with h | h
    · rw [h]
      simp [struckUVValueD, hg]
    · have ho : onShellInsertion u = true := by
        have h3 : onShellInsertion (Term.base u.kin u.route) = true := by rw [h1]; exact h _
        exact h3
      simp [ho, struckUVValueD, hg]

/-- **[R.15a.3.p3.s126] The class sum of [R.15a.3.p3] at `k = 2` and `ξ ≠ 1` is `0`**, from two facts on the graphs of the
class: those with a counterterm are the cut-line `ctQuark` graphs [P4.h10.a.d11], and those without one have a UV subgraph
only as an on-shell insertion. -/
theorem sum_struckClass_eq_zero_of_gauge (hξ : th.gaugeParam ≠ 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (h1 : ∀ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ), hasCt (Γ := Γ) = true →
      ∃ f left anti, Γ ∈ labellings (ctStruck f left anti))
    (h2 : ∀ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ), hasCt (Γ := Γ) = false →
      ∀ R, routing Γ = some R → uvSubsOf R = [] ∨ ∀ k, onShellInsertion (Term.base k R) = true)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = 0 := by
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  cases hc : hasCt (Γ := Γ) with
  | true =>
    obtain ⟨f, left, anti, h⟩ := h1 Γ hΓ hc
    exact (remainderUVValueD_ctStruck ct T f left anti h i x Q μr ε).2 hξ
  | false => exact remainderUVValueD_eq_zero_of_gauge hξ ct T hc (h2 Γ hΓ hc) i x Q μr ε

end DISFact.CtStruck
