import DISFact.Assembly.BornClassifyCatEars
import DISFact.Assembly.BornHandbagLimit
import DISFact.Assembly.UVCatEarsCutRelabel

/-!
# [H.B1.h81] Assembly of the Born check

Step 4 of the plan for [H.B1] (B130): the order-zero DIS sum is `Σ_f 3!·6! · bornSum_f` plus the
cat's-ears labellings [H.B1.h80]. The first part tends to `x Σ_f e_f² (f_q + f_q̄)` by [H.B1.h1]; the
limit of the second part (step 2 of the plan) is the hypothesis `hC`.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[H.B1.h83]** The bare Born quark handbag has no on-shell insertion. -/
theorem onShellInsertion_handbag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (handbag f)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H

set_option maxHeartbeats 1000000 in
/-- **[H.B1.h84] The bare quark Born handbag has the same dim-reg value on every labelling**
(quark partner of [R.15a.3.p2.v125]). -/
theorem evalD_disExpr_handbag_relabel {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (handbag f).g.nV)) (σH : Equiv.Perm (Fin (handbag f).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((handbag f).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (handbag f) i x Q μ) ε := by
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  have hD : (handbag f).IsDIS := handbag_isDIS f
  have hwf : (handbag f).g.WellFormed := hD.wf
  have hV : 0 < (handbag f).g.nV := Nat.zero_lt_succ _
  have hq : ∑ v, qSource (handbag f) v = 0 := by simp [qSource, Fin.sum_univ_succ]
  have hW : Canon.hasCutWilson (handbag f) = false := rfl
  have hL : (handbag f).g.loops = 1 := by simp [FGraph.loops]
  let j0 : Fin (handbag f).g.loops := ⟨0, by omega⟩
  have hj0 : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  have hc := cutReps_bornHandbag f
  have ha : ∀ (R : MomentumRouting (handbag f)) j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 :=
    fun R j => by
      have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornHandbag f R j)
      rwa [(coeff_bornHandbag f R).2.2.1 j] at this
  have heik := fun R j => eikCoord_bornHandbag f R j
  have hne : ∀ (R : MomentumRouting (handbag f)) j, R.loopCoeff 0 j ≠ 0 := fun R j => by
    rw [(coeff_bornHandbag f R).2.2.1 j]
    rcases ha R j with h | h <;> simp [h]
  have hT : (handbag f).g.kind ((handbag f).g.vtx 0) = .target := rfl
  have hfix : (handbag f).g.pair 0 ≠ 0 := by simp (config := {decide := true})
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical (handbag f) hW
    (canonicalRouting_isSome (handbag f) hwf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hwf hV hq hW σV σH
  have hS0 := hardShape_eq_tree_of R0 hL 0 hT (hne R0)
  have hS : hardShape R = .tree :=
    (hardShape_unrelabel R).trans (hardShape_eq_tree_of R.unrelabel hL 0 hT (hne R.unrelabel))
  have hO : ∀ t : Term ((handbag f).relabel σV σH), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht, onShellInsertion_unrelabel]
    exact onShellInsertion_handbag f _ _
  have hO0 : ∀ t : Term (handbag f), t.route = R0 → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_handbag f _ _
  have hu0 := uvSubsOf_eq_nil_of_target' R0 0 hT hfix (hne R0)
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target' R (σH 0)
    (by erw [relabel_vtx, relabel_kind]; exact hT)
    (by erw [relabel_pair]; exact fun h => hfix (σH.injective h)) (hne R.unrelabel)
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR0 hS0 hO0 ε, hu, hu0, base_with_uvSub_nil,
    base_with_uvSub_nil, ctCoeff_relabel (handbag f) σV σH (Term.base k R) (Term.base k R0) rfl,
    couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => termEvalDAt_unrelabel_oneCut k R 2 j0 hj0 hc
    (ha R.unrelabel j0) ((eikCoord_unrelabel R j0).trans (heik R.unrelabel j0)) ℓ η ε fun L =>
      preIntegrandD_bareBorn_relabel f (Or.inl rfl) k hk R ⟨0, L, 0, true⟩ η (4 - 2 * ε))).trans ?_
  exact (integral_termEvalDAt_handbag_eq f k hk R.unrelabel η ε).trans
    (integral_termEvalDAt_handbag_eq f k hk R0 η ε).symm

/-- **[H.B1.h85]** Sum of the bare values over the two Born labelling classes of flavour `f`:
`3!·6!` times [R.15a.3.p2.v129a]. -/
theorem sum_evalD_bornLabellings {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ labellings (handbag f), evalD D (disExpr th ct T Γ i x Q μ) ε +
      ∑ Γ ∈ labellings (antiHandbagB f), evalD D (disExpr th ct T Γ i x Q μ) ε =
      ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * bornSum D ct T f i x Q μ ε := by
  rw [(eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_handbag_relabel D ct T f σV σH i x Q μ ε).2,
    (eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
      fun σV σH => evalD_disExpr_antiHandbagB_relabel D ct T f σV σH i x Q μ ε).2,
    (card_bornHandbagLabellings f).1, (card_bornHandbagLabellings f).2, bornSum, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, mul_add]

/-- **[H.B1.h86]** The Born labelling classes (quark and antiquark) of all flavours. -/
noncomputable def bornClass (nf : ℕ) : Finset (CutGraph nf) := by
  classical
  exact Finset.univ.biUnion fun f : Fin nf => labellings (handbag f) ∪ labellings (antiHandbagB f)

/-- **[H.B1.h87]** Membership in [H.B1.h86]. -/
theorem mem_bornClass {Γ : CutGraph nf} :
    Γ ∈ bornClass nf ↔ ∃ f, Γ ∈ labellings (handbag f) ∨ Γ ∈ labellings (antiHandbagB f) := by
  simp [bornClass]

/-- **[H.B1.h88]** The Born classes are order-zero DIS graphs. -/
theorem bornClass_subset : bornClass nf ⊆ disGraphs nf 0 := by
  intro Γ hΓ
  obtain ⟨f, h | h⟩ := mem_bornClass.1 hΓ
  · exact bornLabellings_subset (.quark f) h
  · exact bornLabellings_subset (.antiquark f) h

/-- **[H.B1.h89]** A sum over the Born classes splits into flavours and species, since the
classes are disjoint [P4.h7.h88]. -/
theorem sum_bornClass (F : CutGraph nf → ℂ) :
    ∑ Γ ∈ bornClass nf, F Γ = ∑ f : Fin nf,
      (∑ Γ ∈ labellings (handbag f), F Γ + ∑ Γ ∈ labellings (antiHandbagB f), F Γ) := by
  classical
  have hq {Γ : CutGraph nf} {f : Fin nf} (h : Γ ∈ labellings (handbag f)) :
      Γ ∈ bornLabellings (.quark f) := h
  have ha {Γ : CutGraph nf} {f : Fin nf} (h : Γ ∈ labellings (antiHandbagB f)) :
      Γ ∈ bornLabellings (.antiquark f) := h
  have e : bornClass nf = Finset.univ.biUnion fun f : Fin nf =>
      labellings (handbag f) ∪ labellings (antiHandbagB f) := by
    ext Γ; simp [mem_bornClass]
  rw [e, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun f _ => Finset.sum_union ?_
    rw [Finset.disjoint_left]
    intro Γ h h'
    cases eq_of_mem_bornLabellings (hq h) (ha h')
  · intro f _ g _ hfg
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro Γ h h'
    apply hfg
    rcases Finset.mem_union.1 h with h | h <;> rcases Finset.mem_union.1 h' with h' | h'
    · exact Parton.quark.inj (eq_of_mem_bornLabellings (hq h) (hq h'))
    · cases eq_of_mem_bornLabellings (hq h) (ha h')
    · cases eq_of_mem_bornLabellings (ha h) (hq h')
    · exact Parton.antiquark.inj (eq_of_mem_bornLabellings (ha h) (ha h'))

/-- **[H.B1.h90] Bare order-zero PDFs** as the lowest-order Collins definitions ([GE.E33ad],
[GE.E33ae]), at every `ε` and scale; no validity of the scheme is needed. -/
theorem pdfBare_zero_eq_collins {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (μr ξ : ℝ) (ε : ℂ) :
    ren.pdfBare T 0 (.quark f) μr ε ξ = collinsTreePdf T (T.treeQuarkDensity f) ξ ∧
      ren.pdfBare T 0 (.antiquark f) μr ε ξ = collinsTreePdf T (T.treeAntiquarkDensity f) ξ := by
  let k := GE.disKin th ren.ct T .F2 ξ μr μr
  have hbare (a : Parton th.nf) : ren.pdfBare T 0 a μr ε ξ = GE.treePdfD D k a ε ξ :=
    (ren.pdfBare_of_ne_two T (by decide) a μr ε ξ).trans
      (GE.treePdfD_eq_sum_pdfGraphValue D k a ε ξ).symm
  exact ⟨(hbare _).trans (GE.treePdfD_quark_eq_collins D k f ε ξ),
    (hbare _).trans (GE.treePdfD_antiquark_eq_collins D k f ε ξ)⟩

/-- **[H.B1.h91]** Constants: `3!·6! · 2x · bornTreeT` is `x e_f² (f_q + f_q̄)` at order zero. -/
theorem factorial_mul_bornTreeT {th : QCDTheory} (T : TargetSubgraph th.nf) (f : Fin th.nf) (x : ℝ) :
    ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * ((2 * x : ℂ) * bornTreeT T f x) =
      (x : ℂ) * ((th.charge f : ℂ) ^ 2 *
        (collinsTreePdf T (T.treeQuarkDensity f) x + collinsTreePdf T (T.treeAntiquarkDensity f) x)) := by
  have hN : (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  rw [bornTreeT, collinsTreePdf, collinsTreePdf]
  generalize (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ) = N at hN ⊢
  field_simp

end DISFact.CtGraphs

namespace DISFact.BornCheck

open DISFact.GE DISFact.CtGraphs Filter Topology

/-- **[H.B1.h81] Born normalization check [H.B1] from the cat's-ears limit.** Hypotheses and
conclusion of `born_check`, plus `hC`: the value of every labelling of a two-flavour cat's ears
tends to `0` (B130, step 2). -/
theorem born_check_of_catEars {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x μr : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (hμr : 0 < μr) (ε : ℂ) (hε : ε ≠ 1)
    (hC : ∀ (f g : Fin th.nf) (Γ : CutGraph th.nf), Γ ∈ labellings (catEarsFG f g) →
      Tendsto (fun Q => evalD radialDimReg (disExpr th ren.ct T Γ .F2 x Q μr) ε) atTop (𝓝 0)) :
    Tendsto (fun Q => ren.disSum T 0 .F2 x Q μr ε) atTop
      (𝓝 ((x : ℂ) * ∑ f, ((th.charge f : ℝ) : ℂ) ^ 2 *
        (ren.pdfBare T 0 (.quark f) μr ε x + ren.pdfBare T 0 (.antiquark f) μr ε x))) := by
  classical
  have hrest : Tendsto (fun Q => ∑ Γ ∈ disGraphs th.nf 0 \ bornClass th.nf,
      evalD radialDimReg (disExpr th ren.ct T Γ .F2 x Q μr) ε) atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∑ _Γ ∈ disGraphs th.nf 0 \ bornClass th.nf, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun Γ hΓ => ?_
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.1 hΓ
    obtain h | ⟨f, g, h⟩ := mem_disGraphs_zero h
    · exact absurd (mem_bornClass.2 h) hn
    · exact hC f g Γ h
  have hborn : Tendsto (fun Q => ∑ f : Fin th.nf, ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
      bornSum radialDimReg ren.ct T f .F2 x Q μr ε) atTop
      (𝓝 (∑ f : Fin th.nf, ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        ((2 * x : ℂ) * bornTreeT T f x))) :=
    tendsto_finsetSum _ fun f _ =>
      Tendsto.const_mul _ (tendsto_bornSum_F2 ren.ct T f μr radialDimReg hT hx₀ hx₁ hε)
  have hsum := hrest.add hborn
  have hv : (0 : ℂ) + ∑ f : Fin th.nf, ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
      ((2 * x : ℂ) * bornTreeT T f x) = (x : ℂ) * ∑ f, ((th.charge f : ℝ) : ℂ) ^ 2 *
        (ren.pdfBare T 0 (.quark f) μr ε x + ren.pdfBare T 0 (.antiquark f) μr ε x) := by
    rw [zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [factorial_mul_bornTreeT, (pdfBare_zero_eq_collins ren T f μr x ε).1,
      (pdfBare_zero_eq_collins ren T f μr x ε).2]
  rw [hv] at hsum
  refine hsum.congr fun Q => ?_
  rw [← Finset.sum_congr rfl fun f _ => sum_evalD_bornLabellings radialDimReg ren.ct T f .F2 x Q μr ε,
    ← sum_bornClass, Finset.sum_sdiff bornClass_subset]
  rfl

end DISFact.BornCheck
