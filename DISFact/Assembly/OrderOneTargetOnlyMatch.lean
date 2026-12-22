import DISFact.Assembly.OrderOneRelabel

/-! # Target-only insertions: region and matching of the representatives (B90 (A))

The only region of [P4.h8.d5] is `{target, qqg vertex}`. Its projected term is the Born hard part
of the `k = 0` handbag times the PDF graph [P4.h8.d6]. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s4.h3]** The attachments of `{target, qqg vertex}` in [P4.h8.d5]: the quark line of the
insertion on the side `left`, the target's other quark leg on the other side. -/
theorem attachments_targetOnlyDIS (f : Fin nf) (left anti s : Bool) :
    (targetOnlyDIS f left anti).attachments ({0, 3} : Finset (Fin 4)) s =
      ({if s = left then 8 else 1} : Finset (Fin 10)) := by
  cases s <;> cases left <;> ext h <;> fin_cases h <;> simp [CutGraph.attachments]

/-- **[P4.h8.s4.h4]** `{target, qqg vertex}` is a region of [P4.h8.d5]. -/
theorem isRegion_targetOnlyDIS (f : Fin nf) (left anti : Bool) :
    (targetOnlyDIS f left anti).IsRegion ({0, 3} : Finset (Fin 4)) := by
  have hat := attachments_targetOnlyDIS f left anti
  have hleg : ∀ s, ∀ h : Fin 10, h ∈ (targetOnlyDIS f left anti).targetLegs s →
      CutGraph.isQuarkLike ((targetOnlyDIS f left anti).g.field h) →
      h = if s = left then 0 else 1 := by
    intro s h
    cases s <;> cases left <;> cases anti <;> fin_cases h <;>
      simp [CutGraph.targetLegs, CutGraph.isQuarkLike, FieldKind.dual]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 0, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 4, rfl, rfl⟩
    attach_nonempty := by intro s; rw [hat]; exact Finset.singleton_nonempty _
    attach_parton := by
      intro s h hh
      rw [hat, Finset.mem_singleton] at hh; subst hh
      cases s <;> cases left <;> cases anti <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      rw [hat, Finset.mem_singleton] at hh hh'; rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      rw [hat, Finset.mem_singleton] at hh; subst hh
      cases s <;> cases left <;> simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' hq hq'
      rw [hleg s h hh hq, hleg s h' hh' hq']
    target_no_ghost := by
      intro s h hh
      revert hh
      cases left <;> cases anti <;> fin_cases h <;>
        simp [CutGraph.targetLegs, CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := by
      cases left <;> cases anti <;> exact of_decide_eq_true rfl }

/-- **[P4.h8.s4.h5]** Every region of [P4.h8.d5] has the collinear set `{target, qqg vertex}`
([P4.h8.s1.z17] for the whole class): `{target}` alone is excluded by the target self-energy clause
[RG.5a] (B65 (c)). -/
theorem targetOnlyDIS_region_eq (f : Fin nf) (left anti : Bool)
    (R : Region (targetOnlyDIS f left anti)) : R.A = ({0, 3} : Finset (Fin 4)) := by
  obtain ⟨A, hA⟩ := R
  change A = ({0, 3} : Finset (Fin 4))
  have h0 : (0 : Fin 4) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 4) ∉ A := hA.current_not_mem 1 f rfl
  have h2 : (2 : Fin 4) ∉ A := hA.current_not_mem 2 f rfl
  have hx : ∀ e : Fin 10, (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) e = 3 →
      e = 7 ∨ e = 8 ∨ e = 9 := by decide
  have h3 : (3 : Fin 4) ∈ A := by
    by_contra h3
    have hcut : ¬ (targetOnlyDIS f left anti).IsCut (8 : Fin 10) := fun h => h.2.2 rfl
    rcases hA.no_target_selfEnergy (8 : Fin 10) h3 h1 hcut {3}
        (by intro v hv; rw [Finset.mem_singleton] at hv; subst hv; exact Finset.mem_compl.2 h3)
        (Finset.mem_singleton.2 rfl)
        (fun h => absurd (Finset.mem_singleton.1 h) (show ¬ (1 : Fin 4) = 3 by decide)) (by
          intro e he _ hv hp
          rcases hx e (Finset.mem_singleton.1 hv) with rfl | rfl | rfl
          · exact absurd h0 hp
          · exact absurd rfl he
          · exact absurd h0 hp) with ⟨v, hv, hp⟩ | ⟨e, he, hp, hc⟩
    · rw [Finset.mem_singleton] at hv
      subst hv
      exact absurd hp (by simp [VertexKind.photonFlavor])
    · rcases hx e (Finset.mem_singleton.1 he) with rfl | rfl | rfl
      · exact hc.2.1 rfl
      · exact h1 hp
      · exact hc.2.1 rfl
  ext v
  fin_cases v <;> simp [h0, h1, h2, h3]

/-- **[P4.h8.s4.h6] (TODO) Matching of the target-only representatives** (B90 (A)): the projected
term of [P4.h8.d5] at `A = {target, qqg}` is the weighted Born endpoint times the value of the PDF
graph [P4.h8.d6]. True factor by factor (check in NOTES/blockers/B90.md): equal labelling, coupling
and colour factors; the collinear piece [GE.E24z2] and the PDF chain [GE.E32e] are the same product
`γ⁺/2`, `k̸/(k² ± iη)`, `qqg` slot at the unprojected `k`; the hard trace, cut Jacobian and on-shell
map are those of the `k = 0` handbag [P4.h7.h62] and fix `k⁺ = xP⁺`, the pinned value of the
PDF graph. The equality holds at each `η > 0`, before the limit. -/
theorem evalD_targetOnlyDIS_eq_pdf {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)))
        (disExpr th ct T (targetOnlyDIS f left anti) i x Q μ)) ε =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
          (targetOnlyPDF f left anti) x μ ε := by
  sorry

end DISFact
