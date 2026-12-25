import DISFact.Graphs.StruckLine
import DISFact.Graphs.RelabelValue
import DISFact.Graphs.MultiChainD
import DISFact.Graphs.OneGluonBlob
import DISFact.Graphs.OneGluonColor

/-!
# Contributor tasks: vanishing graph values

Project lead review, 2026-12-07 (PR #11): among DIS graphs with `k ≤ 2`, three families vanish by
colour: a closed quark loop attached by a single gluon (`tr Tᵃ = 0`), the same with a ghost loop
(`f^{abb} = 0`), and photon–gluon mixing through a quark loop (`tr Tᵃ = 0`). The statements are
colour-factor level (`colorFactorD`, [GE.E25]), with value-level versions ([GE.CZ3]–[GE.CZ6]) for the
pre-integrand [GE.E26] and for `evalD (disExpr …)` on terms with a tree hard shape. The chain colour
`hardColor` ([GE.E33j]) is read only by the PDF-counterterm branch [GE.E33k], never by `disExpr`
values, so no linking lemma is needed here. Not stated: terms with one hard loop (`.one`, the value
goes through `D.integral`/`endpointDR` of the zero function, which Wilson's axioms fix only off a
discrete set) and PDF graphs (`kin.pdf ≠ none`).
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.CZ0] A vertex set joined to the rest of the graph by exactly one gluon line:** `S` does
not contain the target, and the only propagators with one end in `S` and the other outside are the
gluon line `h0`–`pair h0` (`h0` at a vertex of `S`). External legs (`pair h = h`) are not joined to
anything. -/
def OneGluonBlob (Γ : CutGraph nf) (S : Finset (Fin Γ.g.nV)) (h0 : Fin Γ.g.nH) : Prop :=
  (∀ v ∈ S, Γ.g.kind v ≠ .target) ∧
  Γ.g.vtx h0 ∈ S ∧ Γ.g.vtx (Γ.g.pair h0) ∉ S ∧ Γ.g.field h0 = .gluon ∧
  ∀ h, Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∉ S → h = h0

/-- **[GE.CZ2.h1]** The colour factor [GE.E25] of an index assignment vanishes when the graph has
a ghost vertex: the vertex factor of a ghost vertex is `0`, since the fermion-line rule `lineRule`
[N.R2] has no entry for `.ghost`. -/
theorem colorFactorD_eq_zero_of_ghost (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost) (σ : Assign Γ) : colorFactorD t σ = 0 := by
  unfold colorFactorD
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _
  have hp : isPdfOp v = false := by simp [isPdfOp, hv]
  simp [hv, hp, Model.SM.slotKinds, Model.SM.lineRule, Model.SM.bosonColor]

/-- **[GE.CZ1.h18]** The colour factor [GE.E25] vanishes when the graph has a `gggg` vertex, which
has neither a fermion-line rule [N.R2] nor a colour part [N.R3c]. -/
theorem colorFactorD_eq_zero_of_gggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .gggg) (σ : Assign Γ) : colorFactorD t σ = 0 := by
  unfold colorFactorD
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _
  have hp : isPdfOp v = false := by simp [isPdfOp, hv]
  simp [hv, hp, Model.SM.slotKinds, Model.SM.lineRule, Model.SM.bosonColor]

/-- **[GE.CZ1] A blob joined by one gluon has vanishing colour factor** (covers the closed
quark-loop tadpole, `tr Tᵃ = 0`, and photon–gluon mixing through a quark loop, where `S`
contains a current vertex): if `S` consists of quark–gluon, ghost, three- and four-gluon and current
vertices only ([G.6]) and is joined to the rest by exactly one gluon line, then the colour factor
[GE.E25], summed over all index assignments, is `0`. Proof: with a ghost or four-gluon vertex every
term is `0` ([GE.CZ2.h1], [GE.CZ1.h18]); otherwise the colour sum over the labels inside `S` is an
`SU(3)`-invariant vector in the adjoint representation, hence `0` ([GE.CZ1.h17]).

Old → new (B131, project lead 2026-12-25): hypothesis `hwf : Γ.g.WellFormed` [G.16] added; without
it `S` may have external legs and the statement is false. -/
theorem colorFactorD_sum_eq_zero_of_oneGluonBlob (t : Term Γ) (hwf : Γ.g.WellFormed)
    (S : Finset (Fin Γ.g.nV)) (h0 : Fin Γ.g.nH) (hS : OneGluonBlob Γ S h0)
    (hkind : ∀ v ∈ S, (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ghost ∨ Γ.g.kind v = .ggg ∨
      Γ.g.kind v = .gggg ∨ ∃ f, Γ.g.kind v = .current f) :
    ∑ σ : Assign Γ, colorFactorD t σ = 0 := by
  by_cases hg : ∃ v, Γ.g.kind v = .ghost ∨ Γ.g.kind v = .gggg
  · obtain ⟨v, hv | hv⟩ := hg
    · exact Finset.sum_eq_zero fun σ _ => colorFactorD_eq_zero_of_ghost t v hv σ
    · exact Finset.sum_eq_zero fun σ _ => colorFactorD_eq_zero_of_gggg t v hv σ
  · push Not at hg
    refine colorFactorD_sum_eq_zero_of_blob t hwf S h0 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2
      fun v hv => ?_
    rcases hkind v hv with h | h | h | h | h
    exacts [.inl h, absurd h (hg v).1, .inr (.inl h), absurd h (hg v).2, .inr (.inr h)]

/-- **[GE.CZ4.h1]** A DIS term whose graph has a ghost vertex is outside the chain scope
[GE.E24]: the ghost vertex is neither the target nor of a chain kind, so `openChain` is `none`. -/
theorem openChain_eq_none_of_ghost (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost) : openChain t = none := by
  unfold openChain
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right_iff]
      intro h
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ h).2
      rw [List.all_eq_true] at hall
      have := hall v (List.mem_finRange v)
      simp [hv] at this

/-- **[GE.CZ6.h1]** A term with tree hard shape whose pre-integrand [GE.E26] vanishes has bare
dim-reg value [GE.15d] `0`: the integrand is `0`, so is its integral and the `η → 0⁺` limit. -/
theorem termEvalDBare_eq_zero_of_preIntegrandD (D : DimReg) (t : Term Γ)
    (htree : hardShape t.route = .tree)
    (hr : ∀ r H η d, preIntegrandD (t.withRes r) H η d = 0) (ε : ℂ) :
    termEvalDBare D t ε = 0 := by
  have h0 : ∀ H η d, preIntegrandD t H η d = 0 := hr t.res
  unfold termEvalDBare
  split_ifs
  · exact struckValueD_eq_zero_of_preIntegrandD t hr ε
  · rw [htree]
    simp only [termEvalDAt, h0, mul_zero, MeasureTheory.integral_zero, LF.minusValue_zero]
    rw [tendsto_const_nhds.limUnder_eq, mul_zero]

/-- **[GE.CZ2] A ghost tadpole has vanishing colour factor** (`f^{abb} = 0`): a ghost
vertex `v` whose ghost and antighost legs are joined to each other (a closed ghost loop at one
vertex) has colour factor `0`, summed over all index assignments. (The ghost propagators carry the
colour `δ` in [GE.E25], so the sum is `Σ_{b,c} f^{abc} δ_{bc} = 0`.) -/
theorem colorFactorD_sum_eq_zero_of_ghostTadpole (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost)
    (hloop : ∀ h, Γ.g.vtx h = v → Γ.g.field h ≠ .gluon →
      Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = v) :
    ∑ σ : Assign Γ, colorFactorD t σ = 0 :=
  Finset.sum_eq_zero fun σ _ => colorFactorD_eq_zero_of_ghost t v hv σ

/-- **[GE.CZ3] The pre-integrand of a DIS term vanishes for a one-gluon blob**: the
pre-integrand [GE.E26] of a term with `kin.pdf = none` whose graph has a one-gluon blob `S`
[GE.CZ0] of the vertex kinds of [GE.CZ1] is `0`, for every hard-loop split, `η` and `d`. Proof:
no quark line leaves `S`, so a quark walk that returns to the target never meets `S`, and the
vertices of `S` are off every open chain: the scopes [GE.E24], [GE.E24n], [GE.E24u], [GE.E24g1] all
fail and [GE.E26] is `0` by definition ([GE.CZ3.h7]). The colour sum [GE.CZ1] is not used. -/
theorem preIntegrandD_eq_zero_of_oneGluonBlob (t : Term Γ) (hpdf : t.kin.pdf = none)
    (S : Finset (Fin Γ.g.nV)) (h0 : Fin Γ.g.nH) (hS : OneGluonBlob Γ S h0)
    (hkind : ∀ v ∈ S, (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ghost ∨ Γ.g.kind v = .ggg ∨
      Γ.g.kind v = .gggg ∨ ∃ f, Γ.g.kind v = .current f)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = 0 :=
  preIntegrandD_eq_zero_of_noQuarkExit t hpdf S hS.1 _ hS.2.1 h0 (fun f => by simp [hS.2.2.2.1])
    hS.2.2.2.2 H η d

/-- **[GE.CZ4] The pre-integrand of a DIS term vanishes for a ghost tadpole**: as [GE.CZ3]
for the ghost vertex of [GE.CZ2] (a ghost vertex is not on the quark chain, so `openChain` fails;
or the colour sum vanishes). -/
theorem preIntegrandD_eq_zero_of_ghostTadpole (t : Term Γ) (hpdf : t.kin.pdf = none)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ghost)
    (hloop : ∀ h, Γ.g.vtx h = v → Γ.g.field h ≠ .gluon →
      Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = v)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = 0 := by
  rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_ghost t v hv)]
  exact preIntegrandMCD_eq_zero_of_ghost t v hv H η d

/-- **[GE.CZ5] A DIS graph with a one-gluon blob has expression value `0`** (tree hard
shape): for a cut graph `Γ` with a one-gluon blob [GE.CZ0] of the vertex kinds of [GE.CZ1], whose
routing has hard shape `tree` [GE.E27g], `evalD D (disExpr …) = 0` for every `D`. (From [GE.CZ3]:
the integrand is `0`, so is its Lebesgue integral, and the `η → 0⁺` limit of `0`.) -/
theorem evalD_disExpr_eq_zero_of_oneGluonBlob (th : QCDTheory) (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (hR : ∀ R, routing Γ = some R → hardShape R = .tree)
    (S : Finset (Fin Γ.g.nV)) (h0 : Fin Γ.g.nH) (hS : OneGluonBlob Γ S h0)
    (hkind : ∀ v ∈ S, (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ghost ∨ Γ.g.kind v = .ggg ∨
      Γ.g.kind v = .gggg ∨ ∃ f, Γ.g.kind v = .current f) :
    evalD D (disExpr th ct T Γ i x Q μ) = 0 := by
  unfold disExpr
  cases hr : routing Γ with
  | none => simp
  | some R =>
    funext ε
    rw [evalD_single, termEvalD_of_pdfCt_none D _ rfl]
    simp only [Pi.smul_apply, one_smul, Pi.zero_apply]
    exact termEvalDBare_eq_zero_of_preIntegrandD D _ (hR R hr)
      (fun _ H η d => preIntegrandD_eq_zero_of_oneGluonBlob _ rfl S h0 hS hkind H η d) ε

/-- **[GE.CZ6] A DIS graph with a ghost tadpole has expression value `0`** (tree hard
shape): as [GE.CZ5] for the ghost vertex of [GE.CZ2], from [GE.CZ4]. -/
theorem evalD_disExpr_eq_zero_of_ghostTadpole (th : QCDTheory) (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (hR : ∀ R, routing Γ = some R → hardShape R = .tree)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ghost)
    (hloop : ∀ h, Γ.g.vtx h = v → Γ.g.field h ≠ .gluon →
      Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = v) :
    evalD D (disExpr th ct T Γ i x Q μ) = 0 := by
  unfold disExpr
  cases hr : routing Γ with
  | none => simp
  | some R =>
    funext ε
    rw [evalD_single, termEvalD_of_pdfCt_none D _ rfl]
    simp only [Pi.smul_apply, one_smul, Pi.zero_apply]
    exact termEvalDBare_eq_zero_of_preIntegrandD D _ (hR R hr)
      (fun _ H η d => preIntegrandD_eq_zero_of_ghostTadpole _ rfl v hv hloop H η d) ε

/-- **[GE.E33ab.v′]** A PDF cut graph whose cut Wilson line is a bridge has value `0`
for `ξ > 0` (B39 "both", issue #96). -/
theorem pdfGraphValue_bridge_eq_zero (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) {Γ : CutGraph th.nf} {ξ μ : ℝ} (hξ : 0 < ξ)
    (ε : ℂ) (h : Fin Γ.g.nH) (hw : Γ.IsCutEikonal h) (S : Finset (Fin Γ.g.nV))
    (hbridge : ∀ e, (Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∉ S) ↔ e = h)
    (hno : ∀ v, (Γ.g.kind v).photonFlavor = none) :
    pdfGraphValue th D ct T a Γ ξ μ ε = 0 := by
  unfold pdfGraphValue pdfExpr
  cases hr : routing Γ with
  | none => simp
  | some R =>
    obtain ⟨hl, hq⟩ := routing_coeff_eq_zero_of_bridge R S h hbridge hno
    have hguard : ∃ e, Γ.IsCutEikonal e ∧ R.loopCoeff e = 0 ∧ R.qCoeff e = 0 ∧
        ξ * T.Pplus ≠ 0 := ⟨h, hw, hl, hq, (mul_pos hξ T.Pplus_pos).ne'⟩
    simp only [ite_eq_left hguard, map_zero, Pi.zero_apply]

end GE

end DISFact
