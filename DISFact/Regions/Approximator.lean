import DISFact.Graphs.GraphValues
import DISFact.Regions.Region
import DISFact.Graphs.FeynmanRules
import DISFact.Subtraction.Identity
import DISFact.Subtraction.Linear

/-!
# Chapter 5 — Regions: the approximator `T_R` and region scales

`T_R` is the collinear approximation for region `R`. It acts on the **structured** graph
expressions of `DISFact/Graphs/GraphExpr.lean` (decision of the project lead, 2026-12-03,
`NOTES/blockers.md` B18, option S1), term by term:
* the momenta entering `H(R)` from `A(R)` are replaced by their collinear projections
  `k ↦ (k⁺, 0, 0_T)` ([F1.14]) in the factors of `H(R)`, while `A(R)` keeps the exact momenta
  ([RG.11.d3]–[RG.11.d5]);
* on a side of the cut where a quark or antiquark enters `H`, every gluon entering `H` gets the
  K-gluon numerator `k^μ n^ν/(n·k)` (Grammer–Yennie, Q13) ([RG.11.d6]);
* the spinor projection of the quark entering `H` (Q13: `γ⁺γ⁻/4`) and the projection of a
  physically polarized gluon entering `H` are the TODO-def [RG.11.d7], pending the convention
  questions Q-I4 and Q-I5.

The region terms [RG.13]–[RG.15] are the subtraction terms (P2) of the graph expression
`disExpr` [GE.19], evaluated with `eval` [GE.16]; so they are integrands of the same type as
before and H4, H5 and P3 keep their statements.

**Scales** (multi-scale H4/H5, decision Q-RG17/D4 option 1, 2026-12-02): each region `R` has its
own radial variable `λ_R` ([RG.12]); the collinear scale of the graph is
`λ* = min_{R not maximal} λ_R`, or `Q` if every region is maximal or there is none ([RG.12a]).
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

/-- **[RG.11.d1] Composition of momentum substitutions** `(σ ∘ τ)ⱼₖ = ∑ₘ σⱼₘ ∘ τₘₖ`,
componentwise ([GE.10]). -/
def MomSub.comp {Γ : CutGraph nf} (σ τ : MomSub Γ) : MomSub Γ :=
  fun j k => ⟨∑ m, (σ j m).plus * (τ m k).plus, ∑ m, (σ j m).minus * (τ m k).minus,
    ∑ m, (σ j m).perp * (τ m k).perp⟩

/-- **[RG.11.1]** Composition of substitutions acts as composition. -/
theorem MomSub.apply_comp {Γ : CutGraph nf} (σ τ : MomSub Γ) (ℓ : FullLoop Γ) :
    (σ.comp τ).apply ℓ = σ.apply (τ.apply ℓ) := by
  funext j
  simp only [MomSub.apply, MomSub.comp, CompScale.apply, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_smul, Finset.smul_sum, mul_assoc, smul_smul]
  rw [Finset.sum_comm (γ := Fin Γ.g.loops) (f := fun x y => (σ j y).plus * ((τ y x).plus * _)),
    Finset.sum_comm (γ := Fin Γ.g.loops) (f := fun x y => (σ j y).minus * ((τ y x).minus * _)),
    Finset.sum_comm (γ := Fin Γ.g.loops) (f := fun x y => ((σ j y).perp * (τ y x).perp) • _)]

end GE

/-- **[RG.11.d2] Hard-end attachment half-edges** of the vertex set `A`: the half-edges at a vertex
outside `A` whose line ends in `A` (the `H` ends of the `A`–`H` lines, both sides of the cut). -/
def hardAttach (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h => Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∈ A

/-- **[RG.11.d3] Inflow loops** of `A` for a routing: the loop variables that occur in the
momentum of some `A`–`H` line. Projecting exactly these loop variables in the factors of `H`
projects every momentum entering `H` from `A` (the projection is linear), provided the routing
carries no `q` on the `A`–`H` lines (`NOTES/questions.md` Q-I6). -/
def inflowLoops {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (A : Finset (Fin Γ.g.nV)) :
    Finset (Fin Γ.g.loops) :=
  Finset.univ.filter fun j => ∃ h ∈ hardAttach Γ A, ρ.loopCoeff h j ≠ 0

/-- **[RG.11.d4] Hard-part substitution:** the collinear projection [GE.9b] on the inflow loops
[RG.11.d3], the identity on the other loop variables. -/
def hardSub {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (A : Finset (Fin Γ.g.nV)) :
    GE.MomSub Γ :=
  fun j k => if j = k then (if j ∈ inflowLoops ρ A then GE.CompScale.collinear else ⟨1, 1, 1⟩)
    else ⟨0, 0, 0⟩

/-- **[RG.11.d5] Momentum projection of one term:** every vertex factor outside `A` and every
propagator with both ends outside `A` sees the hard-part substitution [RG.11.d4] after its own
substitution; `A` and the `A`–`H` lines keep their momenta. -/
def momProj {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) : GE.Term Γ :=
  { t with
    vsub := fun v => if v ∈ A then t.vsub v else (hardSub t.route A).comp (t.vsub v)
    lsub := fun h => if Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A then
      (hardSub t.route A).comp (t.lsub h) else t.lsub h }

/-- **[RG.11.d6] K-gluons of one term** (Q13): on each side of the cut on which a quark or
antiquark enters `H` from `A`, every gluon entering `H` from `A` gets the K-gluon numerator,
marked at its `H` end ([GE.11]). -/
noncomputable def kGluons {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) : GE.Term Γ :=
  open Classical in
  { t with
    gnum := fun h =>
      if h ∈ hardAttach Γ A ∧ Γ.g.field h = .gluon ∧
          ∃ h' ∈ hardAttach Γ A, Γ.side (Γ.g.vtx h') = Γ.side (Γ.g.vtx h) ∧
            CutGraph.isQuarkLike (Γ.g.field h') then .kGluon
      else t.gnum h }

/-- **[RG.11.d9] Collinear pair projection of `A`** ([GE.11d]; decisions Q-I4, Q-I5): on the
`H` ends of the attachments of the parton entering `H`:
* `quark hL hR` if each side of the cut has a quark or antiquark attachment (unique by
  [RG.5] `attach_one_quark`), `hL` on the left, `hR` on the right;
* `gluon hL hR` if each side has exactly one attachment, a gluon (the physically polarized gluon);
* `none` otherwise: a side with no quark and several gluons is not covered (one physical gluon
  and K-gluons, which one is physical is open, `NOTES/questions.md` Q-I8). -/
noncomputable def pairOf (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) : Option (GE.PairProj Γ) :=
  open Classical in
  let q := fun s => ((Γ.attachments A s).filter fun h => CutGraph.isQuarkLike (Γ.g.field h)).toList
  match q true, q false with
  | [hl], [hr] => some (.quark (Γ.g.pair hl) (Γ.g.pair hr))
  | _, _ =>
    match (Γ.attachments A true).toList, (Γ.attachments A false).toList with
    | [hl], [hr] => if Γ.g.field hl = .gluon ∧ Γ.g.field hr = .gluon then
        some (.gluon (Γ.g.pair hl) (Γ.g.pair hr)) else none
    | _, _ => none

/-- **[RG.11.d7] TODO-def. Parton projections of one term** (Q13; decisions of the project lead,
2026-12-03, Q-I4: Collins's trace form `(γ⁻/2) tr(γ⁺ A/2)` for the quark; Q-I5: the transverse
projection over `d − 2` dimensions for the physical gluon): add the pair projection [RG.11.d9]
of `A` to the term's pair projections. Waits for [GE.12] `Term.pairProj` to hold several
projections: the recursion applies `T_H` to `C_c Γ`, whose terms already carry the projection at
the `A_c` attachments, and both must be kept (asked of Agent G on PR #14, 2026-12-03). -/
noncomputable def partonProj {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    GE.Term Γ :=
  sorry

/-- **[RG.11.d8] Approximation of one term** for the collinear vertex set `A`: momentum
projection [RG.11.d5], K-gluons [RG.11.d6], parton projections [RG.11.d7]. -/
noncomputable def approxTerm {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    GE.Term Γ :=
  partonProj A (kGluons A (momProj A t))

/-- **[RG.11] Approximator** `T_R` for region `R` of `Γ`, linear on graph expressions: the linear
extension of [RG.11.d8] for `A(R)`. Type changed from `Integrand Γ →ₗ[ℂ] Integrand Γ` by the
decision of the project lead, 2026-12-03 (`NOTES/blockers.md` B18, option S1): the approximator
acts on factorized terms, before contraction. The target and `(x, Q)` enter through the terms'
kinematic data [GE.11a]; the arguments are kept for the statement's shape. -/
noncomputable def approx (_T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (_x _Q : ℝ) :
    GE.GraphExpr Γ →ₗ[ℂ] GE.GraphExpr Γ :=
  Finsupp.lmapDomain ℂ ℂ (approxTerm R.A)

/-- **[RG.11.2]** The approximator on a single term. -/
theorem approx_single (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (x Q : ℝ)
    (t : GE.Term Γ) (c : ℂ) :
    approx T Γ R x Q (Finsupp.single t c) = Finsupp.single (approxTerm R.A t) c := by
  simp [approx]

/-- **[RG.12.d1] Light-front momentum of a line** of a cut graph with routing `ρ`, at light-front
loop variables `ℓ`: `(k⁺, k_T)` of the line ([GE.8]; these do not depend on the minus components),
with `k⁻` the on-shell value `k_T²/(2k⁺)` ([LF.7]). `q` is set to `0`: the lines used in [RG.12]
lie in `A(R)`, which carries no `q` under the routing convention Q-I6. -/
noncomputable def lineLF {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (h : Fin Γ.g.nH)
    (ℓ : LoopMomenta Γ) : LC :=
  LF.onShell ((GE.lineMomentum ρ ⟨0, 0, 0⟩ h (GE.fullOf ℓ 0)).plus,
    (GE.lineMomentum ρ ⟨0, 0, 0⟩ h (GE.fullOf ℓ 0)).perp)

/-- **[RG.12.d2] Lines measured by the region scale:** the half-edges at a vertex of `A(R)` whose
line does not end at the target blob (target legs are controlled by H3). -/
def scaleLines {Γ : CutGraph nf} (R : Region Γ) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h => Γ.g.vtx h ∈ R.A ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target

/-- **[RG.12] Region scale** `λ_R(ℓ)`, one per region (decision Q-RG17/D4 option 1,
2026-12-02; `NOTES/design-qd.md` appendix): the maximum of `√(|k⁻| P⁺ + k_T²)` over the
propagators of `Γ` with an end in `A(R)`, target legs excluded (H3 controls them), and `0` if
there are no such propagators. Since `A(R) ⊇ A(R')` for `R ≤ R'`, `λ_R ≥ λ_{R'}`; a maximal
region whose `A` is only the target has `λ = 0` (Collins's all-hard region).

**Body** (Agent I, 2026-12-03; `NOTES/design-lightfront.md` §5): line momenta from the routing
[GE.7] ([RG.12.d1]), with `k⁻` the on-shell value `k_T²/(2k⁺)` on every line (choice recorded as
`NOTES/questions.md` Q-I7); `0` if the graph has no routing. -/
noncomputable def regionScale (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) :
    LoopMomenta Γ → ℝ :=
  fun ℓ => match GE.routing Γ with
  | some ρ => ((scaleLines R).sup fun h =>
      Real.toNNReal (Real.sqrt (|(lineLF ρ h ℓ).minus| * T.Pplus + ‖(lineLF ρ h ℓ).perp‖ ^ 2)) :
        NNReal)
  | none => 0

/-- **[RG.12.1]** Region scales are nonnegative. -/
theorem regionScale_nonneg (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ)
    (ℓ : LoopMomenta Γ) : 0 ≤ regionScale T Γ R ℓ := by
  unfold regionScale
  split <;> simp

/-- **[RG.12.2]** Monotonicity in the region: if `A(R') ⊆ A(R)` (i.e. `R ≤ R'`), then
`λ_{R'} ≤ λ_R`. -/
theorem regionScale_anti (T : TargetSubgraph nf) (Γ : CutGraph nf) {R R' : Region Γ}
    (h : R ≤ R') (ℓ : LoopMomenta Γ) : regionScale T Γ R' ℓ ≤ regionScale T Γ R ℓ := by
  unfold regionScale
  split
  · exact_mod_cast Finset.sup_mono (fun e he => by
      simp only [scaleLines, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨(Region.le_iff R R').mp h he.1, he.2⟩)
  · exact le_rfl

/-- **[RG.12a] Collinear scale** `λ*(ℓ)` of a graph (decision Q-RG17/D4 option 1, 2026-12-02):
the minimum of `λ_R(ℓ)` over the regions `R` that are not maximal, or `Q` if every region is
maximal or there is no region. -/
noncomputable def collinearScale (T : TargetSubgraph nf) (Γ : CutGraph nf) (Q : ℝ)
    (ℓ : LoopMomenta Γ) : ℝ :=
  open Classical in
  if h : (Finset.univ.filter fun R : Region Γ => ¬ IsMax R).Nonempty then
    (Finset.univ.filter fun R : Region Γ => ¬ IsMax R).inf' h fun R => regionScale T Γ R ℓ
  else Q

/-- **[RG.13.d1] Subtraction terms of a DIS cut graph as graph expressions:**
`C_R Γ = T_R(Γ − ∑_{R'<R} C_{R'} Γ)` applied to the expression [GE.19] of `Γ` ([P2.d1]
specialized to the region poset of `Γ`). -/
noncomputable def regionTermExpr (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    GE.GraphExpr Γ :=
  Subtraction.subtractionTerm (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr) R

/-- **[RG.15.d1] Remainder of a DIS cut graph as a graph expression:** `Γ − ∑_R C_R Γ`. -/
noncomputable def regionRemainderExpr (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    GE.GraphExpr Γ :=
  Subtraction.remainder (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr)

/-- **[RG.13] Subtraction terms of a DIS cut graph:** `C_R Γ = T_R(Γ − ∑_{R'<R} C_{R'} Γ)` applied
to the integrand of `Γ` ([P2.d1] specialized to the region poset of `Γ`). Body changed by the
decision of the project lead, 2026-12-03 (B18, S1): the subtraction is done on the graph
expression and the result evaluated with [GE.16]. -/
noncomputable def regionTerm (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    Integrand Γ :=
  GE.eval (regionTermExpr th ct T Γ i x Q μr R)

/-- **[RG.14]** What remains of `Γ` before `R` is subtracted: `Γ − ∑_{R'<R} C_{R'} Γ`. Body
changed by the decision of the project lead, 2026-12-03 (B18, S1): evaluated with [GE.16]. -/
noncomputable def regionBefore (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    Integrand Γ :=
  GE.eval (Subtraction.beforeRegion (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr) R)

/-- **[RG.15] Remainder of a DIS cut graph:** `Γ − ∑_R C_R Γ`. Body changed by the decision of
the project lead, 2026-12-03 (B18, S1): evaluated with [GE.16]. -/
noncomputable def regionRemainder (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  GE.eval (regionRemainderExpr th ct T Γ i x Q μr)

/-- **[RG.15.1]** The remainder is the integrand minus the region terms:
`Γ − ∑_R C_R Γ` after evaluation ([I.3]). -/
theorem regionRemainder_eq (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainder th ct T Γ i x Q μr =
      disIntegrand th ct T Γ i x Q μr - ∑ R, regionTerm th ct T Γ i x Q μr R :=
  Subtraction.map_remainder_eq _ _ GE.eval.toAddMonoidHom

/-- **[RG.15a] Collinear-subtracted integrand** `Γ − ∑_{R not maximal} C_R Γ` (multi-scale H5,
decision Q-RG17/D4 option 1, 2026-12-02). -/
noncomputable def collinearSubtracted (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  open Classical in
  disIntegrand th ct T Γ i x Q μr -
    ∑ R ∈ Finset.univ.filter (fun R : Region Γ => ¬ IsMax R), regionTerm th ct T Γ i x Q μr R

/-- **[RG.15b] Maximal-region terms** `∑_{R maximal} C_R Γ` (multi-scale H5, decision
Q-RG17/D4 option 1, 2026-12-02). -/
noncomputable def maximalTerms (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  open Classical in
  ∑ R ∈ Finset.univ.filter (fun R : Region Γ => IsMax R), regionTerm th ct T Γ i x Q μr R

/-- **[RG.15c]** The remainder is the collinear-subtracted integrand minus the maximal-region
terms. -/
theorem regionRemainder_eq_sub (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainder th ct T Γ i x Q μr =
      collinearSubtracted th ct T Γ i x Q μr - maximalTerms th ct T Γ i x Q μr := by
  classical
  rw [regionRemainder_eq, collinearSubtracted, maximalTerms,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun R : Region Γ => IsMax R)]
  abel

end DISFact
