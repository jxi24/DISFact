import DISFact.Graphs.GraphValues
import DISFact.Graphs.GraphExprExamples
import DISFact.Regions.Hypotheses

/-!
# The order-0 PDF and Collins's operator definition (B30, follow-up of #40)

The PDF-counterterm branch [GE.E33o] uses the order-0 PDF `f⁰_b` [GE.E33n], the sum of the [G.36]
values over `pdfGraphs nf b 0` ([GE.E33r]). Decision of the project lead (2026-12-06, #40): a proved
lemma ties it to Collins's operator definition at lowest order,
(Collins 2011, eq. (6.31) for a quark, eq. (6.33) for an antiquark), in the correlator form of
[G.29] (`TargetSubgraph` docstring):
`f_q(ξ) = ∫ dk⁻ d²k_T/(2π)⁴ Σ_c tr[(γ⁺/2) Φ_{·c,·c}(k)]|_{k⁺ = ξP⁺}`.

Route (B30, last bullet):
* (i) the [G.36] value of the tree graph `pdfTree b` [GE.27] is `1/(3!·6!)` times the correlator
  form ([GE.E33w], [GE.E33x]);
* (ii) the graphs of `pdfGraphs nf b 0` are the `3!·6!` labellings of `pdfTree b` [GE.E33z]
  (relabelling [GE.E33y]), which have the value of `pdfTree b` ([GE.E33ab]), and graphs whose value
  is `0` ([GE.E33ac]: the target attached to the Wilson line; the evaluator's scope [GE.E32] needs a
  target with exactly two quark legs);
* together: `f⁰_q = ` Collins (6.31) and `f⁰_q̄ = ` Collins (6.33) at lowest order ([GE.E33ad],
  [GE.E33ae]).

The gluon operator is outside the scope of the evaluator ([GE.E32], TODO), so the gluon is not
covered here.
-/

namespace DISFact

open MeasureTheory

/-- **[GE.E33t] Integrand of the tree-level antiquark density** of flavor `f` at leg momentum `k`:
`Σ_c tr[(γ⁺/2) Φ̄_{·c,·c}(k)]` with `Φ̄` the antiquark-pair amplitude
`T.amp [(.antiquark f, true), (.quark f, false)] (k, k)` (orientation Q-G8, decision of the
project lead, 2026-12-04: row = Dirac index of the antiquark leaving `T` on the left). This is the
integrand of Collins (6.33), `f_q̄(ξ) = ∫ dw⁻/(2π) e^{−iξP⁺w⁻} Tr[(γ⁺/2) ⟨P| ψ(w) ψ̄(0) |P⟩]`,
in momentum space ([G.29]); the antiquark analogue of [H3.d4]. -/
noncomputable def TargetSubgraph.treeAntiquarkDensity {nf : ℕ} (T : TargetSubgraph nf)
    (f : Fin nf) (k : LC) : ℂ :=
  ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) j i *
    T.amp [(.antiquark f, true), (.quark f, false)] ![k, k]
      (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))

/-- **[GE.E33u] Collins's lowest-order PDF in correlator form:** for a density `ρ` of the leg
momentum `k` ([H3.d4] for a quark, [GE.E33t] for an antiquark),
`∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) ρ(k) = (2π)^{−4} ∫ d²k_T ∫ dk⁻ ρ(ξP⁺, k⁻, k_T)`
(target-leg momenta in 4 dimensions, decision of 2026-12-02). With `ρ = T.treeQuarkDensity f` this
is Collins (6.31), with `ρ = T.treeAntiquarkDensity f` Collins (6.33) ([G.29]), with the
operator's fields contracted directly into the target (no QCD vertex). -/
noncomputable def collinsTreePdf {nf : ℕ} (T : TargetSubgraph nf) (ρ : LC → ℂ) (ξ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
    ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ km : ℝ, ρ ⟨ξ * T.Pplus, km, kT⟩

namespace CutGraph

variable {nf : ℕ}

/-- **[GE.E33y] Relabelling of a cut graph** by a permutation `σV` of the vertices and `σH` of
the half-edges: vertex `σV v` and half-edge `σH h` of the new graph are vertex `v` and half-edge
`h` of `Γ`. -/
def relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    CutGraph nf where
  g :=
    { nV := Γ.g.nV
      nH := Γ.g.nH
      vtx := fun h => σV (Γ.g.vtx (σH.symm h))
      kind := fun v => Γ.g.kind (σV.symm v)
      pair := fun h => σH (Γ.g.pair (σH.symm h))
      pair_invol := fun h => by simp [Γ.g.pair_invol]
      field := fun h => Γ.g.field (σH.symm h) }
  side := fun v => Γ.side (σV.symm v)

end CutGraph

namespace GE

variable {nf : ℕ}

open Classical in
/-- **[GE.E33z] The labellings of the tree PDF graph** `pdfTree b` [GE.27]: its relabellings
[GE.E33y] by all `3!` vertex and `6!` half-edge permutations. -/
noncomputable def pdfTreeLabellings (b : Parton nf) : Finset (CutGraph nf) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 6))).image
    fun σ => (pdfTree b).relabel σ.1 σ.2

section PdfTreeRouting

variable (a : Parton nf)
/-- **[GE.E33w.h1] Spanning tree of the tree graph** [GE.7c]: root `0`, vertex `1` hangs on
half-edge `2`, vertex `2` on half-edge `4`. -/
theorem up_pdfTree : Canon.up (pdfTree a) = ![none, some 2, some 4] := by
  funext v
  fin_cases v <;>
  simp (config := {decide := true}) [Canon.up, Canon.bfs, Canon.bfsFrom, Canon.bfsStep,
    Canon.rootInit, Canon.isRoot, Canon.atTarget, List.finRange_succ, Function.update]
/-- **[GE.E33w.h2] The chord of the tree graph** [GE.7e] is the cut Wilson line `3`–`5`. -/
theorem chords_pdfTree : Canon.chords (pdfTree a) = [3] := by
  simp (config := {decide := true}) [Canon.chords, Canon.isTree, up_pdfTree, List.finRange_succ]
/-- **[GE.E33w.h3]** The tree graph has one loop. -/
theorem loops_pdfTree : (pdfTree a).g.loops = 1 := by simp [FGraph.loops]
/-- **[GE.E33w.h4]** The tree graph has no photon vertex: every `q` source [GE.5] is `0`. -/
theorem qSource_pdfTree (v : Fin 3) : qSource (pdfTree a) v = 0 := by
  fin_cases v <;> simp [qSource]
/-- **[GE.E33w.h5]** The candidate `q` coefficients [GE.7m] of the tree graph vanish, whatever is
avoided. -/
theorem qCoeff_pdfTree (S : Finset (Fin 3)) (h : Fin 6) :
    Canon.qCoeff (Γ := pdfTree a) S h = 0 := by
  simp [Canon.qCoeff, Canon.subQ, qSource_pdfTree]
/-- **[GE.E33w.h6] Loop coefficients of a routing of the tree graph** with coordinate half-edge `3`:
forced by conservation and antisymmetry, `ℓ` flows out of the target along `0` and back in along
`1`. -/
theorem loopCoeff_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3)
    (h : Fin 6) (j : Fin (pdfTree a).g.loops) :
    R.loopCoeff h j = ![1, -1, -1, 1, 1, -1] h := by
  have e0 := congrFun (R.cons_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p0 := congrFun (R.pair_loop 0) j
  have p1 := congrFun (R.pair_loop 1) j
  have p3 := congrFun (R.pair_loop 3) j
  have c3 := congrFun (R.coord_loop j) j
  rw [hc] at c3
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e0 e1 e2
  simp at p0 p1 p3 c3
  fin_cases h <;> simp <;> omega
/-- **[GE.E33w.h7] The routing [GE.7] of the tree graph** (quark or antiquark) is the canonical one:
coordinate half-edge `3` (the cut Wilson line), no `q` flow. -/
theorem routing_pdfTree (ha : a ≠ .gluon) :
    ∃ R, routing (pdfTree a) = some R ∧ (∀ j, R.coord j = 3) ∧ ∀ h, R.qCoeff h = 0 := by
  have hwf := (pdfTree_isPDF a ha).wf
  have hq : ∑ v, qSource (pdfTree a) v = 0 := by simp [qSource_pdfTree]
  have hlen : (Canon.chords (pdfTree a)).length = (pdfTree a).g.loops := by
    rw [chords_pdfTree, loops_pdfTree]; rfl
  have h0 := Canon.checks_empty hwf (by simp) hq hlen
  have hS : ∀ S, Canon.Checks S hlen := by
    intro S
    have e : Canon.qCoeff (Γ := pdfTree a) S = Canon.qCoeff ∅ := by
      funext h; rw [qCoeff_pdfTree, qCoeff_pdfTree]
    unfold Canon.Checks at h0 ⊢
    rw [e]; exact h0
  have hc : ∀ j, Canon.coord hlen j = 3 := by
    have key : ∀ (l : List (Fin 6)) (_ : l = [3]) (i : ℕ) (hi : i < l.length),
        l.get ⟨i, hi⟩ = 3 := by
      rintro _ rfl i hi
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi; rfl
    intro j
    exact key _ (chords_pdfTree a) _ _
  have hA : ∀ S, ∃ R, canonicalRoutingAvoiding (pdfTree a) S = some R ∧
      (∀ j, R.coord j = 3) ∧ ∀ h, R.qCoeff h = 0 := by
    intro S
    unfold canonicalRoutingAvoiding
    rw [dite_eq_left hlen, dite_eq_left (hS S)]
    refine ⟨_, rfl, fun j => ?_, fun h => ?_⟩
    · dsimp only; exact hc j
    · dsimp only; exact qCoeff_pdfTree a S h
  obtain ⟨R, hR, h1, h2⟩ := hA (pdfTree a).regionUnion
  refine ⟨R, ?_, h1, h2⟩
  unfold routing
  rw [hR]
/-- **[GE.E33w.h8]** The tree graph has no counterterm vertex. -/
theorem hasCt_pdfTree : hasCt (Γ := pdfTree a) = false := by
  simp [hasCt, List.finRange_succ, VertexKind.ctOrder]

/-- **[GE.E33w.h9]** No term of the tree graph is an on-shell insertion [GE.E14g]: every uncut line
ends at the target. -/
theorem onShellInsertion_pdfTree (t : Term (pdfTree a)) : onShellInsertion t = false := by
  simp (config := {decide := true}) [onShellInsertion, List.finRange_succ, Canon.isCut]

/-- **[GE.E33w.h10]** The tree graph carries no power of `g_s`. -/
theorem gPower_pdfTree : (pdfTree a).g.gPower = 0 := by
  simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]

/-- **[GE.E33w.h11]** The tree graph has no regulated-direction candidate [GE.E27d]: the loop runs
through the target. -/
theorem hardDirs_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3) :
    hardDirs R = [] := by
  have hL : ∀ j, R.loopCoeff 0 j = 1 := fun j => loopCoeff_pdfTree a R hc 0 j
  have hsub : Subsingleton (Fin (pdfTree a).g.loops) := by rw [loops_pdfTree]; infer_instance
  simp only [hardDirs, List.filter_eq_nil_iff]
  intro c hc'
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hc'
  rcases hc' with ⟨j, -, rfl⟩ | ⟨j, -, k, ⟨-, hjk⟩, -⟩
  · simp only [annihTarget, List.all_eq_true, not_forall]
    refine ⟨0, List.mem_finRange _, ?_⟩
    simp [hL, Pi.single_apply]
  · exact absurd (Subsingleton.elim j k) (ne_of_lt (by simpa using hjk))

/-- **[GE.E33w.h12]** The tree graph has the tree shape [GE.E27g]: no candidate, target rows of full
rank. -/
theorem hardShape_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3) :
    hardShape R = .tree := by
  unfold hardShape
  rw [hardDirs_pdfTree a R hc]
  dsimp only
  rw [ite_eq_left_iff]
  intro hn
  exfalso
  apply hn
  have hl := loops_pdfTree a
  have j : Fin (pdfTree a).g.loops := ⟨0, by omega⟩
  refine le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_
  refine hl.le.trans (Nat.one_le_iff_ne_zero.mpr ?_)
  unfold Matrix.rank
  rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) 0
  simp [targetRows, loopCoeff_pdfTree a R hc] at this
open Filter Topology in
/-- **[GE.E33w.h13] The value of the tree graph as a `.tree` integral** (B31 resume steps (1)–(3)):
routing as in [GE.E33w.h7], no coupling factor, the `.tree` branch of [GE.15d]. -/
theorem pdfGraphValue_pdfTree_reduce (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) (ha : a ≠ .gluon) (ξ μ : ℝ) (ε : ℂ) :
    ∃ R : MomentumRouting (pdfTree a), (∀ j, R.coord j = 3) ∧ (∀ h, R.qCoeff h = 0) ∧
      pdfGraphValue th D ct T a (pdfTree a) ξ μ ε =
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt
              (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ)⟩ R)
            false 0 0 ℓ η ε ∂pinMeasure (pinPlus
              (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ)⟩ R)) := by
  obtain ⟨R, hR, hc, hq⟩ := routing_pdfTree a ha
  refine ⟨R, hc, hq, ?_⟩
  set k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ)⟩
  have hp : (Term.base k R).pdfCt = none := rfl
  have hr : (Term.base k R).route = R := rfl
  have hμ : (Term.base k R).kin.μ = μ := rfl
  simp only [pdfGraphValue, pdfExpr, hR, evalD, Finsupp.linearCombination_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  simp only [termEvalDBare, hp, hasCt_pdfTree, onShellInsertion_pdfTree, hr,
    hardShape_pdfTree a R hc, hμ]
  rw [FR.couplingFactor, gPower_pdfTree a]
  simp
/-- **[GE.E33w.h14]** The loop of the tree graph is pinned at `ℓ⁺ = ξP⁺` [GE.E31] (eikonal cut
coordinate, left side, no `q`). -/
theorem pinPlus_pdfTree (k : Kin nf) (ξ : ℝ) (hk : k.pdf = some (a, ξ))
    (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) :
    pinPlus (Term.base k R) = fun _ => some (ξ * k.T.Pplus) := by
  funext j
  have he : eikCoord R j = true := by
    simp (config := {decide := true}) [eikCoord, hc, Canon.isCut]
  simp [pinPlus, Term.base, hk, he, hc, hq]
end PdfTreeRouting

/-- **[GE.E33w] The [G.36] value of the quark tree graph in correlator form:** `pdfTree (.quark f)`
has value `1/(3!·6!)` (its labelling factor, Q-D2) times Collins (6.31) at lowest order [GE.E33u],
at every `ε` and scale (no power of `g_s`). The operator matrix `γ(cvec n)` [GE.27g] is [H3.d5]'s
`γ⁺` ([GE.E33ag]). TODO. -/
theorem pdfGraphValue_pdfTree_quark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (.quark f) (pdfTree (.quark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        collinsTreePdf T (T.treeQuarkDensity f) ξ := by
  obtain ⟨R, hc, hq, hv⟩ := pdfGraphValue_pdfTree_reduce th D ct T (.quark f) (by simp) ξ μ ε
  rw [hv, pinPlus_pdfTree _ _ ξ rfl R hc hq]
  sorry

/-- **[GE.E33x] The [G.36] value of the antiquark tree graph in correlator form:**
`pdfTree (.antiquark f)` has value `1/(3!·6!)` times Collins (6.33) at lowest order [GE.E33u].
TODO. -/
theorem pdfGraphValue_pdfTree_antiquark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (.antiquark f) (pdfTree (.antiquark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        collinsTreePdf T (T.treeAntiquarkDensity f) ξ := by
  obtain ⟨R, hc, hq, hv⟩ :=
    pdfGraphValue_pdfTree_reduce th D ct T (.antiquark f) (by simp) ξ μ ε
  rw [hv, pinPlus_pdfTree _ _ ξ rfl R hc hq]
  sorry

/-- **[GE.E33ag] The evaluator's `n̸` is [H3.d5]'s `γ⁺`:** the operator vertex [GE.E32c] uses
`γ(cvec n)`, `n = (0, 1, 0_T)`; with `cvec` the covariant components [GE.E4] (decision B31 (a)) this
is `(γ⁰ + γ³)/√2` in the Dirac representation of [F1.D5.aux], the matrix [H3.d5] calls `γ⁺`.
(Old, before B31 (a): `γ(cvec n) = gammaMinus`.) -/
theorem gamma_cvec_n_eq_gammaPlus : DiracModel4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaPlus, DiracModel4.γ, DiracModel4.slashM, DiracModel4.η, cvec, LC.toMink] <;> ring

/-- **[GE.E33aa] The tree graph has `3!·6!` distinct labellings** (it has no automorphism: the
target is the only target vertex, the two operator vertices sit on opposite sides, and the
half-edges at each vertex differ in species or in the vertex they join). TODO. -/
theorem card_pdfTreeLabellings (b : Parton nf) :
    (pdfTreeLabellings b).card = Nat.factorial 3 * Nat.factorial 6 := by
  sorry

/-- **[GE.E33ab] The labellings of the tree graph are order-0 PDF graphs with the tree graph's
value** (for a quark or an antiquark): the [G.36] value is invariant under relabelling. TODO. -/
theorem pdfTreeLabellings_value (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (b : Parton th.nf) (hb : b ≠ .gluon) (ξ μ : ℝ) (ε : ℂ) :
    ∀ Γ ∈ pdfTreeLabellings b, Γ ∈ pdfGraphs th.nf b 0 ∧
      pdfGraphValue th D ct T b Γ ξ μ ε = pdfGraphValue th D ct T b (pdfTree b) ξ μ ε := by
  sorry

/-- **[GE.E33ac] The other order-0 PDF graphs have value `0`** (for a quark or an antiquark). A PDF
graph with `gPower = 0` has only the target and the two operator vertices; besides the labellings
of `pdfTree b` the operators' fields can join as follows: the two parton half-edges joined to each
other and both Wilson-line half-edges to the target, or all four half-edges to the target. In both
the target's legs are not one quark pair, so the PDF chain [GE.E32] is `none` and the value is
`0`. TODO. -/
theorem pdfGraphValue_of_not_mem_pdfTreeLabellings (th : QCDTheory) (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (b : Parton th.nf) (hb : b ≠ .gluon)
    (ξ μ : ℝ) (ε : ℂ) :
    ∀ Γ ∈ pdfGraphs th.nf b 0, Γ ∉ pdfTreeLabellings b →
      pdfGraphValue th D ct T b Γ ξ μ ε = 0 := by
  sorry

/-- **[GE.E33af] The order-0 PDF is `3!·6!` times the value of the tree graph** (for a quark or an
antiquark), from [GE.E33r], [GE.E33aa]–[GE.E33ac]. -/
theorem treePdfD_eq_pdfTree (D : DimReg) (k : Kin nf) (b : Parton nf) (hb : b ≠ .gluon)
    (ε : ℂ) (ξ : ℝ) :
    treePdfD D k b ε ξ = (Nat.factorial 3 * Nat.factorial 6 : ℂ) *
      pdfGraphValue ⟨nf, k.charge, k.gaugeParam⟩ D k.ct k.T b (pdfTree b) ξ k.μ ε := by
  classical
  set th : QCDTheory := ⟨nf, k.charge, k.gaugeParam⟩
  have hL := pdfTreeLabellings_value th D k.ct k.T b hb ξ k.μ ε
  have hZ := pdfGraphValue_of_not_mem_pdfTreeLabellings th D k.ct k.T b hb ξ k.μ ε
  have hsub : pdfTreeLabellings b ⊆ pdfGraphs nf b 0 := fun Γ hΓ => (hL Γ hΓ).1
  rw [treePdfD_eq_sum_pdfGraphValue, ← Finset.sum_subset hsub (fun Γ hΓ hn => hZ Γ hΓ hn),
    Finset.sum_congr rfl (fun Γ hΓ => (hL Γ hΓ).2), Finset.sum_const, card_pdfTreeLabellings,
    nsmul_eq_mul]
  push_cast
  ring

/-- **[GE.E33ad] The order-0 quark PDF is Collins's definition (6.31) at lowest order** (B30 Q2,
project lead 2026-12-05/06): `f⁰_q(ξ) = ∫ dk⁻ d²k_T/(2π)⁴ Σ_c tr[(γ⁺/2) Φ_{·c,·c}(k)]|_{k⁺=ξP⁺}`
[GE.E33u], at every `ε` and scale. -/
theorem treePdfD_quark_eq_collins (D : DimReg) (k : Kin nf) (f : Fin nf) (ε : ℂ) (ξ : ℝ) :
    treePdfD D k (.quark f) ε ξ = collinsTreePdf k.T (k.T.treeQuarkDensity f) ξ := by
  rw [treePdfD_eq_pdfTree D k _ (by simp) ε ξ, pdfGraphValue_pdfTree_quark]
  field_simp

/-- **[GE.E33ae] The order-0 antiquark PDF is Collins's definition (6.33) at lowest order**
(B30 Q2, project lead 2026-12-05/06):
`f⁰_q̄(ξ) = ∫ dk⁻ d²k_T/(2π)⁴ Σ_c tr[(γ⁺/2) Φ̄_{·c,·c}(k)]|_{k⁺=ξP⁺}` [GE.E33u]. -/
theorem treePdfD_antiquark_eq_collins (D : DimReg) (k : Kin nf) (f : Fin nf) (ε : ℂ) (ξ : ℝ) :
    treePdfD D k (.antiquark f) ε ξ = collinsTreePdf k.T (k.T.treeAntiquarkDensity f) ξ := by
  rw [treePdfD_eq_pdfTree D k _ (by simp) ε ξ, pdfGraphValue_pdfTree_antiquark]
  field_simp


end GE


end DISFact
