import DISFact.Graphs.GraphValues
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

/-- **[GE.E33w] The [G.36] value of the quark tree graph in correlator form:** `pdfTree (.quark f)`
has value `1/(3!·6!)` (its labelling factor, Q-D2) times Collins (6.31) at lowest order [GE.E33u],
at every `ε` and scale (no power of `g_s`). TODO, blocked by B31: the evaluator's operator matrix
`γ(cvec n)` [GE.27g] is [H3.d5a]'s `γ⁻`, not [H3.d5]'s `γ⁺` ([GE.E33ag]), so this is false as stated
until the lead settles the slash convention. -/
theorem pdfGraphValue_pdfTree_quark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (.quark f) (pdfTree (.quark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        collinsTreePdf T (T.treeQuarkDensity f) ξ := by
  sorry

/-- **[GE.E33x] The [G.36] value of the antiquark tree graph in correlator form:**
`pdfTree (.antiquark f)` has value `1/(3!·6!)` times Collins (6.33) at lowest order [GE.E33u].
TODO, blocked by B31 (as [GE.E33w]). -/
theorem pdfGraphValue_pdfTree_antiquark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (.antiquark f) (pdfTree (.antiquark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        collinsTreePdf T (T.treeAntiquarkDensity f) ξ := by
  sorry

/-- **[GE.E33ag] The evaluator's `n̸` is [H3.d5a]'s `γ⁻`** (B31): the operator vertex [GE.E32c]
uses `γ(cvec n)`, `n = (0, 1, 0_T)`, with `cvec` the contravariant components [GE.E4], while
[F1.D5.aux] `slashM` contracts its argument as `v_μ γ^μ`; so the evaluator's `γ⁺` is
`(γ⁰ − γ³)/√2` in the Dirac representation of [F1.D5.aux], the matrix [H3.d5a] calls `γ⁻`. -/
theorem gamma_cvec_n_eq_gammaMinus : DiracModel4.γ (cvec ⟨0, 1, 0⟩) = gammaMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaMinus, DiracModel4.γ, DiracModel4.slashM, cvec, LC.toMink] <;> ring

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
