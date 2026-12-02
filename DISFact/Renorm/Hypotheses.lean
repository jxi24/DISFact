import DISFact.Renorm.MSbar
import DISFact.Graphs.FeynmanRules

/-!
# Chapter 4 — Renormalization: the MS-bar scheme (H1 finiteness, H2)

An `MSbarScheme` supplies the UV counterterm coefficients of QCD (one per counterterm vertex kind
and order) and the PDF renormalization kernels `Z^{(j)}_{ab}(ε)`. `MSbarScheme.Valid` is the
content of H2 (counterterms are MS-bar pure poles; `Z` is a pure-pole convolution kernel with
`Z^{(0)} = δ`) together with the finiteness half of H1 (sums of graphs with counterterms have a
finite limit as `ε → 0`). Because pure-pole counterterms that make everything finite are unique
([R.4]), `Valid` pins the counterterms down.
-/

namespace DISFact

open Filter Topology

/-- **[H2.d1] MS-bar renormalization data** for QCD and for the PDF operator. -/
structure MSbarScheme (th : QCDTheory) (D : DimReg) where
  /-- counterterm coefficient of each counterterm vertex kind, as a function of `ε` -/
  ct : CounterTerms th.nf
  /-- order-`j` PDF renormalization kernel `Z^{(j)}_{ab}(ε)` -/
  Z : ℕ → Parton th.nf → Parton th.nf → ℂ → CoeffFn

namespace MSbarScheme

variable {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D)

/-- **[H2.d2]** Sum of the regulated values of all order-`n` DIS cut graphs (with counterterm
vertices) at `d = 4 − 2ε`. -/
noncomputable def disSum (T : TargetSubgraph th.nf) (n : ℕ) (i : StructFn) (x Q μ : ℝ)
    (ε : ℂ) : ℂ :=
  ∑ Γ ∈ disGraphs th.nf n, disGraphValue th D ren.ct T Γ i x Q μ ε

/-- **[H2.d3] Bare PDF at order `n`:** sum of the regulated values of all order-`n` PDF cut
graphs for parton `a`. -/
noncomputable def pdfBare (T : TargetSubgraph th.nf) (n : ℕ) (a : Parton th.nf) (μ : ℝ)
    (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∑ Γ ∈ pdfGraphs th.nf a n, pdfGraphValue th D ren.ct T a Γ ξ μ ε

/-- **[H2.d4] Renormalized PDF at `ε ≠ 0`** (order `n`):
`∑_{j ≤ n} ∑_b Z^{(j)}_{ab} ⊗ f^{(n−j), bare}_b`. -/
noncomputable def pdfRenEps (T : TargetSubgraph th.nf) (n : ℕ) (a : Parton th.nf) (μ : ℝ)
    (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), ∑ b, conv (ren.Z j a b ε) (ren.pdfBare T (n - j) b μ ε) ξ

/-- **[H2] MS-bar renormalization is valid** (with the finiteness half of **[H1]**):
* counterterms vanish on non-counterterm vertex kinds, and an order-`j` counterterm is
  `S_ε^j` times a pure pole;
* `Z^{(0)}_{ab} = δ_{ab} δ(1 − z)`, and for `j ≥ 1` every component of `Z^{(j)}_{ab}` is `S_ε^j`
  times a pure pole (uniformly in `z`: pointwise in `z`);
* for every target obeying H3, the order-`n` DIS graph sum and the renormalized PDF have finite
  limits as `ε → 0`. -/
structure Valid : Prop where
  ct_none : ∀ k, k.ctOrder = none → ren.ct k = 0
  ct_msbar : ∀ k j, k.ctOrder = some j → IsPurePole fun ε => ren.ct k ε / msbarFactor ε ^ j
  Z_zero : ∀ a b ε, ren.Z 0 a b ε = if a = b then CoeffFn.deltaOne else 0
  Z_msbar : ∀ j, 1 ≤ j → ∀ a b,
    IsPurePole (fun ε => (ren.Z j a b ε).delta / msbarFactor ε ^ j) ∧
    (∀ z, IsPurePole fun ε => (ren.Z j a b ε).plus z / msbarFactor ε ^ j) ∧
    (∀ z, IsPurePole fun ε => (ren.Z j a b ε).reg z / msbarFactor ε ^ j)
  dis_finite : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ n i (x Q μ : ℝ),
    0 < x → x < 1 → 0 < Q → 0 < μ →
      ∃ L, Tendsto (ren.disSum T n i x Q μ) (𝓝[≠] 0) (𝓝 L)
  pdf_finite : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ n a (μ ξ : ℝ),
    0 < ξ → ξ ≤ 1 → 0 < μ →
      ∃ L, Tendsto (fun ε => ren.pdfRenEps T n a μ ε ξ) (𝓝[≠] 0) (𝓝 L)

end MSbarScheme

end DISFact
