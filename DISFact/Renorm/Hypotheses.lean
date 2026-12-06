import DISFact.Graphs.GraphValues
import DISFact.Renorm.MSbar
import DISFact.Graphs.FeynmanRules

/-!
# Chapter 4 — Renormalization: the MS-bar scheme (H1 finiteness, H2)

An `MSbarScheme` supplies the UV counterterm coefficients of QCD (one per counterterm vertex kind
and order) and the PDF renormalization kernels `Z^{(j)}_{ab}(ε)`. `MSbarScheme.Valid` is the
content of H2 (counterterms are MS-bar pure poles; `Z` is a pure-pole convolution kernel with
`Z^{(0)} = δ`). The finiteness half of H1 (sums of graphs with counterterms have a finite limit
as `ε → 0`) is `MSbarScheme.FiniteFor T K` (through order `K`), assumed per target (decision of
the project lead, 2026-12-02, B10). Because pure-pole counterterms that make everything finite are unique ([R.4]),
`Valid` together with finiteness pins the counterterms down.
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

/-- **[H2.d2]** Sum of the regulated values of all DIS cut graphs with `gPower = k` (with
counterterm vertices) at `d = 4 − 2ε`: the coefficient of `(g_s/4π)^k = a_s(μ_r)^{k/2}`
(decision Q-D6, 2026-12-02; odd `k` allowed). -/
noncomputable def disSum (T : TargetSubgraph th.nf) (k : ℕ) (i : StructFn) (x Q μr : ℝ)
    (ε : ℂ) : ℂ :=
  ∑ Γ ∈ disGraphs th.nf k, disGraphValue th D ren.ct T Γ i x Q μr ε

/-- **[H2.d3] Bare PDF at `g_s` power `k`:** sum of the regulated values of all PDF cut graphs for
parton `a` with `gPower = k`, i.e. the coefficient of `(g_s/4π)^k = a_s(μ_r)^{k/2}` (decision
Q-D6, 2026-12-02) with the QCD vertices renormalized at the renormalization scale `μr`. -/
noncomputable def pdfBare (T : TargetSubgraph th.nf) (k : ℕ) (a : Parton th.nf) (μr : ℝ)
    (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∑ Γ ∈ pdfGraphs th.nf a k, pdfGraphValue th D ren.ct T a Γ ξ μr ε

/-- **[H2.d5] TODO-def. Re-expansion of the coupling** (decision Q16/(A)). `couplingPow j m ε ρ`
is the coefficient of `a_s(μ_r)^m` in `a_s(μ_f)^j` at `d = 4 − 2ε`, where `ρ = μ_f / μ_r`
(indexed by powers of `a_s`, decision Q-D6, 2026-12-02). It
comes from the `d`-dimensional relation between the renormalized couplings at the two scales,
fixed by the bare coupling `g₀ = μ^ε S_ε^{−1/2} Z_g(a_s(μ), ε) g(μ)`, `a_s = α_s/(4π)` (Q3, Q8),
with `Z_g` built from the coupling
counterterms in `ct`; it carries factors `ρ^{−2ε}` and is not a pure pole. It vanishes for
`m < j`. Needs the coupling and `μ^{2ε}` conventions (`NOTES/questions.md` Q3, Q8).
Reference for the expansion of the PDF at `μ_f` with the `μ_r` dependence: appendix of the
project lead's thesis, https://d.lib.msu.edu/etd/6889. -/
noncomputable def couplingPow (_ren : MSbarScheme th D) (j m : ℕ) (ε : ℂ) (ρ : ℝ) : ℂ :=
  sorry

/-- **[H2.d4] Renormalized PDF at `ε ≠ 0`** at factorization scale `μf`, as the coefficient of
`(g_s/4π)^k = a_s(μ_r)^{k/2}` (decision Q-D6, 2026-12-02: `k` counts powers of `g_s`; `Z`,
`couplingPow` count powers of `a_s`). The MS-bar kernel `Z = ∑_j Z^{(j)} a_s(μ_f)^j` is
re-expanded in `a_s(μ_r)` with `couplingPow`:
`∑_{m ≤ k/2} ∑_{j ≤ m} ∑_b [a_s(μ_f)^j]_{a_s(μ_r)^m} · Z^{(j)}_{ab} ⊗ f^{(k−2m), bare}_b(μ_r)`. -/
noncomputable def pdfRenEps (T : TargetSubgraph th.nf) (k : ℕ) (a : Parton th.nf) (μf μr : ℝ)
    (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (k / 2 + 1), ∑ j ∈ Finset.range (m + 1), ∑ b,
    ren.couplingPow j m ε (μf / μr) * conv (ren.Z j a b ε) (ren.pdfBare T (k - 2 * m) b μr ε) ξ

/-- **[H2] MS-bar renormalization is valid:**
* counterterms vanish on non-counterterm vertex kinds, and an order-`j` counterterm is
  `S_ε^j` times a pure pole;
* `Z^{(0)}_{ab} = δ_{ab} δ(1 − z)`, and for `j ≥ 1` every component of `Z^{(j)}_{ab}` is `S_ε^j`
  times a pure pole (uniformly in `z`: pointwise in `z`); here `Z^{(j)}` is the coefficient of
  `a_s(μ_f)^j`, the scheme's own coupling (decision Q16/(A));
* "pure pole" means near `ε = 0` ([R.1a] `IsPurePoleNear`, decision on B9, project lead,
  2026-12-02): the earlier for-all-`ε` form forced every order-`≥ 1` counterterm and `Z` to vanish,
  because `S_ε = 0` at `ε = 1, 2, …` in Mathlib (`Renorm.Vacuity`).
`Valid` is a property of the scheme alone. Finiteness of the graph sums is assumed per target,
[H1.fin] `FiniteFor` (decision of the project lead, 2026-12-02, B10). -/
structure Valid : Prop where
  ct_none : ∀ k, k.ctOrder = none → ren.ct k = 0
  ct_msbar : ∀ k j, k.ctOrder = some j →
    IsPurePoleNear fun ε => ren.ct k ε / msbarFactor ε ^ j
  Z_zero : ∀ a b ε, ren.Z 0 a b ε = if a = b then CoeffFn.deltaOne else 0
  Z_msbar : ∀ j, 1 ≤ j → ∀ a b,
    IsPurePoleNear (fun ε => (ren.Z j a b ε).delta / msbarFactor ε ^ j) ∧
    (∀ z, IsPurePoleNear fun ε => (ren.Z j a b ε).plus z / msbarFactor ε ^ j) ∧
    (∀ z, IsPurePoleNear fun ε => (ren.Z j a b ε).reg z / msbarFactor ε ^ j)

/-- **[H1.fin] Finiteness after renormalization, for one target, through order `K`** (the
finiteness half of **[H1]**): for every `g_s` power `k ≤ K`, the DIS graph sum with UV
counterterms and the renormalized PDF have finite limits as `ε → 0`. Stated per target and
assumed for each target in the main theorems (decision of the project lead, 2026-12-02, B10). It
used to be part of `Valid`, quantified over every H3 target, so a single pathological target made
H2 false for every scheme.

Bounded by the order `K` (decision of the project lead, 2026-12-03, Q-H1-order): the one-loop
theorem [P5.1] assumes `FiniteFor T 2`, the all-order theorems [P5.F], [P5] assume it for every
`K`. The earlier form (every `k`) made P5.1 assume all-order finiteness, i.e. all-order
renormalizability, so its joint non-vacuity [P5.V] could not be shown in this project.

Why it is a reasonable assumption (decision of the project lead, 2026-12-03, Q-H1-just). These
results justify the hypothesis; none of them is formalized, and none discharges it in Lean.
* UV, all orders: perturbative renormalizability of non-abelian gauge theories in dimensional
  regularization: 't Hooft, Nucl. Phys. B33 (1971) 173; 't Hooft and Veltman, Nucl. Phys. B44
  (1972) 189 and B50 (1972) 318. Rigorous treatments: Becchi, Rouet and Stora, Ann. Phys. 98
  (1976) 287 (BRST); Breitenlohner and Maison, Commun. Math. Phys. 52 (1977) 11, 39, 55
  (dimensional renormalization). These cover `se_finite` and the UV poles of `dis_finite`.
* IR, `dis_finite`: the soft and final-state collinear poles cancel in the sum over final-state
  cuts at fixed order, the Kinoshita–Lee–Nauenberg theorem: Kinoshita, J. Math. Phys. 3 (1962)
  650; Lee and Nauenberg, Phys. Rev. 133 (1964) B1549 (Collins 2011, Sec. 4.4 for the
  sum-over-cuts argument, Sec. 12.5.3 for its scope). The initial-state collinear region lies in
  the target, whose amplitude obeys H3.
* `pdf_finite`: UV renormalization of the light-ray quark and gluon operators with their Wilson
  lines, Collins and Soper, Nucl. Phys. B194 (1982) 445; Collins 2011, Ch. 10.

`se_finite` (decision of the project lead, 2026-12-03, B16): the one-loop renormalized off-shell
quark self-energy [G.34a] is finite. It is target independent; it pins the one-loop quark field
counterterm, which the DIS and PDF sums of a fixed target do not (they see only one combination of
the field and current counterterms, `NOTES/blockers.md` B16), and so gives the one-loop Ward
identity [W.1].

**All-orders:** `se_finite` pins only the one-loop quark counterterm `ct (ctQuark f 1)` (#54). -/
structure FiniteFor (T : TargetSubgraph th.nf) (K : ℕ) : Prop where
  dis_finite : ∀ k, k ≤ K → ∀ i (x Q μr : ℝ), 0 < x → x < 1 → 0 < Q → 0 < μr →
    ∃ L, Tendsto (ren.disSum T k i x Q μr) (𝓝[≠] 0) (𝓝 L)
  pdf_finite : ∀ k, k ≤ K → ∀ a (μf μr ξ : ℝ), 0 < ξ → ξ ≤ 1 → 0 < μf → 0 < μr →
    ∃ L, Tendsto (fun ε => ren.pdfRenEps T k a μf μr ε ξ) (𝓝[≠] 0) (𝓝 L)
  se_finite : ∀ (f : Fin th.nf) (p2 μr : ℝ), p2 < 0 → 0 < μr →
    ∃ L, Tendsto (fun ε => quarkSelfEnergy th D ren.ct f p2 μr ε) (𝓝[≠] 0) (𝓝 L)

end MSbarScheme

end DISFact
