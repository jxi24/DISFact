import DISFact.Graphs.GraphValues
import DISFact.Renorm.MSbar
import DISFact.Renorm.CouplingFactors
import DISFact.Renorm.CouplingPower
import DISFact.Graphs.FeynmanRules
import DISFact.Graphs.Splitting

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

/-- **[H2.d3a] Field counterterm of the PDF operator** for parton `a`, order `a_s`: `δ₂ = ct (ctQuark f 1)`
for a quark or antiquark, from `ψ₀ = Z₂^{1/2} ψ` in the operator with bare quark fields (B120 item 2 (A),
project lead 2026-12-23). `0` for the gluon: the analogous `δ₃` is not included (B120, open point). -/
noncomputable def pdfFieldCt {nf : ℕ} (ct : CounterTerms nf) (a : Parton nf) (ε : ℂ) : ℂ :=
  match a with
  | .quark f | .antiquark f => ct (.ctQuark f 1) ε
  | .gluon => 0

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
Q-D6, 2026-12-02) with the QCD vertices renormalized at the renormalization scale `μr`.
The operator has bare quark fields, `ψ̄₀ψ₀ = Z₂ ψ̄ψ`, so order two has the term `δ₂(μ_r)` [H2.d3a] times the
order-zero sum. Then finiteness gives the MS-bar `Z¹` with pole `−P/ε · S_ε` at `μ_f` (Collins (8.11): `Z_jj`
acts on the bare operator).
Old → new (B120 item 2 (A), project lead 2026-12-23): graph sum → graph sum, plus this term at `k = 2`;
`k ≠ 2` is unchanged ([H2.d3b]). -/
noncomputable def pdfBare (T : TargetSubgraph th.nf) (k : ℕ) (a : Parton th.nf) (μr : ℝ)
    (ε : ℂ) (ξ : ℝ) : ℂ :=
  (∑ Γ ∈ pdfGraphs th.nf a k, pdfGraphValue th D ren.ct T a Γ ξ μr ε) +
    if k = 2 then pdfFieldCt ren.ct a ε *
      ∑ Γ ∈ pdfGraphs th.nf a 0, pdfGraphValue th D ren.ct T a Γ ξ μr ε
    else 0

/-- **[H2.d3b]** Away from order two the bare PDF is the graph sum. -/
theorem pdfBare_of_ne_two (T : TargetSubgraph th.nf) {k : ℕ} (hk : k ≠ 2) (a : Parton th.nf)
    (μr : ℝ) (ε : ℂ) (ξ : ℝ) :
    ren.pdfBare T k a μr ε ξ =
      ∑ Γ ∈ pdfGraphs th.nf a k, pdfGraphValue th D ren.ct T a Γ ξ μr ε := by
  simp [pdfBare, hk]

/-- **[H2.d3c]** At order two the bare PDF is the graph sum plus the field counterterm of the operator
times the order-zero bare PDF. -/
theorem pdfBare_two (T : TargetSubgraph th.nf) (a : Parton th.nf) (μr : ℝ) (ε : ℂ) (ξ : ℝ) :
    ren.pdfBare T 2 a μr ε ξ =
      (∑ Γ ∈ pdfGraphs th.nf a 2, pdfGraphValue th D ren.ct T a Γ ξ μr ε) +
        pdfFieldCt ren.ct a ε * ren.pdfBare T 0 a μr ε ξ := by
  simp [pdfBare]

/-- **[H2.d5] Leading coefficient of the coupling re-expansion** (Q-H2d5).
The factor on each power of the coupling is `ρ^{−2ε}`, since the counterterm ratio is
`1 + O(a_s)`. -/
noncomputable def couplingPowDiagonal (j : ℕ) (ε : ℂ) (ρ : ℝ) : ℂ :=
  ((ρ : ℂ) ^ (-2 * ε : ℂ)) ^ j

/-- **[H2.d5]** The coupling renormalization factor at fixed regulator.
Use the quark–gluon vertex at flavor zero when available and the ghost–gluon
vertex for pure glue. Counterterms are coefficients of Z − 1 (Q-H2d5-off).
The choice of a representative does not assume Slavnov–Taylor identities. -/
noncomputable def couplingZa (ε : ℂ) : PowerSeries ℂ :=
  CouplingExpansion.schemeZa (nf := th.nf)
    (fun f j => ren.ct (.ctQQG f j) ε) (fun f j => ren.ct (.ctQuark f j) ε)
    (fun j => ren.ct (.ctGluon j) ε) (fun j => ren.ct (.ctGhostG j) ε)
    (fun j => ren.ct (.ctGhost j) ε)

/-- **[H2.d5]** Coupling renormalization starts with one in either flavor case. -/
theorem couplingZa_constant (ε : ℂ) :
    PowerSeries.constantCoeff (ren.couplingZa ε) = 1 := by
  unfold couplingZa
  apply CouplingExpansion.schemeZa_constant

/-- **[H2.d5] Re-expansion of the coupling**
(decisions Q16/(A), Q-H2d5, Q-H2d5-off). `couplingPow j m ε ρ`
is the coefficient of `a_s(μ_r)^m` in `a_s(μ_f)^j` at `d = 4 − 2ε`, where `ρ = μ_f / μ_r`
(indexed by powers of `a_s`, decision Q-D6, 2026-12-02). It
comes from the `d`-dimensional relation between the renormalized couplings at the two scales,
fixed by the bare coupling `g₀ = μ^ε Z_g(a_s(μ), ε) g(μ)`, `a_s = α_s/(4π)` (Q3, B20 (a)),
with `Z_g` built from the coupling
counterterms in `ct`; it carries factors `ρ^{−2ε}` and is not a pure pole. It vanishes for
`m < j`. The MS-bar factor `S_ε = (4π)^ε/Γ(1−ε)` belongs to the counterterms (Q8).
Reference for the expansion of the PDF at `μ_f` with the `μ_r` dependence: appendix of the
project lead's thesis, https://d.lib.msu.edu/etd/6889.
Old → new (#260, project lead 2026-12-26): the branch `1 ≤ j < m` was `sorry`, now
`CouplingExpansion.scalePower (couplingZa ε) (ρ^{−2ε}) j m` (from PR #226). -/
noncomputable def couplingPow (_ren : MSbarScheme th D) (j m : ℕ) (ε : ℂ) (ρ : ℝ) : ℂ :=
  if m = j then couplingPowDiagonal j ε ρ
  else if j = 0 ∨ m < j then 0
  else CouplingExpansion.scalePower (_ren.couplingZa ε) ((ρ : ℂ) ^ (-2 * ε : ℂ)) j m

/-- **[H2.d5]** The explicit low-order branches agree with the uniform
coefficient formula, including for a vanishing scale factor. -/
theorem couplingPow_eq_scalePower (j m : ℕ) (ε : ℂ) (ρ : ℝ) :
    ren.couplingPow j m ε ρ =
      CouplingExpansion.scalePower (ren.couplingZa ε) ((ρ : ℂ) ^ (-2 * ε : ℂ)) j m := by
  unfold couplingPow
  split
  · subst m
    exact (CouplingExpansion.scalePower_diag _ _ (ren.couplingZa_constant ε) j).symm
  · split
    · rename_i h
      rcases h with h | h
      · subst j
        exact (CouplingExpansion.scalePower_zero_of_pos _ _
          (ren.couplingZa_constant ε) (show 0 < m by omega)).symm
      · exact (CouplingExpansion.scalePower_of_lt _ _ h).symm
    · rfl

/-- **[H2.d5]** First off-diagonal correction entering both order-four PDFs. -/
theorem couplingPow_one_two (ε : ℂ) (ρ : ℝ) :
    let r := (ρ : ℂ) ^ (-2 * ε : ℂ)
    ren.couplingPow 1 2 ε ρ = PowerSeries.coeff 1 (ren.couplingZa ε) * r * (1 - r) := by
  rw [couplingPow_eq_scalePower]
  exact CouplingExpansion.scalePower_one_two _ _ (ren.couplingZa_constant ε)

/-- **[H2.d5]** The first correction for positive flavor count uses the
vertex and field at the same reference flavor, with the gluon term subtracted. -/
theorem couplingZa_linear_quark (ε : ℂ) (hn : 0 < th.nf) :
    PowerSeries.coeff 1 (ren.couplingZa ε) =
      2 * ren.ct (.ctQQG ⟨0, hn⟩ 1) ε - 2 * ren.ct (.ctQuark ⟨0, hn⟩ 1) ε -
        ren.ct (.ctGluon 1) ε := by
  unfold couplingZa
  exact CouplingExpansion.schemeZa_linear_pos _ _ _ _ _ hn

/-- **[H2.d5]** In pure glue the first correction uses the ghost vertex
and ghost field, with the same gluon contribution. -/
theorem couplingZa_linear_ghost (ε : ℂ) (hn : th.nf = 0) :
    PowerSeries.coeff 1 (ren.couplingZa ε) =
      2 * ren.ct (.ctGhostG 1) ε - 2 * ren.ct (.ctGhost 1) ε - ren.ct (.ctGluon 1) ε := by
  unfold couplingZa
  exact CouplingExpansion.schemeZa_linear_zero _ _ _ _ _ hn

open Polynomial in
/-- **[H2.d5]** At each finite order a common solution of the bare coupling
equation realizes every coefficient used in the PDF scale change. -/
theorem exists_couplingPow_matching (ε : ℂ) (ρ : ℝ) (N : ℕ) :
    let Z := PowerSeries.trunc (N + 1) (ren.couplingZa ε)
    ∃ A : ℂ[X], A.coeff 0 = 0 ∧
      X ^ (N + 1) ∣ Z.comp A * A - C ((ρ : ℂ) ^ (-2 * ε : ℂ)) * (Z * X) ∧
      ∀ j m : ℕ, m ≤ N → (A ^ j).coeff m = ren.couplingPow j m ε ρ := by
  simp only [couplingPow_eq_scalePower]
  exact CouplingExpansion.exists_scalePower_matching _ _ (ren.couplingZa_constant ε) N

/-- **[H2.d5]** At equal scales only the diagonal survives. -/
theorem couplingPow_same_scale (j m : ℕ) (ε : ℂ) :
    ren.couplingPow j m ε 1 = if m = j then 1 else 0 := by
  rw [couplingPow_eq_scalePower, Complex.ofReal_one, Complex.one_cpow]
  exact CouplingExpansion.scalePower_one _ (ren.couplingZa_constant ε) j m

/-- **[H2.d5]** The coefficient on the diagonal uses only the leading coupling relation. -/
@[simp] theorem couplingPow_diag (j : ℕ) (ε : ℂ) (ρ : ℝ) :
    ren.couplingPow j j ε ρ = couplingPowDiagonal j ε ρ := by
  simp [couplingPow]

/-- **[H2.d5]** The constant term of the zeroth power is one. -/
@[simp] theorem couplingPow_zero_zero (ε : ℂ) (ρ : ℝ) :
    ren.couplingPow 0 0 ε ρ = 1 := by
  simp [couplingPowDiagonal]

/-- **[H2.d5]** The one-loop diagonal coefficient keeps the exact scale factor. -/
@[simp] theorem couplingPow_one_one (ε : ℂ) (ρ : ℝ) :
    ren.couplingPow 1 1 ε ρ = (ρ : ℂ) ^ (-2 * ε : ℂ) := by
  simp [couplingPowDiagonal]

/-- **[H2.d5]** A positive-order coefficient of the zeroth power vanishes. -/
theorem couplingPow_zero_of_pos {m : ℕ} (hm : 0 < m) (ε : ℂ) (ρ : ℝ) :
    ren.couplingPow 0 m ε ρ = 0 := by
  simp [couplingPow, Nat.ne_of_gt hm]

/-- **[H2.d5]** Re-expansion never lowers the coupling order. -/
theorem couplingPow_of_lt {j m : ℕ} (h : m < j) (ε : ℂ) (ρ : ℝ) :
    ren.couplingPow j m ε ρ = 0 := by
  simp [couplingPow, ne_of_lt h, h]

/-- **[H2.d4] Renormalized PDF at `ε ≠ 0`** at factorization scale `μf`, as the coefficient of
`(g_s/4π)^k = a_s(μ_r)^{k/2}` (decision Q-D6, 2026-12-02: `k` counts powers of `g_s`; `Z`,
`couplingPow` count powers of `a_s`). The MS-bar kernel `Z = ∑_j Z^{(j)} a_s(μ_f)^j` is
re-expanded in `a_s(μ_r)` with `couplingPow`:
`∑_{m ≤ k/2} ∑_{j ≤ m} ∑_b [a_s(μ_f)^j]_{a_s(μ_r)^m} · Z^{(j)}_{ab} ⊗ f^{(k−2m), bare}_b(μ_r)`. -/
noncomputable def pdfRenEps (T : TargetSubgraph th.nf) (k : ℕ) (a : Parton th.nf) (μf μr : ℝ)
    (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (k / 2 + 1), ∑ j ∈ Finset.range (m + 1), ∑ b,
    ren.couplingPow j m ε (μf / μr) * conv (ren.Z j a b ε) (ren.pdfBare T (k - 2 * m) b μr ε) ξ

/-- **[H2.d5]** At a common nonzero scale the regulated PDF reduces to a
single sum over kernel orders. No coupling re-expansion terms survive. -/
theorem pdfRenEps_same_scale (T : TargetSubgraph th.nf) (k : ℕ) (a : Parton th.nf)
    {μ : ℝ} (hμ : μ ≠ 0) (ε : ℂ) (ξ : ℝ) :
    ren.pdfRenEps T k a μ μ ε ξ =
      ∑ m ∈ Finset.range (k / 2 + 1), ∑ b,
        conv (ren.Z m a b ε) (ren.pdfBare T (k - 2 * m) b μ ε) ξ := by
  unfold pdfRenEps
  rw [div_self hμ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · simp only [couplingPow_same_scale, ↓reduceIte, one_mul]
  · intro j _ hj
    simp [couplingPow_same_scale, Ne.symm hj]

/-- **[H2.d5]** At `k < 2`, the renormalized PDF uses just the constant coupling coefficient. -/
theorem pdfRenEps_of_lt_two (T : TargetSubgraph th.nf) {k : ℕ} (hk : k < 2)
    (a : Parton th.nf) (μf μr : ℝ) (ε : ℂ) (ξ : ℝ) :
    ren.pdfRenEps T k a μf μr ε ξ =
      ∑ b, conv (ren.Z 0 a b ε) (ren.pdfBare T k b μr ε) ξ := by
  simp [pdfRenEps, Nat.div_eq_of_lt hk, couplingPowDiagonal]

/-- **[H2.d5]** At `k = 2`, only the two known diagonal coupling coefficients enter the PDF. -/
theorem pdfRenEps_two (T : TargetSubgraph th.nf) (a : Parton th.nf) (μf μr : ℝ) (ε : ℂ)
    (ξ : ℝ) :
    ren.pdfRenEps T 2 a μf μr ε ξ =
      (∑ b, conv (ren.Z 0 a b ε) (ren.pdfBare T 2 b μr ε) ξ) +
      ∑ b, ((μf / μr : ℝ) : ℂ) ^ (-2 * ε : ℂ) *
        conv (ren.Z 1 a b ε) (ren.pdfBare T 0 b μr ε) ξ := by
  simp [pdfRenEps, Finset.sum_range_succ, couplingPow_zero_of_pos, couplingPowDiagonal]

/-- **[H2] MS-bar renormalization is valid:**
* counterterms vanish on non-counterterm vertex kinds, and an order-`j` counterterm is
  `S_ε^j` times a pure pole;
* `Z^{(0)}_{ab} = δ_{ab} δ(1 − z)`, and for `j ≥ 1` every component of `Z^{(j)}_{ab}` is `S_ε^j`
  times a pure pole (uniformly in `z`: pointwise in `z`); here `Z^{(j)}` is the coefficient of
  `a_s(μ_f)^j`, the scheme's own coupling (decision Q16/(A));
* the one-loop current and quark-field counterterms agree, `δ₁ = δ₂` per flavor ([H2.w], B53);
* the quark and antiquark block of `Z^{(1)}` is the one-loop MS-bar kernel, `−S_ε P⁽⁰⁾_qq/ε` on the
  diagonal and `0` off it ([H2.z1], B132);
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
  /-- **[H2.w]** One-loop MS-bar Ward identity for the conserved electromagnetic current,
  `δ₁ = δ₂` per flavor near `ε = 0` (decision of the project lead, 2026-12-08, B53 option (B)):
  a property of the scheme. [W.1] derives it from H1 for a single-flavor target; [R.15a.3]
  needs it for every flavor. -/
  ct_ward : ∀ f : Fin th.nf,
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.ct (.ctCurrent f 1) ε = ren.ct (.ctQuark f 1) ε
  /-- **[H2.z1]** One-loop PDF kernel between quarks and antiquarks, near `ε = 0` with one
  neighbourhood for all `z`: `Z^{(1)}_{ab} = δ_{ab} (−S_ε P⁽⁰⁾_qq/ε)` ([H.P2], value Q-H3; decision of
  the project lead, 2026-12-26, B132 option (A)). Old → new: only the pure pole of `Z_msbar` → this
  value. The pure pole and [H1.fin] for one target do not fix it: a change `Z_{uu} + D`, `Z_{ud} − D`
  cancels for a target with equal `u` and `d` densities. Entries with a gluon are not constrained. -/
  Z_one : ∀ a b : Parton th.nf, a ≠ .gluon → b ≠ .gluon →
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.Z 1 a b ε = if a = b then FR.expectedZ1qq ε else 0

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
