import DISFact.Graphs.CutGraph
import DISFact.Foundations.LightCone
import DISFact.Graphs.LightFront
import DISFact.DimReg.WilsonAxioms
import DISFact.Renorm.MSbar
import DISFact.Graphs.FeynmanHelpers

/-!
# Chapter 3 — Feynman graphs: target subgraph and Feynman-rule values

The target enters as a generic **target subgraph** `T` (blueprint "What perturbative means
here"): an abstract amplitude attached to the rest of the graph by parton legs, not built from
Feynman rules, and constrained only by hypothesis H3 (`TargetSubgraph.CollinearScaling`).

Graph values are defined from QCD Feynman rules in covariant gauge with ghosts, with the
`F_i` projectors and Dirac/color traces taken before integrating, so that integrands are
`ℂ`-valued (blueprint design choice "scalar integrands early").

**TODO-def.** The value maps below have `sorry` bodies: writing them requires the convention
decisions listed in `NOTES/questions.md` (Q3–Q9: normalization of `α_s` powers, vertex factors
and `i`'s, gauge-parameter treatment, the DIS frame, `F_i` projector normalization, the target
amplitude's index conventions).

**Dimensional regularization in graph values** (decision of the project lead, 2026-12-02, B11):
no Wick rotation. The light-cone components `k⁺, k⁻` of each loop momentum stay ordinary real
integrals, with Feynman `+i0` propagators; only the transverse integral is continued to
`d − 2 = 2 − 2ε` dimensions, by the functional `D`. The main theorems use the project's own
construction `D = radialDimReg` ([P0]), not an arbitrary functional obeying Wilson's axioms, so
these values are determined by the definitions. Defining them needs the radial construction on
transverse integrands containing target-amplitude factors and propagators with complex mass
`M² − i0`, `M² = m² − 2k⁺k⁻` of either sign (`NOTES/blockers.md` B11). The 4-dimensional integrand
[G.35] is formed with the `k⁻` integrals done first (`NOTES/design-lightfront.md`).
Integrals over the target-leg momenta stay 2-dimensional transverse: they are ordinary
4-dimensional Lebesgue integrals against `T.amp` and are not continued. Only hard loops and emitted
partons are regulated by `D` (decision of the project lead, 2026-12-02;
`NOTES/design-dimreg-dis-class.md`).

**Normalization of graph values** (decisions Q-D2 and Q-D6, 2026-12-02):
* every graph value carries the labelling factor `1/(nV! · nH!)`; summed over the labellings of
  one isomorphism class this gives the symmetry factor `1/|Aut|`;
* the coupling factor `(g_s/4π)^{gPower}` is stripped off, so the value of a graph with
  `gPower = k` is its coefficient of `(g_s/4π)^k = a_s(μ_r)^{k/2}` (`NOTES/questions.md` Q3, Q8).
-/

namespace DISFact

open MeasureTheory

/-- **[G.27] Dirac/Lorentz label of a target leg** (decision Q17: four dimensions for now, to be
revisited with Q10). Quarks carry a Dirac index (`tr 1 = 4`, Q2), gluons a Lorentz index; ghosts
and eikonal lines carry none. -/
def FieldKind.spinIdx {nf : ℕ} : FieldKind nf → Type
  | .quark _ | .antiquark _ | .gluon => Fin 4
  | .ghost | .antighost | .eikonal => Unit

/-- **[G.28] Color label of a target leg** (decision Q17: gauge group SU(3) for now). Quarks carry
a fundamental index (`Fin 3`), gluons and ghosts an adjoint index (`Fin 8`); eikonal lines are
never target legs and carry none. -/
def FieldKind.colorIdx {nf : ℕ} : FieldKind nf → Type
  | .quark _ | .antiquark _ => Fin 3
  | .gluon | .ghost | .antighost => Fin 8
  | .eikonal => Unit

/-- **[G.29] Target subgraph.** A target of momentum `P = (P⁺, m²/(2P⁺), 0_T)` and mass scale
`m`, with an amplitude for every list of parton legs. Each leg is a species and a side of the cut
(`true` = left). Leg momenta flow out of `T` on the left and into `T` on the right; the amplitude
maps leg momenta, spin and color labels to `ℂ`.

Orientation and normalization (decision of the project lead, 2026-12-03, Q-G4 and Agent H's Born
check Q-G5): `amp` is the full, **unamputated** blob, so target-leg lines carry no extra propagator.
For the quark pair `[(.quark f, true), (.antiquark f, false)]` at leg momenta `(k, k)`, the entry
with Dirac labels `(i, j)` and colour labels `(c, c')` is the quark correlator
`Φ_{ic, jc'}(k) = ∫ d⁴z e^{ik·z} ⟨P| ψ̄_{jc'}(0) ψ_{ic}(z) |P⟩`, with row `i` the Dirac index of the
quark leaving `T` on the left of the cut. With `(2π)^{−4}` in the loop measure,
`f_q(ξ) = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) Σ_c tr[(γ⁺/2) Φ_{·c, ·c}(k)]`, which equals
`∫ dw⁻/(2π) e^{−iξP⁺w⁻} ⟨P| ψ̄(0, w⁻, 0_T) (γ⁺/2) ψ(0) |P⟩`, Collins's preliminary definition
(Collins 2011, eq. (6.31); its `ψ` field is the quark taken out on the left of the cut). The Wilson
line of the gauge-invariant definition (§7.5) comes from the explicit eikonal lines of the PDF
graphs, not from `T`. -/
structure TargetSubgraph (nf : ℕ) where
  /-- the target's plus momentum -/
  Pplus : ℝ
  Pplus_pos : 0 < Pplus
  /-- the target's mass scale -/
  m : ℝ
  m_pos : 0 < m
  /-- the amplitude -/
  amp : (legs : List (FieldKind nf × Bool)) → (Fin legs.length → LC) →
    ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
    ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ

namespace TargetSubgraph

variable {nf : ℕ} (T : TargetSubgraph nf)

/-- **[G.30]** The target momentum `P = (P⁺, m²/(2P⁺), 0_T)`. -/
noncomputable def P : LC := ⟨T.Pplus, T.m ^ 2 / (2 * T.Pplus), 0⟩

/-- **[H3.d1] Decay weight** of a leg configuration at power `N`:
`∏ⱼ (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}`, with `kⱼ² = 2kⱼ⁺kⱼ⁻ − |kⱼ_T|²` the leg virtuality: the bound
of H3 `decay` and `holder` (decision of the project lead, 2026-12-03, condition 4 option (b);
formerly `|kⱼ⁻| P⁺` in place of `|kⱼ²|`). -/
noncomputable def decayWeight (N : ℝ) {legs : List (FieldKind nf × Bool)}
    (ks : Fin legs.length → LC) : ℝ :=
  ∏ j, (1 + (|LC.dot (ks j) (ks j)| + ‖(ks j).perp‖ ^ 2) / T.m ^ 2) ^ (-N)

/-- **[H3.d2] Distance of two leg configurations in collinear units** (decision B19, option (A),
project lead 2026-12-03): `Σⱼ |Δkⱼ⁺|/P⁺ + |Δkⱼ⁻| P⁺/m² + |Δkⱼ_T|/m`. Each term is invariant
under the boost `k ↦ (λk⁺, k⁻/λ, k_T)`, `P⁺ ↦ λP⁺`. -/
noncomputable def collinearDist {legs : List (FieldKind nf × Bool)}
    (ks ks' : Fin legs.length → LC) : ℝ :=
  ∑ j, (|(ks j).plus - (ks' j).plus| / T.Pplus + |(ks j).minus - (ks' j).minus| * T.Pplus / T.m ^ 2
    + ‖(ks j).perp - (ks' j).perp‖ / T.m)

/-- **[H3.d3] Interior, momentum-conserving leg configurations** at margin `δ` (decision B19,
option (A), project lead 2026-12-03): momentum is conserved across the cut (componentwise), the
total left plus fraction lies in `[δ, 1 − δ]`, and every leg has `δ P⁺ ≤ |k⁺| ≤ (1 − δ) P⁺`. The
lower bound keeps each leg away from `k⁺ = 0`, where `decay` (option (b), 2026-12-03) lets the
amplitude grow like `|k⁺/P⁺|^{η−1}`. -/
def InteriorConserving (δ : ℝ) (legs : List (FieldKind nf × Bool))
    (ks : Fin legs.length → LC) : Prop :=
  δ ≤ (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ ∧
    (∀ j, δ * T.Pplus ≤ |(ks j).plus| ∧ |(ks j).plus| ≤ (1 - δ) * T.Pplus) ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) =
        ∑ j with (legs.get j).2 = false, (ks j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks j).minus) =
        ∑ j with (legs.get j).2 = false, (ks j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks j).perp) =
        ∑ j with (legs.get j).2 = false, (ks j).perp

/-- **[H3] Collinear scaling of the target subgraph** (DRAFT, for review). Under the boost
`k ↦ (λk⁺, k⁻/λ, k_T)` of all legs together with `P⁺ ↦ λP⁺` the amplitude is invariant
(boost covariance: not needed at one loop, since the decay variable is boost invariant and `P⁺`
is fixed as `Q → ∞`; `NOTES/questions.md` Q11); the amplitude vanishes unless
the total plus momentum leaving on the left of the cut is a fraction in `(0, 1]` of `P⁺`
(support); and it falls off faster than any power of the leg
virtualities `|k²|` and of `k_T²` measured in units of `m²`, uniformly in `P⁺`, so that
`k⁺k⁻ ~ m²` and `k_T ~ m` (collinear scaling).

Per-leg support and momentum conservation (decision of the project lead, 2026-12-02, B10): the
blob conserves momentum (what leaves on the left of the cut returns on the right), and every leg
has `|k⁺| ≤ P⁺`. Physically this is momentum conservation in the hadron's infinite-momentum frame:
the spectator system carries non-negative plus momentum, so no parton carries more than `P⁺`
(`k⁺ ≤ P⁺`), and likewise for an antiparton (`−k⁺ ≤ P⁺`, i.e. `x ≥ −1`; Jaffe 1983 support
`|x| ≤ 1` of light-cone correlators).

Decay faster than any power (decision of the project lead, 2026-12-02, B10), chosen so that H3
also serves later pp work: it covers multi-leg blobs (each leg's integral converges), power
corrections to any order and transverse-momentum moments. Perturbative power-law tails at large
`k_T` are part of the explicit graphs outside `T`, not of `T` (question for Soper, Q11).

Small `k⁺` (decision of the project lead, 2026-12-03, condition 4 option (b), REVISIT): the decay
is in the virtuality `k² = 2k⁺k⁻ − k_T²` and in `k_T`, not in `k⁻` itself, and the amplitude may
grow like `|k⁺/P⁺|^{η−1}`. So on-shell wee partons (`k⁻ = k_T²/(2k⁺)` large) are allowed, and the
PDF may rise like a power as `ξ → 0`, as fitted sea and gluon PDFs do. The earlier form, decay in
`|k⁻| P⁺ + k_T²`, forced every PDF to stay bounded as `ξ → 0`. The cost is a `1/|k⁺|` from each
leg's `k⁻` integral, which the multi-leg (K-gluon) analysis must control near `k⁺ → 0`
(`NOTES/blockers.md` B15, REVISIT list).

Hölder continuity in the interior of the support (decision of the project lead, 2026-12-03, B19,
option (A)): in the real target the final-state singularity `K² = (k + q)² → 0` lies inside the
target-leg integral, where virtual (`δ⁺(K²)`) and real (`(K²)^{−1−ε}`) cuts combine into a plus
distribution. Pointwise-in-`x` factorization therefore needs a regular target (Collins §11.2.1:
"only if the structure functions are already smooth does factorization apply point-by-point").
The same regularity makes the plus-distribution convolution `conv` [R.8] well defined. Fitted PDFs
are real-analytic on `0 < x < 1` by construction; a grid-level check of CT14, CT18 and NNPDF3.x
found no jumps or kinks (`NOTES/blockers.md` B19). -/
structure CollinearScaling : Prop where
  /-- support: the total plus momentum leaving `T` on the left of the cut is a fraction in
  `(0, 1]` of `P⁺` -/
  support : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    0 < (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ∧
      (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1
  /-- per-leg support: every leg of a nonzero amplitude has `|k⁺| ≤ P⁺` (momentum conservation
  in the infinite-momentum frame; decision 2026-12-02, B10) -/
  leg_support : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    ∀ j, |(ks j).plus| ≤ T.Pplus
  /-- momentum conservation: the total momentum leaving `T` on the left of the cut equals the total
  momentum entering `T` on the right (componentwise; decision 2026-12-02, B10) -/
  conservation : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    (∑ j with (legs.get j).2 = true, (ks j).plus) =
        ∑ j with (legs.get j).2 = false, (ks j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks j).minus) =
        ∑ j with (legs.get j).2 = false, (ks j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks j).perp) =
        ∑ j with (legs.get j).2 = false, (ks j).perp
  /-- decay in the leg virtualities and `k_T` on the collinear scale, faster than any power
  (decision of the project lead, 2026-12-02, B10), with an integrable growth at small `k⁺`
  (decision of the project lead, 2026-12-03, condition 4 option (b), marked REVISIT): one exponent
  `η ∈ (0, 1]`, and for each leg configuration and **every** `N` a constant `C` with
  `∏ⱼ |kⱼ⁺/P⁺|^{1−η} · |amp| ≤ C ∏ⱼ (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}`, i.e.
  `|amp| ≤ C ∏ⱼ |kⱼ⁺/P⁺|^{η−1} (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}` away from `kⱼ⁺ = 0` -/
  decay : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ legs spins colors, ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
    (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤
      C * T.decayWeight N ks
  /-- Hölder continuity in the interior of the support, in collinear units (decision of the
  project lead, 2026-12-03, B19, option (A); Collins §11.2.1): one exponent `α ∈ (0, 1]`, and for
  every margin `δ > 0` and power `N` a constant `C` with
  `|amp ks − amp ks'| ≤ C · dist(ks, ks')^α · (w_N(ks) + w_N(ks'))` on interior momentum-conserving
  configurations -/
  holder : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ,
    ∀ ks ks', T.InteriorConserving δ legs ks → T.InteriorConserving δ legs ks' →
      ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
        C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')

end TargetSubgraph

/-- **[G.31] Loop momenta** of a cut graph, in light-front variables: `(k⁺, k_T) ∈ ℝ × ℝ²` per
loop ([LF.6]). Each loop's `k⁻` integral is done first: by residues for a virtual loop ([G.35b]),
or by the cut `δ⁺` for a loop through a cut line ([LF.9], [LF.10]). Changed from
`Fin Γ.g.loops → Mink` by the approved light-front design (`NOTES/design-lightfront.md` §1, project
lead 2026-12-02 and 2026-12-03). -/
abbrev LoopMomenta {nf : ℕ} (Γ : CutGraph nf) : Type := Fin Γ.g.loops → LF.Momentum

/-- **[G.32] Integrands** on the loop-momentum space of a cut graph. -/
abbrev Integrand {nf : ℕ} (Γ : CutGraph nf) : Type := LoopMomenta Γ → ℂ

/-- **[G.31a] Cut measure** of a cut graph: Lebesgue measure on the light-front loop variables
(`NOTES/design-lightfront.md` §2, approved by the project lead). Every cut line's `2π δ⁺(k²)` has
been integrated against its `k⁻` (or solved for the component that is not an integration variable,
amendment of 2026-12-03), and the leftover factor `2π θ(k⁺)/(2k⁺)` ([LF.10]) lives in the
integrand [G.35]. So all the cut structure is in `disIntegrand`. Integrands are integrated, and
bounded almost everywhere, with respect to this measure (H4, H5, [R.15], [P3]). Formerly a
TODO-def (decision Q-D1, 2026-12-02). -/
noncomputable def cutMeasure {nf : ℕ} (Γ : CutGraph nf) : Measure (LoopMomenta Γ) :=
  volume

/-- **[G.33] Counterterm values:** the coefficient of each counterterm vertex kind, as a function
of `ε` (supplied by a renormalization scheme). -/
abbrev CounterTerms (nf : ℕ) : Type := VertexKind nf → ℂ → ℂ

/-- **[G.34] TODO-def. Regulated value of a DIS cut graph:** the contribution of `Γ` to
`F_i(x, Q²)` at `d = 4 − 2ε` (projector applied, traces taken, loop integrals done with `D`,
counterterm vertices valued by `ct`, including the current counterterm `ctCurrent` (decision of
the project lead, 2026-12-03, B16), renormalization scale `μ`; target-leg momenta integrated in
4 dimensions, not continued: decision of 2026-12-02), as the coefficient of
`(g_s/4π)^{gPower Γ} = a_s(μ)^{gPower Γ / 2}` (decision Q-D6, 2026-12-02), including the
labelling factor `1/(nV! · nH!)` (decision Q-D2, 2026-12-02). -/
noncomputable def disGraphValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) : ℂ :=
  sorry

/-- **[G.34a.d1] Light-front integrand of the one-loop quark self-energy** at fixed plus fraction
`x = l⁺/p⁺` of the gluon: `(1 − x) · D[(l_T² + x(1 − x)(−p²))^{−1}]`, the transverse integral done
by `D` in dimension `d − 2 = 2 − 2ε` ([H.3]). It is what is left of
`∫ dl⁻ (p⁺ − l⁺) / ((l² + i0)((p − l)² + i0))` after the `l⁻` integral by residues, in the frame
`p = (p⁺, p²/(2p⁺), 0_T)`: for `0 < l⁺ < p⁺` the gluon pole is the only one in the lower half
plane, and there `(p − l)² = −(p⁺/l⁺)(l_T² + x(1 − x)(−p²))`, so the `l⁻` integral is
`πi/(p⁺ (l_T² + x(1 − x)(−p²)))` (`NOTES/report-agent-G-O1.md` §2, `μ = x(1−x)(−p²) > 0` for
`p² < 0`); outside `0 < l⁺ < p⁺` both poles lie on one side and the integral is `0`. -/
noncomputable def seIntegrand (D : DimReg) (p2 : ℝ) (ε : ℂ) (x : ℝ) : ℂ :=
  (1 - x) * D.integral (FR.transverseDim ε) 0
    (DR.propagatorIntegrandC 0 0 ((x * (1 - x) * (-p2) : ℝ) : ℂ) 1)

/-- **[G.34a] One-loop renormalized off-shell quark self-energy** of flavor `f`
(decision of the project lead, 2026-12-03, B16): the coefficient of `p̸` in the one-loop
self-energy `Σ(p)` plus the counterterm insertion valued by `ct (ctQuark f 1)`, at spacelike
`p² = p2 < 0`, `d = 4 − 2ε`, loop integral done with `D`, renormalization scale `μ`; coefficient of
`(g_s/4π)²` (decision Q-D6, 2026-12-02). Massless quarks: no `1`-coefficient (mass counterterm
deferred, decision of the project lead, 2026-12-03). Its finiteness at `ε → 0` is part of H1
([H1.fin] `se_finite`) and pins the one-loop quark field counterterm, so the one-loop Ward
identity [W.1] follows from finiteness. Sign and normalization conventions as for [G.34]
(`NOTES/questions.md` Q3–Q9).

**Body** (Agent H, 2026-12-03). Conventions: `Σ` is defined by `−iΣ(p)` = the amputated one-loop
1PI two-point function, so the full propagator is `i/(p̸ − Σ)` (Peskin–Schroeder); Feynman rules
Q4 (vertex `+i g_s γ^μ T^a`, quark propagator `i p̸/(p² + i0)`, gluon `−i g_{μν}/(l² + i0)` in
Feynman gauge); `∫ dᵈl/(2π)ᵈ`; `γ^μ a̸ γ_μ = −(d − 2) a̸` (Q2); `C_F = 4/3` (Q17). Then
`−iΣ(p) = g₀² C_F (d − 2) ∫ dᵈl/(2π)ᵈ (p̸ − l̸)/((l² + i0)((p − l)² + i0))`.
* **Coefficient of `p̸`.** It is read off as `tr(γ⁺Σ)/(4p⁺)` in the frame `p_T = 0`
  (`tr(γ⁺p̸) = 4p⁺`). The `γ⁺` projection removes the `γ⁺ l⁻` part of the numerator, so the
  numerator `(p⁺ − l⁺)` has no `l⁻` dependence, the `l⁻` integrand decays like `|l⁻|^{−2}`, and
  no instantaneous term arises (R1; consistent with Q-G2, which sets those terms to `0`).
* **Order of integration** (decision (a), 2026-12-02): `l⁻` by residues ([G.34a.d1]), `l_T` by `D`,
  then `l⁺ = x p⁺` over `(0, 1)` as the `ε`-continued endpoint integral `DR.endpointDR` (E2(b)).
  This gives `Σ_V = −π g₀² C_F (d − 2)(2π)^{−d} ∫₀¹ dx (1 − x) D[(l_T² + x(1−x)(−p²))^{−1}]`.
* **Coupling** (Q3, amended 2026-12-03, B20 (a)): `g₀² = (4π)² (g_s/4π)² μ^{2ε}` ([H.1], [H.2]).
* **Counterterm** (`NOTES/questions.md` Q-H1, decided by the project lead, 2026-12-03): `ctQuark f 1` is the vertex of
  `δ₂ ψ̄ i∂̸ ψ` with `δ₂ = ct (ctQuark f 1)`, Feynman rule `+i δ₂ p̸`, so it adds `−δ₂ p̸` to `Σ`
  ([H.5] `FR.ctQuarkSigma`).
* **Gauge parameter.** The light-front evaluation above is the Feynman-gauge (`ξ = 1`) loop. In a
  general covariant gauge the massless one-loop loop term is exactly `ξ` times its Feynman-gauge
  value in `d` dimensions: the longitudinal part `−(1−ξ) l̸(p̸ − l̸)l̸/(l⁴(p − l)²)` reduces, with
  `l̸(p̸ − l̸)l̸ = p² l̸ − (p − l)² l̸ − l² p̸`, a scaleless tadpole and
  `∫ 1/(l⁴(p − l)²) = −(d − 3)/p² ∫ 1/(l²(p − l)²)`, to `−(1 − ξ)` times the Feynman-gauge term
  (so it vanishes in Landau gauge). The body therefore multiplies the loop by `th.gaugeParam`
  (phase C uses `ξ = 1`, Q5; Q-H2, approved by the project lead, 2026-12-03). -/
noncomputable def quarkSelfEnergy (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (p2 μ : ℝ) (ε : ℂ) : ℂ :=
  (th.gaugeParam : ℂ) * (-(Real.pi : ℂ) * FR.couplingSqFactor μ ε * FR.loopFactor ε * FR.CF *
      FR.transverseDim ε * DR.endpointDR (seIntegrand D p2) 1 ε) +
    FR.ctQuarkSigma (ct (.ctQuark f 1) ε)

/-- **[G.35] TODO-def. Four-dimensional integrand of a DIS cut graph** (projected and traced),
UV-renormalized at integrand level, as used in the region analysis (H4, H5); it is integrated
against `cutMeasure Γ` ([G.31a]). For `gPower ≤ 2` (decision Q-D6, 2026-12-02)
the UV counterterms are integrand-level subtractions of the large-momentum asymptote (Collins
§9.5), tuned to reproduce MS-bar at one loop (decision of the project lead, 2026-12-03, B12
option (iii); `NOTES/report-agent-M-B12.md` §2–§3):
* each one-loop UV-divergent subgraph `γ` (the current vertex, the quark self-energy) is
  subtracted by its large-`l_T` asymptote at fixed `l⁺` (covariant zero-momentum subtractions are
  pure zero modes in light-front variables), IR-regulated by a mass, `a_γ(l⁺)/(l_T² + μ_γ²)`;
* `μ_γ` is fixed by requiring that the dim-reg value of the subtraction term equal the MS-bar
  counterterm (`ctCurrent`, `ctQuark`, pinned by H1 finiteness) times the reduced graph, up to
  `O(ε)`: `μ_γ² = μ² e^{B_γ/A_γ}` with `A_γ` the one-loop pole coefficient and `B_γ` the finite
  part at `μ_γ = μ` (closed-form constants, TODO). **Choice** (project lead, 2026-12-03, Q-M3): the
  subtraction terms use `d`-dimensional Dirac algebra, like [G.34], so the subtraction term and
  the graph share one numerator; `μ_γ` is computed in this convention;
* instantaneous terms are dropped, as in [G.34] (decision Q-G2);
* counterterm graphs (`ctQuark`, `ctCurrent`, …) have integrand `0`: their role is played by the
  subtractions inside the parent graph.
* **contour deformation** (decision of the project lead, 2026-12-03, `NOTES/blockers.md` B15,
  option (b′), marked REVISIT): near non-pinch zeros of the light-front energy denominators
  (ring zeros, present for target legs with `k² > 0`), the internal loop's transverse variable is
  deformed into the complex plane on the side fixed by the Feynman `i0`. The deformation
  vanishes on pinch surfaces, target-leg momenta stay real, and the value is the deformed
  integrand times its Jacobian, as a function of the real loop variables. By Cauchy's theorem
  this equals the `i0 → 0` limit of the real-contour integral;
Then `∑_Γ (disGraphValue − DR[disIntegrand])` tends to `0` as `ε → 0` at `k ≤ 2`, which is what
[R.15] needs. Beyond one loop the 4-dimensional
renormalized integrand is not available in this form (`NOTES/blockers.md` B1). Normalization as
for [G.34]: coefficient of `(g_s/4π)^{gPower Γ}`, labelling factor `1/(nV! · nH!)` (decisions
Q-D2 and Q-D6, 2026-12-02). -/
noncomputable def disIntegrand (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μ : ℝ) : Integrand Γ :=
  sorry

/-- **[G.36] TODO-def. Regulated value of a PDF cut graph** for parton `a` at momentum fraction
`ξ`, `d = 4 − 2ε`, with Wilson-line Feynman rules ([G.40]); target-leg momenta integrated in
4 dimensions, not continued (decision of 2026-12-02); coefficient of
`(g_s/4π)^{gPower Γ}`, with the labelling factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6,
2026-12-02). -/
noncomputable def pdfGraphValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ) (ε : ℂ) : ℂ :=
  sorry

/-- **[G.37] TODO-def. Regulated value of a DIS cut graph on an on-shell massless partonic
target** `a` (the target blob replaced by external parton `a` states, spin and color averaged),
used to define the coefficient functions. It is a distribution in the momentum fraction `z`
(`δ(1 − z)`, plus-distributions and a regular part), hence `CoeffFn`-valued, with no `z`
argument (decision Q-D5, 2026-12-02). Coefficient of `(g_s/4π)^{gPower Γ}`, with the labelling
factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6, 2026-12-02). -/
noncomputable def partonicDISValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ) : CoeffFn :=
  sorry

/-- **[G.38] TODO-def. Regulated value of a PDF cut graph for parton `b` in partonic target
`a`**, a distribution in the momentum fraction `z`, hence `CoeffFn`-valued with no `z` argument
(decision Q-D5, 2026-12-02; the tree-level value is `δ(1 − z)`). Coefficient of
`(g_s/4π)^{gPower Γ}`, with the labelling factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6,
2026-12-02). -/
noncomputable def partonicPDFValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) : CoeffFn :=
  sorry

end DISFact
