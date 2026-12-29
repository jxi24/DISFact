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

The partonic value maps live in `PartonicValues.lean` (B42). The conventions for graph values
are collected in `NOTES/questions/INDEX.md`.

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

/-- **[G.29a]** An amplitude or weight on ordered target legs. -/
abbrev TargetLegAmplitude (nf : ℕ) :=
  (legs : List (FieldKind nf × Bool)) → (Fin legs.length → LC) →
    ((j : Fin legs.length) → (legs.get j).1.spinIdx) →
    ((j : Fin legs.length) → (legs.get j).1.colorIdx) → ℂ

/-- **[G.29b]** A transposition of two distinct target slots of the same species and side. -/
structure TargetLegSwap {nf : ℕ} (legs : List (FieldKind nf × Bool)) where
  /-- First slot. -/
  i : Fin legs.length
  /-- Second slot. -/
  j : Fin legs.length
  /-- A transposition exchanges distinct slots. -/
  distinct : i ≠ j
  /-- Both slots have the same species and side. -/
  identical : legs.get i = legs.get j

namespace TargetLegSwap

variable {nf : ℕ} {legs : List (FieldKind nf × Bool)} (s : TargetLegSwap legs)

/-- **[G.29c]** The permutation of slot positions. -/
def perm : Equiv.Perm (Fin legs.length) := Equiv.swap s.i s.j

/-- **[G.29d]** A swap of identical legs preserves species and side at each position. -/
theorem get_perm (k : Fin legs.length) : legs.get (s.perm k) = legs.get k := by
  rw [perm, Equiv.swap_apply_def]
  split_ifs with hi hj
  · rw [hi, s.identical]
  · rw [hj, s.identical]
  · rfl

/-- **[G.29e]** Carry dependent indices along with their leg. -/
def transport {α : FieldKind nf → Type} (xs : (k : Fin legs.length) → α (legs.get k).1)
    (k : Fin legs.length) : α (legs.get k).1 :=
  cast (congrArg (fun leg => α leg.1) (s.get_perm k)) (xs (s.perm k))

end TargetLegSwap

/-- **[G.29f]** The amplitude sign of exchanging two identical legs. -/
def FieldKind.exchangeSign {nf : ℕ} : FieldKind nf → ℂ
  | .quark _ | .antiquark _ => -1
  | _ => 1

/-- **[G.29g]** Exchange law on identical same-side legs. Such transpositions generate every
permutation preserving species and side. Use sign one for weights. -/
def TargetLegAmplitude.ExchangeLaw {nf : ℕ} (amp : TargetLegAmplitude nf)
    (sign : FieldKind nf → ℂ) : Prop :=
  ∀ legs (s : TargetLegSwap legs) ks spins colors,
    amp legs (ks ∘ s.perm) (s.transport spins) (s.transport colors) =
      sign (legs.get s.i).1 * amp legs ks spins colors

/-- **[G.29] Target subgraph.** A target of momentum `P = (P⁺, m²/(2P⁺), 0_T)` and mass scale
`m`, with an amplitude for every list of parton legs. Each leg is a species and a side of the cut
(`true` = left). Leg momenta flow out of `T` on the left and into `T` on the right; the amplitude
maps leg momenta, spin and color labels to `ℂ`. Exchanging identical same-side legs carries
these labels along and contributes a minus sign for identical fermions (B45, project lead
2026-12-07).

Orientation and normalization (decision of the project lead, 2026-12-03, Q-G4 and Agent H's Born
check Q-G5): `amp` is the full, **unamputated** blob, so target-leg lines carry no extra propagator.
For the quark pair `[(.quark f, true), (.antiquark f, false)]` at leg momenta `(k, k)`, the entry
with Dirac labels `(i, j)` and colour labels `(c, c')` is the quark correlator
`Φ_{ic, jc'}(k) = ∫ d⁴z e^{ik·z} ⟨P| ψ̄_{jc'}(0) ψ_{ic}(z) |P⟩`, with row `i` the Dirac index of the
quark leaving `T` on the left of the cut. With `(2π)^{−4}` in the loop measure,
`f_q(ξ) = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) Σ_c tr[(γ⁺/2) Φ_{·c, ·c}(k)]`, which equals
`∫ dw⁻/(2π) e^{−iξP⁺w⁻} ⟨P| ψ̄(0, w⁻, 0_T) (γ⁺/2) ψ(0) |P⟩`, Collins's preliminary definition
(Collins 2011, eq. (6.31); its `ψ` field is the quark taken out on the left of the cut).
For the antiquark pair `[(.antiquark f, true), (.quark f, false)]` (decision of the project lead,
2026-12-04, Q-G8) the entry is the antiquark correlator
`Φ̄_{ic, jc'}(k) = ∫ d⁴z e^{ik·z} ⟨P| ψ_{jc'}(0) ψ̄_{ic}(z) |P⟩`, with row `i` the Dirac index of the
antiquark leaving `T` on the left of the cut. After `w = −z` this is Collins (6.33),
`f_q̄(ξ) = ∫ dw⁻/(2π) e^{−iξP⁺w⁻} Tr[(γ⁺/2) ⟨P| ψ(w) ψ̄(0) |P⟩]`, with the same field order and
Fourier sign. The two leg orders are independent data in `amp`. The Wilson
line of the gauge-invariant definition (§7.5) comes from the explicit eikonal lines of the PDF
graphs, not from `T`.

Old → new (docstring only; Q-TLEG, project lead 2026-12-22): "the full blob is the correlator `Φ`" →
`amp` is Collins's `B` (Collins 2011, (8.67) and Fig. 8.12): full propagators on its legs, so all
corrections on a single target leg are inside `amp` and excluded from the graphs ([G.20c]), but no
ladder rungs. The correlator `Φ` written above also contains the rungs, which the graphs keep
([G.20], [G.21]); it fixes the orientation, field order and normalization of `amp`, not its
diagram content.

Old → new (docstring only; Q-IDFERM (a), project lead 2026-12-25): for four or more quark legs `amp` is
the correlator with its fields in reverse slot order, the right side of the cut first, as written above
for one pair. The evaluators carry the matching sign of the open quark chains [GE.E11m]. -/
structure TargetSubgraph (nf : ℕ) where
  /-- the target's plus momentum -/
  Pplus : ℝ
  Pplus_pos : 0 < Pplus
  /-- the target's mass scale -/
  m : ℝ
  m_pos : 0 < m
  /-- the amplitude -/
  amp : TargetLegAmplitude nf
  /-- **[G.29]** The signed exchange law for the target amplitude. -/
  amp_exchange : amp.ExchangeLaw FieldKind.exchangeSign

namespace TargetSubgraph

variable {nf : ℕ} (T : TargetSubgraph nf)

/-- **[G.29h]** Multiplying the amplitude by an invariant weight preserves its exchange law. -/
theorem weighted_amp_exchange (w : TargetLegAmplitude nf) (hw : w.ExchangeLaw (fun _ => 1)) :
    TargetLegAmplitude.ExchangeLaw
      (fun legs ks spins colors => w legs ks spins colors * T.amp legs ks spins colors)
      FieldKind.exchangeSign := by
  intro legs s ks spins colors
  simp only [hw legs s ks spins colors, T.amp_exchange legs s ks spins colors, one_mul]
  exact mul_left_comm _ _ _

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

/-- **[H3.d3g] Gluon-endpoint, momentum-conserving leg configurations** at margin `δ` around the
gluon leg `i` (decision B82, option (A′), project lead 2026-12-18): leg `i` is a gluon whose plus
momentum may take any value with `|kᵢ⁺| ≤ (1 − δ) P⁺`, including `kᵢ⁺ = 0` and both signs; every
other leg is interior (`δ P⁺ ≤ |kⱼ⁺| ≤ (1 − δ) P⁺`); momentum is conserved across the cut and the
total left plus fraction lies in `[δ, 1 − δ]`. This is a two-sided neighbourhood of the
configurations with a zero-plus gluon and interior other legs. -/
def GluonEndpointConserving (δ : ℝ) (legs : List (FieldKind nf × Bool)) (i : Fin legs.length)
    (ks : Fin legs.length → LC) : Prop :=
  (legs.get i).1 = FieldKind.gluon ∧
    δ ≤ (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ ∧
    (∀ j, |(ks j).plus| ≤ (1 - δ) * T.Pplus) ∧
    (∀ j, j ≠ i → δ * T.Pplus ≤ |(ks j).plus|) ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) =
        ∑ j with (legs.get j).2 = false, (ks j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks j).minus) =
        ∑ j with (legs.get j).2 = false, (ks j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks j).perp) =
        ∑ j with (legs.get j).2 = false, (ks j).perp

/-- **[H3.d3s] Gluon-set-endpoint, momentum-conserving leg configurations** at margin `δ` around a
nonempty set `S` of gluon legs (decision B134, option (A), project lead 2026-12-26): every leg in `S`
is a gluon whose plus momentum may take any value with `|kᵢ⁺| ≤ (1 − δ) P⁺`, including `kᵢ⁺ = 0` and
both signs, for all legs of `S` at the same time; every other leg, in particular every quark leg, is
interior (`δ P⁺ ≤ |kⱼ⁺| ≤ (1 − δ) P⁺`); momentum is conserved across the cut and the total left plus
fraction lies in `[δ, 1 − δ]`. For `S = {i}` this is [H3.d3g]. The condition gets weaker as `S`
grows. -/
def GluonSetEndpointConserving (δ : ℝ) (legs : List (FieldKind nf × Bool))
    (S : Finset (Fin legs.length)) (ks : Fin legs.length → LC) : Prop :=
  S.Nonempty ∧ (∀ i ∈ S, (legs.get i).1 = FieldKind.gluon) ∧
    δ ≤ (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ ∧
    (∀ j, |(ks j).plus| ≤ (1 - δ) * T.Pplus) ∧
    (∀ j, j ∉ S → δ * T.Pplus ≤ |(ks j).plus|) ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) =
        ∑ j with (legs.get j).2 = false, (ks j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks j).minus) =
        ∑ j with (legs.get j).2 = false, (ks j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks j).perp) =
        ∑ j with (legs.get j).2 = false, (ks j).perp

/-- **[H3.d3m] Gluon-set neighbourhoods with two margins** (decision B161, option (A), project lead
2026-12-28): the configurations [H3.d3s], with the margin `δ₀` of the total left plus fraction separated from
the margin `δ` of the individual legs. The total left plus fraction lies in `[δ₀, 1 − δ₀]`; every leg has
`|kⱼ⁺| ≤ (1 − δ) P⁺`; every leg outside the nonempty set `S` of gluon legs has `δ P⁺ ≤ |kⱼ⁺|`; momentum is
conserved across the cut. For `δ₀ = δ` this is [H3.d3s] ([H3.d3m1]). -/
def GluonSetConserving (δ₀ δ : ℝ) (legs : List (FieldKind nf × Bool))
    (S : Finset (Fin legs.length)) (ks : Fin legs.length → LC) : Prop :=
  S.Nonempty ∧ (∀ i ∈ S, (legs.get i).1 = FieldKind.gluon) ∧
    δ₀ ≤ (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ₀ ∧
    (∀ j, |(ks j).plus| ≤ (1 - δ) * T.Pplus) ∧
    (∀ j, j ∉ S → δ * T.Pplus ≤ |(ks j).plus|) ∧
    (∑ j with (legs.get j).2 = true, (ks j).plus) =
        ∑ j with (legs.get j).2 = false, (ks j).plus ∧
      (∑ j with (legs.get j).2 = true, (ks j).minus) =
        ∑ j with (legs.get j).2 = false, (ks j).minus ∧
      (∑ j with (legs.get j).2 = true, (ks j).perp) =
        ∑ j with (legs.get j).2 = false, (ks j).perp

/-- **[H3.d3m1]** With equal margins [H3.d3m] is [H3.d3s]. -/
theorem gluonSetConserving_self {δ : ℝ} {legs : List (FieldKind nf × Bool)}
    {S : Finset (Fin legs.length)} {ks : Fin legs.length → LC} :
    T.GluonSetConserving δ δ legs S ks ↔ T.GluonSetEndpointConserving δ legs S ks := Iff.rfl

/-- **[H3.d3m2]** A configuration with margins `δ₀`, `δ` has the common margin `min δ₀ δ`. -/
theorem GluonSetConserving.toEndpoint {δ₀ δ : ℝ} {legs : List (FieldKind nf × Bool)}
    {S : Finset (Fin legs.length)} {ks : Fin legs.length → LC}
    (h : T.GluonSetConserving δ₀ δ legs S ks) :
    T.GluonSetEndpointConserving (min δ₀ δ) legs S ks := by
  obtain ⟨hS, hg, h1, h2, h3, h4, h5⟩ := h
  have hP := T.Pplus_pos.le
  exact ⟨hS, hg, (min_le_left _ _).trans h1, h2.trans (by linarith [min_le_left δ₀ δ]),
    fun j => (h3 j).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right δ₀ δ]) hP),
    fun j hj => (mul_le_mul_of_nonneg_right (min_le_right _ _) hP).trans (h4 j hj), h5⟩

/-- **[H3.d3m3]** The margin of the individual legs is at most one. -/
theorem GluonSetConserving.margin_le_one {δ₀ δ : ℝ} {legs : List (FieldKind nf × Bool)}
    {S : Finset (Fin legs.length)} {ks : Fin legs.length → LC}
    (h : T.GluonSetConserving δ₀ δ legs S ks) : δ ≤ 1 := by
  obtain ⟨i, -⟩ := h.1
  by_contra hδ
  have h1 := (abs_nonneg _).trans (h.2.2.2.2.1 i)
  nlinarith [T.Pplus_pos]

/-- **[H3.d8] Total momentum `K` leaving the target on the left of the cut**, the momentum in the clause
`spacelike` of [H3]. For one leg on each side it is the leg momentum. -/
noncomputable def leftMomentum {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) : LC :=
  ⟨∑ j with (legs.get j).2 = true, (ks j).plus, ∑ j with (legs.get j).2 = true, (ks j).minus,
    ∑ j with (legs.get j).2 = true, (ks j).perp⟩

/-- **[H3.d9] Decay weight of the total momentum** [H3.d8] at power `N`: `(1 + (|K²| + K_T²)/m²)^{−N}`, the factor
of one leg in [H3.d1] (decision B165, option (A) modified, project lead 2026-12-28). At fixed `K⁺ ≠ 0` it
bounds `K⁻`. -/
noncomputable def totalWeight (N : ℝ) {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) : ℝ :=
  (1 + (|LC.dot (leftMomentum ks) (leftMomentum ks)| + ‖(leftMomentum ks).perp‖ ^ 2) / T.m ^ 2) ^ (-N)

/-- **[H3.d10] Decay weight in the minus momenta of a set `S` of gluon legs** at power `ρ`:
`(1 + Σ_{j ∈ S} |kⱼ⁻| P⁺/m²)^{−ρ}` (decision B165, option (A) modified, project lead 2026-12-28). -/
noncomputable def gluonMinusWeight (ρ : ℝ) {legs : List (FieldKind nf × Bool)}
    (S : Finset (Fin legs.length)) (ks : Fin legs.length → LC) : ℝ :=
  (1 + (∑ j ∈ S, |(ks j).minus|) * T.Pplus / T.m ^ 2) ^ (-ρ)

/-- **[H3.d3s1]** A configuration in the neighbourhood [H3.d3g] of one gluon leg `i` is in the
neighbourhood [H3.d3s] of the set `{i}`. -/
theorem GluonEndpointConserving.toSet {δ : ℝ} {legs : List (FieldKind nf × Bool)}
    {i : Fin legs.length} {ks : Fin legs.length → LC} (h : T.GluonEndpointConserving δ legs i ks) :
    T.GluonSetEndpointConserving δ legs {i} ks := by
  obtain ⟨hg, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Finset.singleton_nonempty i, fun j hj => ?_, h1, h2, h3,
    fun j hj => h4 j fun e => hj (Finset.mem_singleton.2 e), h5⟩
  obtain rfl := Finset.mem_singleton.1 hj
  exact hg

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
For `conv` [R.8], the proof route uses PDF Hölder estimates at `x` and kernel bounds at `z = 1`
(B37). Fitted PDFs are real-analytic on `0 < x < 1` by construction. A grid-level check of CT14,
CT18 and NNPDF3.x found no jumps or kinks (`NOTES/blockers.md` B19).

**All-orders:** boost covariance (Q11), the small-`k⁺` option (b) and the Hölder option (A) are
marked REVISIT for multi-leg blobs (#60).

Spacelike total momentum (decision of the project lead, 2026-12-24, Q-TIMELIKE, option (A)), old → new:
no condition on the sign of the square → new clause `spacelike`, the total momentum leaving `T` on the
left of the cut has square `≤ 0`. Reason: a stable target. If the spectator system has mass `M_X ≥ M`,
the total momentum `k` with `ξ = k⁺/P⁺` has `k² = ξM² − (ξM_X² + k_T²)/(1 − ξ) ≤ −ξ²M²/(1 − ξ) < 0`. For
`k² > 0` the two propagators of the order-two ladder pinch at `η → 0`. The condition is not imposed leg by
leg: with several target legs one leg may be timelike. The other clauses are unchanged.

Several gluons at zero plus momentum (decision of the project lead, 2026-12-26, B134, option (A)), old → new:
`holder_gluon` for one gluon leg at `k⁺ = 0`, every other leg interior → for a nonempty set of gluon legs, all
of which may reach `k⁺ = 0`, the quark legs interior. Reason: at `k = 2` two target gluons end on the Wilson
line, and `∫dl₁⁺dl₂⁺ T/((l₁⁺ + l₂⁺ − iη)(l₂⁺ − iη))` need not converge as `η → 0` if `T` depends on `l₁⁺/l₂⁺`
near `l₁⁺ = l₂⁺ = 0`. The other clauses are unchanged.

Small quark plus momentum next to a gluon at zero plus momentum (decision of the project lead, 2026-12-28,
B161, option (A)), old → new: `holder_gluon` (Hölder estimate with a constant `C(δ)` of unknown growth, `δ` one
margin for the total and for each leg) → `gluon_zero`: (1) a size bound with no growth in the gluon legs of `S`,
(2) the same Hölder estimate with constant `C δ^(−M)`, both uniform in the margin `δ` of the legs; `C`, `M`, `β`
may depend on the margin `δ₀` of the total fraction, so a density that rises for `ξ → 0` stays allowed. Reason:
on the pole line `l₂⁺ = 0` of two target gluons the quark leg `k⁺ = xP⁺ − l₁⁺` runs through zero. The old clause
follows ([H3.g0] `holder_gluon`). The other clauses are unchanged.

Minus momenta next to gluons at zero plus momentum (decision of the project lead, 2026-12-28, B165, option (A)
modified), old → new: right side `C w_N` of the size bound (1) in `gluon_zero` → `C w_N`, times the decay
`(1 + (|K²| + K_T²)/m²)^(−N)` in the total momentum `K` [H3.d9], times `(1 + Σ_{j∈S} |kⱼ⁻| P⁺/m²)^(−ρ)` for some
`ρ > 1` [H3.d10]. Reason: `w_N` bounds `kⱼ⁺kⱼ⁻`, so two legs near `k⁺ = 0` leave one minus integral free. The `ρ`
factor is needed for two gluons on the same side, the `K` factor for one gluon on each side. Both factors are
inside (1), at a fixed margin `δ₀` of the total fraction, and not in a separate clause with the growth factor
of `decay`: that factor vanishes at zero gluon plus momentum, where the bound is needed. So the growth for
`ξ → 0` is not restricted. For one leg on each side the `K` factor is automatic (`K` is the leg momentum).

Decay at large and at small plus momentum (decision of the project lead, 2026-12-29, Q-H3-LARGEX, #374), old → new:
`decay` with `0 < η` and every power `N`, uniformly up to `ξ = 1` → `1/2 < η`; every power `N` at a margin
`1 − ξ ≥ δ`, with a constant that depends on `δ`; and one power `N₀ > 3/2` uniformly up to `ξ = 1` (`ξ`: the total
plus fraction leaving `T` on the left). Reasons: (1) for a stable target `k² → −∞` as `ξ → 1`, so decay faster than
every power there would force the tree PDF to vanish faster than any power of `1 − ξ`, while fitted valence PDFs
fall like `(1 − ξ)³`. (2) For `η ≤ 1/2` the cat's-ears vertex graph is not power suppressed (numerics on a model,
`NOTES/generic-targets.md`). The other clauses are unchanged. -/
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
  /-- decay in the leg virtualities and `k_T` on the collinear scale, with an integrable growth at small `k⁺`
  (decisions of the project lead, 2026-12-02, B10; 2026-12-03, condition 4 option (b); 2026-12-29, Q-H3-LARGEX):
  exponents `η ∈ (1/2, 1]` and `N₀ > 3/2`; for each leg configuration (1) for every margin `δ > 0` and **every**
  power `N` a constant `C` that holds where the total left plus fraction is at most `1 − δ`, and (2) for the one
  power `N = N₀` a constant `C` that holds everywhere, with
  `∏ⱼ |kⱼ⁺/P⁺|^{1−η} · |amp| ≤ C ∏ⱼ (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}`, i.e.
  `|amp| ≤ C ∏ⱼ |kⱼ⁺/P⁺|^{η−1} (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}` away from `kⱼ⁺ = 0` -/
  decay : ∃ η N₀ : ℝ, 1 / 2 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧ ∀ legs spins colors,
    (∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
      (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ →
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks) ∧
    ∃ C : ℝ, ∀ ks,
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N₀ ks
  /-- Hölder continuity in the interior of the support, in collinear units (decision of the
  project lead, 2026-12-03, B19, option (A); Collins §11.2.1): one exponent `α ∈ (0, 1]`, and for
  every margin `δ > 0` and power `N` a constant `C` with
  `|amp ks − amp ks'| ≤ C · dist(ks, ks')^α · (w_N(ks) + w_N(ks'))` on interior momentum-conserving
  configurations -/
  holder : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ,
    ∀ ks ks', T.InteriorConserving δ legs ks → T.InteriorConserving δ legs ks' →
      ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
        C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')
  /-- the amplitude where a nonempty set `S` of gluon legs may reach zero plus momentum, all at the same
  time and with both signs (decisions of the project lead: 2026-12-18, B82, option (A′); 2026-12-26, B134,
  option (A); 2026-12-28, B161, option (A)): one exponent `α ∈ (0, 1]`, and for every margin `δ₀ > 0` of the
  total left plus fraction and every power `N` numbers `β ∈ (0, 1]`, `ρ > 1`, `M ≥ 0`, `C`, such that for
  **every** margin `δ > 0` of the individual legs, on the configurations [H3.d3m],
  (1) `∏_{j ∉ S} |kⱼ⁺/P⁺|^{1−β} · |amp| ≤ C w_N (1 + (|K²| + K_T²)/m²)^{−N} (1 + Σ_{j∈S} |kⱼ⁻|P⁺/m²)^{−ρ}`, `K` the
  total momentum on the left [H3.d8]: no growth in the gluon legs of `S`, and decay in `K` and in the gluon
  minus momenta (the last two factors: decision of the project lead, 2026-12-28, B165, option (A) modified);
  (2) `|amp ks − amp ks'| ≤ C δ^{−M} · dist(ks, ks')^α · (w_N(ks) + w_N(ks'))`: no jump at zero plus momentum,
  and at most a power growth of the constant when a leg outside `S` reaches `k⁺ = 0` or a leg reaches `±P⁺`.
  Old → new: `holder_gluon`, (2) with a constant `C(δ)` for `δ₀ = δ`, which follows ([H3.g0]) -/
  gluon_zero : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ₀ : ℝ, 0 < δ₀ → ∀ N : ℝ,
    ∃ β ρ M C : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 < ρ ∧ 0 ≤ M ∧ ∀ (S : Finset (Fin legs.length)) (δ : ℝ), 0 < δ →
      (∀ ks, T.GluonSetConserving δ₀ δ legs S ks →
        (∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β)) * ‖T.amp legs ks spins colors‖ ≤
          C * (T.decayWeight N ks * T.totalWeight N ks * T.gluonMinusWeight ρ S ks)) ∧
      ∀ ks ks', T.GluonSetConserving δ₀ δ legs S ks → T.GluonSetConserving δ₀ δ legs S ks' →
        ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
          C * δ ^ (-M) * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks')
  /-- spacelike total momentum: the total momentum leaving `T` on the left of the cut has square
  `≤ 0` (stable target; decision of the project lead, 2026-12-24, Q-TIMELIKE, option (A)) -/
  spacelike : ∀ legs ks spins colors, T.amp legs ks spins colors ≠ 0 →
    LC.dot
      ⟨∑ j with (legs.get j).2 = true, (ks j).plus, ∑ j with (legs.get j).2 = true, (ks j).minus,
        ∑ j with (legs.get j).2 = true, (ks j).perp⟩
      ⟨∑ j with (legs.get j).2 = true, (ks j).plus, ∑ j with (legs.get j).2 = true, (ks j).minus,
        ∑ j with (legs.get j).2 = true, (ks j).perp⟩ ≤ 0

variable {T} in
/-- **[H3.g0] Hölder continuity across zero gluon plus momentum:** the clause `holder_gluon` in its form
before B161 (decisions B82, option (A′), 2026-12-18, and B134, option (A), 2026-12-26): the second part of
`gluon_zero` for `δ₀ = δ`. -/
theorem CollinearScaling.holder_gluon (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ N : ℝ,
      ∃ C : ℝ, ∀ (S : Finset (Fin legs.length)) ks ks', T.GluonSetEndpointConserving δ legs S ks →
        T.GluonSetEndpointConserving δ legs S ks' →
        ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
          C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks') := by
  obtain ⟨α, h0, h1, H⟩ := hT.gluon_zero
  refine ⟨α, h0, h1, fun legs spins colors δ hδ N => ?_⟩
  obtain ⟨β, ρ, M, C, -, -, -, -, hC⟩ := H legs spins colors δ hδ N
  exact ⟨C * δ ^ (-M), fun S ks ks' h h' => (hC S δ hδ).2 ks ks' h h'⟩

variable {T} in
/-- **[H3.g1] One gluon leg at zero plus momentum:** the clause `holder_gluon` for the sets `S = {i}`,
which is its form before B134 (decision B82, option (A′), project lead 2026-12-18). -/
theorem CollinearScaling.holder_gluon_single (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ N : ℝ,
      ∃ C : ℝ, ∀ (i : Fin legs.length) ks ks', T.GluonEndpointConserving δ legs i ks →
        T.GluonEndpointConserving δ legs i ks' →
        ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
          C * T.collinearDist ks ks' ^ α * (T.decayWeight N ks + T.decayWeight N ks') := by
  obtain ⟨α, h0, h1, H⟩ := hT.holder_gluon
  refine ⟨α, h0, h1, fun legs spins colors δ hδ N => ?_⟩
  obtain ⟨C, hC⟩ := H legs spins colors δ hδ N
  exact ⟨C, fun i ks ks' h h' => hC {i} ks ks' (h.toSet T) (h'.toSet T)⟩

end TargetSubgraph

/-- **[G.31] Loop momenta** of a cut graph, in light-front variables: `(k⁺, k_T) ∈ ℝ × ℝ²` per
loop ([LF.6]). Each loop's `k⁻` integral is done first: by residues for a virtual loop ([G.35b]),
or by the cut `δ⁺` for a loop through a cut line ([LF.9], [LF.10]). Changed from
`Fin Γ.g.loops → Mink` by the approved light-front design (`NOTES/design-lightfront.md` §1, project
lead 2026-12-02 and 2026-12-03).
Meaning of the coordinate, old → new (B99 (A), project lead 2026-12-22; type unchanged): for the 4-d
DIS integrands [GE.14] `(ℓ j).1` is `ℓⱼ⁻`, and the plus components are fixed by the cuts or integrated
([GE.E15]); for the dim-reg integrands [GE.15] and the PDF side it is `ℓⱼ⁺`, as described above. -/
abbrev LoopMomenta {nf : ℕ} (Γ : CutGraph nf) : Type := Fin Γ.g.loops → LF.Momentum

/-- **[G.32] Integrands** on the loop-momentum space of a cut graph. -/
abbrev Integrand {nf : ℕ} (Γ : CutGraph nf) : Type := LoopMomenta Γ → ℂ

/-- **[G.31a] Cut measure** of a cut graph: Lebesgue measure on the light-front loop variables
(`NOTES/design-lightfront.md` §2, approved by the project lead). Every cut line's `2π δ⁺(k²)` has
been integrated against its `k⁻` (or solved for the component that is not an integration variable,
amendment of 2026-12-03), and the leftover factor `2π θ(k⁺)/(2k⁺)` ([LF.10]) lives in the
integrand [G.35]. So all the cut structure is in `disIntegrand`. Integrands are integrated, and
bounded almost everywhere, with respect to this measure (H4, H5, [R.15], [P3]). Formerly a
TODO-def (decision Q-D1, 2026-12-02).
For the 4-d DIS integrands the variables are `(ℓ⁻, ℓ_T)` and the leftover factor is `2π θ(k⁻)/(2k⁻)`
([GE.E15m5]; B99 (A), project lead 2026-12-22); the measure is the same. -/
noncomputable def cutMeasure {nf : ℕ} (Γ : CutGraph nf) : Measure (LoopMomenta Γ) :=
  volume

/-- **[G.33] Counterterm values:** the coefficient of each counterterm vertex kind, as a function
of `ε` (supplied by a renormalization scheme). -/
abbrev CounterTerms (nf : ℕ) : Type := VertexKind nf → ℂ → ℂ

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
  (phase C uses `ξ = 1`, Q5; Q-H2, approved by the project lead, 2026-12-03).

**All-orders:** one loop, massless, and uses the one-loop-only identity loop(ξ) = ξ · loop(ξ = 1)
(#55). -/
noncomputable def quarkSelfEnergy (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (p2 μ : ℝ) (ε : ℂ) : ℂ :=
  (th.gaugeParam : ℂ) * (-(Real.pi : ℂ) * FR.couplingSqFactor μ ε * FR.loopFactor ε * FR.CF *
      FR.transverseDim ε * DR.endpointDR (seIntegrand D p2) 1 ε) +
    FR.ctQuarkSigma (ct (.ctQuark f 1) ε)

/-- **[G.37/G.38] External pair of a partonic tree.** Read the field at each target half-edge
and the cut side at its other end. The multiset test is invariant under relabelling and
requires exactly one external leg on each side. -/
def partonicTreeLegs {nf : ℕ} (Γ : CutGraph nf) (a : Parton nf) : Prop :=
  let legs := (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
  (↑(legs.map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) :
    Multiset (FieldKind nf × Bool)) = { (a.toField, true), (a.toField.dual, false) }

/-- **[G.37/G.38] Endpoint term of one labelled graph** (Q-D2). -/
noncomputable def partonicTreeDelta {nf : ℕ} (Γ : CutGraph nf) (c : ℂ) : CoeffFn :=
  ⟨c / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)), 0, 0⟩

end DISFact
