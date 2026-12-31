# #288 N6 · Target polarization, PDF mixing and gluon field renormalization

**Design only, against 4a7196c including #377.** [Lead decisions, §7](design-gluon-pdf.md)
adopt D1(A), D3(A), E3(A) with the single endpoint E1(A). Activate all three
with N7 and g6 in one PR. Until then the bare gluon PDF is zero through
order two. An early nonzero gluon-from-quark counterterm would leave an
uncancelled pole for a generic quark density. An early nonzero tree gluon
density would invalidate the present matching argument.

The proposed Lean snippets elaborated in an isolated local check with
temporary structures and a separate namespace for the replacement field term.
The local cache predates #377 and lacked the quark splitting kernel, so
the check included [H.P1] and [H.P2] verbatim from 4a7196c. Integration
with the actual H2 and H3 structures and their users remains for N7.
IDs with suffixes N6 are provisional. No contact graphs, changes to H1,
H4 or H5, or higher-order field series are required by this proposal.

## D1 · [H3] in DISFact/Graphs/FeynmanRules.lean

**Old → new.** After the existing `spacelike` field, no further restrictions
→ two new fields in `TargetSubgraph.CollinearScaling`. Leave
`CollinearScalingBase` unchanged. Keep the #377 decay clauses including
η > 1/2, the interior estimates at every power and the single uniform
power N₀ > 3/2. The existing `gluon_zero` field controls small plus
**momentum**. D1 controls a Lorentz **component** even at nonzero momentum.

In namespace `DISFact.TargetSubgraph`, before the docstring of [H3], add

```lean
/-- **[H3.N6a]** Read a Cartesian spin label in a known gluon slot. -/
def gluonSpinSlot {f : FieldKind nf} (hf : f = .gluon) (μ : Fin 4) : f.spinIdx := by
  subst f
  exact μ
```

Append these fields to the structure, with the existing section variable
`T : TargetSubgraph nf`.

```lean
  /-- **[H3.N6b]** The plus contraction vanishes in each slot of an
  all-gluon list, in the covariant target-slot convention of [GE.E24m]. -/
  gluon_only_plus : ∀ (legs : List (FieldKind nf × Bool)) ks
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx) colors,
    ∀ (hg : ∀ j : Fin legs.length, (legs.get j).1 = .gluon) (i : Fin legs.length),
      T.amp legs ks (Function.update spins i (gluonSpinSlot (hg i) 0)) colors =
      T.amp legs ks (Function.update spins i (gluonSpinSlot (hg i) 3)) colors
  /-- **[H3.N6c]** No ghost or antighost legs on the target. -/
  ghost_zero : ∀ (legs : List (FieldKind nf × Bool)) ks spins colors,
    ∀ i : Fin legs.length,
      ((legs.get i).1 = .ghost ∨ (legs.get i).1 = .antighost) →
      T.amp legs ks spins colors = 0
```

Here `spins` ranges over the full dependent family.
The first field leaves quark–gluon lists unrestricted. The second covers
every list containing a ghost, including mixed lists, as in [B145](blockers/B145.md).
It places no restriction on internal ghost lines.

**Index check.** Follow [GE.E24m] `tgtGluonKEntry` in
[GraphExpr](../DISFact/Graphs/GraphExpr.lean). For n = `wilsonDir` = (0,1,0⊥),
`LC.toMink` gives (1,0,0,−1)/√2. Lowering the index with `cvec` gives
(1,0,0,1)/√2. Thus `DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ)`
has weights (1,0,0,−1)/√2. The contraction on stored slots vanishes
exactly when the slot-0 and slot-3 entries agree. This formulation avoids
importing GraphExpr into its own prerequisite. Check the equality to
the four-term sum by expanding the four labels downstream at N7. Test
the vectors (1,0,0,1) and (1,0,0,−1) as positive and negative controls.
If D4 uses a contravariant physical tensor, lower its spatial indices
when identifying it with these stored coefficients. In particular the
physical expression (A⁰ + A³)/√2 has the same sign as this contraction
after conversion. Confirm this interface at g6.

A concrete cross-check for D4 is [the N0 script](../scripts/gluon_pdf_check_d.py).
It sets M[0] = −M[3] and M[:,0] = −M[:,3] for its **contravariant**
input. Convert by η M η before reading the two stored covariant slots.
Without that conversion the two tests select opposite polarizations.
If the lead chooses to store contravariant entries directly at N7, revisit
the equality above together with the [GE.E24m] bridge before activation.

### Witnesses and transport to review

- [H3.b3] `CollinearScalingBase.toCollinearScaling` in
  [Regions/Hypotheses](../DISFact/Regions/Hypotheses.lean) currently takes
  the base and `spacelike`. Append the two field propositions above as
  parameters and pass them last in the constructor. Keep `toBase` as is.
- The full `CollinearScaling.mulWeight` and `CollinearScaling.mulMomWeight`
  in that file and [SpacelikeWitness](../DISFact/Regions/SpacelikeWitness.lean)
  currently permit spin-dependent weights. For N7 add a premise that the
  weight agrees for the two spin updates of [H3.N6b] on all-gluon lists
  (drop `ks` for `mulWeight`). Multiplication preserves both fields then.
  Exchange invariance alone is insufficient. On two gluons on opposite sides
  a bounded indicator for spin 0 on the left can destroy the cancellation.
  Keep both base transport lemmas unchanged.
- [H3.1.h] the quark witness follows from `eq_of_quarkPairWeight_ne_zero`.
  On a forbidden list the quark-pair factor vanishes for every spin choice.
- [H3.1.k2] `spacelikeGaussTarget_collinearScaling` needs special handling.
  The amplitude is spin independent but admits a ghost on the left and
  an antighost on the right with equal momenta (1/2,−1,0⊥). There is no
  identical-slot exchange, both cutoff factors are one and the Gaussian
  gives exp(−2). This violates the **proposed** ghost field. Seek approval
  to replace the witness in [H3.1.k2] by a new target multiplying this one
  by the indicator of ghost-free lists. Use the base weight lemma and
  re-establish the spacelike and D1 fields. Preserve the statement of
  [H3.1.k3] `exists_collinearScaling_twoGluon`. Its quark–gluon–gluon–
  antiquark list survives the mask. These examples establish H3 only.

## D3 · [H2.z1] in DISFact/Renorm/Hypotheses.lean

**Old → new.** Keep the exact field below for existing fermion users.
The previously unconstrained gluon entries gain a companion field.
Replace the sentence about unconstrained entries in the old docstring.

```lean
  Z_one : ∀ a b : Parton th.nf, a ≠ .gluon → b ≠ .gluon →
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.Z 1 a b ε = if a = b then FR.expectedZ1qq ε else 0
  /-- **[H2.z1.N6]** Complete the one-loop matrix on the gluon row and column. -/
  Z_one_gluon : ∀ a b : Parton th.nf, (a = .gluon ∨ b = .gluon) →
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.Z 1 a b ε = FR.expectedZ1gluon a b ε
```

Add the following after [H.P2] in [Graphs/Splitting](../DISFact/Graphs/Splitting.lean),
namespace `DISFact.FR`. Here a is the measured parton and b the source in
`pdfRenEps`. The sign follows [Q-H3](questions/Q-H3.md), with aₛ = αₛ/(4π).
Use SU(3) C_A = 3, T_R = 1/2 and the existing CF = 4/3. The qg entry is per
flavor and orientation. The multiplicity 2 n_f enters only after summing.

```lean
/-- **[H.P1.N6a]** Gluon to one quark or antiquark. -/
noncomputable def P0qg : CoeffFn :=
  ⟨0, 0, fun z => (z : ℂ) ^ 2 + (1 - (z : ℂ)) ^ 2⟩

/-- **[H.P1.N6b]** Quark or antiquark to gluon. -/
noncomputable def P0gq : CoeffFn :=
  ⟨0, 0, fun z => 2 * CF * (1 + (1 - (z : ℂ)) ^ 2) / (z : ℂ)⟩

/-- **[H.P1.N6c]** Gluon to gluon, with the plus on the denominator. -/
noncomputable def P0gg (nf : ℕ) : CoeffFn :=
  ⟨(33 - 2 * (nf : ℂ)) / 3,
   fun z => 12 / (1 - (z : ℂ)),
   fun z => 12 * (-1 + (1 - (z : ℂ)) / (z : ℂ) + (z : ℂ) * (1 - (z : ℂ)))⟩

/-- **[H.P1.N6d]** Entries involving a gluon, zero elsewhere. -/
noncomputable def P0gluon {nf : ℕ} (a b : Parton nf) : CoeffFn :=
  match a, b with
  | .gluon, .gluon => P0gg nf
  | .gluon, _ => P0gq
  | _, .gluon => P0qg
  | _, _ => 0

/-- **[H.P2.N6]** One-loop gluon entries of MS-bar Z. -/
noncomputable def expectedZ1gluon {nf : ℕ} (a b : Parton nf) (ε : ℂ) : CoeffFn :=
  let P := P0gluon a b
  ⟨-msbarFactor ε / ε * P.delta, fun z => -msbarFactor ε / ε * P.plus z,
    fun z => -msbarFactor ε / ε * P.reg z⟩
```

The gg convention is essential because [R.5] records three functions and
[H2.z1] asks for equality of their stored values. Acting on a test φ,
z[1/(1−z)]₊ gives the integral of (zφ(z)−φ(1))/(1−z). This equals
[1/(1−z)]₊ − 1 as a distribution, explaining the regular −1 above.
Using [z/(1−z)]₊ at the same delta coefficient would add 4 C_A to the
momentum moment. The 1/z terms are regular on each [δ,1] with δ > 0.
Use Lean's total division at the endpoints. The single neighborhood
in ε per a,b gives all z at once, as for the quark block.

**Non-vacuity.** [Renorm/Vacuity](../DISFact/Renorm/Vacuity.lean)
`oneLoop` takes the signed pole residue P and multiplies by Sε/ε.
[H2.v14] `oneLoop_valid` needs an extra premise for the gluon block,
`∀ a b, (a = .gluon ∨ b = .gluon) → P a b = ⟨-(FR.P0gluon a b).delta, fun z => -(FR.P0gluon a b).plus z, fun z => -(FR.P0gluon a b).reg z⟩`.
Give [H2.v15–16] a full residue matrix using this branch and the existing
`quarkBlockKernel` otherwise. Retain [H2.d7] for the fermion block.
Check `Z_msbar` componentwise as before. This constructs a valid scheme
without asserting `FiniteFor` for any target.

## E3 · [H2.d3a] in DISFact/Renorm/Hypotheses.lean

**Old** `| .gluon => 0` **→ new** `| .gluon => ct (.ctGluon 1) ε`.
The complete proposed body is

```lean
/-- **[H2.d3a]** Field counterterm of the bare operator at order two. -/
noncomputable def pdfFieldCt {nf : ℕ} (ct : CounterTerms nf) (a : Parton nf) (ε : ℂ) : ℂ :=
  match a with
  | .quark f | .antiquark f => ct (.ctQuark f 1) ε
  | .gluon => ct (.ctGluon 1) ε
```

[H2.d3] already multiplies the order-zero graph sum by this field term at
k = 2. [G.38.E8] already adds it to the partonic tree residue. Update their
docstrings. For a gluon in a gluon the check is 2(−δ₃/2) + δ₃ = 0 using
[G.37.E13] `externalFieldFactor`. Keep the scaleless graph value separate
from this cancellation. No new δ₃ hypothesis is proposed. The Feynman-gauge
pole used in [the design checks](design-gluon-pdf.md) is a literature input.

## N7 proof dependencies

1. Switch both tree and order-two gluon PDF evaluation, fusion and the
   matching projection together. Replace the two zero theorems in
   `Assembly/GluonTreePdf.lean` with the actual tree formula. The old
   inventory predates two new users of `pdfBare_zero_gluon`.
2. [OrderTwoFiniteEps](../DISFact/Assembly/OrderTwoFiniteEps.lean)
   `eventually_pdfRenEps_two_fermion` now needs the additional
   (μ_f/μ_r)^(−2ε) Z¹_qg ⊗ f⁰_g contribution for each orientation.
   Propagate it into `OrderTwoFiniteEpsSum` and the cancellation against
   the gluon-source quark PDF graphs. Keep the fermion-only prescription
   used by `HardKernelCoeff` for a fermion source.
3. [OrderTwoMatchingLimit](../DISFact/Assembly/OrderTwoMatchingLimit.lean)
   `sum_conv_tree_fermions` needs a separate gluon summand
   C¹_g ⊗ f⁰_g. Thread it through `tendsto_orderTwo_of_matching` and
   `tendsto_sum_regionTermValue_two_of_classes`. Verify both flows and
   the [P4] and [P5.1] axioms again. Revisit the proposed fermion-only
   explicit corollary (#338) at the same time.
4. Obtain lead approval of the exact stored gg representative, target-slot
   identification with g6, and the witness and helper signature changes above.
   The design decisions stand. The general Slavnov–Taylor replacement is
   deferred to #321. No claim here proves the N8 or N9 graph poles.

## Reproducible checks

The following exact rational test integrates z times each splitting
function after applying the plus subtraction. In qq the test reduces
to −2 C_F times the integral of 1 + z². In gg the four terms after β₀
are the denominator plus, the regular −1, (1−z)/z and z(1−z).
Run from the repository root.

```sh
python3 -I - <<'PY'
from fractions import Fraction as F
CF,CA,TR = F(4,3),3,F(1,2)
qq = -2*CF*(1+F(1,3))
gq = 2*CF*(1+F(1,3))
qg = 2*TR*(F(1,4)+F(1,12))
assert qq+gq == 0 and qg == F(1,3)
for n in (0,3,5,6):
    beta = (11*CA-4*n*TR)/3
    gg = beta + 4*CA*(-1-F(1,2)+F(1,2)+F(1,12))
    assert gg + 2*n*qg == 0
    assert gg + 2*n*qg + 4*CA != 0
    print(n, qq, gq, qg, gg, beta)
PY
```

For n_f = 5 this gives −32/9, 32/9, 1/3, −10/3 and β₀ = 23/3.
The two column sums vanish. The incorrect plus prescription fails the
control by 12. These checks test the algebra in the proposed formulas.
They do not test the Lean evaluator. For the independent model checks
of §4 run `python3 -IB scripts/gluon_pdf_check.py` and for §8 run
`python3 -IB scripts/gluon_pdf_check_d.py`. On 4a7196c the first run gave an n_f = 5
momentum residual of −4.1 × 10⁻⁷ and a virtual contribution of 6.
The second compared 59 order-two classes at d = 4, 5, 6, 7 to within
2 × 10⁻¹³ relative difference. Its 18 ghost or four-gluon classes are
outside the comparison. At N7 also prove the Cartesian
slot equivalence, both masked witness examples, H2 non-vacuity and
the field cancellation in Lean before running the full build.
