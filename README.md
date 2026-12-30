# DISFact

[Physicist’s reading guide](docs/readers-guide.md) · Follow the one-loop argument from the observable to the factorized form. The [project website](https://jxi24.github.io/DISFact/) has the same material in more detail, with diagrams, checks, limits and live status.

A Lean 4 + Mathlib formalization of **leading-twist collinear factorization for inclusive
deep-inelastic scattering (DIS)**. It follows the Collins–Soper–Sterman subtraction argument as
presented in J. C. Collins, *Foundations of Perturbative QCD* (Cambridge, 2011), chapters 6–11.

The goal is to check, with a proof assistant, the combinatorial and algebraic core of the
factorization proof. The analytic physics input is stated as a short list of explicit hypotheses.
Leading regions, power counting and approximator accuracy are taken as hypotheses, not proved.
The aim is that a QCD expert can read those hypotheses and agree that they are exactly the
standard inputs.

> **Status (December 2026): work in progress.**
> - All statements are written and `lake build` passes.
> - The algebraic core is proved: the subtraction identity for an arbitrary finite poset of
>   regions, the **remainder bound (P3) from the one-loop hypotheses H4/H5**, radial dimensional
>   regularization and the one-propagator master integrals, Dirac traces, SU(N) Casimirs, abelian
>   Ward identities, light-cone kinematics and the convolution algebra.
> - The current proof target is the **one-loop milestone** (`dis_factorization_oneLoop`, Feynman
>   gauge). The main theorem itself still depends on `sorry`.
> - See [`PROGRESS.md`](PROGRESS.md) for the item-by-item status.

---

## Contents

- [What is being proved](#what-is-being-proved)
- [The hypotheses](#the-hypotheses)
- [Conventions](#conventions)
- [Repository layout](#repository-layout)
- [Status and roadmap](#status-and-roadmap)
- [Building](#building)
- [Contributing](#contributing)
- [Documents](#documents)
- [References](#references)

---

## What is being proved

**Process.** We consider e + h → e + X with one-photon exchange and an unpolarized target, in
massless QCD with MS-bar renormalization. We work at **leading power in m/Q** and **order by order
in the strong coupling**.

**Statement.** For each structure function F_i there are coefficient functions `C` that do not
depend on the target, such that for every admissible target and every order,

```
F_i(x, Q; μ_r)  −  Σ_j Σ_a  [ C^(j)_{i,a}( · ; μ_r/Q, μ_f/Q) ⊗ f_a( · ; μ_f, μ_r) ](x)
        =  O( (m/Q)^p · log^k(Q/m) )        as Q → ∞ at fixed x,
```

Here:
- `a` runs over quarks, antiquarks and the gluon. At present every gluon term is 0, because the
  graph evaluator does not cover the gluon operator and photon-gluon fusion yet. So the one-loop
  theorem covers the quark and antiquark channels only (issue #288);
- `f_a` is the MS-bar renormalized parton density at factorization scale `μ_f`, expanded in
  `α_s(μ_r)`;
- `⊗` is the Mellin convolution `∫_x^1 dξ/ξ`;
- the sum over `j` is the Cauchy product of the perturbative expansions. `F` and `f` are expanded
  in powers `k` of `g_s/(4π) = √a_s`, so graphs with an odd number of extra gluons from the target
  are included. `C^(j)` is the coefficient of `a_s^j`, and the order-`k` sum is
  `Σ_{j ≤ k/2} C^(j) ⊗ f^[k−2j]`.

The coefficient functions are distributions in `z`: a δ(1−z) part, plus-distributions, and a
regular part.

**Why the quantifier order matters.** `C` is chosen *before* the target. That is what
universality means.

**What "target" means.** Lean cannot describe a real proton. Following Collins, the target enters
as a generic **target subgraph** `T`: an arbitrary amplitude with parton legs, constrained only
by support and collinear-scaling properties (hypothesis H3). The theorem holds for *every* such
`T`, graph by graph.

The Lean statement is in [`DISFact/Main.lean`](DISFact/Main.lean), in three versions:

| Name | Scope | Status |
|---|---|---|
| `dis_factorization_oneLoop` | through one loop, Feynman gauge | current target |
| `dis_factorization_feynmanGauge` | all orders, Feynman gauge | needs the all-order hypotheses (open) |
| `dis_factorization` | all orders, general covariant gauge | final goal |

## The hypotheses

Hypotheses are Lean `structure`s passed as explicit arguments. No `axiom` is used anywhere.

| | Name | Content |
|---|---|---|
| **H1/H2** | `MSbarScheme`, `MSbarScheme.Valid`, `MSbarScheme.FiniteFor` | H2: MS-bar counterterms and the PDF renormalization kernel `Z` are pure poles times `S_ε^j`; at one loop the current and quark-field counterterms agree and the quark part of `Z` has its MS-bar value. H1 is a separate assumption per target, `MSbarScheme.FiniteFor`: renormalized quantities are finite at ε → 0 |
| **H3** | `TargetSubgraph.CollinearScaling` | Support and collinear scaling of the target amplitude: plus-momentum fraction in (0, 1], momentum conservation, and decay in `\|k²\|` and `k_T²` of each leg on the scale `m²`. Also Hölder continuity of the amplitude and a total momentum that is not timelike |
| **H4** | `LeadingRegions.InclusiveDIS` | Power counting: an envelope for each graph whose integral, weighted by the approximator accuracy, is power suppressed |
| **H5** | `ApproximatorBounds` | Pointwise accuracy of the collinear and hard approximators relative to that envelope (multi-scale, one per region), integrability of the remainder, and convergence of its dim-reg value to the 4-dimensional integral as ε → 0 |

H4 and H5 are currently stated through one loop. Collins (§10.7) notes that the all-order version
of the region argument is not fully rigorous in the literature; stating it is one of the open
questions in [`NOTES/questions/INDEX.md`](NOTES/questions/INDEX.md).

## Conventions

Each convention below was decided explicitly and recorded in
[`NOTES/questions/INDEX.md`](NOTES/questions/INDEX.md).

- **Dimensional regularization** with complex `d = 4 − 2ε`. It is constructed by radial
  continuation and shown to satisfy Wilson's axioms (`DISFact/DimReg`).
- **MS-bar** with Collins's `S_ε = (4π)^ε / Γ(1−ε)`.
  - The expansion parameter is `a_s = α_s/(4π)`.
  - Renormalization and factorization scales `μ_r` and `μ_f` are kept separate.
  - Converting to other conventions: [`docs/paper-notes/scheme-conversion.md`](docs/paper-notes/scheme-conversion.md).
- **Feynman rules** follow the FeynRules SM model, with `D_μ = ∂_μ − i g_s T^a A^a_μ`.
  - The Wilson line is matched to this sign.
  - Future-pointing lines.
  - Eikonal propagator `i/(n·k + i0)`.
- **Gauge:** Feynman gauge first, then general covariant gauge. Ghost cuts are kept.
- **Kinematics:** exact Nachtmann kinematics, the standard `W^{μν}` decomposition,
  d-dimensional projectors, and CDR (d−2 gluon polarizations).
- **Gauge group SU(3), target legs in 4 dimensions** for now. Both are to be generalized later.

## Repository layout

```
DISFact/
  Foundations/   Minkowski space, light-cone coordinates, Dirac and color algebra
  DimReg/        dimensional regularization by radial continuation; Wilson axioms; master integrals
  Graphs/        Feynman graphs (half-edge representation), cut graphs, Wilson lines,
                 target subgraph (H3), Feynman-rule values
  Regions/       regions of a cut graph and their order, approximators, H4/H5,
                 worked examples (handbag, real emission)
  Subtraction/   the abstract subtraction identity on a finite poset (P2), remainder bound (P3)
  Ward/          Ward identities for longitudinally polarized gluons (P1)
  Renorm/        MS-bar scheme (H1/H2), coefficient-function space, renormalized PDF
  Assembly/      coefficient functions, sum over regions → factorized form (P4)
  Main.lean      the main theorems (P5)
docs/
  blueprint.md   the specification: informal statement, objects, hypotheses, proof plan
  paper-notes/   notes intended for the eventual paper
NOTES/
  questions/     one file per convention or physics question, with decisions (INDEX.md)
  blockers/      one file per open problem in the proof plan (INDEX.md)
  design-*.md    design notes for statement revisions
  agent-*.md     work reports
PROGRESS.md      generated status table: one row per blueprint item
scripts/         build helpers (memory-capped lake; ICER cluster interface), axiom check,
                 progress-table generator
```

Every declaration has a docstring that starts with its blueprint ID in bold, e.g. `**[P2.1]**`.
`PROGRESS.md` is generated from these tags.

## Status and roadmap

As of 2026-12-29, `PROGRESS.md` tracks:
- about **9,500 theorems and lemmas proved**, and **8 stated with `sorry`**;
- about **2,500 definitions**, none with a `sorry` body. The graph values and the integrand still
  carry the tag **TODO-def**: some graph classes outside the present scope evaluate to 0 (listed in
  their docstrings).

`dis_factorization_oneLoop` is proved from H1–H5 (Feynman gauge, `k ≤ 2`, quark and antiquark channels) and depends only
on Lean's standard axioms. No remaining `sorry` is on its path.

Done so far:
- **Subtraction method** (Collins §10.1, §10.7):
  - the subtraction identity for an arbitrary finite poset of regions with additive approximators
    (recursion, local form, chain expansion, product form, exactness);
  - the **remainder bound P3** from the multi-scale one-loop H4/H5.
- **Graph combinatorics:**
  - finitely many DIS and PDF cut graphs at each order;
  - explicit handbag, one-loop real-emission and "cat's ears" graphs, with their regions computed
    in Lean. These show the definitions are not vacuous and that each graph is counted once.
- **Dimensional regularization:**
  - the radial construction and its analytic continuation;
  - the propagator closed form for every exponent;
  - scaleless integrals vanish (from Wilson's axioms);
  - massive and massless tadpoles.
- **Algebra:**
  - Dirac traces, with an explicit 4×4 model;
  - SU(N) Casimirs `C_F`, `C_A` and existence of generators, for every N ≥ 2;
  - abelian Ward identities for one and two gluons;
  - MS-bar pole parts (existence and uniqueness).
- **Foundations:** light-cone kinematics, Minkowski identities, the convolution algebra.

Next steps:
1. Dimensional regularization following Peskin & Schroeder App. A.3–A.4. Done: d-dimensional
   numerator algebra, Feynman parameters (A.40), the Euclidean master formulas, the scaleless
   1/ε_IR − 1/ε_UV cancellation, and Wilson's axioms for the concrete construction.
2. Show that the hypotheses of the one-loop theorem can hold together for a nontrivial target.
   Done with `GraphRemainderSuppressed` in place of H4 and H5
   (`oneLoop_graphRemainder_hypotheses_nonvacuous`); open with H4 and H5
   (`oneLoop_hypotheses_nonvacuous`).
3. The gluon channel at one loop (issue #288).
4. All-order H4/H5 and the QCD Ward/BRST argument (Collins §11.3).

Open problems are listed in [`NOTES/blockers/INDEX.md`](NOTES/blockers/INDEX.md).

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`
(Lean `v4.36.0`, Mathlib `v4.36.0`).

```bash
git clone https://github.com/jxi24/DISFact.git
cd DISFact
lake exe cache get      # download prebuilt Mathlib (do not build Mathlib from source)
lake build
```

A full build of the project takes a few minutes once Mathlib is cached. Warnings of the form
"declaration uses `sorry`" are expected.

**Axiom check.** This is expected to fail while any `sorry` remains:

```bash
lake env lean scripts/check_axioms.lean
```

**Laptops and limited memory.** Lean uses about 1 GB per worker and starts one worker per core.
`scripts/lake-capped.sh build` runs lake in a memory-capped systemd scope (default 8 GB, set with
`LAKE_MEM_MAX`) and serializes concurrent builds. It needs Linux with systemd.

**HPC cluster.** `scripts/icer/` contains a SLURM interface for running builds on a cluster. It is
set up for MSU ICER; edit `scripts/icer/env.sh` and the `#SBATCH` lines for another cluster.

## Contributing

The rules below are enforced for every change (see also [`CLAUDE.md`](CLAUDE.md)).

- **The blueprint is the source of truth.** Do not change the hypotheses H1–H5, the main
  theorem, or an agreed definition without discussing it first. Never weaken a statement or make
  it vacuous to get a proof through. If a statement looks false, record why in
  `NOTES/blockers/`.
- **No `axiom`, `admit`, `native_decide` or `implemented_by`.** `sorry` is allowed only in items
  marked TODO in `PROGRESS.md`.
- **`lake build` must pass before every commit.** Commit small changes, with messages that name
  the blueprint ID (e.g. `P2.1: unfold the subtraction recursion`).
- **Never invent Mathlib lemma names.** Find them with `exact?` / `apply?` / `rw?` or by grepping
  `.lake/packages/mathlib`, and check them by compiling.
- **Don't guess conventions.** If a definition depends on a normalization, sign or light-cone
  convention, raise it in `NOTES/questions/`.
- **Docstrings** start with the bold blueprint ID. After any change, regenerate the status table
  with `python3 scripts/progress_table.py`.

Physics feedback on the hypotheses is especially welcome. They are what the theorem assumes, so
they are where a reviewer's attention matters most. A good starting point is
`DISFact/Regions/Hypotheses.lean`, together with the open questions in `NOTES/questions/`.

## Documents

- [`docs/blueprint.md`](docs/blueprint.md): the full specification, including the informal
  statement, the objects, the hypotheses and the proof plan (P0–P5).
- [`PROGRESS.md`](PROGRESS.md): status of every blueprint item.
- [`NOTES/questions/INDEX.md`](NOTES/questions/INDEX.md): convention and physics decisions.
- [`NOTES/blockers/INDEX.md`](NOTES/blockers/INDEX.md): known gaps and open problems.
- [`docs/paper-notes/scheme-conversion.md`](docs/paper-notes/scheme-conversion.md): conversions
  between MS-bar conventions.

## References

- J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
  Chapters 6–8 (DIS, parton densities), 10 (factorization and subtractions), 11 (Ward
  identities, gauge invariance).
- J. C. Collins, D. E. Soper, G. Sterman, "Factorization of Hard Processes in QCD",
  *Adv. Ser. Direct. High Energy Phys.* 5 (1989) 1, arXiv:hep-ph/0409313.
- [Mathlib](https://github.com/leanprover-community/mathlib4).
