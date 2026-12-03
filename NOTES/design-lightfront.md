# Design: light-front form of the one-loop integrand (k⁻ integrals first)

Status: DRAFT for project-lead review (2026-12-02). The decision to do the `k⁻` integrals first
was made by the project lead, 2026-12-02 (roadmap step 4). This note proposes how. Nothing in Lean
changes until the PR containing this note is approved.

## Why
H4 and H5 bound `disIntegrand` pointwise almost everywhere. A Minkowski-space integrand with
`1/(k² + i0)` factors is a distribution on the real contour, not a function, so pointwise bounds do
not make sense for it. Doing each `k⁻` integral first (by Cauchy's theorem) leaves a function of
real `k⁺` and `k_T`. This is the light-front form Collins uses for collinear power counting.

## 1. Variables (changes the approved [G.31])
- Each loop momentum is `k = (k⁺, k⁻, k_T)`. After the `k⁻` integrals, a loop is described by
  `(k⁺, k_T) ∈ ℝ × ℝ²`.
- [G.31] `LoopMomenta Γ` changes from `Fin Γ.g.loops → Mink` to light-front variables,
  `Fin Γ.g.loops → ℝ × EuclideanSpace ℝ (Fin 2)`.
- `Integrand Γ` [G.32] keeps its form: `LoopMomenta Γ → ℂ`.

## 2. Cut lines and the cut measure [G.31a]
- On a cut line, `2π δ⁺(k²)` fixes `k⁻ = k_T²/(2k⁺)` with `k⁺ > 0`. Its Jacobian `1/(2k⁺)` and
  the step function `θ(k⁺)` go **into the integrand**.
- **Amendment (project lead, 2026-12-03, decision 3 on `NOTES/report-agent-G-O1.md` §7):** `δ⁺`
  is solved for whichever light-front component of the cut line is **not** an integration
  variable. For an emitted parton whose `(k⁺, k_T)` are loop variables this is the rule above. For
  the struck quark `K = k + q` of the Born and virtual graphs in phase C, no loop momentum flows
  through `K` and `K⁺ = (1 − z)k⁺`, so `2π δ⁺(K²) = 2π δ(1 − z)/(2k⁺q⁻)`: a `δ(1 − z)` term of the
  `CoeffFn` (G.37), not a fixing of a minus component.
- So `cutMeasure Γ` becomes Lebesgue measure on the light-front variables, or the same measure
  restricted to a support set. Proposal: define `cutMeasure Γ := volume`. It is then no longer a
  TODO-def, and all the cut structure lives in `disIntegrand`.

## 3. Virtual loops: the k⁻ integral by residues
- On a virtual loop, every propagator is linear in `k⁻`: `1/(2k⁺k⁻ − k_T² − M² + i0)`, with one pole
  whose side of the real axis is set by the sign of `k⁺`.
- Close the contour.
  - If all poles lie on one side, the integral is zero. This is the usual light-front support
    property: `k⁺` lies between the plus momenta entering the loop.
  - Otherwise it is a sum of residues, giving step functions in the `k⁺` fractions times light-front
    energy denominators.
- At one loop each graph has at most one virtual loop (gPower ≤ 2), so only a single `k⁻` integral
  of a rational function with simple poles and enough decay is needed.
- Lean lemma [G.35b], new: the real-line integral of such a rational function equals the residue
  sum. Mathlib has Cauchy's integral formula on circles but no general residue theorem for
  real-line integrals. We prove the case we need: simple poles, decay like `|k⁻|^{−2}`. This lemma
  is what ties `disIntegrand` to the dim-reg graph value `disGraphValue`, in which `k⁺` and `k⁻`
  stay ordinary integrals. It is used on the R.15 path.

## 4. Open check before implementation (O1)
After the `k⁻` integrals, the light-front energy denominators of intermediate states on one side
of the cut can vanish at real momenta that are **not** pinches. If that happens at one loop, the
integrand is still a distribution there. The first agent of the wave must settle this for the
one-loop DIS cut graphs and report before writing definitions.
- **(i)** If no such zero occurs at one loop: proceed as above.
- **(ii)** If zeros do occur, the options are:
  - **(a)** combine the cuts of the same uncut forward-Compton graph at fixed light-front loop
    momenta before taking the integrand. The sum over cuts is what cancels these singularities
    (unitarity), and inclusive DIS sums over cuts anyway;
  - **(b)** keep an `i0 = η > 0` in the integrand and state H4/H5 uniformly in `η → 0`.

  The project lead decides. This changes how `disGraphs` and `disIntegrand` are organized.

**Outcome (Agent G, PR #5) and decision (project lead, 2026-12-03).**
- Phase C: outcome (i).
- Real targets with timelike legs: outcome (ii). Option (a) does not cancel the zeros (they are
  target-side states).
- Option (b) with absolute bounds uniform in `η` fails: `∫|·| ~ log(1/η)`.
- **Decided: (b′) contour deformation.** `disIntegrand` is the integrand on a contour that is
  deformed near the non-pinch zeros, in the internal loops' transverse variables. It is still a
  function of real `ℓ`, integrated against `volume`. Details and the REVISIT list are in
  `NOTES/blockers.md` B15.

## 5. Approximators and region scales
- [RG.11] `approx`: the collinear projection acts on light-front variables directly. It replaces
  the hard-part momentum by `(k⁺, 0, 0_T)` (G.41: `n·k = k⁺`) and applies the spinor projector and
  the K-gluon replacement.
- [RG.12] `regionScale T Γ R ℓ`: the radial variable is `max √(|k⁻| P⁺ + k_T²)` over the lines of
  `A(R)` (target legs excluded). Here `k⁻` is the on-shell or residue value, as a function of
  `(k⁺, k_T)`.

## 6. Wave plan (after this PR is approved)
- **Agent G (first, alone):**
  - settle O1 and report;
  - then implement §1–§3: the G.31 type change, `cutMeasure := volume`, the light-front kinematics
    of cut lines, and the residue lemma G.35b;
  - re-prove whatever the type change affects (H4/H5, R.15 and P3 are stated against
    `LoopMomenta`; P3's proof is measure-generic).
- **Agents H and I (in parallel, after G):**
  - H: the Feynman-rule values `disIntegrand`, `disGraphValue` and `pdfGraphValue` for one-loop
    graphs. This covers momentum routing, the labelling factor, the d-dimensional traces (B8) and
    the radial dim reg for the transverse integral.
  - I: `approx` and `regionScale`, then the partonic values as `CoeffFn`.
- Each agent opens a PR (`CLAUDE.md`, Git workflow).
