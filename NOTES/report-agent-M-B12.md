# Agent M report: B12, is R.15 `F_eq_remainder_add_regionTerms` false as stated?

Status: REPORT for the project lead (2026-12-03). **No statement or definition is changed.**
Lean items: see §5 (moved and renamed after the lead's review, 2026-12-03)
(no `sorry`). Scope: phase C / one loop (`k ≤ 2`), Feynman gauge, as in
`NOTES/design-dimreg-dis-class.md` §0. Report items are labelled B12.1–B12.5.

Conventions in the computations: `a_s = g²/(4π)²`, Minkowski metric `(+,−,−,−)`,
`γ^α γ^β γ_α = −(d − 2) γ^β`, `S_ε = (4π)^ε/Γ(1 − ε)` (Q8), coupling `g² μ_r^{2ε}`.
`H` is the tree-level handbag value for the given target (the `k = 0` graph; it has no
`D`-integral, so it does not depend on `ε`).

## 0. Summary

1. **B12.1 (integrability): confirmed.** R.15 as stated is unprovable, and false in general:
   at a `Q` where a remainder is not integrable, `∫ regionRemainder` is the junk value `0`
   (**[B12.v1]** shows the mechanism on `x⁻¹`), and nothing in R.15's hypotheses excludes this.
   Fix: add `hLR`, `hPC`, take `x : Ioo 0 1`, conclude `∀ᶠ Q in atTop`. P5.1's plan goes
   through unchanged with the fixed form: **[P5.1a]** (formerly B12.v3/v4) proves the P5.1 bound for one
   `(T, k, i, x)` from the fixed R.15, P4's conclusion and P3 (proved, no `sorry`).
2. **B12.2 (scheme mismatch): confirmed, and worse than B12 says.** Three separate effects at
   `k = 2` (quark-leg handbag family, real target):
   - **(a) New finding: `F` had no counterterm for the EM current.** `VertexKind` had
     `ctQuark` (field renormalization `δ₂`) but no current counterterm `δ₁^γ = δ₂`. This is a
     bookkeeping mismatch, not a physical divergence: in a massless on-shell calculation with
     neither `δ₁^γ` nor `δ₂`, the vertex UV pole cancels against the scaleless leg self-energies
     and only IR poles remain (`Z_j = Z₁/Z₂ = 1`). The project includes `δ₂` (MS-bar `ctQuark`,
     the Q-G1 leg factor) without its partner, so one `−δ₂ H` per side is left over.
     **Decided (lead, 2026-12-03): F1, done on this branch** (`ctCurrent f j`, [G.9a]). So `disSum` at
     `k = 2` has the pole `−2δ₂ H = +2 C_F a_s S_ε H/ε`, and `ren.FiniteFor T` is **false**
     for every target with a nonzero quark handbag (unless `ren.ct` is chosen non-MS-bar).
     The main theorems are then vacuous for those targets. Recorded as **B16** in
     `NOTES/blockers.md` and **Q-M1** in `NOTES/questions.md`. Every option below needs
     this fixed first.
   - **(b) Vertex vs. internal self-energy: cancels by the Ward identity**, provided the
     integrand-level subtractions are Ward-compatible (§2.3). With one covariant subtraction
     this is an exact integrand identity. In the light-front `disIntegrand` it is not
     automatic (§2.5).
   - **(c) Field renormalization of the target legs: does *not* cancel.** Even with (a) fixed
     and (b) Ward-compatible, MS-bar `F` and the integrand-level sum differ by `−c_Σ H`, where
     `c_Σ` is the finite part of the quark self-energy subtraction. This is the finite
     renormalization of the quark field attached to `T`. The same shift appears in the PDF, so
     it cancels in `F − C ⊗ f`, but **not inside R.15**. It vanishes only if the subtraction is
     tuned to MS-bar (`c_Σ = 0`).
3. **Light-front form matters (B12.4).** In the light-front `disIntegrand` (`l⁻` done first), a
   covariant zero-momentum subtraction term is a **pure zero mode**: its `l⁻` integral is `0`
   at every `l⁺ ≠ 0`, and its whole value sits at `l⁺ = 0`, like the instantaneous terms of
   Q-G2. So "subtract the large-momentum asymptote (Collins §9.5)" has to be done at fixed
   `l⁺`, in `l_T`. With massless lines it needs an IR mass, since `1/l_T²` is IR divergent in
   two dimensions (§2.4).
4. **Related risk (B12.5), not verified in detail:** for the real target, the per-graph 4-d
   integrand of a virtual vertex graph has a final-state collinear singularity (`l ∥ K`, the
   on-shell cut quark), and the cut-line self-energies have the massless on-shell LSZ problem.
   Neither is absolutely integrable graph by graph. Then H5 `integrable` fails per graph. The
   way out is to combine the cuts of one forward graph at fixed light-front variables (O1
   option (a)).
5. **Recommendation (§4):** fix B16 (current counterterm), restate R.15 as in B12.1, and take
   **option (iii)**: integrand-level subtractions *tuned* to reproduce MS-bar exactly at one
   loop (one IR mass per subtraction type, fixed by a closed-form lemma). Then R.15 holds
   graph-family by graph-family with no Ward lemma and no change to `F`, P4 or P5.1.

## 1. B12.1 Integrability

### 1.1 The problem
R.15 has hypotheses `ren.Valid`, H3, `FiniteFor`, `k ≤ 2`, `0 < x < 1`, `0 < Q`, and concludes,
for every such `Q`,
`F = ∑_Γ ∫ r_Γ ∂cutMeasure Γ + limUnder_ε ∑_Γ ∑_R regionTermValue`.
- Nothing among the hypotheses mentions integrability. Integrability of `r_Γ` comes only from
  H5 `integrable`, and only `∀ᶠ Q in atTop`.
- If `r_Γ` is not integrable at some `Q`, Mathlib's `∫` returns `0` (`integral_undef`).
  **[B12.v1]** `B12Report.inv_junk`: `x⁻¹` on `(0, 1]` is positive, not integrable, and has
  integral `0`. R.15 then claims `F = (the other graphs) + (region terms)`, i.e. graph `Γ`'s
  remainder is dropped. At small `Q` (where the approximators are not accurate) there is no
  reason for that to hold.
- Also, `limUnder` returns a junk value if the `ε`-limit of the region-term sum does not exist.
  R.15 does not assert that it exists.

So R.15 cannot be proved from its hypotheses (it is false for any admissible data with a
non-integrable remainder at some `Q`). I could not build a concrete Lean counterexample,
because `disIntegrand`, `approx`, `cutMeasure` and `regionTermValue` are TODO-defs.

### 1.2 Fixed statement (draft, needs approval)
```lean
theorem F_eq_remainder_add_regionTerms (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 (F ren T k i x Q μr -
          ∑ Γ ∈ disGraphs th.nf k, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ))
```
Changes, old → new:
- add `hLR`, `hPC` (H4, H5; the same per-target hypotheses as P5.1);
- `{x} (hx₀) (hx₁)` → `(x : Ioo (0 : ℝ) 1)`, matching H4/H5/P5.1 quantifiers;
- `(hQ : 0 < Q)`, "for every `Q`" → `∀ᶠ Q in atTop`;
- `F = ∫ r + limUnder …` → `Tendsto (region sum) (𝓝[≠] 0) (𝓝 (F − ∫ r))`. This **asserts** that
  the limit exists, so it is stronger than the `limUnder` form, not weaker. The `limUnder` form
  with `∀ᶠ Q` (B12's original proposal) also works for P5.1; I recommend the `Tendsto` form
  because it has no junk value.

Is it weaker or vacuous? It is weaker than the old statement in `Q` (eventually instead of every
`Q > 0`) and adds H4/H5. This is not weakening to get a proof through: the old form is false at
small `Q`. H4/H5 are hypotheses of P5.1 anyway, and the main theorems are asymptotic in `Q`.

### 1.3 P5.1 still works
Plan: given `T, hT, hfin, hLR, hPC, k ≤ 2, i, x, μr, μf`, take `C := coeff ren`.
- R.15 (fixed) and P4 both hold `∀ᶠ Q`. Their `ε`-limits agree (`Filter.Tendsto.limUnder_eq`,
  or uniqueness of limits for the `Tendsto` form), so `F − ∑ C ⊗ f = ∑_Γ ∫ r_Γ` eventually.
- P3 `remainder_bound` bounds `∑_Γ ∫ r_Γ` by `powerScale`.
- **[P5.1a]** `oneLoop_bound_of_R15_P4_P3` (formerly `B12_v3`, `B12_v4`) proves exactly this step in Lean (originally with the `limUnder`
  form of the split as a hypothesis, and P4's conclusion for an arbitrary `C`), via
  **[B12.v2]** `B12Report.assemble`. No `sorry`; it uses only the proved P3.
- What P5.1 additionally needs is unaffected: `CoeffFn.Regular` for `coeff`, and the choice of `C`
  before `T` (P4's `coeff ren` does not depend on `T`).

## 2. B12.2 Scheme mismatch

### 2.1 The graphs and what is UV divergent at k = 2
Take the 2-quark-leg target family (blob → quark `k` → current → cut quark `K = k + q`).
The `k = 2` graphs with a UV-divergent subgraph are:

| graph (per side L, R) | UV-divergent subgraph | in `F` (MS-bar dim reg) |
|---|---|---|
| `Γ_V`: gluon across the current vertex | vertex `Λ^μ` | no counterterm (no `ctCurrent` kind) |
| `Γ_Σ`: self-energy on the target leg `k` (internal, `k² ≠ 0`) | `Σ(k)` | `ctQuark f 1` on the same line |
| `Γ_ΣK`: self-energy on the cut line `K` | `Σ(K)`, `K² = 0` | convention open (LSZ, as Q-G1) |
| real emission (4 cuts) | none (bounded phase space) | — |

Multi-leg blobs at `k ≤ 2` have tree hard parts (UV finite); target-leg integrals are not
continued (decision of 2026-12-02) and are made finite by H3. `ctGluon` does not enter at `k ≤ 2`.

### 2.2 B16: the missing current counterterm (the finite-ness of `F` itself)
In renormalized perturbation theory the EM current is `j^μ = Z₂ ψ̄ γ^μ ψ`: in terms of
renormalized fields the current vertex carries the counterterm `δ₁^{EM} = δ₂` (Ward identity
`Z₁ = Z₂`). The project's vertex kinds (`Graphs/Graph.lean`, [G.6]) have `ctQuark` but no current
counterterm, and `disGraphValue` [G.34] values counterterm vertices by `ct` only.

One-loop UV parts (Feynman gauge, massless):
- `Σ(p) = −a_s C_F (1 − ε)(4π)^ε Γ(ε) p̸ ∫₀¹(1 − x)(−x(1 − x)p²/μ_r²)^{−ε} dx`, so
  `Σ_UV = δ₂ p̸`, `δ₂ = −a_s C_F S_ε/ε` (`Z₂ = 1 − a_s C_F/ε`);
- Ward: `Λ^μ(p, p) = −∂Σ/∂p_μ`, so `Λ^μ_UV = −δ₂ γ^μ`.

Inserted in the left half of the handbag (propagator `S = i/k̸`):
- vertex graph: `−δ₂ H` (UV part);
- self-energy on `k`: `S(−iΣ)S` gives `+δ₂ H`;
- `ctQuark` on `k` (vertex `iδ₂k̸`): `−δ₂ H`.

Sum per side: `−δ₂ H` (UV pole). The vertex and the bare self-energy cancel (Ward); the `ctQuark`
insertion is left over. A current counterterm `+δ₂` per vertex would cancel it. So:

`disSum T 2 i x Q μr ε = (finite) − 2δ₂ H + O(ε) = (finite) + 2 C_F S_ε H/ε + O(ε)`.

The cut-line convention cannot repair this: in the physical treatment the cut line contributes
`R = 1 + δZ_OS − δ₂ = 1 − δ₂` (an IR pole, cancelled by real emission), which is already part of
the "finite" bookkeeping of the correctly renormalized theory; the deficit is exactly the absent
`2δ₂` of the two current vertices.

Consequence: with `ren.ct (ctQuark f 1)` at its MS-bar value, `FiniteFor T` is false for every
target with `H ≠ 0` (e.g. `gaussTarget`). `Valid` does not force the MS-bar value; a scheme with
`ct (ctQuark f 1) = 0` (bare fields) or `2δ₂` would make the `k = 2` quark family finite, but
`FiniteFor` quantifies over **all** `k`, and at `k = 4` internal self-energy subdivergences need
the genuine `δ₂`. So most likely **no** `ren` satisfies `Valid ∧ FiniteFor T` for such `T`, and
P5.1 (and P5.F, P5) are vacuous for them. I have not checked `k = 4` in detail; the one-loop
statement above is solid.

Fixes (lead decision, Q-M1):
- **(F1, recommended)** add a vertex kind `ctCurrent f j` (signature `{quark f, antiquark f}`,
  `gPower = 2j`, `ctOrder = some j`) and include it in `IsDIS`-graphs like `current`.
  `Valid.ct_msbar` then covers it unchanged, and `FiniteFor` plus R.4 pins it to `δ₂`. A one-loop
  lemma "**Ward (one loop):** `Valid` ∧ `FiniteFor T` ∧ `H ≠ 0` → `ct (ctCurrent f 1) = ct (ctQuark f 1)`"
  is then provable from the closed forms (P0) and R.4. This is the precise statement of
  `Z₁^{EM} = Z₂` the project needs.
- **(F2)** say in G.34 that each current vertex carries the factor `Z₂ = 1 + ct (ctQuark f ·)`.
  Same content, no new vertex kind, but it hard-wires the Ward identity into the definition.
- **(F3)** bare-field convention: no field counterterms anywhere. Changes H2 (`ctQuark`,
  `ctGluon`, the field parts of `ctQQG`), not recommended.

Every option in §3 assumes F1 or F2.

### 2.3 With F1: the one-loop difference, explicitly
Let `s_γ` be the integrand-level subtraction term of subgraph `γ` (what `disIntegrand` [G.35]
subtracts), and define its finite part relative to MS-bar by
`DR[s_γ](ε) = (MS-bar counterterm of γ) · (reduced graph) + c_γ · (reduced graph) + O(ε)`.
Natural design: `disIntegrand` of a counterterm graph is `0` (the subtraction lives inside the
parent graph's integrand). Then, per side, `F`'s graphs minus the dim-reg values of the
`disIntegrand`s are:
- vertex graph + current counterterm graph: `−c_V H`;
- self-energy on `k` + `ctQuark` on `k`: `−c_Σ H`;
- cut line `K` (LSZ residue, `R_int = 1 − δ₂ − c_Σ` vs `R_MS = 1 − δ₂`): `−½ c_Σ H`.

Total, both sides:

  `lim_ε ∑_Γ (disGraphValue_Γ − DR[disIntegrand_Γ]) = −2(c_V + c_Σ) H − c_Σ H.`

- **Ward identity:** `c_V + c_Σ = 0` if the subtractions are Ward-compatible (below). Then the
  difference is `−c_Σ H`.
- **The leftover `−c_Σ H` is physical bookkeeping, not an error:** it is the finite
  renormalization `Z₂^{int}/Z₂^{MS}` of the quark field attached to `T`, one factor for the
  pair of legs. For fixed `T`, `F` depends on the normalization of the fields `T` attaches to.
  The PDF `f(T)` shifts by the same factor, and the partonic coefficients do not shift (partonic
  difference `−2(c_V + c_Σ) = 0`: two LSZ legs instead of one internal line plus one leg). So
  `F − C ⊗ f` is scheme independent at leading power, but **R.15 alone sees `−c_Σ H`**.

Explicit covariant example (the Collins-style asymptote; used to show the sizes):
`s_Σ = T¹_p Σ_μg(l; p)` and `s_V = T⁰ Λ_μg(l; 0, 0)`, Taylor expansions at zero external
momenta of the integrands with a gluon mass `μ_g` in the **gluon propagator only**, loop momentum
= gluon momentum. Then
- `DR[s_Σ] = −a_s C_F S_ε p̸ [1/ε + ln(μ_r²/μ_g²) − ½] + O(ε)`
  (from `∫ 1/(l²(l² − μ²)) = i(4π)^{−d/2}Γ(ε)μ^{−2ε}/(1 − ε)`, factor `(d − 2)²/d`), so
  `c_Σ = a_s C_F (½ − ln(μ_r²/μ_g²))`;
- `c_V = −c_Σ` exactly, because `Λ^μ(l; p, p) = −∂Σ(l; p)/∂p_μ` holds for the integrands
  (only the quark propagators depend on `p`, and the gluon mass does not touch them) and Taylor
  operators commute with `∂_p` (`T⁰ ∂_p = ∂_p T¹`).
- `c_Σ = 0` for `μ_g² = μ_r² e^{−1/2}` (with this numerator convention: the constant depends on
  whether the subtraction term uses `d`- or 4-dimensional Dirac algebra, an `ε · 1/ε` effect).

Using a quark mass instead breaks the integrand-level Ward identity unless the mass is also put
in the numerator (`p̸ − l̸ + m`), and then `s_Σ` has an `m`-term (a finite mass renormalization,
absent in massless MS-bar). Using different masses for `s_V` and `s_Σ` gives
`c_V + c_Σ = a_s C_F ln(μ_Σ²/μ_V²) ≠ 0`, and R.15 is then off by `2a_s C_F ln(μ_Σ²/μ_V²) H` more.

### 2.4 Massless subtractions at zero momentum are IR divergent
- Covariant: `T¹Σ` massless contains `p̸/(l²)²` and `l̸(l·p)/(l²)³`, and `T⁰Λ` contains
  `l̸γ^μl̸/(l²)³`: all `~ 1/l⁴` at `l → 0`, so `∫ d⁴l` diverges logarithmically at `l = 0`.
  The subtracted 4-d integrand is then **not integrable**, so H5 `integrable` would be false and
  the main theorem vacuous.
- In dim reg these massless asymptotes are scaleless (`0 = UV pole − IR pole`), which is why
  they look harmless.
- Light-front form: the transverse asymptote `a(l⁺)/l_T²` is IR divergent in `d²l_T`.
- So the subtraction needs an IR regulator that does not touch the UV: a mass in the subtraction
  term only (`a(l⁺)/(l_T² + μ²)`, or the gluon mass above), or a Euclidean subtraction point.
  The regulator scale is the free parameter that sets `c_γ`.
- Separately, the on-shell massless self-energy on the **cut line** (`K² = 0`) is IR divergent
  in 4 dimensions whatever the subtraction (its LSZ derivative `dΣ/dK̸` at `K² = 0`). It cannot be
  a pointwise 4-d integrand on its own (B12.5).

### 2.5 B12.4: light-front form and the instantaneous terms (Q-G2)
- `disIntegrand` is to be a function of `(l⁺, l_T)` after the `l⁻` residues
  (`design-lightfront.md`). In a covariant zero-momentum subtraction term all lines carry the
  same momentum `l`, so all `l⁻` poles lie on the same side for `l⁺ ≠ 0` and the residue sum is
  `0`. Terms decaying only like `1/l⁻` (e.g. `l̸/(l²(l² − μ²))`) are instantaneous-type: their
  `l⁻` integral is conditionally convergent and their covariant value is concentrated at
  `l⁺ = 0` (their `1/l⁻` coefficient is `∝ 1/(l⁺)²`, not integrable at `0`). **So covariant
  BPHZ subtraction terms are invisible in the light-front integrand** (zero a.e.), and the
  unsubtracted light-front vertex is UV divergent at fixed `l⁺` (`8Q²/(l_T² + Δ)`, G's report
  §5). The subtraction must be the transverse asymptote at fixed `l⁺`.
- With a fixed-`l⁺` transverse subtraction, the Ward-compatibility of §2.3 is **not automatic**:
  fixed-`l⁺` asymptotics do not commute with `∂_p` the way covariant Taylor operators do, and the
  `l⁺`-distributions of the vertex and self-energy UV coefficients, `a_V(x)` and `a_Σ(x)`, need
  only cancel after integration over `x`, not pointwise. `c_V^{LF} + c_Σ^{LF}` has to be computed.
  It is a closed-form one-loop computation (the `l_T` integrals are P0 tadpoles/bubbles at
  `r = 0` in phase C), but I have not done it.
- **Instantaneous terms.** Q-G2 sets them to `0` in `disGraphValue`, which equals their covariant
  value (massless tadpole). For R.15 the requirement is consistency: `disIntegrand` must **also**
  drop them (they are not functions of `(l⁺, l_T)` anyway). Then, before UV subtraction,
  `DR[disIntegrand_ε] = disGraphValue` graph by graph (agreement lemma (c) of
  `design-dimreg-dis-class.md` §2 plus G's boost-invariance lemma), and the whole mismatch is in
  the `c_γ` of the transverse subtraction terms, which have no zero-mode part. If `disIntegrand`
  kept any regularized instantaneous piece, its value would be an extra, regulator-dependent
  constant times the reduced graph, added to the `c_γ`.
- In phase C (partonic hard parts) the only instantaneous terms come from external-leg
  self-energies, which are amputated (Q-G1), so phase C has none.

### 2.6 What exactly has to be stated and proved
For option (ii) (Ward cancellation), at `k ≤ 2`:
1. **F1/F2** (current counterterm), and the one-loop Ward lemma `ct (ctCurrent f 1) = ct (ctQuark f 1)`
   from `Valid`, `FiniteFor`, R.4.
2. **Scheme lemma.** For every target with H3,
   `Tendsto (fun ε => ∑_Γ (disGraphValue_Γ ε − DR[disIntegrand_{ε,Γ}])) (𝓝[≠] 0) (𝓝 (−c_Σ · H))`
   with an explicit `c_Σ`; under option (iii) `c_Σ = 0` and the right side is `0`. This needs:
   linearity of `DR` on the light-front class, closed forms of `DR[s_γ]` (P0 at `r = 0`), the
   vertex/self-energy Ward cancellation `c_V + c_Σ = 0` (or `c_V = c_Σ = 0` by tuning), and the
   cut-line convention.
3. **Region side.** `regionTermValue` defined as `DR` of the region term built from the
   `d`-dimensional extension of `disIntegrand`, plus PDF counterterms that cancel over the
   regions of each graph; then `∑_R regionTermValue + DR[r_ε] = DR[disIntegrand_ε]` by linearity
   and P3.2, and `DR[r_ε] → ∫ r` (agreement with Lebesgue for the integrable remainder, with a
   domination uniform in `ε`).
R.15 (fixed) follows from 2 and 3 when the right side of 2 is `0`.

## 3. Options

All options assume B16 is fixed (F1 or F2) and R.15 gets the B12.1 fix.

### (i) Integrand scheme everywhere: `regionTermValue` from `disIntegrand`, `F` restated
- `regionTermValue`: body = `DR` of the region term of the `d`-dimensional `disIntegrand`, with
  MS-bar PDF counterterms (docstring of P4.d1 gains "UV-renormalized as in [G.35]").
- `F` (R.12) old → new: `limUnder ε (disSum …)` → `limUnder ε ∑_Γ DR[disIntegrand_{ε,Γ}]`
  ("integrand-scheme structure function").
- R.15 then needs only §2.6 item 3. No Ward lemma.
- Cost: `F` is no longer the MS-bar structure function. For fixed `T` it differs by `c_Σ H` at
  `k = 2` (field normalization of `T`'s legs). P4 must then use coefficients and PDFs in the same
  scheme: `coeff` (A.1) and `pdf` (R.11) restated, or a conversion lemma. P5.1's statement keeps
  its form but its `F`, `pdf` and `coeff` change meaning.
- Weaker/vacuous? Not weaker logically, but it **changes an approved definition** (`F`) and the
  meaning of the main theorem. Needs the lead's approval. Not recommended.

### (ii) Keep MS-bar `F`; prove the cancellation (Ward identity)
- Statements: R.15 as in B12.1; G.35 docstring: specify the subtraction (Ward-compatible
  fixed-`l⁺` transverse asymptote, IR mass `μ`, instantaneous terms dropped, `ct` graphs `↦ 0`);
  `regionTermValue` as in (i).
- **Gap:** even with a perfect Ward cancellation, R.15 is off by `−c_Σ H` (§2.3). So (ii) alone
  makes R.15 **true only if `c_Σ = 0`**, which is option (iii). Otherwise R.15 must carry the
  explicit term:

  `… (𝓝 (F − ∑ ∫ r + c_Σ · F ren T (k − 2) i x Q μr))` for `k = 2` (and `+0` for `k < 2`),

  with P5.1 absorbing it into `C⁽¹⁾ := C⁽¹⁾ + c_Σ C⁽⁰⁾` (target independent, since `c_Σ` is a
  number). That is option (iv) below.
- Cost: the Ward lemma for the light-front subtraction (§2.5, not automatic), plus everything in
  §2.6.

### (iii) Tuned subtraction: integrand-level subtractions that reproduce MS-bar at one loop (recommended)
- G.35 docstring: each one-loop UV subtraction term is the fixed-`l⁺` transverse asymptote with
  IR mass `μ_γ`, where `μ_γ` is **defined** by `c_γ(μ_γ) = 0`. Since `c_γ(μ) = A_γ ln(μ_r²/μ²) + B_γ`
  with `A_γ` the (nonzero) one-loop pole coefficient, `μ_γ² = μ_r² e^{B_γ/A_γ}`. One constant per
  subgraph type (vertex, quark self-energy), computed once in closed form.
- Then `lim_ε (disGraphValue − DR[disIntegrand])` is `0` for each pair (graph + its counterterm
  graph) — **graph-family by graph-family, with no Ward identity needed**, and the cut-line and
  target-leg normalization agree with MS-bar.
- Statements: R.15 as in B12.1 (nothing else); G.35 docstring (subtraction scheme); P4.d1
  docstring as in (i). `F`, P4, P5.1 unchanged.
- Cost: two closed-form one-loop constants (`B_V/A_V`, `B_Σ/A_Σ`) in the light-front form, which
  depend on the `d`- vs 4-dimensional numerator convention of the subtraction term (record the
  choice). The lemmas of §2.6 items 1 and 3 remain. It needs the cut-line convention (B12.5).
- Weaker/vacuous? No: H4/H5 still bound the genuine renormalized integrand, which differs from any
  other choice by a finite, target-independent amount, and the statement of R.15 is the fixed one.
  `μ_γ` depends on `μ_r`, which is already a parameter of `disIntegrand`.

### (iv) Explicit finite-renormalization term in R.15
- R.15 conclusion gets `+ κ_k(μr) · F ren T (k − 2) i x Q μr` with an explicit target-independent
  `κ` (`κ_2 = c_Σ`, `κ_0 = κ_1 = 0`), for any IR mass.
- P5.1: absorb into `C`; this needs `F ren T 0 = ∑ C⁽⁰⁾ ⊗ f⁽⁰⁾ + O(power)` (the `k = 0` case of
  P5.1 itself) — fine, but it makes P5.1's proof use its own `k = 0` case and adds a definition
  (`κ`).
- Weaker? No, but heavier than (iii) for the same content. Useful only if the lead prefers a
  fixed, untuned subtraction (e.g. `μ = μ_r`).

## 4. Recommendation and decisions needed

1. **B16: DECIDED (lead, 2026-12-03), F1, implemented on this branch.** Remaining: the one-loop
   Ward lemma once G.34 exists. Original item: add the EM current counterterm. Recommended F1
   (`ctCurrent f j` vertex kind, pinned to `δ₂` by `FiniteFor` + R.4; prove the one-loop Ward
   lemma). Without it, `FiniteFor` fails at `k = 2` for MS-bar counterterms and the main theorems
   are vacuous for every target with a quark handbag. *Decision needed: F1, F2 or F3 (Q-M1).*
2. **B12.1: APPROVED (lead, 2026-12-03), implemented.** Original item: approve the fixed R.15 of §1.2 (`hLR`, `hPC`, `x : Ioo 0 1`, `∀ᶠ Q in atTop`,
   `Tendsto` form). P5.1's plan is unaffected ([P5.1a]).
3. **B12.2: option (iii) ADOPTED (lead, 2026-12-03); G.35 and P4.d1 docstrings updated.** Original item: adopt option (iii): tuned fixed-`l⁺` transverse subtractions in G.35, instantaneous
   terms dropped in `disIntegrand` as in `disGraphValue` (closes the B12 part of Q-G2),
   counterterm graphs `↦ 0` in `disIntegrand`, `regionTermValue` built from the same integrand.
   *Decision needed: (iii) vs (ii)+(iv) vs (i).*
4. **B12.5:** decide how the real-target cut-line self-energies enter `disGraphValue` (G.34; the
   real-target analogue of Q-G1) and `disIntegrand`; and whether H5 `integrable` should be stated
   for the sum over the cuts of one forward graph (O1 option (a)), since final-state collinear
   singularities of single virtual graphs are not integrable in 4 dimensions. Phase T, ties to
   B15. *Decision (lead, 2026-12-03): moved forward from phase T; addressed in the next PR, after
   the closed-form constants, the scheme lemma and the proofs of R.15 and W.1b.*

Not checked here: the region posets of target-leg self-energy graphs (a hard approximator applied
to a self-energy on the target leg puts `1/k̸̂` at `k̂² = 0`, so those self-energies must sit in
`A`); `k = 4` consequences of B16; the explicit light-front constants `c_V^{LF}`, `c_Σ^{LF}`.

## 5. Lean items (after the lead's review of PR #8, 2026-12-03)
- Illustrations, moved out of the library into `DISFact/Examples/B12Report.lean`
  (namespace `DISFact.B12Report`):
  - **[B12.v1]** `inv_junk`: `x⁻¹` on `(0, 1]` is not integrable, has integral `0`, and is positive.
  - **[B12.v2]** `assemble`: `F = A + B` and `B = C` eventually, `A = O(g)` ⇒ `F − C = O(g)`.
- On the P5.1 path, in `DISFact/Assembly/Factorize.lean`: **[P5.1a]**
  `oneLoop_bound_of_R15_P4_P3`, the P5.1 bound for one `(T, k ≤ 2, i, x)` from the restated R.15,
  P4 and P3. Its proof is complete and depends on the TODOs R.15 and P4. It replaces the earlier
  `B12_v3_oneLoop_of_split` (the `limUnder`-form variant, removed) and `B12_v4_oneLoop_bound`
  (renamed).
- Ward identity, `DISFact/Ward/CurrentWard.lean`: [W.0], [W.1a], [W.1] (proved), [W.1b] (TODO).
