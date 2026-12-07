# Plan: the open DimReg task issues #37, #38, #39 (2026-12-06)

Status: plan. Nothing is claimed. The sub-tasks are filed as issues: T1 is #43, T2 is #44, T3 is #45 and
T4 is #46. Their statements were settled with the project lead on 2026-12-06 (§6), but they are not yet
in the code. #37, #38 and #39 are blocked on them.

| Issue | Blueprint ID | Declaration | Used downstream? |
|---|---|---|---|
| #37 | P0.M2 | `DISFact.DR.masslessBubble` | no |
| #38 | P0a.4 | `DISFact.radialDimReg_eq_lebesgue` | no |
| #39 | P0b | `DISFact.radialDimReg_wilsonAxioms` | no |

(`grep` finds no use of any of the three outside its own file, so none of them blocks R.15 now.)

## 1. What the repository already has

- **Split continuation:**
  - `splitDR`, `StableRadius`, `IRContinues`, `UVContinues` and `ContinuesPiece` are the definitions.
  - `splitDR_of_pieces` (P0.S10) builds a stable radius from the pieces.
  - `splitDR_of_ball_full` (P0.H0) applies when the ball piece is entire and the full integral converges on a left half-plane.
  - The identity-theorem helpers are `eventuallyEq_nhdsNE_of_codiscreteWithin` and `isPreconnected_rightHalf` / `isPreconnected_leftHalf` (`SplitLebesgue.lean`).
- **Linearity:** `SplitGood` and `goodSubmodule` (P0.S12–S13). `radialDimReg_linear_of_generators` (P0.S14a) reduces P0b `linear` to "every generator is good".
- **Massive hard loop:** `splitDR_hardLoop` and `splitGood_hardLoop` (P0.H, P0.Ha) cover the integrand `∏⟨eₗ,v⟩ ρ^a ∏ᵢ(‖v+pᵢ‖²+ρ²+μᵢ)^{−bᵢ}`. They need **μᵢ ∈ lowerSlit** (so μ ≠ 0) and **Re bᵢ > 0**.
  - In that setting the ball piece is entire.
  - The full integral comes from Fubini over `ℝʳ × Δₙ`, with the Feynman mass `M(x)` kept in a fixed annulus.
- **Lebesgue agreement:** `radialDimReg_eq_lebesgue_of_good` (P0a.4g) needs both pieces meromorphic past `r+m` and holomorphic at `r+m`. It has the instances `tadpoleC_eq_lebesgue` and `hardLoop_eq_lebesgue`.
- **Not yet in the repo:**
  - goodness of the Gaussian generators;
  - anything with a **massless** propagator (μᵢ = 0, which `complexMassDomain` and real `M = 0` both allow);
  - generators with **Re bᵢ ≤ 0**;
  - any IR continuation of a ball piece around a singular point of `v`.

## 2. The shared gap

The admissible class is the span of three kinds of generator:
- translated, rescaled Gaussians;
- real-mass propagator products with `M ≥ 0` and any `b ∈ ℂ`;
- complex-mass propagator products with `μ ∈ complexMassDomain` (this includes `0`) and any `b ∈ ℂ`.

#39 `linear` needs every generator to be good. #38 needs that plus more. #37 is one massless generator. The generators sort into three groups:

| Generator group | Ball piece | Full `v`-integral | Status |
|---|---|---|---|
| Gaussians | entire | entire | easy, not done (T1) |
| all μᵢ ∈ lowerSlit, any `b` | entire | converges on a left half-plane | bookkeeping onto P0.Ha (T2) |
| some μᵢ = 0, all Re bᵢ > 0, strip nonempty | IR-singular at `−pᵢ` | converges only on a strip | new analysis (T3) |
| some μᵢ = 0, strip empty (e.g. Re a ≤ 0 in #37) | IR-singular | converges nowhere | needs an IR continuation lemma (T4) |

**Why T4 can't be avoided.** In #37 with Re a ≤ 0, rewriting the integrand doesn't help:
- Numerator reduction such as `A^{−a} = A^N A^{−a−N}`, or expanding `A = B + p² − 2p(v+p)`, always leaves at least one term whose convergence strip is empty.
- Example: the term `v^{2N} A^{−a−N} B^{−b}`. It needs Re s > 2Re b at `v = −p` and Re s < 2Re(a+b) at infinity. Both hold only when Re a > 0.
- So for those terms the ball piece has to be continued directly, from an expansion of the transverse value near the singular point.

## 3. Proposed task issues

The estimates are rough line counts of new Lean. The helper IDs are suggestions only.

### T1. Gaussian generators are good, with value `c^{−s} π^{s/2}` (about 300 lines)

- The integrand `translate (rescale (gaussian r) c) q` factorizes. The transverse continuation is `e^{−c²‖v+q‖²} · π^{(s−r)/2} c^{−(s−r)}` for every `s` and `v`.
- The ball piece is entire, and the full integral converges for every `s`, so `splitDR_of_ball_full` applies with any σ.
- This also gives P0b `normalization` (`c = 1`, `q = 0`).

### T2. Massive generators with any complex `b` are good (about 400–700 lines)

- For each propagator with Re bᵢ ≤ 0, write `Bᵢ^{−bᵢ} = Bᵢ^{N} Bᵢ^{−bᵢ−N}` and expand `Bᵢ^N` into monomials `∏⟨eₗ,v⟩ · ρ^{2k}`.
- Each monomial is a `hardLoopIntegrand` with `a = 2k`. It is good by `splitGood_hardLoop`, so the sum lies in `goodSubmodule`.
- Translating and rescaling a `hardLoopIntegrand` gives another one: the `pᵢ` shift, and the masses scale by `c⁻²`.
- No new analysis is needed.

### T3. Massless two-point loop, Re a, Re b > 0 (the core of #37; about 1500–2500 lines)

Notation:
- `f = A^{−a} B^{−b}`, with `A = v²+ρ²` and `B = (v+p)²+ρ²`.
- `r = 1` and `n = s − 1`.
- `c = n/2 − a − b`.
- `Q_x(v) = (v + (1−x)p)² + x(1−x)p²`.

Steps:

1. **(T3a) Transverse form.** For `v ∉ {0, −p}`, the masses `v²` and `(v+p)²` are positive, so they lie in lowerSlit.
   - Then `transverseDR_hardLoop` gives `T(s,v) = P(s) g(s,v)` off a discrete set of `s`.
   - Here `P(s) = π^{n/2} Γ(a+b−n/2)/(Γ(a)Γ(b))` and `g(s,v) = ∫₀¹ x^{a−1}(1−x)^{b−1} Q_x(v)^c dx`.
   - The current lemma takes μ as a constant in lowerSlit. It needs a variant that takes the masses at the point `v` directly.
   - The two excluded points are a null set. That is enough, because `ContinuesPiece` only sees integrals.
2. **(T3b) Full integral on the strip** `max(2Re a, 2Re b) < Re s < 2Re(a+b)`.
   - Fubini over `(v, x)`.
   - The inner integral is `∫_ℝ ((v+u)²+m²)^c dv = √π Γ(−c−½)/Γ(−c) · m^{2c+1}`.
   - Then the Beta integral `∫ x^{s/2−b−1}(1−x)^{s/2−a−1} dx` follows (EndpointBeta has related lemmas).
   - The Gamma algebra gives exactly the right-hand side of P0.M2: `Γ(−c)` cancels `Γ(a+b−n/2)`. No duplication formula is needed.
3. **(T3c) UV piece continued to all of ℂ.** Take `R ≥ 2‖p‖ + 1`. After the shift `y = v + u`, the outer region is two half-lines `y > L` with `L ≥ R − ‖p‖ > m`.
   - Expand `(y²+m²)^c = y^{2c}(1+t)^c` with `t = m²/y² ≤ ¼`.
   - The Taylor remainder satisfies `|(1+t)^c − Σ_{k<N} C(c,k) tᵏ| ≤ C_N tᴺ`, uniformly for `c` in compact sets.
   - So on `Re c < N − ½` the UV piece equals `Σ_{k<N} C(c,k) m^{2k} L^{2c−2k+1}/(2k−2c−1)` plus a holomorphic remainder.
   - Integrating over `x` gives a dominated, hence holomorphic, function, with `L` and `m` bounded in `x`.
   - Every `N` works, and meromorphy is local, so the piece is meromorphic on ℂ.
4. **(T3d) Ball piece.**
   - Show it converges and is holomorphic on `Re s > max(2Re a, 2Re b)`. Domination: `∫_{ball} Q_x^{σ} ≤ C m_x^{2σ+1}` for σ < −½, and then a Beta bound.
   - On the strip, IR + UV = full integral, by `integral_add_compl`.
   - Set `G_IR = P·F − G_UV`. It is meromorphic on ℂ and agrees with the ball piece on the strip, so by the identity theorem it agrees on the whole right half-plane.
5. **(T3e) Assemble** with `splitDR_of_pieces`. The value is `P·F`, independent of `R`.

This settles #37 when Re a > 0 and Re b > 0. It does **not** settle #37 as stated, which is for every `a, b ∈ ℂ`.

T3' (the general massless hard loop with nonempty strip, any `n`, `r`) is the same scheme. The step that gets harder is T3b: there `M(x)` vanishes on faces of the simplex, so it needs Beta-type simplex integrals.

### T4. IR continuation near a singular point (the crux; about 1500–3000 lines)

- Statement to prove: suppose that on `|v − v₀| < δ`, for every `N`, `T(s,v) = Σ_{j<N} c_j(s) |v−v₀|^{β_j(s)} ω_j(v̂) + R_N(s,v)`. Here `R_N(s,·)` is integrable and holomorphic in `s` on `Re s > σ_N`, with `σ_N → −∞`. Then the piece over `|v − v₀| < δ` continues meromorphically to ℂ.
- At `r = 1`, the angular factor is a sign, and the radial-in-`|v−v₀|` integral looks like the IR half of `RadialAdmissible`. The difference is that here the coefficients and exponents depend on `s`.
- The hard part is producing the expansion for a massless hard loop, including Re bᵢ ≤ 0.
- With T4, #37 follows for every `a, b`, and so does goodness of every massless generator.

### T5. #39 P0b assembly (about 600–1000 lines once T1–T4 are done)

Each field of `DimReg.WilsonAxioms`:
- **`gaussian_mem`, `propagatorProduct_mem`:** take `c = 1`, `q = 0` and use `rescale f 1 = f`, `translate f 0 = f`.
- **`translate_mem`, `rescale_mem`:** the generator set is closed under both operations, so the span is too:
  - `translate (translate (rescale G c) q) p = translate (rescale G c) (q + p)`;
  - `rescale (translate (rescale G c) q) c' = translate (rescale G (c c')) (q / c')`.
- **`linear`:** P0.S14a together with T1–T4.
- **`scaling`:** this can be proved abstractly for every good `f`, because rescaling maps balls centred at `0` to balls centred at `0`.
  - It needs a scaling lemma for `radialDRAny`: `transverseDR s r (rescale f c) v = c^{−(s−r)} transverseDR s r f (c • v)`.
- **`translation`:** this can't be done abstractly. The ball `B(0,R)` becomes `B(−q,R)`, and good integrands give no control over pieces inside the annulus at intermediate `s`. Two options:
  - per generator, show the value doesn't depend on the `pᵢ`;
  - or add a property "regular outside `R₀`" that is closed under the span: every bounded piece outside `B(0,R₀)` is holomorphic, off the poles of a fixed prefactor.
- **`normalization`:** T1.
- **`meromorphic`:** free, since `splitDR` is in normal form (`meromorphicNFOn_splitDR`).

### T6. #38 P0a.4 assembly (the largest; it needs T1–T4 plus new structure)

- P0a.4g needs both pieces holomorphic at `s = r+m`.
- For a span element `f = Σ cᵢ gᵢ`, integrability of the lift doesn't imply integrability of each `gᵢ`. Pauli–Villars-style differences, for example, are integrable while their terms are not.
- So the margin has to come from expansions of the **combined** transverse value at each singular point and at infinity:
  - the lift is integrable, so every exponent that survives the cancellation is strictly integrable;
  - that gives a strip around `r+m` on which both pieces converge.
- This needs the T4 expansions for every generator, uniformly across a finite sum, and a class closed under the span.
- I checked the obvious candidates for a counterexample (translated scaleless differences, rescaled massless pairs) and found none, so I believe the statement is true. Still, this is the least certain of the three.

## 4. Suggested order

1. T1 and T2. They are small and independent, and give part of #39 (`normalization`, the massive half of `linear`, all the `*_mem` fields, `meromorphic`).
2. T3. This gives #37 for Re a, Re b > 0, and the scheme for T3'.
3. T4 (the crux), then #37 in full and the massless half of `linear`.
4. T5 `scaling` and `translation`, which closes #39.
5. T6 (#38).

## 5. Questions for the lead (answered 2026-12-06)

- **Q1/Q2.** T1–T4 are filed as #43–#46. Each states the issues it blocks, and #37–#39 each carry a
  comment listing their blockers. The helper statements are settled in §6. Adding `task` labels is the
  project lead's step, once the statements are in the code.

## 6. Decided statements (project lead, 2026-12-06)

**Placement (import cycle).**
- `masslessBubble` is in `MasterIntegrals.lean`, which `ComplexMass.lean` imports.
- `radialDimReg_eq_lebesgue` and `radialDimReg_wilsonAxioms` are in `WilsonAxioms.lean`, which every DimReg file imports.
- The whole split / hard-loop chain is downstream of both files, so none of the three can be proved where it stands.
- Decision: move all three, statements unchanged, into a new downstream file `DISFact/DimReg/OpenTasks.lean`. The new helpers below go in the same file. The File lines of #37–#39 get updated with the move.

**Statements.** Every docstring starts with its ID. Each statement compiled against `main` with `sorry`.
Namespace `DISFact.DR`.

```lean
/-- **[P0.G1]** (T1, #43) Gaussian generators are good, value `c^{−s} π^{s/2}` for every `s`. -/
theorem splitGood_gaussian (r : ℕ) {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (gaussian r) c) q) ∧
      splitDR r (translate (rescale (gaussian r) c) q) =
        fun s => (c : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (s / 2)

/-- **[P0.G2]** (T2, #44) Massive complex-mass generators (masses in `lowerSlit`, any `bᵢ`). -/
theorem splitGood_propagatorProductC_massive (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ lowerSlit)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q)

/-- **[P0.G2a]** (T2, #44) Massive real-mass generators (`Mᵢ > 0`, any `bᵢ`). -/
theorem splitGood_propagatorProduct_massive (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) (hl : ∀ t ∈ l, 0 < t.2.1)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProduct r l) c) q)

/-- **[P0.G3]** (T3, #45) Massless bubble, convergent-strip case `Re a, Re b > 0`. -/
theorem splitGood_masslessBubble {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    SplitGood 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) ∧
      splitDR 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]) =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b))

/-- **[P0.G4]** (T4, #46) Every complex-mass generator (masses in `complexMassDomain`, so
`μ = 0` is allowed; any `bᵢ`). -/
theorem splitGood_propagatorProductC (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain)
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProductC r l) c) q)

/-- **[P0.G4a]** (T4, #46) Every real-mass generator (any real `Mᵢ`, any `bᵢ`; the unused
hypothesis `0 ≤ Mᵢ` was dropped by the project lead on 2026-12-07). -/
theorem splitGood_propagatorProduct (r : ℕ)
    (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ))
    {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (translate (rescale (propagatorProduct r l) c) q)
```

Choices behind these statements:
- **T1:** equality holds for every `s`, since `splitDR` is in normal form and the right side is entire.
- **T2:** goodness only.
- **T3:** `r = 1` only, the same integrand and right side as #37.
- **T4:** freezes the outcome, not the IR-continuation lemma; whoever proves it chooses the lemma's form.
- **Still open:** translation invariance of generator values (for P0b `translation`). It will be a T5 item; it has no issue yet.
