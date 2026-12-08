- **Q-H2d5 — convention for [H2.d5] `couplingPow` (coupling re-expansion between μ_f and μ_r). DECIDED (project lead, 2026-12-07).**

`couplingPow j m ε ρ` is the coefficient of `a_s(μ_r)^m` in `a_s(μ_f)^j` at `d = 4 − 2ε`, `ρ = μ_f/μ_r`.
From the bare coupling (Q3, Q8, B20 (a)): `a_s(μ_f) = ρ^{−2ε} · Z_a(μ_r)/Z_a(μ_f) · a_s(μ_r)`.
At one loop (`j, m ≤ 1`, all that P5.1 needs) the `β₀` terms do not enter (they start at `m = 2`).

Decisions:
1. **Keep `ρ^{−2ε}` exactly** (do not set it to 1). Against `Z⁽¹⁾ ∝ 1/ε` it produces the finite
   `log(μ_f/μ_r) · P ⊗ f` term, as in the project lead's thesis appendix (https://d.lib.msu.edu/etd/6889).
2. **`S_ε = (4π)^ε/Γ(1−ε)`** inside `Z`, as in Q8 (differs from `e^{−γε}(4π)^ε` only at `O(ε²)`).
3. **Scope:** define the one-loop values now: `couplingPow 0 0 = 1`, `couplingPow 1 1 = ρ^{−2ε}`,
   `couplingPow j m = 0` for `m < j`. The general case (`m ≥ 2`, from `Z_g` extracted from the
   coupling counterterms in `ct`) is a later TODO. Implementation choice (agent): how to keep the
   general case open without making the one-loop path depend on `sorry` (e.g. a separate
   one-loop definition used by P5.1, with the general one still TODO-def); record it in the PR.

Also confirmed the same day: [A.1] `coeff` stays defined from on-shell partonic targets
(Collins Ch. 8), as its docstring already says; P4 carries the matching to the region terms.
