# Notes for the paper: coupling normalization and MS-bar conventions

Status: draft for the paper. The conventions are fixed in `NOTES/questions/INDEX.md` (Q3, Q8).
The claims in §3 are not formalized yet; [§4](#4-possible-lean-lemmas) lists the Lean
lemmas that would formalize them.

## 1. Conventions used in DISFact

- **Expansion parameter.** Order n means the coefficient of a_s(μ_r)^n, where
  a_s = α_s/(4π) = g²/(16π²). It applies to `F`, `pdf`, `coeff`, and
  `couplingPow`.
- **Bare coupling.** In d = 4 − 2ε (Collins 2011, §3.2):

  g₀ = μ^ε Z_g(a_s(μ), ε) g(μ), with S_ε = (4π)^ε / Γ(1 − ε)
  (amended 2026-12-03, `NOTES/blockers/INDEX.md` B20 (a); the earlier form with an extra S_ε^{−1/2}
  counted S_ε twice).

  Here Z_g − 1 is S_ε times a pure pole in ε, order by order in a_s. Every order-j QCD
  counterterm is S_ε^j times a pure pole near ε = 0 (`msbarFactor`, `IsPurePoleNear`,
  `MSbarScheme.Valid.ct_msbar`; local form decided 2026-12-02, `NOTES/blockers/INDEX.md` B9).
- **PDF renormalization.** The kernel Z_{ab}(z; a_s(μ_f), ε) = Σ_j a_s(μ_f)^j Z^{(j)}_{ab}(z, ε) is
  also MS-bar: Z^{(j)} is S_ε^j times a pure pole near ε = 0 (`Valid.Z_msbar`). It is then re-expanded in
  a_s(μ_r) with `couplingPow`. The source for that expansion is the appendix of
  https://d.lib.msu.edu/etd/6889.

## 2. Converting the expansion parameter

Let X = Σ_n X^{(n)} a_s^n, with a_s = α_s/(4π). The coefficient of (α_s/k)^n is then
X^{(n)} (k/4π)^n. For the common choices:

| Expansion parameter | Order-n coefficient |
|---|---|
| a_s = α_s/(4π) (DISFact) | X^{(n)} |
| α_s/(2π) | X^{(n)} / 2^n |
| α_s/π | X^{(n)} / 4^n |
| α_s | X^{(n)} / (4π)^n |

The factorization statement is unchanged by any constant rescaling c of the coupling. In the
Cauchy product Σ_{j ≤ n} C^{(j)} ⊗ f^{(n−j)}, both sides of order n pick up the same factor c^n.

The β-function in this normalization is

  da_s/d ln μ² = −β₀ a_s² − β₁ a_s³ − …,
  β₀ = (11/3) C_A − (4/3) T_F n_f,
  β₁ = (34/3) C_A² − 4 C_F T_F n_f − (20/3) C_A T_F n_f.

In d dimensions there is an additional term −ε a_s on the right-hand side.

## 3. Changing the ε-dependent MS-bar factor

The two common MS-bar factors are

- S_ε^C = (4π)^ε / Γ(1 − ε), from Collins (used here);
- S_ε^γ = (4π e^{−γ_E})^ε, common in the modern literature.

Their ratio is

  r(ε) = S_ε^C / S_ε^γ = e^{γ_E ε} / Γ(1 − ε) = exp(−Σ_{k≥2} ζ_k ε^k / k)
       = 1 − (π²/12) ε² − (ζ₃/3) ε³ + O(ε⁴).

**Claim: the two schemes give identical renormalized quantities at ε = 0, to all orders.**

*Argument.*
1. With g₀² = μ^{2ε} Z_α(a_s(μ), ε) a_s(μ) (Q3 as amended 2026-12-03, B20 (a)), the order-j term
   of Z_α − 1 is a_s^j S_ε^j times a pure pole, so Z_α depends on a_s and S_ε only through
   a_s S_ε (the same holds for every counterterm and for the PDF kernel Z). Replacing S_ε by
   S_ε r(ε) in the counterterms therefore gives
   g₀² = μ^{2ε} r^{−1} Z_α^{old}(r a_s') (r a_s') = (μ r^{−1/(2ε)})^{2ε} Z_α^{old}(r a_s') (r a_s'):
   the new scheme at scale μ is the old scheme at the shifted scale μ' = μ r(ε)^{−1/(2ε)}, with
   couplings related by r(ε) a_s'(μ) = a_s(μ').
2. Write ln r(ε) = r₂ε² + O(ε³), where r₂ = −π²/12 for the case above. Then

   μ' = μ exp(−ln r / 2ε) = μ (1 − r₂ ε/2 + O(ε²)).

3. So a_s'(μ) = a_s(μ')/r(ε) exactly, at every ε, and all renormalization factors of the new
   scheme at μ equal those of the old scheme at μ'.
4. Every renormalized quantity G'(μ, ε) equals G(μ', ε). Here G means a renormalized Green
   function, a PDF at μ_f, a structure function or a Z kernel's effect. Its order-n coefficient
   in a_s' is G'^{(n)}(μ, ε) = r(ε)^n G^{(n)}(μ', ε) (the coupling itself: a_s' = a_s(μ')/r).
5. G^{(n)} is analytic at ε = 0 after renormalization, μ' → μ and r(ε) → 1 as ε → 0. Therefore
   G'^{(n)}(μ, 0) = G^{(n)}(μ, 0).

The same argument applies to the PDF kernel at μ_f.

*What does change.*
- Quantities at ε ≠ 0 change. Examples are the regulated renormalized PDF `pdfRenEps` and the
  partonic structure functions before ε → 0.
- How a finite d-dimensional result splits into "pole times S_ε^j" plus a remainder also
  changes. The renormalized limits do not.

*Correction to the session discussion of 2026-12-02.* An earlier message claimed that the two
choices give different C^{(j)} for j ≥ 2. That is wrong, for the reason above: the
ε² · ε^{−2} cross terms are absorbed into the ε-dependent shift μ → μ'. That shift is invisible
at ε = 0.

**Contrast: MS versus MS-bar.**
- MS has S_ε = 1. For the ratio to MS-bar, ln r = ε(ln 4π − γ_E) + O(ε²) has a **linear** term.
- The scale shift therefore survives at ε = 0:

  μ²_MS = μ²_MS-bar · e^{γ_E} / (4π),

  that is, a_s^{MS-bar}(μ) = a_s^{MS}(μ e^{γ_E/2}/√(4π)).
- The C^{(j)} and f^{(m)} differ between MS and MS-bar by the usual terms in L = ln(4π) − γ_E.
  These follow by re-expanding with the running coupling and the DGLAP evolution.

**General rule.** Rescale S_ε by r(ε), with r(0) = 1, in the counterterms and Z^{(j)} (where
S_ε sits since B20 (a); g₀ = μ^ε Z_g g carries none).
- If r'(0) = 0, the scheme is unchanged at ε = 0.
- If r'(0) ≠ 0, it is equivalent to the rescaling μ² → μ² e^{−r'(0)} in both μ_r and μ_f.

## 4. Possible Lean lemmas

These are candidate follow-ups. None is a dependency of `dis_factorization`.
- `msbarFactor_ratio`: r(ε) = 1 + O(ε²). This needs the Taylor expansion of Γ near 1;
  Mathlib has `Real.eulerMascheroniConstant` and the digamma at 1.
- `scheme_independence`: if two `MSbarScheme`s satisfy `Valid` with factors S and S·r, and
  r = 1 + O(ε²), then `F`, `pdf` and `coeff` agree. This is the formal version of §3.
