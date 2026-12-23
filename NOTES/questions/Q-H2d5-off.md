<!-- section: Conventions (agent a1-coeff, 2026-12-13) -->
- **Q-H2d5-off — off-diagonal branch of [H2.d5] `couplingPow` (`m > j ≥ 1`). OPEN.**

  Affects: [H2.d5] `MSbarScheme.couplingPow` (TODO-def branch), [H2.d4] `pdfRenEps`, and
  `#print axioms` of [P5.1].

  **Facts.**
  - At `k ≤ 2`, `pdfRenEps` only uses `j ≤ m ≤ 1`, so P5.1 never evaluates this branch. The
    branch is first reached at `m = 2` (`k ≥ 4`).
  - The `sorry` still sits in the definition body, so every user of `pdfRenEps` (P5.1 included)
    carries `sorryAx`. Removing it needs either a body for the general case or a definition
    change on the one-loop path.
  - Q-H2d5 fixes `a_s(μ_f) = ρ^{−2ε} Z_a(μ_r)/Z_a(μ_f) · a_s(μ_r)`. Equivalently, with
    `G(a) = a · Z_a(a, ε)`, `G(a_f) = ρ^{−2ε} G(a_r)`. Then `couplingPow j m` is the coefficient of
    `a_r^m` in `(G⁻¹(ρ^{−2ε} G(a_r)))^j`, a formal power-series inversion.
  - `ren.ct` is a single function of `ε` per vertex kind, but the kinds carry their order
    (`ctQQG f j`, `ctQuark f j`, `ctGluon j`, `ctGhost j`, `ctGhostG j`, `ctGGG j`, …). So
    `Z_a = Z_g²` can be built order by order from `ct`. That needs conventions that are not
    settled: which vertex defines `Z_g` (`Z_1F/(Z_2 Z_3^{1/2})` via `ctQQG`/`ctQuark`/`ctGluon`,
    or the ghost or 3-gluon vertex; these agree only through Slavnov–Taylor, which `Valid` does
    not assert), which flavor `f` (`ctQQG f j` may depend on `f`), and how `ct` values relate to
    `Z − 1` (signs; not recorded in `NOTES/questions/`).

  **Options.**
  - (i) Define the branch from `ct` through `Z_g = Z_1F/(Z_2 Z_3^{1/2})` on flavor `0` (or
    flavor-averaged), with power-series inversion. `Valid` may need a flavor-independence or
    Slavnov–Taylor conjunct. This needs the lead to pick the vertex and flavor convention.
  - (ii) Add a field `za : ℕ → ℂ → ℂ` (the order-`j` coefficient of `Z_a`) to `MSbarScheme`,
    with a `Valid` conjunct `IsPurePoleNear (za j · / S_ε^j)`. This changes an approved
    structure.
  - (iii) Keep the TODO-def. Nothing at `k ≤ 2` needs it. P5.1 keeps `sorryAx`, but the `sorry`
    is not on its mathematical path.

  **Recommendation.** (iii) for now. P5.1 is still blocked by [P4], and any filled `coeff` adds
  the higher-order `sorry` branches of [G.37]/[G.38] to its axioms. Then (i), once the lead fixes
  the vertex, flavor and `ct ↔ Z` sign conventions, because it uses only existing data. Not filled
  by agent a1-coeff.

**Decision (project lead, 2026-12-13): option (iii), keep the TODO for now.** The off-diagonal branch
of `couplingPow` stays `sorry` (not evaluated at k ≤ 2); P5.1 is not `sorry`-free until it is filled.
Revisit with option (i) (`Z_g = Z_1F/(Z_2 Z_3^{1/2})` from `ct`) once the vertex, flavor and
`ct ↔ Z` sign conventions are fixed.

**Decision (project lead, 2026-12-21).** Pursue option (i), the quark–gluon
vertex route. Investigate the signs and require flavor independence for a
flavor-based extraction. Changes to approved hypotheses remain subject to review.

**Implementation and remaining choices (2026-12-21).** In `DISFact/Renorm/CouplingSeries.lean`,
`qqgZa` uses normalized series V = Z₁F, Q = Z₂ and D = Z₃. Its unique solution
of Zₐ Q² D = V² has linear term z = 2 V₁ − 2 Q₁ − D₁. With r = ρ^(−2ε),
`qqgZa_matched_next` yields j z r^j (1 − r) from the triangular matching
recurrence. In particular, j = 1 needs z r (1 − r). The general recurrence
still needs a proof relating its equations to formal substitution at all orders.

* Q-H1 fixes Q₁ = +ctQuark. The minus sign in the self-energy convention
  does not reverse this. [GE.15] in GraphExpr.lean excludes ctQQG and ctGluon
  insertions from the implemented counterterm rules. Decide whether V and D
  use +ctQQG and +ctGluon as coefficients of Z − 1, respectively.
* At first order it suffices for V₁(f) − Q₁(f) to be independent of f.
  The electromagnetic ct_ward clause does not supply this. For all orders
  require a common squared vertex quotient, or prove it from other input.
  The current matching results take their premises explicitly.
* QCDTheory allows nf = 0. A quark-based extraction then has no witness.
  A separate pure-glue prescription (for example a ghost–gluon vertex) needs
  approval. No default value or change to Valid or couplingPow has been made.

**Literature check and recommendation (2026-12-21, pending lead approval).**
Use the coefficients of Z − 1 for all three scalar counterterms. In particular
write Z₁F = 1 + ∑ⱼ≥₁ ctQQG(f,j) a_s^j and Z₃ = 1 + ∑ⱼ≥₁ ctGluon(j) a_s^j.
The plus sign defines the stored coefficient. It does not assert positivity
of the pole residue. Q-H1 already makes this choice for Z₂.

* [Chetyrkin, *Four-loop renormalization of QCD*, (5)–(13)](https://arxiv.org/pdf/hep-ph/0405193#page=3)
  multiplies the quark–gluon interaction by Z₁F and the transverse kinetic
  term by Z₃, with gauge fixing unchanged when ξ₀ = Z₃ ξ. Subtracting the
  corresponding tree terms leaves δZᵢ = Zᵢ − 1 in each case.
* In Q4's convention the vertex insertion is the tree rule +i g_s γ^μ Tᵃ
  times δZ₁F, with the same scale conventions as the tree coupling.
  For incoming momenta q and −q the transverse two-point insertion is
  −i δᵃᵇ (q² g^{μν} − q^μ q^ν) δZ₃. The minus belongs to the kinetic
  operator. See [Guillet, *QCD Lectures III*, slides 22–25](https://indico.in2p3.fr/event/32045/contributions/142216/attachments/86319/129888/slide_cIII.pdf#page=60).
  At first order this gives 2 ctQQG − 2 ctQuark − ctGluon for Zₐ.
* For nf = 0, recommend the ghost–gluon quotient in Chetyrkin (11).
  With W the ghost vertex and H the ghost field factor it gives W²/(H²D).
  For nf > 0, (11) and (12) agree under WQ = VH. CouplingGhost.lean
  proves this implication for normalized field factors. Valid does not
  currently assert the identity. No fallback has been installed.

**Finite-order matching (2026-12-21).** CouplingSubstitution.lean now proves
the substitution link above at arbitrary finite order N. For every normalized
input Z, exists_matching_powers supplies one polynomial A matching the bare
equation modulo X^(N+1) and realizing all required power coefficients through N.
The coefficient at degree m in power j depends only on Z through degree m−j
when m ≥ j and vanishes otherwise. Identifying Z with scheme data still needs
the decisions above.

**Decision (project lead, 2026-12-21, following the literature review).**
Adopt the Z − 1 convention for the quark field, quark–gluon vertex and gluon
field. Use the ghost–gluon quotient with the same Z − 1 convention for the
ghost field and vertex when nf = 0. For nf > 0 use flavor zero as the
representative in the quark–gluon quotient. Both vertex and field come from
that same flavor. This supersedes the earlier deferral of the off-diagonal
branch. No additional H2 assumption was approved.

**Implementation.** CouplingFactors.lean normalizes every input series to
constant one and uses the counterterms only at positive orders. The conditional
schemeZa_eq_qqgZa theorem permits any flavor given the vertex identities.
Hypotheses.lean keeps the explicit diagonal and zero cases. The remaining
branch uses scalePower with r = ρ^(−2ε) and the normalized scheme factor.
Theorem exists_couplingPow_matching verifies the common bare-coupling
relation through every finite order. Graph-level insertion rules and the
proof of Slavnov–Taylor consistency remain separate work.
