# Bare PDF field factors through two loops and beyond

Proposal for #292, pending the project lead's decision. No Lean change to [H2.d3].
See [B120, item 2](blockers/B120.md), [B144](blockers/B144.md) and
[the single-endpoint design, §§1, 7](design-gluon-pdf.md).

## Coefficients

Let \(S_{a,k}\) denote the existing sum of `pdfGraphValue` over `pdfGraphs`
at power \(k\) of \(g_s/(4\pi)\), with target, fraction, regulator and
renormalization scale fixed. It includes the QCD counterterm vertices.
The two bare fields at the operator together supply one field factor
\(Z_{\mathrm{field},a}\). Its coefficients count powers of
\(a_s=(g_s/(4\pi))^2\). Write \(F_{a,0}=1\) and, for \(j>0\), use

| Parton | Proposed \(F_{a,j}=Z_{\mathrm{field},a}^{(j)}\) |
|---|---|
| quark or antiquark of flavour \(f\) | `ren.ct (.ctQuark f j) ε` |
| gluon | `ren.ct (.ctGluon j) ε` |

The gluon row presupposes the E3 switch with N7. Keep the field factor
at \(\mu_r\) separate from the flavour-mixing convolution kernel at
\(\mu_f\) in [H2.d5]. The operator uses the measured momentum at the
single endpoint. No new graph predicate, Wilson emission or contact vertex
enters the field factor.

## Proposed change for approval

Old [H2.d3] → new [H2.d3]

\[
 S_{a,k}+{\bf1}_{k=2}\,\mathrm{pdfFieldCt}(a) S_{a,0}
 \quad\longrightarrow\quad
 \sum_{j=0}^{\lfloor k/2\rfloor} F_{a,j} S_{a,k-2j}.
\]

Each summand uses the raw graph sum. Recursing on the already dressed
`pdfBare` would count an extra \(F_1^2 S_0\) at order four. The field
factor multiplies the whole graph once, with no additional square root,
factor of two or factorial. There is no call to a counterterm at index zero.

| Power | Result with parton subscripts suppressed |
|---|---|
| 0 | \(S_0\) |
| 1 | \(S_1\) |
| 2 | \(S_2 + F_1 S_0\) |
| 3 | \(S_3 + F_1 S_1\) |
| 4 | \(S_4 + F_1 S_2 + F_2 S_0\) |

Odd powers are allowed by Q-D6. A vanishing odd graph sum would need a
separate proof for the target in question.

## Migration and checks after approval

1. Confirm that the indexed counterterms carry the full field coefficients
   at every positive index. Keep [H2.d3a] as the order-one specialization
   and coordinate the gluon case with E3. Do not change H1–H5 in this work.
2. Replace the unrestricted `k ≠ 2` conclusion of [H2.d3b]
   `pdfBare_of_ne_two` by a low-order result for \(k<2\) and a general
   expansion. This needs explicit statement approval. Check callers in
   `AssemblyBorn`, `BornCheckAssembly`, `Factorize` and `GluonTreePdf`.
3. Recover [H2.d3c] at order two and check the partonic counterpart
   [G.38.E8] at the same switch. For a gluon target verify the sign
   against the \(-\delta_3\) residue before activating the new branch.
4. Test order three with nonzero \(S_1\). At order four vary \(F_2\)
   independently of \(F_1\), including the case where only \(S_0\) is
   nonzero. This detects both the missing two-loop term and double counting.

**Decision requested.** Approve the finite sum for all powers with the
indexed field coefficients and the corresponding [H2.d3b] migration, or
retain the current order-two truncation pending a higher-order counterterm
specification. I recommend the finite sum once the coefficient convention
is confirmed. This note leaves the implementation and switch to a later PR.
