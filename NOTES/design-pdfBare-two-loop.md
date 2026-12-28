# Bare PDF field and Wilson factors through two loops and beyond

For #292. The lead approved the field-factor sum only together with the
Wilson-line correction (B152, 2026-12-27). This is a design note. Leave
[H2.d3] and the production evaluator unchanged until the coordinated switch.
See [B120, item 2](blockers/B120.md), [B144](blockers/B144.md),
[the single-endpoint design, §§1, 7](design-gluon-pdf.md) and
[the coupling convention](questions/Q-H2d5-off.md).

## Count emissions on each graph

Use one factor per `eikonalG` vertex. This keeps the existing graph list,
Wilson ordering, symmetry factors and vertex kinds. Let \(m(Γ)\) count
these vertices on **both** sides of the cut. A gluon joining two Wilson
vertices counts twice. A cut Wilson segment alone counts zero. The existing
vertex already contributes one power of \(g_s\), so the extra factor starts
with one. Adding a separate counterterm vertex as well would count it twice.

Write \(u=(g_s/(4π))^2\). For fixed target, fraction, regulator and
renormalization scale, let \(V_Γ\) be the existing `pdfGraphValue`, including
its QCD counterterm vertices. Let \(S_{a,r,m}\) be its sum over
`pdfGraphs` of power \(r\) with exactly \(m\) Wilson emissions, and
\(S_{a,r}=\sum_m S_{a,r,m}\). Both field and Wilson factors are at
\(μ_r\). The flavour-mixing kernel at \(μ_f\) is separate.

## Field and Wilson series

The two bare operator fields together contribute one
\(F_a(u)=Z_{\mathrm{field},a}(u)\). Set \(F_{a,0}=1\).
For \(j>0\), use `ren.ct (.ctQuark f j) ε` for quark or antiquark of
flavour \(f\), and `ren.ct (.ctGluon j) ε` for the gluon (E3 with N7).
There is no counterterm lookup at index zero.

Collins (7.41) uses \(g_0 A_0\) on the Wilson line. With the conventions
of B152 and Collins (3.10), write
\[
 g_0 A_0 = g μ^{ε} W A,\qquad W=Z_g Z_3^{1/2}=V/Q.
\]
Follow the representative used by `MSbarScheme.couplingZa` [H2.d5].
For positive flavour count use \(V=Z_{qqg}, Q=Z_2\) at **the same reference
flavour zero**, even for a gluon operator. For pure glue take
\(V=X, Q=\widetilde Z\) from `ctGhostG` and `ctGhost`. Both series have
constant coefficient one. This choice does not assume equality across
flavours or between the two ratios for arbitrary scheme inputs.

Compute the coefficients by \(QW=V\), with \(W_0=1\) and
\[
 W_j=V_j-\sum_{i=1}^j Q_i W_{j-i}.
\]
In particular \(W_1=δ_W=V_1-Q_1\) and \(W_2=V_2-Q_2-Q_1δ_W\).
The coefficient at order two of \(W^m\) is
\(mW_2+\binom m2 δ_W^2\). The binomial counts distinct placements.
No extra factorial belongs in the graph weight.

## Nonlinear field strength and E1 (A)

Factoring out \(Z_3^{1/2}\) from a bare field strength leaves
\[
 G_0^{+j}=Z_3^{1/2}
  [\partial^+ A^j-\partial^j A^+ + g μ^ε W f A^+ A^j].
\]
Thus an explicit nonlinear endpoint would carry one extra \(W\) for
its extra gluon. In the adopted single-endpoint form, the adjacent Wilson
emission that absorbs this term already carries precisely that factor.
The measured \(ξP^+\) stays fixed. Do not multiply the linear endpoint by
a second \(W\), or introduce contact graphs. The two overall square roots
give the single gluon field factor \(F_g=Z_3\).

## Proposed change to [H2.d3]

Old graph sum with a field correction only at \(k=2\) → joint expansion
\[
 \sum_{j=0}^{\lfloor k/2\rfloor}
 \sum_{Γ\in\mathrm{pdfGraphs}(a,k-2j)}
 [u^j]\big(F_a(u)W(u)^{m(Γ)}\big) V_Γ.
\]
Equivalently the coefficient is \(\sum_{i=0}^j F_{a,i}[u^{j-i}]W^m\).
Use raw graph sums throughout. Recursing on an already dressed PDF
would add a spurious \(F_1^2 S_0\) at order four.

Suppress the parton index and let \(E_r=\sum_m m S_{r,m}\).
Each Wilson emission costs at least one power, so \(E_0=0\).

| Power of \(g_s/(4π)\) | Result |
|---|---|
| 0 | \(S_0\) |
| 1 | \(S_1\) |
| 2 | \(S_2+F_1 S_0\) |
| 3 | \(S_3+F_1 S_1+δ_W E_1\) |
| 4 | \(S_4+F_1 S_2+F_2 S_0+δ_W E_2\) |

The first Wilson correction is at power three for a target gluon on the
line. At power four a graph in \(S_{2,2}\) receives \(2δ_W\), while
one in \(S_{2,0}\) receives none. Odd powers are allowed by Q-D6.

## Check of the Feynman-gauge pole

Write \(P=S_ε/ε\). With the one-loop QCD inputs of B152,
\[
 δ_W=\mathrm{ct}(\mathrm{ctQQG}\ f\ 1)-
       \mathrm{ct}(\mathrm{ctQuark}\ f\ 1)
     =-(C_F+C_A)P-(-C_F P)=-C_A P.
\]
A second check uses \(W^2=Z_a Z_3\), consistent with
`couplingZa_linear_quark` and `couplingZa_linear_ghost`.
Using the one-loop coupling and field poles in the single-endpoint
design (§4), in units of \(P\),
\[
 2δ_W/P=-(11C_A-4n_f T_R)/3+(5C_A-4n_f T_R)/3=-2C_A.
\]
The flavour terms cancel, including at \(n_f=0\). For SU(3) this gives
\(-3P\). Both checks use supplied pole coefficients and do not derive
the counterterms from the graph integrals.

## Migration after the lead authorizes implementation

1. Keep [H2.d3a] as the first field coefficient. Coordinate E3 with N7.
2. Replace the unrestricted `k ≠ 2` conclusion of [H2.d3b]
   `pdfBare_of_ne_two` by a low-order result for \(k<2\) and the general
   expansion. Check callers in `AssemblyBorn`, `BornCheckAssembly`,
   `Factorize` and `GluonTreePdf` before changing the statement.
3. Recover [H2.d3c] and [G.38.E8] at order two. Verify the gluon field
   correction cancels the \(-δ_3\) residue. Test powers three and four
   with zero, one and two emissions separately.
