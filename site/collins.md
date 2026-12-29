# Comparison with Collins

Equation numbers refer to J. C. Collins, *Foundations of Perturbative QCD* (Cambridge, 2011).

| Step | Collins | DISFact |
|---|---|---|
| Target as a blob with full external propagators | (8.67) | the same: `TargetSubgraph` |
| Regions of the momentum integrals | §5.8, §11.2 | only target-collinear and hard parts |
| Collinear approximator \(T_R\) | (8.68), §10.4.2 | `approx`, acting on symbolic graph terms |
| Subtractions \(C_R\Gamma\) and remainder | (10.3) to (10.5) | literally the same recursion |
| Size of the remainder | §10.7 | same idea; the bounds are the hypotheses H4 and H5 |
| Longitudinal gluons to the Wilson line | §11.3, (11.5) | proved for up to two target gluons |
| Factorized form | (8.81), (8.83b) | the theorem |
| One-loop coefficient | (9.54) | agrees, see [coefficients](coefficients.md) |

## Where the formal proof differs

**Pointwise in \(x\).** Collins averages over \(x\) with a smooth function (11.2), because the structure function of a general target may be singular in \(x\). Here H3 asks for a Hölder-continuous target amplitude, and the result holds at each \(x\).

**No soft or jet regions.** The book first discusses soft exchanges and final-state jets and then shows that they cancel in the inclusive sum. The formal proof has no such regions. Their cancellation is contained in H1, H4 and H5, and no contour deformation is proved.

**One bound for all regions.** Instead of separate factors for each region, the error is controlled by one minimum of two powers: \(\min[(\lambda_\star/Q)^a,(m/\lambda_\star)^b]\).

**An extra ultraviolet comparison.** The remainder is four-dimensional and the structure function is dimensionally regulated. Showing that both treatments agree is a separate, long part of the proof ([step 5](argument.md#5-compare-two-treatments-of-the-ultraviolet-divergences)).

**Dimensional regularization of transverse momenta only.** The integrals over \(k^+\) and \(k^-\) stay real, with \(i0\) in the propagators. The target legs stay in four dimensions. There is no Wick rotation.

**Counting orders.** The order \(k\) counts powers of \(g_s\) outside the target. So single gluons from the target appear at odd \(k\).

## Conventions

- \(S_\epsilon=(4\pi)^\epsilon/\Gamma(1-\epsilon)\), Collins (3.18), and \(a_s=\alpha_s/(4\pi)\).
- Light-cone coordinates with the target along \(+z\), \(v^\pm=(v^0\pm v^3)/\sqrt2\).
- Covariant derivative \(D_\mu=\partial_\mu-ig_sT^aA^a_\mu\), and a future-pointing Wilson line to match.
- \(\mu_r\) and \(\mu_f\) are separate scales.

How to convert to other schemes: [scheme conversion note](gh:docs/paper-notes/scheme-conversion.md).
