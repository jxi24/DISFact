# One-loop coefficients

The formal proof defines the coefficients through a limit and then computes them. With \(a_s=\alpha_s/(4\pi)\), quark charge \(e_f\), \(F_1=\sum C_1\otimes f\) and \(F_2=x\sum C_2\otimes f\):

**Lowest order**

\[
C_2^{(0)}(z)=e_f^2\,\delta(1-z),\qquad C_1^{(0)}(z)=\tfrac12\,e_f^2\,\delta(1-z).
\]

**One loop, quarks and antiquarks**

\[
\begin{aligned}
\frac{C_2^{(1)}(z)}{e_f^2\,C_F}={}&\Big[\frac{4\ln(1-z)-3}{1-z}\Big]_+-\Big(9+\frac{2\pi^2}{3}\Big)\delta(1-z)\\
&-2(1+z)\ln(1-z)-\frac{2(1+z^2)}{1-z}\ln z+6+4z\\
&+\ln\frac{Q^2}{\mu_f^2}\Big[\frac{2(1+z^2)}{1-z}\Big]_+
\end{aligned}
\]

\[
C_1^{(1)}(z)=\tfrac12\,C_2^{(1)}(z)-2\,C_F\,e_f^2\,z .
\]

The second relation says that the longitudinal coefficient, for \(F_L=F_2-2xF_1\), is \(4C_F e_f^2 z\). At this order nothing depends on \(\mu_r\).

In Lean: `HardKernel.hardLimit` in [Assembly/HardKernelF1.lean](gh:DISFact/Assembly/HardKernelF1.lean). `HardKernel.isCoeffLimit_coeff_one` shows that it is the limit that defines the coefficient.

## Agreement with published results

| Source | Compared | Result |
|---|---|---|
| Collins (2011), (9.54) | \(C_2^{(1)}\) at \(\mu_f=Q\) | same |
| Vermaseren, Vogt, Moch, [hep-ph/0504242](https://arxiv.org/abs/hep-ph/0504242), (4.3) | \(C_2^{(1)}\) at \(\mu_f=Q\) | same |
| Moch, Vermaseren, [hep-ph/9912355](https://arxiv.org/abs/hep-ph/9912355), (132), (135), (157) | moments \(N=1,2,3,6,10\) and the longitudinal coefficient | same |

- **Adler sum rule:** \(\int_0^1 C_2^{(1)}\,\mathrm dz=0\), as it must be.
- **Bjorken sum rule (unpolarized):** the first moment of \(C_1\) gives the correction \(-2\alpha_s/(3\pi)\).
- **Convolutions:** 48 test cases agree to a relative difference of about \(10^{-13}\). Three deliberately wrong versions fail.

The comparison is numerical, with the Lean formulas copied by hand into a script: [`scripts/coefficient_literature.py`](gh:scripts/coefficient_literature.py), [note](gh:NOTES/coefficient-literature.md).

## The gluon coefficient

In QCD photon–gluon fusion contributes at the same order. The theorem does not contain it: graphs with two gluon legs on the target are given the value zero in the present version. See [limits](scope.md#the-gluon-channel).
