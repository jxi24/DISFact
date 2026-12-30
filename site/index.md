---
title: Overview
---
# Collinear factorization in DIS, checked by machine

In deep-inelastic scattering the structure functions split into a short-distance coefficient, which can be calculated, and parton densities, which are universal. DISFact is a proof of this statement through one loop in QCD, written in the proof assistant [Lean 4](https://lean-lang.org). It follows the subtraction argument of Collins, *Foundations of Perturbative QCD* (2011). Every step between the stated hypotheses and the conclusion is checked by the Lean kernel.

\[
F_i(x,Q) \;=\; w_i(x)\sum_{a}\int_x^1\frac{\mathrm d\xi}{\xi}\;C_{i,a}\!\left(\frac{x}{\xi};\frac{\mu_r}{Q},\frac{\mu_f}{Q}\right) f_{a/T}(\xi;\mu_f)\;+\;O\!\left(\Big(\frac mQ\Big)^{p}\ln^N\frac Qm\right)
\]

<figure markdown="0">{{fig:handbag}}<figcaption>The lowest-order graph. The photon strikes one quark of the target. Both photon vertices and the struck quark belong to the hard part H. The target T and the quark legs k carry momenta collinear to the target (part A).</figcaption></figure>

## What is proved, and under which conditions

- **Proved.** For every target that satisfies the hypotheses, the formula holds order by order through one loop, for \(F_1\) and \(F_2\), at fixed \(0<x<1\) as \(Q\to\infty\). The coefficients are fixed before the target is chosen: that is universality.
- **Assumed.** Finiteness of the renormalized quantities, properties of the target amplitude, and power counting. These are five explicit hypotheses, H1 to H5. [Read what each one says](assumptions.md).
- **Not covered.** The gluon channel, quark masses, and orders beyond one loop. That some target satisfies all hypotheses together is proved only for the version of the theorem with a weaker condition in place of H4 and H5. [Read the full list of limits](scope.md).

The one-loop quark coefficients that come out of the formal definitions agree with the published \(\overline{\text{MS}}\) results. [See the formulas](coefficients.md).

## Where to start

| You want to | Read |
|---|---|
| follow the argument as a physicist | the [reading guide](guide.md), then [the argument](argument.md) with diagrams |
| judge the assumptions | [what is assumed](assumptions.md) and [limits and open problems](scope.md) |
| compare with the textbook | [comparison with Collins](collins.md) |
| see tests against known results | [checks against known physics](checks.md) |
| check the proof on your own computer | [verify it yourself](verify.md) |
| translate a Lean name | the [glossary](glossary.md) |
| see what is being worked on | [project status](status.md) and [beyond one loop](beyond.md) |

You do not need to know Lean to read this site. The proof is long, but you do not have to trust it line by line: Lean checks it. What needs a physicist's judgement is the definitions and the hypotheses.
