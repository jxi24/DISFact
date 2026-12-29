# Checks against known physics

Lean guarantees that the proof is correct for the definitions as written. It cannot tell whether the definitions describe QCD. These checks address that question.

Two kinds are kept apart here: **proved** in Lean, and **numerical**, done by scripts outside the proof.

| Question | Answer | Kind |
|---|---|---|
| Does the regulator behave like dimensional regularization? | It satisfies Wilson's axioms: `radialDimReg_wilsonAxioms` | proved |
| Does the lowest order have the right normalization? | The parton-model result with \(e_f^2\) comes out: `BornCheck.born_check` | proved |
| Is the computed kernel the one the definition refers to? | Yes, for quark targets: `HardKernel.isCoeffLimit_coeff_one` | proved |
| Are the one-loop coefficients right? | They agree with Collins and with Vermaseren, Vogt and Moch ([details](coefficients.md#agreement-with-published-results)) | numerical |
| Do published parton densities have the properties the proof uses? | Yes at interior \(x\), and for typical fits at large \(x\), see below | numerical |
| Does the weaker power-counting assumption hold for general targets? | For the vertex graph in a model, yes; for the cat's-ears graph under a condition, see below | numerical |

## Published parton densities

The theorem expands in the coupling and has a formal target, so a fitted density cannot simply be inserted. The meaningful question is: take a fitted density at one scale as the function \(f\) in \(C\otimes f\). Does it have the properties that the proof uses?

CT18, NNPDF4.0, MMHT2014 and MSHT20 were tested, with all members of each set:

| Property | Needed for | Result |
|---|---|---|
| Zero outside \(0<\xi\le1\) | support | holds |
| Bounded on \([x,1]\) | convergence of the convolution | holds |
| Hölder continuous at interior \(x\) | the pointwise statement | holds |
| Growth at small \(\xi\) within the bound that H3 allows | support integrals | holds |
| Finite one-loop convolution for \(F_1\) and \(F_2\) | the prediction itself | holds |
| Fall-off at \(\xi\to1\) that H3 allows for a stable proton | consistency of the target model | holds for typical fits, see below |

The last line needs care. For a stable proton \(k^2\to-\infty\) as \(\xi\to1\), so the decay that H3 asks for in \(k^2\) limits how slowly the density may vanish. H3 allows \((1-\xi)^b\) with \(b>2\) (a paper argument). Typical fits have \(b\approx3\) for valence quarks; some NNPDF replicas fall more slowly. An earlier form of H3 allowed no power at all. This check led to the change ([note](gh:NOTES/h3-decay-study.md)).

Positivity and the momentum and number sum rules are not used by the proof. Details and numbers: [note](gh:NOTES/pdf-sets.md), [script](gh:scripts/pdf_sets_check.py).

## General targets

H5 fails for targets whose small spin component does not vanish at \(k^-=0\). The version of the theorem with the [weaker assumption](result.md#three-versions-in-lean) was therefore tested in a model:

- **Vertex graph:** the remainder is finite and falls like \((m/Q)^2\ln Q\).
- **Cat's-ears vertex graph:** it falls like \((m/Q)^{4\eta-2}\) up to logarithms, where \(\eta\) is the small-\(k^+\) exponent in H3. So it is power suppressed only for \(\eta>\tfrac12\), which H3 requires.

Details: [note](gh:NOTES/generic-targets.md).

## Counterchecks

The coefficient script includes deliberately wrong inputs, for example a shifted delta function or a wrong sign of the scale logarithm. They must fail, and they do.
