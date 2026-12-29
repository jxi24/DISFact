# B170 · Regulated lower orders (#353)

Proposal for approval. No Lean change. Keep Q = 1, rr and rf fixed. Write Fⱼ(a, ε)
for the action of partonicDISSum at power 2j, and fₘ(a,b,ε) for
partonicPDFRenConv at power 2m. Both act on the test function before evaluation at x.

## Old → new in Assembly/Coefficient.lean

* [A.1e] Old prev has type ℕ → Parton th.nf → CoeffFn and the summand is
  `conv (prev l b) (partonicPDFRenConv ren (2 * (j - l)) a b rf rr ε φ) x`.
  New prev has type ℕ → Parton th.nf → ℂ → (ℝ → ℂ) → ℝ → ℂ and the summand is
  `prev l b ε (partonicPDFRenConv ren (2 * (j - l)) a b rf rr ε φ) x`.
  Keep the outer term, both sums and subtraction unchanged.
* [A.1h] Old coeffRec recursively supplies the selected limit coefficient for each
  lower order. Introduce the recursive action Hⱼ below. For j > 0 set
  `coeffRec ren i rr rf j a = chooseCoeff (IsCoeffLimit (H j a))`.
  [A.1] retains its signature. Update its prose to specify regulated subtractions.
  No new choice at finite ε and no classification of regulated distributions is needed.

Define B(a) = chooseCoeff (IsCoeffLimit (F₀(a, ·))). Anchor
H₀(a, ε) φ x = conv B(a) φ x. For j > 0 use the new [A.1e] with
prev l b = Hₗ(b, ·) for l < j and the zero action otherwise. In particular

    H₂(a, ε) = F₂(a, ε) − Σ_b B(b) ⊗ f₂(a,b,ε) − Σ_b H₁(b,ε) ∘ f₁(a,b,ε).

For j = 0 define coeffRec directly as B(a) to preserve even the fallback on
invalid inputs. This is the base case of the replacement above. The old range
is empty there. For j = 1 the only summand is exactly the old conv B applied
to f₁ φ at x. Thus the pairing, limit predicate and choice agree pointwise for
every scheme, including the gluon. This argument uses no smoothness of f₁ φ.
The physical justification for the anchor is the ε-independent Born result.
Retain the order-zero equation directly when migrating induction lemmas.
At higher orders one still needs integrability on nested test functions,
a common regulator domain and existence of a regular limit. A limit against
smooth fixed tests alone does not justify insertion inside a pole.

## Migration after approval

First prove the two low-order equations above. Use them to transport the
existing Born and hard-kernel proofs. Keep a separate name for H and for
the pairing whose limit is selected. At order zero the latter is F₀,
even though H₀ acts by B. At positive orders the two coincide.

| Current dependency | Required replacement |
|---|---|
| CoefficientInduction, coeff_eq_chooseCoeff and coeff_limits_through | Pass H to the subtraction. Split off j = 0 when rewriting the selected pairing. |
| coeffEpsPairing_two | Expand to the two actions displayed above, with one common ε. |
| coeffEpsPairing_two_oneLoopCoeff, coeff_two_isLimit and conv_coeff_two_eq_of_limit | Supply an action agreeing with H at orders zero and one for each ε. Equality of the limiting representatives alone is insufficient. |
| TwoLoopLimit, coeff_two_limits_of_split_singular and coeff_limit_of_split_singular | State the singular decompositions for the regulated actions on the nested tests. Reuse the scalar limit lemmas. |

These are proposed interface changes for review. The low-order equality
does not identify the two order-two pairings. In particular the finite
shift below cannot be repaired by changing the choice of representative.

## Numerical regression

Run `python3 -I scripts/regulated_recursion.py`. Take the quark longitudinal
combination C₂ − 2 C₁ in the project's weighted convention, unit charge,
Q = μr = μf = 1. Born vanishes. By [P4.h14.e1–2,e7] the one-loop kernel is
4 C_F z Sε Aε (z/(1−z))^ε, where Sε = (4π)^ε/Γ(1−ε) and
Aε = 2(1−ε) Beta(2−ε,1−ε). Differentiating the angular integral gives
A′₀ = ∫₀¹ 2t (−1−log t−log(1−t)) dt = 1.

Use φ = 1 and the [H.P2] pole f₁ φ = Sε p/ε. Integrating the whole plus
prescription gives p(y) = −2 C_F (−log y + 1/2 + y + 2 log(1−y)).
Write P = C₀₊ ⊗ p with C₀₊ the ε = 0 **one-loop** kernel, D = C′₀₊ ⊗ p.
Supply a synthetic F₂ φ = P/ε + S′₀ P + D + (1−x²)/2. The last term
is the pairing of z². The subtraction contains **two** Sε factors.
Both recursions cancel the pole. The old leaves D extra, and freezing only
Aε leaves P extra. The test extrapolates from negative ε and checks all three
limits to 2 × 10⁻⁵ absolute tolerance.

| x | regulated | old | frozen angular |
|---|---:|---:|---:|
| .13 | .491550 | −69.705200 | −15.119844 |
| .37 | .431550 | 4.043059 | 4.282725 |
| .71 | .247950 | 49.546160 | 11.108678 |

This isolates one channel of the subtraction. It does not compute the QCD
two-loop coefficient or establish the cancellation for other channels.
