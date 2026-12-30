# SF05 · Wilson orientation convention table for lead review

[Issue #313](https://github.com/jxi24/DISFact/issues/313) · Proposed interface in `DISFact/Graphs/WilsonOrientation.lean`. No production definitions change. Q7 fixes the future-pointing DIS column. The other column requests decisions for future work.

| Datum | DIS, future ray | Opposite ray |
|---|---|---|
| Geometric direction | Minus Wilson direction `wilsonDir`, so n·k = k⁺ | Decide how to encode the reversed contour and beam basis together. Keep cut side independent. |
| Path order | From the operator out to the cut on each side. The nearest uncut segment sees all emissions, then successive suffixes. | Specify the reference traversal and color multiplication order for each representation. Reading a stored word backwards is an involution only. |
| Momentum flow | For a gluon select its line half-edge on the left and its mate on the right, per B76 and B94. Each momentum is routed before projection. | Fix the signed momentum convention at both ends before comparing denominators. |
| Scalar vertex | +iG on the left, −iG on the right, times the Lorentz contraction in N.W1. Color is separate. | Decide together with transporter orientation and any dual representation. |
| Uncut segment | i/(p⁺ + iδ) on the left, −i/(p⁺ − iδ) on the right, δ tending to zero from above. Conjugation here holds at a common real p⁺. | No pole assignment. Supply its boundary-value derivation and conjugation relation. |
| Cut segment | Unit scalar. The existing measure supplies the ξP⁺ pin once. | Review the cut measurement and endpoints before transferring the rule. |

## What the checks cover

- `Path.backwards_backwards` applies to either ray. Reversing a list leaves its ray and side unchanged. `dis` accepts only a future path. The two halves of a cut are evaluated separately.
- `plus_sides`, `prop_left`, `prop_conj` and `vertex_sides` check the DIS projections and scalar signs. The caller supplies a compatible Lorentz realization of n, the half-edge momenta and the contracted vector. These checks do not construct a routing.
- `dis_nil`, `dis_one` and `dis_two` reduce the scalar segment and vertex products to N.W1 and N.W2. At two emissions with projected momenta a and b the denominators see a+b and b. The cut carries no additional propagator.
- `swapped_pair` and `matrix_order` detect reversed multiplication. The 2 × 2 test uses matrix units, independent of any physical representation. Deriving the color word from graph slots and proving equality to the full labelled graph evaluator remain separate tasks.

## What a reversed prescription would require

SF08 (#316) must justify the inclusive sum over cuts with the chosen measurement, identify spectator poles and allowed deformations including any pinch, and control the regulator limits and boundary terms. SF06 (#314) owns ordered Ward contractions. SF10 (#318) needs the operator-level argument for equality of integrated PDFs after renormalization. Neither list reversal nor complex conjugation at fixed real momentum implies PDF universality.

Preserve B144's single measured gluon endpoint. B152 requires joint field and Wilson corrections in the coordinated production switch. This interface changes neither `pdfBare` nor the field or Wilson expansion.
