<!-- section: Joint non-vacuity (project lead, 2026-12-03) -->
- **Q-H1-just — justification of H1 finiteness. DECIDED (lead 2026-12-03).**
  - Keep finiteness as a hypothesis: all orders in P5.F and P5, `K = 2` in P5.1.
  - Cite as justification, in [H1.fin], [P5] and the blueprint:
    - UV: all-order renormalizability ('t Hooft 1971; 't Hooft–Veltman 1972; BRS 1976;
      Breitenlohner–Maison 1977);
    - IR poles of the DIS sum: KLN (Kinoshita 1962; Lee–Nauenberg 1964);
    - PDF operator renormalization: Collins–Soper 1982.
  - These results are not formalized and cannot discharge the hypothesis in Lean.
  - A hypothesis "renormalizable at all orders" would cover only off-shell Green functions. Bridging
    it to `FiniteFor` needs the KLN sum over cuts and the PDF operator results, and it must not
    quantify over every H3 target (B10).
  - For [P5.V], `FiniteFor T 2` is to be proved for the witness by direct one-loop calculation.
