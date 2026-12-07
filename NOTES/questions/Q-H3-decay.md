<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
- **Q-H3-decay — condition 4 of H3, the decay variable. DECIDED (lead 2026-12-03): option (b);
  REVISIT.** The old bound `|amp| ≤ C ∏ⱼ (1 + (|kⱼ⁻| P⁺ + |kⱼ_T|²)/m²)^{−N}` forces every PDF of an
  H3 target to stay bounded as `ξ → 0` and suppresses on-shell wee partons
  (`k⁻ = k_T²/(2k⁺)` large). It is replaced by decay in the leg virtuality and `k_T`, with an
  integrable growth at small `k⁺`: one `η ∈ (0, 1]` per target, and for every `N` a `C` with
  `∏ⱼ |kⱼ⁺/P⁺|^{1−η} |amp| ≤ C ∏ⱼ (1 + (|kⱼ²| + |kⱼ_T|²)/m²)^{−N}`. The `|k⁺|^{1−η}` factor
  multiplies the left side, so nothing is forced at `k⁺ = 0`. Consequence for the Hölder clause
  (B19): its interior [H3.d3] now also keeps each leg at `|kⱼ⁺| ≥ δP⁺`, since the amplitude may
  be singular at `kⱼ⁺ = 0` (smoothness may fail at the boundaries: lead, 2026-12-03). `gaussTarget`
  satisfies the new form with `η = 1` ([H3.1.c8]–[H3.1.c10]). REVISIT: each leg's `k⁻` integral
  now gives a `1/|k⁺|`, so the multi-leg (K-gluon) analysis must control `k⁺ → 0`; this sits with
  the B15 REVISIT item on the eikonal pole at `k₂⁺ = 0`. Question for Soper (Q11). (H3, H4, H5)
