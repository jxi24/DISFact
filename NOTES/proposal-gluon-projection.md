# HO4 · Field-strength projection for a gluon pair

Decision for [#351](https://github.com/jxi24/DISFact/issues/351), approved by the project lead on 2026-12-28. This addresses B-3 of the [review](review-2026-12-28-beyond-one-loop.md). It updates Q-I5 and leaves D1, the hard kernel and all Lean definitions unchanged.

## D2 old → new

Replace only the D2 entry in [the gluon-channel plan](plan-gluon-channel.md). Retain the nested rule B137 (A).

**Old**

> **D2. Approximator** (changes Q-I5; nested rule as B137 (A)): `T_T: H_{μν}(k)M^{μν}(k) → + Σ_{i,j∈{1,2}} H_{ij}(k̂) M^{ij}(k̂⁺, k⁻, k_T)`. No `1/(d−2)`: it comes out of the phase-space integral.

**Approved**

> **D2. Approximator** (changes Q-I5, nested rule per B137 (A)). For a gluon pair with common momentum k and K = k⁺ = ξP⁺ > 0 use
> `T_T[H_{μν}(k) M^{μν}(k)] = + Σ_{i,j∈{1,2}} H_{ij}(k̂) M̃^{ij}(K,k⁻,k_T)`,
> where `M̃^{ij} = M^{ij} − (k^i M^{+j} + k^j M^{i+})/K + k^i k^j M^{++}/K²`.
> Use the physical transverse momentum on the target side even when the hard momentum k̂ is collinear. The phase-space integral supplies the polarization average. Insert no additional `1/(d−2)`.

In implementation step 3 of the same plan, use K times the transverse trace of M̃ for the general tree-level operator integrand. Under D1 both plus slots vanish and the existing expression follows. For a Hermitian density the vanishing of the plus row implies the vanishing of the plus column. For a general ordered tensor check both. Do not change the k = 2 D1 regression.

## Derivation and normalization

Take the contravariant target tensor with propagators included as proposed in D4. For a vector A define Eᵢ(A) = Aⁱ − kⁱ A⁺/K. Then Eᵢ(k) = 0. The projected pair Eᵢ ⊗ Eⱼ annihilates a pure momentum in either slot. The two transverse metric signs multiply to +1. Keep i and j separate until contraction with the hard tensor.

For the [single endpoint B144](design-gluon-pdf.md), the left and conjugate right field strengths give −i(K Aⁱ − qⁱ A⁺) and +i(K Bʲ − q′ʲ B⁺). Their product divided by K gives K Eᵢ(A) Eⱼ(B) when q = q′ = k. Thus the PDF trace has one power of K, whereas the approximator has none. With Wilson emissions preserve the **measured** K and the two distinct absorbed transverse momenta. The common-momentum identity alone does not establish the multi-emission Ward identity. No extra contact graphs enter this proposal.

## Quark test

Run `python3 -I scripts/gluon_projection_check.py` with NumPy. The script compares the analytic trace against explicit Dirac matrices contracted with the six terms in `gluon_pdf_lean_defs.gluonOpTerms`. The common coupling, spin average and color factor are stripped on both sides. Both gluon propagator denominators remain.

Let p be an on-shell massless quark with p_T = 0, r = p − k the on-shell spectator, and z = K/p⁺ in (0,1). With g⁺⁻ = 1 the spin trace is
`M^{μν} = 4(r^μ p^ν + p^μ r^ν − g^{μν} p·r)/(k²)²`.
Here p·r = |k_T|²/[2(1−z)], M⁺ⁱ = −4p⁺kⁱ/(k²)², and M⁺⁺ = 8(1−z)(p⁺)²/(k²)². Substitution yields
`tr M̃ / tr M_T = 1 + 2(1−z)/z² = [1 + (1−z)²]/z²`.
The difference survives a longitudinal boost. At z = 0.625 and k_T = (0.6,0.3) the ratio is 2.92 at Q = 10, 100 and 10000 with P⁺ = Q and p⁺ = 0.8 Q.

Nine points gave a maximum relative operator discrepancy below 10⁻¹⁴. The script also checks off-diagonal entries, pure-gauge shifts and the D1 reduction. This four-dimensional test precedes phase-space integration. It does not settle B-4, prove a graph sum, or test evanescent components.
