# Agent D report: graphs, regions, RG.17, design of the one-loop graph values

Branch `agent-d-graphs`. Lean files touched: `DISFact/Graphs/Graph.lean`,
`DISFact/Graphs/CutGraph.lean`, `DISFact/Graphs/WilsonLine.lean`, `DISFact/Regions/Region.lean`,
new `DISFact/Regions/Examples.lean` (imported from `DISFact.lean`). `PROGRESS.md` and the other
`NOTES/*.md` were not edited. New declarations use sub-IDs (`G.7a`, `G.16a–d`, `G.22a–h`,
`G.42a–c`, `G.43*`, `G.44*`, `G.45*`, `RG.ex*`), so they do not collide with existing IDs.

## 1. PhysLean (now `leanprover-community/physlib`)

The repository `HEPLean/PhysLean` redirects to `leanprover-community/physlib` (Apache-2.0, active:
last push 2026-12-02). Its `lean-toolchain` is `v4.36.0`, and its manifest pins Mathlib
`v4.36.0` at **the same commit as ours** (`fc4f59e5…`). A dependency would be technically
painless. Contents relevant to us:

| Need | What physlib has | Reusable? |
|---|---|---|
| Feynman diagrams / graphs | `Physlib/QFT/PerturbationTheory/FeynmanDiagrams/Basic.lean` is a 30-line stub ("work in progress, contact JTS"). Wick contractions are well developed (`WickContraction/*`, Wick's theorem for field-operator algebras), but they work on operator strings, not on graphs with cuts, counterterms, target blobs or Wilson lines. | No. Our half-edge `FGraph`/`CutGraph` is still needed. |
| Minkowski space / Lorentz group | `Relativity/MinkowskiMatrix.lean` (`η = diag(1,−1,…)` on `Fin 1 ⊕ Fin d`, so (+,−,−,−) as in our Q1), `LorentzGroup/*` (boosts, proper/orthochronous, restricted), tensor-index library (`Tensors/RealTensor/Vector/MinkowskiProduct`). | Not worth it. Our `Mink`/`LC` are a few lines and use light-cone coordinates directly. Lorentz covariance is not used in the proof (H3 dropped boost covariance, Q11). |
| Gamma matrices | `Relativity/Fermions/Dirac/GammaMatrices.lean`, `Relativity/CliffordAlgebra.lean`: explicit 4×4 matrices (Dirac representation), anticommutator, γ5, chiral projectors, Clifford-algebra isomorphism. **4 dimensions only.** | No for the proof: we need d-dimensional trace rules (Q2, axiomatized `DiracTraceRules`). It could serve as a **model** showing that `DiracTraceRules` is consistent at d = 4 (a non-vacuity check), but one 4×4 instance is easy to write without the dependency. |
| SU(3) generators | `Mathematics/Groups/SpecialUnitary/LieAlgebra/GellMann/*`: generalized Gell-Mann basis of su(n), orthogonality `tr(λ_a λ_b)`, structure constants (`gellMannStructureConst`, `lie_gellMannMatrices`). Also `PhyslibAlpha/.../GlobalGaugeGroup/SU/GellMann.lean`. | Possibly later, for proving `C_F = 4/3`, `C_A = 3` from explicit generators. Today `Color.lean` defines the Casimirs as numbers, so nothing needs it. |
| Light-cone coordinates | None. `PhyslibAlpha/Relativity/Causality/LightCone.lean` is about causal futures/pasts of sets, not about `v^± = (v⁰ ± v³)/√2`. | No. |

**Recommendation: do not depend on physlib now.** Only the Gell-Mann basis might pay off
(Casimir identities), and it would pull a 1700-file library into every build to save one small
file. If wanted later, vendor the few needed lemmas, or add the dependency only once color
algebra becomes a bottleneck. The Mathlib pin matches today, but physlib moves fast, so a
dependency would also tie our Mathlib upgrades to theirs.

## 2. Graph and region lemmas: status

| ID | Lean name | Status |
|---|---|---|
| G.23 | `finite_disGraphs` | **proved** |
| G.24 | `finite_pdfGraphs` | **proved** |
| G.41 | `dot_wilsonDir` | **proved** |
| RG.9 | `Region.le_iff` | **proved** (`Iff.rfl`) |
| G.7a, G.16a–d, G.22a–h | bounds and encodings used by G.23/G.24 | proved |
| G.43, G.43a–f | handbag graph: `IsDIS`, order 0, 1 loop, `∈ disGraphs nf 0`; flipped copy also in `disGraphs` | proved |
| G.44, G.44a–d | one-loop real-emission graph: `IsDIS`, order 1, 2 loops, `∈ disGraphs nf 1` | proved |
| G.45, G.45a | cat's-ears graph `∈ disGraphs nf 0` | proved |
| RG.ex1–ex4 | region computations, RG.17 counterexamples | proved |
| RG.17 | `regions_oneLoop` (in `Subtraction/Remainder.lean`) | **still `sorry`: the statement is false** (§3); not edited |

`#print axioms` for `regions_oneLoop_counterexamples` and `realEmission_not_topMin`: only
`propext`, `Classical.choice`, `Quot.sound`.

Proof of finiteness (G.23/G.24). In a well-formed graph, every non-target vertex has at most 4
half-edges (signature). The target's half-edges are paired injectively with non-target ones,
because there are no target self-loops. So `nH ≤ 8·nV`. Every vertex except the target, the
currents (DIS) or the operator vertices (PDF) carries `g_s^{≥1}` (counterterms carry `≥ 2`
because `ct_pos`), so `nV ≤ 3 + gPower ≤ 2n + 4`. Each vertex's counterterm order is at most
`gPower`. Then the cut graph injects (`CutGraph.encode`) into a finite set of
`Σ (nV, nH), data` tuples.

### Non-vacuity checks

* **The tree-level handbag is in `disGraphs nf 0`** (`handbag_mem_disGraphs`). It has exactly
  one region, `A = {target}` (`handbag_region_unique`).
* **The one-loop real-emission graph (ISR gluon, cut) is in `disGraphs nf 1`**
  (`realEmission_mem_disGraphs`).
* So `IsDIS`, `WellFormed`, `order` and `disGraphs` are not vacuous at orders 0 and 1. `loops`
  counts the target-leg momentum as a loop (handbag: 1, real emission: 2). That is consistent
  with `LoopMomenta` including the target-leg integrations.

### Definition problems found (proposals only; no approved definition changed)

**D1. Double counting from the target's side.** `CutGraph.side` assigns a side to the target
vertex too. The blueprint says it is irrelevant, but it is free data, so every DIS/PDF cut graph
appears **twice** in `disGraphs`/`pdfGraphs` (`handbagFlip_mem_disGraphs`: the handbag with
`side target = false` is a different member). Fix, either:
(a) add `target_side : ∀ v, Γ.g.kind v = .target → Γ.side v = true` to `IsDIS`/`IsPDF`
(preferred); or (b) include a factor `1/2` in `disGraphValue`/`pdfGraphValue`/`disIntegrand`.
Note that the ratio DIS/PDF is unaffected (both double count), so factorization would still
"work". But `F` itself would be twice the physical value, and the textbook one-loop check (step 6)
would fail.

**D2. Labelled graphs: symmetry factors.** Graphs are `Fin`-labelled, so each isomorphism class
of a cut graph with `nV` vertices and `nH` half-edges appears `nV!·nH!/|Aut|` times. The graph
value should therefore be `(1/(nV!·nH!)) ×` (the Feynman-rule value without symmetry factor).
Summed over labellings, this gives exactly `value/|Aut|`, the standard symmetry factor
(half-edge automorphisms). This should be written into the docstring of `disGraphValue`
(currently "symmetry factors are part of the graph's value"). It is a pure normalization
decision, so: question for the lead (Q-D2 below).

**D3. `IsRegion` admits regions with a cut line from `A` on one side to `H` on the other.**
Example: in the real-emission graph, `A = {T, a}` (`a` = the left quark–gluon vertex) is a
region (`realEmission_isRegion_left`). There the cut gluon `a–b` runs from `A` (left) into `H`
(right), and the quark `b → w` inside `H` is forced to be collinear by momentum conservation
(it carries the sum of two collinear momenta). So no pinch surface corresponds to it: the region
is topological only. Its `C_R` term is still built and must be controlled by H5. That makes H5
harder to satisfy (or false), for no physical reason. Proposed extra clause:

```
attach_same_side : ∀ s, ∀ h ∈ Γ.attachments A s,
  Γ.g.kind (Γ.g.vtx h) ≠ .target → Γ.side (Γ.g.vtx h) = s
```

That is, an `A`–`H` line not leaving the target blob does not cross the cut. With it, the
real-emission graph has exactly the regions `{T}` and `{T,a,b}`, and so does the gluon-initiated
box. Whether this is the right physics in general (Collins's cut-graph leading regions: does
every collinear final-state line belong to `A`?) is a question for the lead/Soper (Q-D3).

**D4. Graphs with no region.** `catEars` (both legs of each current vertex run into the target
blob) is an order-0 DIS graph with **no** region (`catEars_isEmpty_region`). That is physically
right: it is a higher-twist four-quark contribution. But all statements that assume a region
exists must allow `Region Γ` to be empty. For such graphs the remainder is `Γ` itself, and
H4/H5 must make `∫ Γ` power suppressed. Check: in that case `accuracyWeight` is `(λ/Q)^a` (no
non-minimal region) and H5 has nothing to say. So the remainder bound for these graphs must
come from H4's `envelope_bound` together with `|Γ| ≤ C (λ/Q)^a E`, which **no clause of H5
provides when there is no region**. So P3 is not derivable for region-less graphs. H5
`collinear` should get a clause for graphs with no region (`|Γ| ≤ C (λ/Q)^a E`), or H4 should
say directly that region-less graphs are power suppressed (Q-D4).

**D5. Spurious cuts.** `IsDIS` allows cuts where a component of one side is attached to the rest
only by cut lines (for example, a left-side gluon loop joined to the right side by two cut
gluons). Such terms vanish (positive-energy δ⁺'s with nothing to supply the energy), so this is
harmless but inflates the graph sets and region lists. No change proposed.

## 3. RG.17 `regions_oneLoop`: FALSE as stated

Statement: for `Γ ∈ disGraphs th.nf n` with `n ≤ 1`, `∃ top, IsTop top ∧ ∀ R ≠ top, IsMin R`.
Formal counterexamples are in `DISFact/Regions/Examples.lean`, collected in
`regions_oneLoop_counterexamples (th) (f : Fin th.nf)`. RG.17 fails for every theory with at least
one quark flavor:

1. **Order 0, no region**: `catEars f`. `Region` is empty, so there is no `top`.
2. **Order 1, three-element chain**: `realEmission f` has the regions `{T} > {T,a} > {T,a,b}`
   (`realEmission_isRegion_hard/left/coll`). `{T,a}` is neither top nor minimal
   (`realEmission_not_topMin`). Symmetrically `{T,b}` is also a region, so the poset is a
   diamond `{T,a,b} < {T,a}, {T,b} < {T}`. This one is caused by D3.
3. **Order 1, genuine diamond (not cured by D3)** (argued by hand, not formalized): target with
   four legs `q, g` on the left and `g, q̄` on the right. Left: `T –q→ a`, `T –g→ a`, `a –q→ v`.
   Right: `w –q→ b`, `T –g→ b`, `b –q→ T`. Cut quark `v–w`. `gPower = 2` (vertices `a`, `b`), order 1.
   The regions `{T}`, `{T,a}`, `{T,b}`, `{T,a,b}` all satisfy `IsRegion`, also with the D3 clause:
   on each side one quark plus one (`A⁺`) gluon attaches to `H`, and no `A`–`H` line crosses the cut.
   Physically these are genuine: the K-gluon attaches to `H` on either side independently. So
   the one-loop region poset is **not** "top + minimal" whenever the target has extra gluon legs
   on both sides.
4. Graphs where it does hold: the handbag (one region), the virtual vertex correction (regions
   `{T}`, `{T,a}`: `{T,b}` is disconnected, and for `{T,a,b}` `H = {v,w}` is disconnected), self
   energies on the incoming line, and the gluon-initiated box once D3 is imposed (`{T}`, `{T,a,b}`).
   A 3-leg target `(q, q̄, g)` with a single K gluon gives odd `gPower`, so it is excluded (§5).

Consequences for the P3 plan in `Subtraction/Remainder.lean`, and proposed fixes:
* "Empty, or top + all others minimal" is not enough either: case 3 has chains of length 3 even
  with D3. So the P3 proof cannot rest on this poset shape. It must use H5 for general posets
  (the nested `regionBefore` form, which P2.2 already provides). Then H5's single-scale
  `regionScale` (Q13) is the real limitation: case 3 has two collinear loop lines and needs a
  multi-scale version.
* Short term (one-loop milestone): restrict the one-loop H4/H5/P3 to graphs whose **target has
  exactly two legs** (one parton on each side), and add the D3 clause. For those I expect RG.17 to
  hold for nonempty posets: `A ∋ T` and `A ⊆ {T} ∪ (vertices adjacent to T on the parton line)`
  at order 1. I have not proved this, and it would need a structural enumeration of order-1
  graphs.
  The 3- and 4-leg target graphs (K gluons) at one loop are exactly what the Ward identity (P1)
  is for, so they cannot simply be dropped from the full theorem. They do belong in the
  "abelian-type one-loop Ward identity" milestone (B5 decision).

Questions for the lead: Q-D3, Q-D4, and Q-RG17 below.

## 4. Design: one-loop `disIntegrand`, `disGraphValue`, `pdfGraphValue` (write-up only)

### 4.0 A blocking type issue: cut lines are δ-functions

Every cut propagator carries `2π δ⁺(k²)` (Q4). Even the handbag integrand is
`δ⁺((k+q)²) × (smooth)` on its 1-loop space `Mink`. A function
`Integrand Γ = LoopMomenta Γ → ℂ` integrated against Lebesgue `volume` (as in H4/H5:
`∫ ℓ, …`, `Integrable`, `∀ᵐ ℓ`) **cannot represent a cut-graph integrand**. Options:

* (A, recommended) Keep `Integrand Γ := LoopMomenta Γ → ℂ` but change [G.31] `LoopMomenta Γ` to
  a parametrization of the δ-support. Choose a momentum routing in which every cut line's momentum
  is an independent loop variable. Each cut line is then an on-shell 3-vector `(p⁺ > 0, p_T)`
  (with `p⁻ = p_T²/2p⁺`). Every other loop momentum stays a 4-vector, and the Jacobian
  `1/(2p⁺(2π)^3)` goes into the integrand. This needs the cut lines to be independent in the
  cycle space: true when every cut line lies on a cycle through `T` that crosses the cut once.
  Otherwise the graph is a D5-type zero and its integrand can be defined as 0.
* (B) Keep `LoopMomenta` and attach a measure `cutMeasure Γ` (product of `δ⁺` measures,
  `Measure.map` of the on-shell parametrization). Then replace `volume` by `cutMeasure Γ` in
  H4/H5. That changes approved hypothesis statements.
* (C) A nascent-δ regulator `δ_η` with a limit. That needs another limit everywhere, so it is not
  recommended.

Both (A) and (B) change an approved definition/hypothesis, so this is **for the lead** (Q-D1).

### 4.1 Momentum routing (needed by all three values)

`MomentumRouting Γ`: for each half-edge `h`, a momentum `ℓ ↦ κ_h(ℓ) + c_h q` that is linear in the
loop momenta with integer coefficients, with `κ_{pair h} = −κ_h` (momentum flows out of the
vertex) and conservation at every vertex: the sum of the outgoing momenta is `+q` at the left
current, `−q` at the right current, and `0` elsewhere, **including the target**. The target is
forward, `P` in and out. The map `ℓ ↦ (κ_h ℓ)_h` is a bijection onto the conserved flows
(unimodular). Existence: the cycle space of a connected graph is free of rank `E − V + 1 = loops`.
That is a finite combinatorial lemma; it is not in Mathlib for multigraphs, so it must be proved
by spanning-tree induction. Define the value with `Classical.choose`, and prove routing
independence by a unimodular change of variables (`MeasurePreserving` of an integer linear map
with determinant ±1). For option (A), also require that the cut lines' momenta are coordinates.

### 4.2 `disIntegrand th ct T Γ i x Q μ` (4-dimensional, one loop)

With routing `κ`, at loop point `ℓ`:

`(1/(nV!·nH!)) · (1/2 if D1 is not fixed) · P_i^{μν}(P, q) ·`
`  Σ_{spins, colors, Lorentz indices} [T.amp legs (κ on target half-edges) spins colors] ·`
`  ∏_{vertices ≠ T} (vertex factor; right of the cut: complex conjugate) ·`
`  ∏_{uncut propagators} (propagator, +i0 handled as below) ·`
`  ∏_{cut lines} (numerator: p̸ or −g^{μν}, ghost: 1) · (Jacobian of option (A)) ·`
`  (−1)^{#closed fermion loops} · counterterm values (ct k 0)`

* Vertex factors and propagators: Q4 (FeynRules SM, massless). Gluon propagator in Feynman gauge
  `−i g^{μν}/(k²+i0)`, general ξ per Q5. Ghost loops: sign −1. Photon vertex `+i e Q_f γ^μ`, with
  `e Q_f` stripped into the overall `e_f²`: `th.charge f`.
* The Dirac and color structure is an explicit finite sum over index assignments: Dirac indices
  `Fin 4`, color `Fin 3`/`Fin 8` as in Q17, Lorentz `Fin 4`. Use explicit 4×4 γ matrices (a model
  of `DiracTraceRules` at d = 4) and explicit Gell-Mann matrices. This keeps the 4-d integrand a
  computable sum. Use the trace axioms only in d dims.
* `+i0`: uncut propagators are evaluated at real `k² ≠ 0`, the value being `1/(k²)` off a null set.
  The `i0` matters only as a distribution (poles on the real axis). At one loop in DIS the
  relevant uncut lines are spacelike or off-shell in the regions, and principal values can be
  avoided only after integrating `k⁻`. **Recommendation**: integrate the minus components of the
  QCD loop analytically (by residues) before forming the 4-d integrand, i.e. define the integrand
  on `(k⁺, k_T)` per loop. This is the standard Collins treatment (light-front variables), and it
  also turns H4/H5's `λ = √(|k⁻|P⁺ + k_T²)` into a function of the remaining variables. This is a
  design choice the lead must approve (it changes [G.31] further).
* UV counterterms at one loop: integrand-level subtraction of the large-momentum asymptote
  (Collins §9.5), as the [G.35] docstring says. Implement it as `ct`-valued vertices in which
  `ct k 0` multiplies the asymptotic-subtraction integrand. Its relation to MS-bar is a finite,
  target-independent renormalization.

### 4.3 `disGraphValue th D ct T Γ i x Q μ ε` (d = 4 − 2ε)

* Same algebra, but the QCD loop integrations become d-dimensional: the light-cone components
  `ℓ⁺, ℓ⁻` stay Lebesgue (blueprint step 5), and the transverse part goes through `DimReg`.
* **d-dimensional extension of the integrand.** After the Dirac/color traces (with the d-dim trace
  rules, Q2), the projected integrand is a polynomial in `d` with coefficients that are scalar
  functions of the invariants. Write it as `Σ_k d^k f_k`. The `f_k` depend on the transverse loop
  momentum `ℓ_T ∈ ℝ^{d−2}` only through `ℓ_T·p_T` for external transverse momenta `p_T`, and
  through `ℓ_T²`. In the DIS frame (Q9: `q_T = 0`, `P_T = 0`) the only external transverse
  momenta are the target-leg `k_T`'s:
  - for the approximated terms (`T_R` sets `k_T → 0`, Q13): `r = 0`, and the integrand depends on
    `|ℓ_T|` only, so `D.integral (2 − 2ε) 0 f_k`. This is the tadpole/bubble class, which is not
    affected by B3;
  - for unapproximated graphs: `r = 2` with `v ∈ ℝ²` the physical transverse plane and `ρ` the
    radial `(−2ε)`-dim complement, `D.integral (2 − 2ε) 2 f_k`. This is exactly the case B3 says
    is broken (`r ≥ 1`). So **`disGraphValue` for unapproximated one-loop graphs depends on the B3
    redesign.** If the 4-d mixed formulation (B1 decision) is kept, unapproximated graphs are only
    ever integrated in 4 dims, and `r = 0` suffices for the dim-reg region terms.
* The target-leg momenta are **not** dim-regulated: `T.amp` is 4-dimensional (Q17). So the value
  is `∫ d⁴k (target legs) T.amp(k) × [inner dim-reg QCD loop integral]`. Integrate the outer
  integral with Lebesgue, and pass the inner one as a `DRIntegrand` with the target momenta as
  parameters.
* Cut lines: `δ⁺(ℓ²)` in d dims. With option (A), the on-shell transverse integral
  `d^{d−2}ℓ_T/(2ℓ⁺)` goes through `DimReg` like the rest.
* Order and coupling: multiply by `S_ε^{-n}μ^{2nε}`-type factors per Q3/Q8 (`g₀ = μ^ε S_ε^{−1/2}
  Z_g g`), and divide by `a_s^n` (Q3: `a_s = α_s/4π`). The `ct` vertices carry their `S_ε^j` pole
  coefficients.
* The real one-loop collinear divergence is regulated by the target's `k_T` decay (H3), not by dim
  reg. For partonic targets ([G.37]) it is regulated by dim reg (on-shell massless partons).

### 4.4 `pdfGraphValue th D ct T a Γ ξ μ ε`

* The operator vertices fix the plus momentum through the parton line: `δ(k⁺ − ξP⁺)` from
  `∫ dw⁻/(2π) e^{−iξP⁺w⁻}` (Q7 normalization; quark `γ⁺/2` trace; gluon `1/(ξP⁺) Σ_j G^{+j}G^{+j}`,
  where `G^{+j}` contributes `k⁺ g^{jν} − k^j n^ν` factors).
* Eikonal line: vertex `+i g T^a n^μ` (left), propagator `i/(n·p + i0) = i/(p⁺ + i0)`
  ([G.39–G.41], `dot_wilsonDir` now proved). Right side: complex conjugates. At one loop (real
  emission with `ℓ⁺ = (1−ξ)P⁺`) the `i0` matters only at `ξ = 1`. For a generic target the PDF is
  a function of `ξ` (smooth in `ξ < 1`), so `pdfGraphValue` as a pointwise `ℂ` is fine, and the
  `ξ → 1` endpoint is integrable by H3 decay. Define the eikonal denominator as the limit
  `δ → 0⁺` of `eikonalDenom` **after** the `ℓ` integration (value = `limUnder (𝓝[>] 0)`).
* Virtual Wilson-line graphs (eikonal self-energy and vertex graphs) with a generic target are
  not scaleless (the target sets `k_T`), so they are kept. For partonic targets they are
  scaleless and vanish (P0c).
* **Partonic values ([G.37], [G.38]) cannot be `ℂ`-valued pointwise in `z`.** The tree-level
  partonic PDF is `δ(1 − z)` (Q7), and one-loop terms have `[1/(1−z)]₊`. They must be `CoeffFn`
  (Q15: `c δ(1−z) + [g]₊ + h`) at fixed ε, or a distribution acting on test functions. Today
  `partonicPDFValue … (z μ : ℝ) (ε : ℂ) : ℂ` is unused, so this can be fixed before it is used
  (Q-D5).

## 5. Order bookkeeping (`FGraph.order = gPower / 2`)

* `WellFormed.even` requires `gPower` even, so the floor never acts: `order = gPower/2` exactly.
  DIS and PDF graphs use the same rule, and counterterms carry `g^{2j}` (or `2j+1` for vertex
  counterterms, matching their tree vertex), so the counting agrees between DIS and PDF graphs.
* **Odd sector dropped.** A target with an odd number of extra gluon legs (e.g. `q, q̄, g`) is
  coupled to the rest with an odd power of `g` outside `T` (one K gluon costs `g` at a `qqg`
  vertex in DIS, or at an `eikonalG` vertex in the PDF). Such graphs are excluded from **both**
  `disGraphs` and `pdfGraphs` by `even`. The Ward identity maps DIS K-gluon attachments
  (`g` each) to eikonal vertices (`g` each) and `C` has even powers, so the odd and even sectors
  factorize separately. Excluding the odd sector on both sides is therefore **consistent**, and
  no floor mismatch arises between DIS and PDF graphs at one loop.
* But it is **incomplete physics**: for a real hadron the target's internal coupling makes the
  odd sector part of the same order. The first Wilson-line term (`O(g)`: one eikonal gluon
  attached to the target) is exactly the leading K-gluon contribution, and it never appears.
  Since T is generic and the theorem is per graph sector, the theorem is still true and
  non-vacuous for the even sector. It just says nothing about the gauge-link at odd order, and the
  milestone "Ward identity at one loop" is tested only by the 4-leg even graphs (case 3 of §3).
  Proposal: index orders by `gPower` (half-integer `α_s` powers, `a_s^{k/2}`) and drop `even`, or
  state the theorem separately for `gPower = 2n` and `gPower = 2n+1` (Q-D6).

## 6. Questions for the project lead

* **Q-D1 (blocking for [G.35], H4/H5):** cut lines carry `δ⁺(k²)`. Change [G.31] `LoopMomenta` to
  on-shell parametrize the cut lines (option A, possibly also with loop minus-components integrated
  by residues), or put a `cutMeasure Γ` into H4/H5 (option B)?
* **Q-D2:** confirm the normalization `value = (1/(nV!·nH!)) ×` the unsymmetrized Feynman value for
  `Fin`-labelled graphs.
* **Q-D1b (D1):** add `target_side` to `IsDIS`/`IsPDF` (recommended), or a factor `1/2` in the
  values?
* **Q-D3 (D3):** add `attach_same_side` to `IsRegion`?
* **Q-D4 (D4):** graphs with no region (e.g. `catEars`): H5 has no clause bounding them. Add
  `|Γ| ≤ C (λ/Q)^a E` for region-less graphs?
* **Q-RG17:** RG.17 is false (formal counterexamples). Replace it, and P3's plan, by an argument
  over general posets with multi-scale H5, or restrict the one-loop milestone to 2-leg targets?
* **Q-D5:** make `partonicPDFValue`/`partonicDISValue` `CoeffFn`-valued (δ and plus distributions).
* **Q-D6:** the odd-`gPower` sector (odd number of extra target gluons) is excluded from DIS and
  PDF graphs. Is that acceptable for v1, or should orders be half-integer?
