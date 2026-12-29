# Target Slavnov–Taylor identities beyond one loop (#321)

Paper study for the lead. No change to H3, H5, Q-TLEG or the evaluator.
The calculations below separate a hard Ward cancellation from a possible
identity on the target. The distinction affects what one should ask H3 to supply.

**Result.** In a minimal real-cut quark example at k = 3 a three-gluon vertex
produces a leading longitudinal endpoint. Dropping one conjugate ordering
leaves a nonzero number. The complete two-ordering contraction kills this
endpoint for *any* target tensor entering the specified quark projection.
The same cancellation works with a K gluon on each side at k = 4.
This rules out this family as evidence for a new target assumption.
The virtual, other cut and nonuniform collinear limits remain open.
In particular this is neither a general absence result nor a counterexample
to the higher-order theorem.

## 1. A real cut with a non-Abelian attachment

Take massless quarks in Feynman gauge. Draw a cut through one quark r and
one gluon ℓ. On the left a quark p from T absorbs the photon q and emits a
gluon h, in either order. A three-gluon vertex joins h to a target gluon k
and the cut gluon ℓ. On the right an incoming quark P absorbs q and emits ℓ
in either order. Here k in momentum equations is a four-vector. In order
labels k counts powers of the coupling outside T.

The left vertices cost two powers (qqg and ggg), the right one power (qqg).
This is minimal for an incoming K gluon feeding a cubic vertex that also
supplies a real gluon radiated by a quark on the other side. The two photon
vertices cost zero. At k = 4 put the analogous one-K tree on the right too.
This argument concerns these topologies only.

The cut graphs obey the Q-TLEG exit test. On the active quark path, every
connected interval of internal qqg vertices has two quark exits unless it
touches T. An interval reaching T on the incoming line is bounded by a
current on the other end and has a gluon exit. Including adjacent cubic
vertices can close that gluon exit only by reaching another quark vertex
with its own exit to a current. A cubic vertex alone has two non-target
exits. This reasoning includes sets spanning the cut. The excluded left
orderings where p and k first merge through a qqg vertex would instead
have only one exit. They belong inside T. For the kept trees with A = {T}
each side reaches its current, the cut connects the two sides and the
quark attachments are uncut. The gluon and quark paths around the cut
protect the emitted-line part from the isolated-leg exclusion.

### Algebra [paper]

Let P = p + k, k = zP, 0 < z < 1, h = ℓ − k, r = P + q − ℓ.
P, p, k, ℓ and r are lightlike with positive energies. q² = −Q².
Work away from every internal pole. Write S(v) = slash(v)/v², V for
the photon matrix, and suppress the external spinors. Define

    J_s^μ = γ^μ S(P+q) V                 J_u^μ = V S(P−ℓ) γ^μ
    J'_s^μ = γ^μ S(p+q) V                J_h = J'_s + J_u
    J = J_s + J_u

The two propagators in the u channels agree since p − h = P − ℓ.
Between the indicated spinors, ℓ·J = 0 and h·J_h = 0 by the free Dirac
equations. Let a and b be the incoming and final gluon color generators,
respectively, and write d = ba − ab. Strip the common factor −g_s for
inserting the contracted K gluon and the common photon and emission
factors. Restore the K projector denominator equally on every term.

The four allowed quark-line insertions of slash(k), ordered from the
incoming quark, give the following reduced terms by telescoping. Here
γ labels the photon and B the emitted gluon.

| Order | Contribution |
|---|---|
| γ K B | ba (J'_s − J_s) |
| γ B K | −ab J'_s |
| B γ K | −ab V S(p−ℓ) γ^μ |
| B K γ | ab (V S(p−ℓ) γ^μ − J_u) |

Their sum is d J'_s − ba J_s − ab J_u. For the cubic graph take the
three tensor slots (k, −ℓ, h) incoming and metric (+,−,−,−). Direct
contraction with k gives

    C^{μν} = h² g^{μν} − h^μ h^ν + ℓ^μ ℓ^ν .

The cubic contribution is −d C^{μν} J_{h,ν} / h². With Q4 the extra
quark vertex times propagator supplies −g_s. Changing the outgoing
momenta in [N.L.VVV1] to these incoming slots reverses the cubic tensor.
Together with the gluon propagator and division by −g_s this gives
+i f^{abc} t^c = −d. Take the complex conjugate on the right, including
the derivative-vertex rule of [B148](blockers/B148.md).

Using h·J_h = 0, the sum of the six graphs on the left becomes

    W^μ + L^μ = −ba J^μ − d ℓ^μ (ℓ·J_h) / h² .

W has the incoming Wilson generator on the right of the outgoing color
matrix. L is longitudinal in the **cut** momentum. At fixed angles and
fractions both J and L scale as Q⁻¹ before the external spinors.
The extra numerator ℓ^μ ℓ^ν offsets the hard denominator. With spin sums
the interference is of order Q⁰ in the reduced normalization. Any common
K projector factor affects W and L together. This comparison makes no
claim about integration over collinear endpoints or the Q scaling of T.

With Q6's −g polarization sum, L contracts to zero with the full right J.
For k = 4 the same identity kills both mixed terms and ℓ² = 0 kills L L*.
These identities hold before color summation. A single real cut gluon
with a quark on either side requires no cut ghost pair in this test.

### Reproduction [numerical]

Run `python3 -I scripts/target_st_check.py` with NumPy. The script contracts
the full cubic tensor and all four insertions independently of the predicted
endpoint. P/Q = (1,0,0,1), q/Q = (0,0,0,−1), ℓ⁰ = Q/2, cos θ = 0.2,
z = 0.3 and V = γ¹. Choose generators 1 and 2 of SU(3) on the first
fundamental component and divide out (ba)₁₁ = −i/4, giving ba = 1, ab = −1.
The traces strip common colors including the ordinary right emission.
These are reduced spin traces with slash(P) and slash(r), without spin
averaging, target weights, phase-space factors or a claim about a color
singlet target. At k = 3 compare the contracted amplitude minus W with
the two right orderings. At k = 4 compare the square with the square of W.

| Q | Right s | Right u | Sum | k = 4 difference | Reversed cubic sign, k = 3 sum |
|---:|---:|---:|---:|---:|---:|
| 1 | −30 | 30 | −4.4e−16 | −7.1e−15 | 184 |
| 10 | −30 | 30 | −8.0e−15 | 2.5e−14 | 184 |
| 100 | −30 | 30 | 2.7e−15 | 1.4e−14 | 184 |
| 1000 | −30 | 30 | −5.3e−15 | 8.2e−14 | 184 |

The wrong-sign control breaks the identity. The script also checks 32
fraction, angle and transverse-polarization combinations at Q = 10.
An independent edge-list check enumerates every nonempty subset of QCD
vertices, including disconnected ones. All 12 order-three and 36 order-four
combinations have at least two non-target exits. Both forbidden controls
with K first fail Q-TLEG. This checks the topology without Lean.
The test has no regulated loop, target model, distributional endpoint
or comparison with a full sum of PDF graphs.

### Further controls and a virtual contraction [numerical]

The open-spin check keeps the complex matrix between the incoming
projectors. It varies the two color-word coefficients independently,
uses fractions 0.21 and 0.62 on opposite sides and varies the photon
components independently. All 128 comparisons have norm below 1e−12.
This test shares the cubic tensor and sign convention with the trace
test. The arbitrary color coefficients probe linearity in the two words.

For a partial virtual k = 3 test, let a and k enter from T and q from the
photon. Put A = a+k, p = a+q, r = p+k, b = ℓ+k and write [v] for slash(v).
With the same S and V as above, set

    M = S(p−ℓ) S(p) V + S(p−ℓ) V S(a−ℓ)
    M' = S(r−ℓ) S(p) V + S(r−ℓ) V S(A−ℓ)
    P(X) = γ^μ X γ_μ

Contracting the insertion between two propagators uses
S(v+k)[k]S(v) = S(v) − S(v+k). The three internal insertions telescope
to (C_F − C_A/2) P(M−M')/ℓ². The cubic tensor adds
(C_A/2) times ((b²−ℓ²)P(M) + R)/(ℓ² b²), where

    R = [ℓ] M [ℓ] − [b] M [b] = −[k] M [ℓ] − [b] M [k].

Thus, after the external insertions, the off-shell result is

    C_F ([r] S(p) P(M) − P(M') + P(S(r−ℓ))(S(p)−S(r)) V) / ℓ²
    + (C_A/2) (P(M')/ℓ² − P(M)/b² + R/(ℓ² b²)).

Here C_A/2 = 3/2. The script checks the fundamental color factors and
compares direct insertions with this formula at 64 random off-shell
points (maximum relative error 1.1e−15 or less). Reversing the cubic
sign gives a relative error of about 0.021 at the fixed control.
P(M')/ℓ² and P(M)/b² differ by a loop translation. We retain both.

With r on shell, omit the external insertion containing S(r) on both
sides before projecting with [r] and [A]. In 24 collinear cases the
remaining numerator agrees with the second expression for R. For k
parallel to null A the rightmost [k][A] vanishes, but the left term
need not. In particular, the trial replacement by −2 times the projected
Born matrix fails. At z = 0.3 with a fixed transverse offset in k the
real component along the Born matrix changes from −1.374 at Q = 1 to
−1.042 at Q = 1000, after stripping the denominator and C_A/2.
This is a fixed-routing numerator diagnostic. Neither the regulated
loop integration nor the cancellation with other cuts, ghost terms,
counterterms and PDF subtractions has been established.


## 2. What a target identity would have to mean [proposal]

Collins §11.3, (11.18) displays one BRST-exact combination. Equation
(11.20) tracks the mixing of invariant, BRST-exact and equation-of-motion
operators. Dropping the last two classes needs a physical matrix element.
The extension of the local classification to multilocal operators is
qualified on p. 410. Section 11.9, (11.23) amputates a full K propagator
on a complete time-ordered Green function. The following discussion and
Fig. 11.8 explicitly address the missing collinear-reducible graphs.
Equations (11.24)–(11.27) use parallel projected momenta. None gives
a homogeneous transverse condition on an arbitrary individual leg of
the cut, unamputated target in [Q-G29](questions/Q-G29.md).

### Candidate source equation

For a *completed* correlator G introduce a two-branch ordered product.
Place the anti-time-ordered right word first and the time-ordered left
word second. Keep the physical outer states BRST closed, the intermediate
sum complete with the gauge-fixed metric and its ghosts, and the insertion
between branches BRST invariant. Applying the **same** conserved charge to
the product then gives zero. A separate transformation of just one branch
can leave a charge at the cut. Equivalently one must keep the corresponding
intermediate-state variation until the two sides have been combined.

For clarity the following is a trial transcription in Q4 variables with a
left odd derivation s, D = ∂ − i g A and [tᵃ,tᵇ] = i fᵃᵇᶜ tᶜ. This choice
puts the odd parameter on the opposite side to Collins (3.6). Use

    s Aᵃ = ∂cᵃ + g fᵃᵇᶜ Aᵇ cᶜ         s cᵃ = −(g/2) fᵃᵇᶜ cᵇ cᶜ
    s ψ = i g cᵃ tᵃ ψ                 s ψ̄ = i g ψ̄ tᵃ cᵃ
    s c̄ᵃ = −∂·Aᵃ/ξ .

The last formula eliminates the auxiliary field, so nilpotence there is
modulo the ghost equation of motion. It cancels the variation of
−(∂·A)²/(2ξ) against that of Q-N3's −c̄ ∂·D c. For an ordered word X
of ghost number −1 the candidate identity is

    Σ_j (−1)^(number of odd fields before j) G[X with X_j replaced by s X_j] = 0.

This is an identity of renormalized composite insertions, with the contacts
of contour ordering retained. For example, with c̄ first one obtains
G[(∂·Aᵃ)Y] = −ξ G[c̄ᵃ sY]. For Y = Aᵇ it reproduces the relative sign
in (11.18) at ξ = 1. For Y = ψ̄(y) ψ(z) the two variations have opposite
graded signs at y and z. A trivial color rotation cancels for a singlet
at coincident points, whereas the separated product needs a gauge link.
When the antighost has to cross a fermion to reach the first slot, include
the graded sign. Reversal on the right conjugates the vertices (B148).
With Fourier kernel exp(+i k·x) the derivative gives −i k, and with its
conjugate +i k. Use the branch and leg orientation of the actual kernel.
Moving a derivative outside a time ordering requires its contact term.

| Word to vary | Divergence term | Companions before contact reductions |
|---|---|---|
| c̄ A | two gluons | two ghosts from ∂c and three fields from A c |
| c̄ ψ̄ ψ | three fields | four fields, c̄ c and the quark pair, with the ghost at either endpoint |
| c̄ A ψ̄ ψ | four fields | four from ∂c, five from A c or the two matter variations |
| c̄ c̄ c | three fields, either antighost varied | four from c c |

In general the linear terms preserve the count n, nonlinear terms give
n+1 elementary fields with a coincident pair. In momentum space this is
a split of one momentum integrated over the split variable, on the same
branch. To get fewer-leg objects one also needs contact or inverse-line
identities. For example the gauge equation relates the linear inverse
vector tensor acting on G[A Y] to current insertions (quark, ghost and
gluon pairs and three gluons) and a variation of Y. Differentiating one
A in Y produces a delta contact leaving n−2 fields. The branch signs
for this Schwinger–Dyson relation follow from the opposite action signs
on the contour. A BRST variation alone cannot discard that term.

The diagnostic in [B145](blockers/B145.md) is particularly useful.
The numerator k² M⁺⁺ − k⁺ k_ν M⁺ν contains **both** parts of the
linear inverse vector tensor. Even putting k_ν M⁺ν = 0 leaves k² M⁺⁺
off shell. A complete closure test needs the equation-of-motion and
composite-operator mixings as well. The gluon PDF check a2e concerns
the gluon channel at order two. It does not exhibit a quark-channel
failure at order three.

### Why G cannot simply be replaced by T.amp

* [Q-TLEG](questions/Q-TLEG.md) puts full leg propagators and their
  corrections in the blob and keeps ladder rungs in the graph sum.
  If G = B + R[B], with B the blob and R the reconstructed rung
  contribution, the ordered identity on G implies ST(B) = −ST(R[B]).
  This is bookkeeping for a linear variation on a family of correlators.
  Proving the reconstruction with the actual graph weights, contacts and
  subtraction convention is an additional obligation. Amputating just
  one bare line or adding its self-energy outside B double counts.
* [G.29f](../DISFact/Graphs/FeynmanRules.lean) assigns +1 to identical
  ghost legs on the same branch. Ordinary Grassmann correlators exchange
  them with −1. Imposing both on the same nonzero components is impossible
  over ℂ. The lead must choose an ordered auxiliary correlator and a sign
  dictionary, an explicit restriction, or a revised representation before
  using repeated ghost legs. The cut rule Q6 includes ghost cuts while
  [RG.5](../DISFact/Regions/Region.lean) excludes target ghosts from
  regions. One must specify where the auxiliary ghost graphs cancel.
* H3 bounds the elementary amplitude. It supplies neither the renormalized
  coincident products nor the convergence of their momentum convolutions.
  A distributional identity must say which smearings, branch traces,
  UV subtractions and contact terms it permits. A coincident insertion
  cannot automatically use per-leg support as a bound on a merged momentum.
* Counting only couplings outside B is delicate. A nonlinear variation
  contains an explicit g multiplying a different target word. If canceling
  it against an extra external vertex changes the external power, prove
  that the proposed identity is homogeneous in the project's grading, or
  obtain a lead decision on the expansion. A formal physical-state Ward
  identity at fixed coupling does not by itself prove each k coefficient.

## 3. Decision and next checks

| Option | Benefit | Remaining cost |
|---|---|---|
| Full BRST and equation-of-motion identities on a reconstructed family | Reusable beyond DIS | Needs composite insertions, sign dictionary, cut and rung reconstruction, grading and physical-state assumptions |
| Restricted target class | Can remove specific longitudinal components as in B145(A) | May exclude physical targets or kill the witness. Does not imply general identities |
| Explicit identities on grouped graphs | Smallest testable interface through k = 4 | Must enumerate the groups and justify their cancellations independently of the matching conclusion |

Recommendation for review: first group the hard attachments that have the
same external projected variables, stripped target word and common cut
measure. Keep the ghost and endpoint contributions until the sum closes.
Use the calculation in section 1 as a positive control. A condition on
remaining groups should state explicit residual kernels paired with the
target and should exclude the desired factorization formula itself.
Separate their derivation for physical targets from the analytic bound.

H5 currently sums cuts of one forward graph. Distinct attachment orderings
can change the forward graph. A bound obtained only after grouping them
requires common routings and measure, a justified regulator limit, a grouped
envelope in H4 and a grouped accuracy estimate in H5. The fixed-angle test
alone does not establish the need for changing either hypothesis. For P5.V
evaluate each proposed identity on the witness, including contact sources
and the elementary nonzero quark pair. Setting all ghost and extra-gluon
entries to zero can make a homogeneous equation trivial while a source
from a lower-point function remains. Keep the separate B135 charge and
endpoint requirements.

## 4. Dependencies for [#307](https://github.com/jxi24/DISFact/issues/307)

| Card | Proposed gate |
|---|---|
| A01 | Keep approval open. Decide which target family, grading and grouping are quantified before extending the theorem through k = 4. Keep the coefficient choice independent of T. |
| F03 | Prove the projected endpoint identity including both color orders, then the missing commutator terms for neighboring K gluons. Separate a closed hard Ward sum from identities needing target data. |
| F05 | Pair each residual cut momentum with the *whole* opposing emission current. Include ghost pairs at higher multiplicity. Check shifted plus-momentum support, common weights, endpoint distributions and legitimate changes of variables before integrating. |
| H03 | At k = 3 the one-K real family tests the real part of C¹ ⊗ f₁. Still include virtual, counterterm and collinear subtraction partners and C⁰ ⊗ f₃. No vanishing-by-oddness argument is available. |
| #56 / B5 | Iterating a strictly projected identity cannot control super-leading terms multiplied by small projection errors. Track those remainders and the independent gluon-operator channel. An all-orders operator argument also needs a stated result or assumption for nonlocal BRST cohomology. |

**Next falsification test.** Extend the k = 3 virtual test to the complete group of
quark insertions,
ghost and inverse-propagator endpoints, and allowed cuts. Retain the
exact transverse momenta before the Taylor expansion. At k = 4 include the
two-gluon and ghost-pair cut sector and examine the regions h² → 0 and
(p+q)² → 0 omitted here. A nonzero residual must survive the completed
group, overlap subtractions, and comparison with its PDF counterpart
before it can motivate an additional target condition. Whether one does
is the remaining part of #321.
