# B136, option (A): exact definition of [GE.E29n] and numerical test (2026-12-26)

Status: **exact text of section 2 approved by the project lead 2026-12-26 and implemented** on `lead/b136-convergent-real-cuts`.
Sections 1–7 are the proposal as approved. "This branch" in them, and the files `HardKernelRegion*.lean`, mean `agent-real-region`.
Labels: **[L]** proved in Lean, **[S]** `scripts/b136_jump_check.py` (30 s, exit 0), **[D]** read off the definitions, **[P]** paper argument.

## 1. Result
- (A) works for the four real graphs: with a density that jumps at `ξ = 1` the region term converges to the partonic kernel [S].
- The new branch is taken for exactly one kind of term in scope: `T_{T}` alone, real cut. There `l_T` is bounded, so nothing is UV divergent [P].
- No statement on `main` changes or becomes false. Four proofs need a new case or one more rewrite; one on `agent-real-region` needs its definition changed (section 5).
- One exception outside the scope of the evaluator: the gluon channel (section 3).

## 2. Proposed text
New, `DISFact/DimReg/WilsonAxioms.lean` (after [P0.d22]):
```lean
/-- **[P0.d43] The convergent transverse integral** `∫ dʳv Ω_{s−r} ∫₀^∞ dρ ρ^{s−r−1} f(v, ρ)`: [P0.d22] with the
Lebesgue radial integral [P0.d2] instead of its continuation; by Fubini the integral over `ℝʳ × (0, ∞)`. Used where the integral converges absolutely. -/
noncomputable def lebesgueDR (s : ℂ) (r : ℕ) (f : DRIntegrand r) : ℂ :=
  ∫ v, sphereArea (s - r) * radialIntegral (s - r) (f v)
```
New, `DISFact/Graphs/GraphExpr.lean`, before [GE.E29n]; then the `some _` branch of [GE.E29n], old → new:
```lean
/-- **[GE.E14v] The hard cut line contains `l_T`:** the hard cut line [GE.E14q] has a nonzero coefficient [GE.E21d] of
the hard transverse momentum along `c`, after the projections of the term (`lsub`). -/
def hardCutHasLT {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.loops → ℤ) : Prop :=
  ∃ i, hardCutOf t = some i ∧ ltCoeff t c ((cutReps (Γ := Γ)).get i) ≠ 0

-- old
    | some _ => ∫ lp : ℝ, D.integral (FR.transverseDim ε) 2 fun v ρ =>
        termEvalDBlobAt t true c (-ρ ^ 2) (withHard j b lp v) η ε
-- new
    | some _ => open Classical in
      if hardCutHasLT t c then
        ∫ lp : ℝ, DR.lebesgueDR (FR.transverseDim ε) 2 fun v ρ =>
          termEvalDBlobAt t true c (-ρ ^ 2) (withHard j b lp v) η ε
      else
        ∫ lp : ℝ, D.integral (FR.transverseDim ε) 2 fun v ρ =>
          termEvalDBlobAt t true c (-ρ ^ 2) (withHard j b lp v) η ε
```
**The condition must read `ltCoeff`, not `loopCoeff`.** `∑ₖ loopCoeff h k · c k` is the exact momentum. It is nonzero for every real cut, also for `T_{T,x}`
and the ladder `T_{T,x,y}`, where the projection removes `l_T` [S]. That would change the proved ladder and send UV-divergent terms to the Lebesgue integral.
`ltCoeff` is the number `hardMapBlob` puts in front of `l_reg²`. It is real valued, so the test is classical, as in `hardCut`, which tests `plusCoeff ≠ 0` the same way.

## 3. Which terms change
[S] part 0: 60 random labellings, all cuts, all regions and nested pairs, routing as in `b94_item4_routing.py`, projection [RG.11.d5].

| Term | `l_T` in the hard cut line | Value |
|---|---|---|
| `T_{T}`, real: ladder, both interference cuts, struck line | yes, every labelling | **changes** |
| `T_{T}`, virtual: vertex (both sides); struck line | no (`OneCutLoop.lq` [L]); on-shell insertion, [GE.15r] | same |
| ladder `T_{T,x,y}`, `T_{T,x}`, `T_{T,y}`; interference and vertex `T_{T,x}` | no (`TwoCut.lq` [L] for ladder `T_{T,x,y}`) | same |
| nested `T_{T}T_{T,x}`, `T_{T}T_{T,x,y}`, `T_{T,x}T_{T,x,y}` | no: the larger set projects the loop too | same |
| two target K gluons, `ctCurrent`, `ctQuark` | shape `.tree` or [GE.15r], [GE.E29n] is not read | same |
| gluon channel, `T_{T}` | yes | `0` before and after |
| gluon channel (the two graphs with `x`, `y` adjacent), `T_{T,x,y}`, `T_{T}T_{T,x,y}` | **depends on the labelling** (about half) | `0` before and after |

**Gluon channel.** For these labellings `hardCut` picks the collinear quark `x–y`, whose momentum is not projected (the defect of B94 item 4, not repaired there for this channel).
All these terms are `0` by scope, `evalD_gluonTarget` [L]; its proof shows that the integrand `termEvalDBlobAt` is `0`, so the new branch gives `0` too [P].
If the gluon channel is ever switched on (B94 item 7), `hardCut` has to be repaired first. Otherwise (A) would use a Lebesgue integral where convergence is not known.

**UV.** For `T_{T}` real, `k̂⁺ = l⁺ + xP⁺ + l_T²/(2(q⁻ − l⁻)) ≤ P⁺` by the support in [H3], and `θ(q⁻ − l⁻)`. So `0 < l⁺ < (1−x)P⁺` and
`l_T² ≤ 2l⁺q⁻(1 − l⁺/((1−x)P⁺))`: bounded at every `(k⁻, k_T)`, for all four graphs. The UV-divergent terms (vertex; the nested ones) all stay with `D.integral`.

## 4. The integral: (ii) recommended
(i) `π^{1−ε}/Γ(1−ε) ∫dt t^{−ε} F(t)`; (ii) `∫d²v ∫dρ Ω_{−2ε} ρ^{−2ε−1} f(v, ρ)`.
- (ii) needs no function of `l_T²`. (i) needs a choice of direction, e.g. `f(√t e₁, 0)`, and is right only if the integrand is isotropic.
- For `f = F(‖v‖² + ρ²)` they agree: [P] polar coordinates, [S] part 1 to 1e-10 with a jump.
- **Absolute convergence:** at fixed `η > 0`, `l⁺`, blob variables, `F` is bounded with bounded support, and `ρ^{−2Re ε−1}` is integrable at `0` exactly for `Re ε < 0`.
  Uniformly in `l⁺` and `η`: the majorant `(1−z)^{−1−Re ε}(u(1−u))^{−Re ε}(1/u + 1)` (`integrable_hardMaj` [L]).
  That the hard factors of the four graphs satisfy `RealHard` is still [P] (reg.c).
- For `Re ε ≥ 0` (ii) is not convergent and has a meaningless value. `limCont` [P0.d41] only reads `Re ε < 0`, so this does no harm.
- **Equal to `radialDimReg` on admissible slices:** `splitDR_iso` [L] gives `isoValue F s` for `Re s > 2`, i.e. `Re ε < 0`, and (ii) is the same number
  (`integral_shift_cpow` [L], which does not ask for admissibility). Isotropic, bounded, bounded support; nothing is claimed beyond that.

## 5. General `D`, and the existing statements
The new branch ignores `D`: a convergent integral needs no regulator, and `DimReg` carries no axiom that ties `D` to Lebesgue integrals.
The price: for `D ≠ radialDimReg` a region term and its partonic partner may use different functionals. [P4] uses `radialDimReg`.
The 12 files with `hardValueOne`:

| File | Statement | Effect |
|---|---|---|
| `GraphExpr`, `OrderOnePdfVanish` | `hardValueOne_of_none`, `termEvalD_eq_zero_of_breakpoints` (general `D`) | true, unchanged: `hardPlus = none` |
| `OrderTwoLadderPdf` | `pdf_hardValueOne` (general `D`) | true, unchanged: pinned loop |
| `HardLoopValue`, `OrderTwoLadderValue` | [GE.15d1], [GE.15d2], `evalD_approx_disExpr_of_one`, `pdfGraphValue_of_one` (general `D`) | true, unchanged: `hardValueOne` stays folded |
| `LowOrderBubble`, `CtClassify` | value `0` for a zero integrand | true; proof: one more case, `lebesgueDR` of `0` is `0` |
| `OrderTwoLadderTop` | `ladderTerm_hardValueOne` | true; proof: condition false by `TwoCut.lq = 0` |
| `HardKernelVertexRegionValue`, `…Gen` | `hardValueOne_eq` | true; proof: condition false by `OneCutLoop.lq = 0` |
| `HardKernelVertexRegionLimit` | uses the previous one | true, unchanged |
| `HardKernelRegionRealForm` (on `agent-real-region` only) | `hardValueOne_eq` | **false as it stands** for a density that is not admissible |

- For the last row, `regionInner` [P4.h13.reg.b.d10] has to use `lebesgueDR`. Then the text of `hardValueOne_eq` stays, and `RealAdmissible` can be dropped from `regulated_eq`,
  `integral_regionInner`, `tendsto_integral_regionInner`, `tendsto_integral_hardValueOne`, `termEvalDBare_eq` (stronger statements).
- `region_eq_zero_of_jump`, `region_eq_zero_of_const`, `region_spacelike_eq_zero` are about the old `regionInner`. They stay true for it (keep it under another name) but no longer describe the evaluator.
- Files that open `termEvalDBare` without `hardValueOne`: the general-`D` lemmas I opened (`OpenTasks`, `UVCancel`, `PartnerIdentityValues`, `PartnerIdentityRegions`) assume shape `.tree`.
  I did not open every one of the 34 files; the first full build decides.

## 6. Numerical test [S]
`x = 0.3`, `Q = 2`, `P⁺ = 1.7`. Inside `l_T²` at fixed `(k⁻, k_T)`, `l⁺`, `i0 = η` in every propagator; then `l⁺`; then the target. Kernel side: exact traces of `p4_k2_end_to_end.py`.
Densities: **J** constant in `ξ` on `(0, 1]`, `0` beyond; **K** `(0.3 + |ξ − 0.6|^{1/2})(1 − ξ)^{1/2}` times a function of `(ξ, k⁻, k_T)`, Hölder ½, not smooth.
`|region/kernel − 1|`, larger of `F₁`, `F₂`; both interference cuts give the same numbers:

| Graph | density, `ε` | `η = 10⁻²` | `10⁻⁴` | `10⁻⁶` | `10⁻⁸` | `10⁻¹⁰` | `η = 0` |
|---|---|---|---|---|---|---|---|
| ladder | J, −0.3 / −0.45 | 1.3e-1 / 5.3e-2 | 3.2e-2 / 6.7e-3 | 8.1e-3 / 8.4e-4 | 2.0e-3 / 1.1e-4 | 5.1e-4 / 1.3e-5 | 1e-9 / 3e-14 |
| interference | J, −0.3 | 4.1e-1 | 1.1e-1 | 2.9e-2 | 7.2e-3 | 1.8e-3 | 2e-9 |
| interference | J, −0.45 | 2.3e-1 | 3.1e-2 | 4.0e-3 | 5.0e-4 | 6.3e-5 | 8e-14 |
| struck | J, −0.3 / −0.45 | 1.3e-1 / 5.0e-2 | 3.4e-2 / 6.3e-3 | 8.4e-3 / 7.9e-4 | 2.1e-3 / 1.0e-4 | 5.3e-4 / 1.3e-5 | 7e-10 / 4e-14 |
| interference (worst) | K, −0.3 / −0.45 | 4.8e-1 / 2.9e-1 | 1.4e-1 / 4.1e-2 | 3.5e-2 / 5.2e-3 | 8.8e-3 / 6.5e-4 | 2.2e-3 / 8.2e-5 | 2e-9 / 8e-14 |

- The difference falls like `η^{−Re ε}` (fitted exponents 0.30 and 0.45), so agreement is in the limit, not at finite `η`. The approach is slow for small `|Re ε|`. Grid change ≤ 6e-8.
- With the old definition density J gives `0` for every graph (`region_eq_zero_of_jump` [L]), while the kernel side is 1.7e-4 to 2.5e-3. K does not separate old from new: its slices probably are admissible.
- **Edge `ξ = 1`** (part 2, `η = 0`, 2000 values of `l⁺`, `ε = −0.3, −0.45, −0.01`, `F₁` and `F₂`): the hard factor is nonzero for all four graphs. Ladder and struck line keep one sign;
  the interference changes sign once, at an isolated `l⁺`. So the proviso "nonzero for almost all `l⁺`" holds numerically, and all four graphs have the B136 problem.
- Not covered: Lean itself, colour and labelling factors, complex `ε`, antiquarks, a density without power expansions at every point.

## 7. Against (A)
Nothing found that rules it out. To know before approving:
1. It changes an approved definition, and one branch no longer depends on `D`.
2. The gluon-channel labellings of section 3: harmless now, a trap later.
3. It removes `RealAdmissible` only. `RealHard` per graph (reg.c) and the continuation to `ε = 0` (reg.d, Hölder) are still open.
4. Orders above 2 were not enumerated. [P] The `.one` branch has a single hard loop, so the bound of section 3 should carry over to `T_{T}` with extra target gluons.
