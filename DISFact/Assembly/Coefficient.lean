import DISFact.Renorm.PDF
import DISFact.Graphs.PartonicValues

/-!
# Chapter 8 — PDFs and coefficient functions: the coefficient functions

The hard coefficients `C^{(j)}_{i,a}(z; μ_r/Q, μ_f/Q)` (coefficient of `a_s(μ_r)^j`, PDFs
renormalized at `μ_f`) are defined from on-shell partonic targets with subtractions: at `ε ≠ 0`,
`C^{(j)}_{i,a} = F^{(2j)}_{i, partonic a}(μ_r)
  − ∑_{l<j} ∑_b C^{(l)}_{i,b} ⊗ f^{(2(j−l))}_{b/a}(μ_f; μ_r)`,
then `ε → 0`. Coefficients stay indexed by powers of `a_s`; structure functions and PDFs are
indexed by powers of `g_s/(4π) = √a_s` (decision Q-D6, 2026-12-02). Partonic graph values are
`CoeffFn`-valued (decision Q-D5, 2026-12-02). They do not depend on the target, by construction
(the type of `coeff` has no target argument); P4 shows they are the right ones for every target.

Decision Q-A1 (A), 2026-12-13: the limit `ε → 0` is taken distributionally, by choice of a
regular `CoeffFn` whose pairing with smooth test functions is the limit of the subtracted
`ε`-pairing (nested `conv`, so no convolution of two `CoeffFn`s is needed), at `Q = 1`,
`μ_r = rr`, `ρ = rf/rr`; see `NOTES/questions/Q-A1.md`.
-/

namespace DISFact

open Filter Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[A.1a] Plain sum of finitely many graph values**, componentwise in `δ`, the plus part and
the regular part (decision Q-A1 (A), 2026-12-13: partonic sums at order `2n`, `n ≠ 1`, are plain
graph sums). -/
noncomputable def coeffGraphSum {nf : ℕ} (graphs : Finset (CutGraph nf))
    (value : CutGraph nf → CoeffFn) : CoeffFn :=
  ⟨∑ Γ ∈ graphs, (value Γ).delta, fun z => ∑ Γ ∈ graphs, (value Γ).plus z,
    fun z => ∑ Γ ∈ graphs, (value Γ).reg z⟩

/-- **[A.1b] Partonic structure function** `F^{(k)}_{i, partonic a}(ε; Q, μ)`, the coefficient of
`(g_s/4π)^k` on an on-shell partonic target `a` ([G.37]): at `k = 2` the order-two sum with the
external residue ([G.37.E35]), otherwise the plain graph sum (decision Q-A1 (A), 2026-12-13). -/
noncomputable def partonicDISSum (ren : MSbarScheme th D) (k : ℕ) (a : Parton th.nf)
    (i : StructFn) (Q μ : ℝ) (ε : ℂ) : CoeffFn :=
  if k = 2 then partonicDISOrderTwo th D ren.ct a i Q μ ε
  else coeffGraphSum (disGraphs th.nf k) fun Γ => partonicDISValue th D ren.ct a Γ i Q μ ε

/-- **[A.1c] Bare partonic PDF** `f^{(k), bare}_{b/a}(ε; μ)` of parton `b` in the on-shell partonic
target `a` ([G.38]): at `k = 2` the order-two sum with the external residue ([G.38.E8]),
otherwise the plain graph sum (decision Q-A1 (A), 2026-12-13). -/
noncomputable def partonicPDFSum (ren : MSbarScheme th D) (k : ℕ) (a b : Parton th.nf) (μ : ℝ)
    (ε : ℂ) : CoeffFn :=
  if k = 2 then partonicPDFOrderTwo th D ren.ct a b μ ε
  else coeffGraphSum (pdfGraphs th.nf b k) fun Γ => partonicPDFValue th D ren.ct a b Γ μ ε

/-- **[A.1d] Renormalized partonic PDF paired with a test function** `φ`:
`(f^{(k)}_{b/a}(ε; μ_f, μ_r) ⊗ φ)(y)`, the MS-bar renormalized PDF of parton `b` in the partonic
target `a` at `μ_f`, expanded in `g_s(μ_r)/(4π)`, convolved with `φ`. It is `pdfRenEps` [H2.d5]
with the target PDF of parton `c` replaced by `f^{bare}_{c/a} ⊗ φ`, written with nested `conv`
(decision Q-A1 (A), 2026-12-13). -/
noncomputable def partonicPDFRenConv (ren : MSbarScheme th D) (k : ℕ) (a b : Parton th.nf)
    (μf μr : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (k / 2 + 1), ∑ j ∈ Finset.range (m + 1), ∑ c,
    ren.couplingPow j m ε (μf / μr) *
      conv (ren.Z j b c ε) (conv (partonicPDFSum ren (k - 2 * m) a c μr ε) φ) y

/-- **[A.1e] Subtracted `ε`-pairing** of order `a_s^j` with the test function `φ` at `x`, at
`Q = 1`, `μ_r = rr`, `μ_f = rf` (decision Q-A1 (A), 2026-12-13):
`(F^{(2j)}_{i, partonic a} ⊗ φ)(x) − ∑_{l<j} ∑_b (C^{(l)}_{i,b} ⊗ (f^{(2(j−l))}_{b/a} ⊗ φ))(x)`,
where `prev l b` stands for the lower-order coefficient `C^{(l)}_{i,b}`. -/
noncomputable def coeffEpsPairing (ren : MSbarScheme th D) (j : ℕ) (i : StructFn)
    (a : Parton th.nf) (rr rf : ℝ) (prev : ℕ → Parton th.nf → CoeffFn) (ε : ℂ) (φ : ℝ → ℂ)
    (x : ℝ) : ℂ :=
  conv (partonicDISSum ren (2 * j) a i 1 rr ε) φ x -
    ∑ l ∈ Finset.range j, ∑ b,
      conv (prev l b) (partonicPDFRenConv ren (2 * (j - l)) a b rf rr ε φ) x

/-- **[A.1f] Limit predicate** (decision Q-A1 (A), 2026-12-13): `C` is regular and, for every
smooth test function `φ` and every `x ∈ (0, 1)`, the pairing `pair ε φ x` tends to `(C ⊗ φ)(x)`
as `ε → 0`. -/
def IsCoeffLimit (pair : ℂ → (ℝ → ℂ) → ℝ → ℂ) (C : CoeffFn) : Prop :=
  C.Regular ∧ ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    Tendsto (fun ε => pair ε φ x) (𝓝[≠] 0) (𝓝 (conv C φ x))

/-- **[A.1g] Choice with tie-break** (decision Q-A1 (A), 2026-12-13): a `δ`-only representative
`⟨c, 0, 0⟩` satisfying `P` if one exists, else some `C` satisfying `P`, else `0`. -/
noncomputable def chooseCoeff (P : CoeffFn → Prop) : CoeffFn :=
  open Classical in
  if h : ∃ c : ℂ, P ⟨c, 0, 0⟩ then ⟨h.choose, 0, 0⟩
  else if h' : ∃ C, P C then h'.choose else 0

/-- **[A.1h] Coefficient functions of all orders below and at `j`**, by strong recursion on `j`:
order `j` is `chooseCoeff` of the limit predicate for the subtracted pairing [A.1e], with the
lower orders as subtractions. -/
noncomputable def coeffRec (ren : MSbarScheme th D) (i : StructFn) (rr rf : ℝ) (j : ℕ)
    (a : Parton th.nf) : CoeffFn :=
  chooseCoeff (IsCoeffLimit (coeffEpsPairing ren j i a rr rf
    (fun l b => if l < j then coeffRec ren i rr rf l b else 0)))
termination_by j

/-- **[A.1] Coefficient function** `C^{(j)}_{i,a}(z; r_r, r_f)` with `r_r = μ_r/Q` and
`r_f = μ_f/Q`, the coefficient of `a_s(μ_r)^j` (indexed by powers of `a_s`, decision Q-D6,
2026-12-02). Decision Q-A1 (A), 2026-12-13: a chosen regular `CoeffFn` whose pairing with every
smooth test function equals the `ε → 0` limit of the subtracted `ε`-pairing
`F^{(2j)}_{i, partonic a} − ∑_{l<j} ∑_b C^{(l)}_{i,b} ⊗ f^{(2(j−l))}_{b/a}(μ_f; μ_r)` at `Q = 1`,
`μ_r = rr`, `ρ = rf/rr` ([A.1e]), preferring the `δ`-only representative; `0` if no regular
limit exists. For `F₂` it is the coefficient of `F₂/x`, `C₂(z) = F̂₂(z)/z`, as the weight [G.3a] of the
factorized sum requires; the factor `1/z` is in [G.37.E33] (old: `F̂₂(z)`, for which no limit exists at
`j = 1`; B120 item 1 (A), project lead 2026-12-23). -/
noncomputable def coeff (ren : MSbarScheme th D) (j : ℕ) (i : StructFn) (a : Parton th.nf)
    (rr rf : ℝ) : CoeffFn :=
  coeffRec ren i rr rf j a

/-- **[A.1i]** A choice made by `chooseCoeff` is regular when every candidate is. -/
theorem chooseCoeff_regular {P : CoeffFn → Prop} (hP : ∀ C, P C → C.Regular) :
    (chooseCoeff P).Regular := by
  unfold chooseCoeff
  split_ifs with h h'
  · exact hP _ h.choose_spec
  · exact hP _ h'.choose_spec
  · exact CoeffFn.regular_zero

/-- **[A.1j]** If `⟨c, 0, 0⟩` is the only `δ`-only representative satisfying `P`, then
`chooseCoeff P = ⟨c, 0, 0⟩` (the tie-break of [A.1g]). -/
theorem chooseCoeff_eq_delta {P : CoeffFn → Prop} {c : ℂ} (hc : P ⟨c, 0, 0⟩)
    (huniq : ∀ c' : ℂ, P ⟨c', 0, 0⟩ → c' = c) : chooseCoeff P = ⟨c, 0, 0⟩ := by
  have h : ∃ c : ℂ, P ⟨c, 0, 0⟩ := ⟨c, hc⟩
  unfold chooseCoeff
  simp only [h, ↓reduceDIte]
  rw [huniq _ h.choose_spec]

/-- **[A.1k]** The `ε`-pairing that vanishes identically has the `δ`-only limit `0` and no other
`δ`-only limit. -/
theorem isCoeffLimit_zero_iff (c : ℂ) :
    IsCoeffLimit (fun _ _ _ => 0) ⟨c, 0, 0⟩ ↔ c = 0 := by
  constructor
  · rintro ⟨-, h⟩
    have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have ht := h (fun _ => 1) contDiff_const _ hx
    have hconv : conv ⟨c, 0, 0⟩ (fun _ => (1 : ℂ)) (1 / 2) = c := by simp [conv]
    rw [hconv] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · rintro rfl
    refine ⟨?_, fun φ _ x _ => ?_⟩
    · exact CoeffFn.regular_zero
    · have : conv ⟨0, 0, 0⟩ φ x = 0 := conv_zero φ x
      rw [this]
      exact tendsto_const_nhds

/-- **[A.1l]** On a gluon target there is no tree-level partonic structure function. -/
theorem partonicDISSum_zero_gluon (ren : MSbarScheme th D) (i : StructFn) (Q μ : ℝ) (ε : ℂ) :
    partonicDISSum ren 0 .gluon i Q μ ε = 0 := by
  have hval : ∀ Γ ∈ disGraphs th.nf 0, partonicDISValue th D ren.ct .gluon Γ i Q μ ε = 0 := by
    intro Γ hΓ
    have hk : Γ.g.gPower = 0 := by
      simp only [disGraphs, Set.Finite.mem_toFinset] at hΓ
      exact hΓ.2
    rw [← PartonicEval.disTree_eq th D ren.ct .gluon Γ i Q μ ε hk]
    unfold PartonicEval.disTree
    split_ifs <;> rfl
  unfold partonicDISSum coeffGraphSum
  simp only [show ¬((0 : ℕ) = 2) by norm_num, ↓reduceIte]
  change (⟨_, _, _⟩ : CoeffFn) = ⟨0, 0, 0⟩
  congr 1
  · exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl

/-- **[A.3] The coefficient functions are regular** (`CoeffFn.Regular`, Q15): under decision
Q-A1 (A), 2026-12-13, `coeff` is chosen among regular candidates, or is `0`. -/
theorem coeff_regular (ren : MSbarScheme th D) (hren : ren.Valid) (j : ℕ) (i : StructFn)
    (a : Parton th.nf) (rr rf : ℝ) : (coeff ren j i a rr rf).Regular := by
  unfold coeff
  rw [coeffRec]
  exact chooseCoeff_regular fun _ hC => hC.1

/-- **[A.2]** At tree level (`a_s^0`, decision Q-D6, 2026-12-02: `coeff` is indexed by
powers of `a_s`) there is no gluon coefficient: `C^{(0)}_{i,g} = 0`. -/
theorem coeff_zero_gluon (ren : MSbarScheme th D) (hren : ren.Valid) (i : StructFn)
    (rr rf : ℝ) :
    coeff ren 0 i .gluon rr rf = 0 := by
  unfold coeff
  rw [coeffRec]
  have hpair : ∀ prev : ℕ → Parton th.nf → CoeffFn,
      coeffEpsPairing ren 0 i .gluon rr rf prev = fun _ _ _ => 0 := by
    intro prev
    funext ε φ x
    simp [coeffEpsPairing, partonicDISSum_zero_gluon, conv_zero]
  rw [hpair]
  exact chooseCoeff_eq_delta ((isCoeffLimit_zero_iff 0).2 rfl)
    fun c' h => (isCoeffLimit_zero_iff c').1 h

end DISFact
