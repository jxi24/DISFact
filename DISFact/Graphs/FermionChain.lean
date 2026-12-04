import DISFact.Foundations.DiracModelD
import DISFact.Foundations.ColorSU3

/-!
# Chapter 3 — Fermion chains and traces across the cut (Agent N, decision 1B)

Assembly of the numerator of a fermion line of a cut graph, MadGraph/HELAS style, before any
loop integral: an ordered list of vertex factors and propagator numerators along the fermion
flow becomes a product in the Clifford algebra of `DiracTraceRules d V A` ([F1.D1]), and a line
that closes (through the cut, or as a loop) becomes a trace.

* **Syntax first.** A fermion-line numerator is a `DiracWord` ([N.C1]): slashed vectors, scalars,
  sums, products, and `sandwich w = γ^μ w γ_μ` for a Lorentz index contracted *inside* the line
  (a gluon exchanged along the same line, or the `−g_{μν}` part of a projector). It is evaluated
  only at the end ([N.C2]), so the approximators [RG.11] can act on the syntax (B18) and the same
  word can be evaluated with `DiracModel4` (G.35, `d = 4`) or `DiracModelD.rules d` (G.34, Q-M3).
  Contractions are always taken on a sandwich, the only form for which `DiracTraceRules` fixes
  them (design-dimreg §2(d)).
* **Feynman-rule elements** ([N.C3]) carry the side of the cut (`true` = left, as `CutGraph.side`).
  Rules right of the cut are the complex conjugates of those on the left (Q4): scalar factors
  are conjugated, the `i0` of a denominator flips (that part is G's evaluator), and the Dirac
  structure is the Dirac conjugate `Γ̄ = γ⁰Γ†γ⁰` read along the fermion flow. For a product of
  slashed *real* vectors `Γ̄` is the same product in reverse order ([N.C9]), so writing the
  conjugate amplitude along its own fermion flow keeps every `γ^μ` and `p̸` unchanged.
* **Closing** ([N.C5]): `(−1)^{#closed fermion loops} · coefficient · tr_D(Dirac word) ·
  tr_c(colour matrix)`. The trace of a tensor product of a Dirac and a colour matrix factorizes
  ([N.C6]), which is why the two are kept apart.

Massless quarks throughout (Q4). The propagator numerators are `i p̸` (left) and `−i p̸` (right)
with `p` along the fermion flow; a cut quark line has numerator `p̸` (its `2π δ⁺(p²)` is the
cut measure, [G.31a], [LF.10]). Denominators `1/(p² ± i0)` are not part of the chain.
-/

namespace DISFact

namespace Chain

/-! ### Dirac words -/

/-- **[N.C1] Dirac word:** the syntax of a fermion-line numerator before index contraction.
`sandwich w` is `γ^μ w γ_μ`. -/
inductive DiracWord (V : Type*) where
  /-- the unit `1` -/
  | one
  /-- a slashed vector `v̸` (a Lorentz slot filled by `v`) -/
  | slash (v : V)
  /-- a scalar multiple -/
  | smul (c : ℂ) (w : DiracWord V)
  /-- a sum -/
  | add (w w' : DiracWord V)
  /-- a product along the fermion flow -/
  | mul (w w' : DiracWord V)
  /-- `γ^μ w γ_μ`: a Lorentz index contracted inside the line -/
  | sandwich (w : DiracWord V)

namespace DiracWord

variable {V : Type*}

/-- **[N.C1]** The product of a list of words along the fermion flow (first element leftmost). -/
def prod : List (DiracWord V) → DiracWord V
  | [] => one
  | w :: ws => mul w (prod ws)

variable {d : ℂ} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.C2] Evaluation** of a Dirac word in the Clifford algebra of `D`; `sandwich` is the
contraction `D.contract (x, y ↦ x̸ X y̸)`. -/
def eval : DiracWord V → A
  | one => 1
  | slash v => D.γ v
  | smul c w => c • eval w
  | add w w' => eval w + eval w'
  | mul w w' => eval w * eval w'
  | sandwich w => D.contract (DiracTraceRules.sandwich D.γ (eval w))

@[simp] theorem eval_one : (one : DiracWord V).eval D = 1 := rfl
@[simp] theorem eval_slash (v : V) : (slash v).eval D = D.γ v := rfl
@[simp] theorem eval_smul (c : ℂ) (w : DiracWord V) : (smul c w).eval D = c • w.eval D := rfl
@[simp] theorem eval_add (w w' : DiracWord V) : (add w w').eval D = w.eval D + w'.eval D := rfl
@[simp] theorem eval_mul (w w' : DiracWord V) : (mul w w').eval D = w.eval D * w'.eval D := rfl

/-- **[N.C2]** A product of words evaluates to the product of the values. -/
theorem eval_prod (ws : List (DiracWord V)) : (prod ws).eval D = (ws.map (eval D)).prod := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [prod, ih]

/-- **[N.C2]** A product of slashed vectors evaluates to `(l.map γ).prod`. -/
theorem eval_prod_slash (l : List V) : (prod (l.map slash)).eval D = (l.map D.γ).prod := by
  rw [eval_prod, List.map_map]; rfl

/-- **[N.C4] `γ^μ γ_μ = d`.** -/
theorem eval_sandwich_one : (sandwich (one : DiracWord V)).eval D = algebraMap ℂ A d := by
  have hs : DiracTraceRules.sandwich D.γ (1 : A) = (LinearMap.mul ℂ A).compl₁₂ D.γ D.γ :=
    LinearMap.ext fun x => LinearMap.ext fun y => by simp
  simp only [eval, hs, D.contract_gamma]

/-- **[N.C4] `γ^μ a̸ γ_μ = −(d − 2) a̸`.** -/
theorem eval_sandwich_slash (a : V) :
    (sandwich (slash a)).eval D = (-(d - 2)) • D.γ a :=
  D.contract_sandwich_one a

/-- **[N.C4] `γ^μ a̸ b̸ γ_μ = 4 a·b − (4 − d) a̸ b̸`.** -/
theorem eval_sandwich_slash_two (a b : V) :
    (sandwich (mul (slash a) (slash b))).eval D =
      algebraMap ℂ A (4 * D.g a b) - (4 - d) • (D.γ a * D.γ b) :=
  D.contract_sandwich_two a b

/-- **[N.C4] `γ^μ a̸ b̸ c̸ γ_μ = −2 c̸ b̸ a̸ + (4 − d) a̸ b̸ c̸`.** -/
theorem eval_sandwich_slash_three (a b c : V) :
    (sandwich (mul (mul (slash a) (slash b)) (slash c))).eval D =
      (-2 : ℂ) • (D.γ c * D.γ b * D.γ a) + (4 - d) • (D.γ a * D.γ b * D.γ c) :=
  D.contract_sandwich_three a b c

/-- **[N.C4]** The sandwich is linear: `γ^μ (c w) γ_μ = c γ^μ w γ_μ`. -/
theorem eval_sandwich_smul (c : ℂ) (w : DiracWord V) :
    (sandwich (smul c w)).eval D = c • (sandwich w).eval D := by
  simp only [eval]
  rw [show DiracTraceRules.sandwich D.γ (c • w.eval D) =
      c • DiracTraceRules.sandwich D.γ (w.eval D) from
    LinearMap.ext fun x => LinearMap.ext fun y => by simp [mul_smul_comm, smul_mul_assoc],
    map_smul]

/-- **[N.C4]** The sandwich is additive. -/
theorem eval_sandwich_add (w w' : DiracWord V) :
    (sandwich (add w w')).eval D = (sandwich w).eval D + (sandwich w').eval D := by
  simp only [eval]
  rw [show DiracTraceRules.sandwich D.γ (w.eval D + w'.eval D) =
      DiracTraceRules.sandwich D.γ (w.eval D) + DiracTraceRules.sandwich D.γ (w'.eval D) from
    LinearMap.ext fun x => LinearMap.ext fun y => by simp [mul_add, add_mul],
    map_add]

end DiracWord

/-! ### Feynman-rule elements along a fermion line -/

/-- **[N.C3a] Conjugation by side of the cut** (Q4): a scalar factor left of the cut (`true`) is
kept, right of the cut (`false`) it is complex conjugated. -/
def sideConj (left : Bool) (c : ℂ) : ℂ := if left then c else star c

@[simp] theorem sideConj_left (c : ℂ) : sideConj true c = c := rfl
@[simp] theorem sideConj_right (c : ℂ) : sideConj false c = star c := rfl

/-- **[N.C3b] Sign of the `i0`** of a denominator on a side of the cut (Q4, Q7): `+i0` on the
left, `−i0` on the right. Used by the evaluator for `1/(p² ± i0)` and `1/(n·p ± i0)`. -/
def i0Sign (left : Bool) : ℝ := if left then 1 else -1

/-- **[N.C3] Feynman-rule element on a fermion line**, read along the fermion flow, with its side
of the cut (`true` = left):
* `vertex left c x`: a vector vertex `c γ^μ` with its Lorentz slot filled by `x` (for the
  model's rules `c = i g_s` (qq̄g, colour `T^a` kept apart) or `c = i e Q_f` (qq̄γ), Q4);
* `prop left p`: a massless quark propagator numerator, `i p̸` (left) or `−i p̸` (right), `p`
  along the fermion flow;
* `cut p`: a cut quark line, numerator `p̸` (Q4: `i/(p² + i0) → 2π δ⁺(p²)`);
* `exchange left c₁ c₂ ξ k k2 w`: a gluon of momentum `k` (`k2 = k²`) emitted and reabsorbed on
  the same line, both ends on one side, with couplings `c₁ γ^μ`, `c₂ γ^ν` and the inner word `w`
  between them, contracted with the numerator `−i [g_{μν} − (1 − ξ) k_μ k_ν / k²]` of the gluon
  propagator (Q5); on the right everything is conjugated;
* `word w`: any other Dirac word (projectors, spin sums, approximator insertions). -/
inductive LineElem (V : Type*) where
  | vertex (left : Bool) (c : ℂ) (x : V)
  | prop (left : Bool) (p : V)
  | cut (p : V)
  | exchange (left : Bool) (c₁ c₂ ξ : ℂ) (k : V) (k2 : ℂ) (w : DiracWord V)
  | word (w : DiracWord V)

namespace LineElem

variable {V : Type*}

open DiracWord in
/-- **[N.C3]** The Dirac word of an element (Q4 rules, conjugated right of the cut). -/
noncomputable def toWord : LineElem V → DiracWord V
  | vertex left c x => smul (sideConj left c) (slash x)
  | prop left p => smul (sideConj left Complex.I) (slash p)
  | cut p => slash p
  | exchange left c₁ c₂ ξ k k2 w =>
      smul (sideConj left (c₁ * c₂ * (-Complex.I)))
        (add (sandwich w) (smul (-(sideConj left ((1 - ξ) / k2)))
          (mul (mul (slash k) w) (slash k))))
  | word w => w

end LineElem

/-- **[N.C3c] The chain of a fermion line:** the product of its elements along the fermion flow. -/
noncomputable def chainWord {V : Type*} (l : List (LineElem V)) : DiracWord V :=
  DiracWord.prod (l.map LineElem.toWord)

/-- **[N.C5a] Sign of the closed fermion loops** `(−1)^n` (Q4). -/
def loopSign (n : ℕ) : ℂ := (-1) ^ n

/-- **[N.C5] Closing a fermion line into a trace across the cut:**
`(−1)^{nLoops} · c · tr_D(chain) · tr_c(colour)`. `nLoops` is `1` when the line is a closed
fermion loop of the forward amplitude (e.g. `γ* g → q q̄`) and `0` when it ends on the target or on
external spinors whose spin sum has been inserted as a `word` (e.g. `p̸` for a massless quark
target, Q7 averaging done by the caller). The colour matrix is the product of the line's colour
factors, summed over internal adjoint labels by the caller (identities [F2.8]–[F2.12]). -/
noncomputable def closeTrace {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A]
    [Algebra ℂ A] (D : DiracTraceRules d V A) (nLoops : ℕ) (c : ℂ) (l : List (LineElem V))
    (color : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  loopSign nLoops * c * D.tr ((chainWord l).eval D) * color.trace

section Lemmas

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.C3c]** The chain evaluates to the product of its elements. -/
theorem eval_chainWord (l : List (LineElem V)) :
    (chainWord l).eval D = (l.map fun e => e.toWord.eval D).prod := by
  rw [chainWord, DiracWord.eval_prod, List.map_map]; rfl

/-- **[N.C7]** A vertex left of the cut is `c v̸`; right of the cut it is `c̄ v̸`. -/
theorem eval_vertex (left : Bool) (c : ℂ) (x : V) :
    (LineElem.vertex left c x).toWord.eval D = sideConj left c • D.γ x := rfl

/-- **[N.C7]** A propagator numerator is `i p̸` on the left and `−i p̸` on the right. -/
theorem eval_prop (left : Bool) (p : V) :
    (LineElem.prop left p).toWord.eval D = (if left then Complex.I else -Complex.I) • D.γ p := by
  cases left <;> simp [LineElem.toWord, sideConj, Complex.conj_I]

/-- **[N.C7]** Feynman gauge (`ξ = 1`): a gluon exchanged along the line, left of the cut, is
`−i c₁ c₂ γ^μ w γ_μ`. -/
theorem eval_exchange_feynman (c₁ c₂ : ℂ) (k : V) (k2 : ℂ) (w : DiracWord V) :
    (LineElem.exchange true c₁ c₂ 1 k k2 w).toWord.eval D =
      (c₁ * c₂ * (-Complex.I)) • (DiracWord.sandwich w).eval D := by
  simp [LineElem.toWord]

/-- **[N.C8] Odd chains have zero trace:** a chain of slashed vectors of odd length (in particular
any massless line with an odd number of vertices and propagators) closes to `0`. -/
theorem tr_eval_prod_slash_odd (l : List V) (hl : Odd l.length) :
    D.tr ((DiracWord.prod (l.map DiracWord.slash)).eval D) = 0 := by
  rw [DiracWord.eval_prod_slash]; exact D.tr_odd l hl

/-- **[N.C10] Check: the `−g_{μν}`-contracted Born trace.**
`tr(p̸ γ^μ k̸ γ_μ) = −4(d − 2) p·k`, so `−g_{μν} tr(p̸ γ^μ k̸ γ^ν) = 4(d − 2) p·k`, the
`d`-dimensional `−g`-projection of the LO quark line (`= 8 p·k` at `d = 4`). -/
theorem tr_born (p k : V) :
    D.tr ((DiracWord.mul (DiracWord.slash p) (DiracWord.sandwich (DiracWord.slash k))).eval D) =
      -4 * (d - 2) * D.g p k := by
  rw [DiracWord.eval_mul, DiracWord.eval_slash, DiracWord.eval_sandwich_slash, mul_smul_comm,
    map_smul, D.tr_two, smul_eq_mul]
  ring

/-- **[N.C11] Open-chain closure against target matrices** (for fermion lines whose ends are
target legs, Q17): `(−1)^{nLoops} · c · tr_D(chain · M) · tr_c(colour · M_c)`, with `M` (Dirac,
`A = Matrix (Fin 4) (Fin 4) ℂ` in both concrete models) and `M_c` (colour) built from `T.amp`.
`closeTrace` is the case `M = 1`, `M_c = 1`. -/
noncomputable def closeWith (D : DiracTraceRules d V A) (nLoops : ℕ) (c : ℂ)
    (l : List (LineElem V)) (M : A) (color Mc : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  loopSign nLoops * c * D.tr ((chainWord l).eval D * M) * (color * Mc).trace

/-- **[N.C11]** `closeTrace` is `closeWith` against identity matrices. -/
theorem closeWith_one (nLoops : ℕ) (c : ℂ) (l : List (LineElem V))
    (color : Matrix (Fin 3) (Fin 3) ℂ) :
    closeWith D nLoops c l 1 color 1 = closeTrace D nLoops c l color := by
  simp [closeWith, closeTrace]

end Lemmas

/-! ### Four-dimensional basis slots for target legs (Q17) -/

/-- **[N.C12] Basis slot** `e_μ`, `μ : Fin 4`, for a Lorentz index that contracts with a target
leg (`T.amp` has `Fin 4` Lorentz indices, Q17). Contractions with target legs are summed in four
dimensions, `∑_μ η_μμ X(e_μ) Y^μ`, also in `evalD`; only loop-internal contractions are
`d`-dimensional (`DiracWord.sandwich`). -/
noncomputable def basisSlot (μ : Fin 4) : Fin 4 → ℂ := Pi.single μ 1

/-- **[N.C12] Four-dimensional contraction** `∑_μ η_μμ X(e_μ) Y_μ` of a slot function `X` with
the components `Y` of a target-leg index. -/
noncomputable def contract4 (X : (Fin 4 → ℂ) → ℂ) (Y : Fin 4 → ℂ) : ℂ :=
  ∑ μ, DiracModel4.η μ * X (basisSlot μ) * Y μ

/-- **[N.C12]** For a linear slot function, `contract4 X Y = X(Ŷ)` with `Ŷ^μ = η_μμ Y_μ`, i.e.
the basis sum reproduces contraction with the vector of lowered components. -/
theorem contract4_linear (X : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) (Y : Fin 4 → ℂ) :
    contract4 X Y = X (fun μ => DiracModel4.η μ * Y μ) := by
  have hv : (fun μ => DiracModel4.η μ * Y μ) =
      ∑ μ, (DiracModel4.η μ * Y μ) • basisSlot μ := by
    funext ν; simp [basisSlot, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [contract4, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ => by ring

/-! ### Dirac and colour traces factorize -/

/-- **[N.C6]** The trace of a Dirac ⊗ colour matrix is the product of the traces; this is why
`closeTrace` keeps the two parts apart. -/
theorem trace_kronecker_dirac_color (a : Matrix (Fin 4) (Fin 4) ℂ)
    (m : Matrix (Fin 3) (Fin 3) ℂ) :
    (Matrix.kroneckerMap (· * ·) a m).trace = a.trace * m.trace :=
  Matrix.trace_kronecker a m

/-! ### Dirac conjugation right of the cut (model at `d = 4`) -/

namespace DiracModel4Bar

open DiracModel4 Matrix

/-- **[N.C9.aux]** `γ⁰` in the Dirac representation. -/
noncomputable def γ0 : Matrix (Fin 4) (Fin 4) ℂ := DiracModel4.γ (Pi.single 0 1)

/-- **[N.C9] Dirac conjugate of a slashed vector:** `γ⁰ (v̸)† γ⁰ = (v̄)̸` (componentwise complex
conjugate). For real momenta and real polarization slots, `Γ̄` of a product of slashed vectors is
the same product reversed, which justifies writing the conjugate amplitude right of the cut along
its own fermion flow with unchanged `γ`'s (Q4, [N.C3]). -/
theorem bar_slash (v : Fin 4 → ℂ) :
    γ0 * (DiracModel4.γ v)ᴴ * γ0 = DiracModel4.γ (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [γ0, DiracModel4.γ, slashM, Pi.single_apply, Complex.conj_I] <;> ring

/-- **[N.C9]** `γ⁰ γ⁰ = 1`. -/
theorem γ0_mul_self : γ0 * γ0 = 1 := DiracModelD.γe0_mul_self

/-- **[N.C9]** The Dirac conjugate reverses products: `γ⁰ (XY)† γ⁰ = (γ⁰ Y† γ⁰)(γ⁰ X† γ⁰)`. -/
theorem bar_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    γ0 * (X * Y)ᴴ * γ0 = (γ0 * Yᴴ * γ0) * (γ0 * Xᴴ * γ0) := by
  rw [conjTranspose_mul]
  calc γ0 * (Yᴴ * Xᴴ) * γ0 = γ0 * Yᴴ * (γ0 * γ0) * Xᴴ * γ0 := by
        rw [γ0_mul_self]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

end DiracModel4Bar

end Chain

end DISFact
