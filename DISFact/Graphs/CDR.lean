import DISFact.Graphs.FermionChain

/-!
# Chapter 3 — Word-level CDR: the transverse loop-momentum average (Agent N, Q-G6 (a))

In `evalD` [GE.15] the numerators are `d`-dimensional (Q-M3, CDR). After the `l⁻` integral the
transverse loop momentum appears as `l̸_T ⋯ l̸_T` inside the fermion lines, and the angular
integral replaces `l_T^i l_T^j` by `δ^{ij} l_T²/(d − 2)`: a transverse sandwich over `d − 2`
dimensions (decision Q-G6 (a), project lead 2026-12-03).

This file provides that reduction at the level of Dirac words:
* `LWord V` ([N.D1]): Dirac words with a symbolic `l̸_T` (`lT`); `subst l` substitutes a vector;
* `Ctx V` ([N.D2]): one-hole contexts (products, scalars, sandwiches around a hole), evaluated
  as linear maps `Ctx.lin` ([N.D3]);
* `LWord.toPoly` ([N.D5]): the expansion `w = w₀ + Σ C[l̸] + Σ C[l̸ M l̸]`, exact whenever its
  flag `ok` holds ([N.D6]); `ok` fails only for degree ≥ 3 or for two `l̸` *interleaved* with a
  sandwich (one inside a `γ^α ⋯ γ_α`, the other outside), neither of which occurs at one loop;
* `sandwichT n n̄ M = γ^μ M γ_μ − n̸ M n̸̄ − n̸̄ M n̸` ([N.D7]), the transverse sandwich
  `γ_T^i M γ_{T,i}` for a null pair `n·n̄ = 1`: `sandwichT 1 = d − 2`, `sandwichT a̸_T = −(d − 4) a̸_T`
  ([N.D8]), i.e. the transverse space has dimension `d − 2`;
* `LPoly.cdr` ([N.D9]): `w₀ + Σ C[(l_T²/(d − 2)) sandwichT(M)]` (degree 1 averages to zero);
* the justification at `d = 4` ([N.D10]): in `DiracModelD.rules 4`, `cdr` is the exact average
  of `subst l` over `l ∈ {±r e₁, ±r e₂}`, which is the angular average for these degree-≤ 2
  numerators (the four-point rule is exact for trigonometric polynomials of degree ≤ 2).

Only contractions on sandwiches are used, the form for which `DiracTraceRules` fixes `contract`
(design-dimreg §2(d)); `DiracModelD.contract d` does not commute with outer products, which is
why the reduction is done in place inside its context. Target legs stay four-dimensional (Q17).
-/

namespace DISFact

namespace Chain

open DiracWord

/-! ### Contexts -/

/-- **[N.D2] One-hole context** in a Dirac word: products on either side, scalar multiples and
sandwiches around a hole. -/
inductive Ctx (V : Type*) where
  | hole
  | mulL (X : DiracWord V) (C : Ctx V)
  | mulR (C : Ctx V) (X : DiracWord V)
  | smul (c : ℂ) (C : Ctx V)
  | sw (C : Ctx V)

namespace Ctx

variable {V : Type*}

/-- **[N.D2]** Filling the hole. -/
def apply : Ctx V → DiracWord V → DiracWord V
  | hole, w => w
  | mulL X C, w => mul X (C.apply w)
  | mulR C X, w => mul (C.apply w) X
  | smul c C, w => DiracWord.smul c (C.apply w)
  | sw C, w => sandwich (C.apply w)

/-- **[N.D2]** A context without a sandwich around its hole is `L · _ · R`. -/
def split : Ctx V → Option (DiracWord V × DiracWord V)
  | hole => some (one, one)
  | mulL X C => C.split.map fun lr => (mul X lr.1, lr.2)
  | mulR C X => C.split.map fun lr => (lr.1, mul lr.2 X)
  | smul c C => C.split.map fun lr => (DiracWord.smul c lr.1, lr.2)
  | sw _ => none

/-- **[N.D2]** The pair `(L, R)` of a split context (`(1, 1)` if it does not split). -/
def lr (C : Ctx V) : DiracWord V × DiracWord V := C.split.getD (one, one)

end Ctx

section Linear

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.D3] The sandwich as a linear map** `X ↦ γ^μ X γ_μ`. -/
def swLin : A →ₗ[ℂ] A where
  toFun X := D.contract (DiracTraceRules.sandwich D.γ X)
  map_add' X Y := by
    rw [show DiracTraceRules.sandwich D.γ (X + Y) =
        DiracTraceRules.sandwich D.γ X + DiracTraceRules.sandwich D.γ Y from
      LinearMap.ext fun x => LinearMap.ext fun y => by simp [mul_add, add_mul], map_add]
  map_smul' c X := by
    rw [show DiracTraceRules.sandwich D.γ (c • X) = c • DiracTraceRules.sandwich D.γ X from
      LinearMap.ext fun x => LinearMap.ext fun y => by
        simp [mul_smul_comm, smul_mul_assoc], map_smul]
    rfl

/-- **[N.D3]** `eval (sandwich w) = swLin (eval w)`. -/
theorem eval_sandwich_eq (w : DiracWord V) :
    (sandwich w).eval D = swLin D (w.eval D) := rfl

/-- **[N.D3] A context as a linear map** on the value of what fills the hole. -/
def Ctx.lin : Ctx V → A →ₗ[ℂ] A
  | .hole => LinearMap.id
  | .mulL X C => (LinearMap.mulLeft ℂ (X.eval D)).comp (C.lin)
  | .mulR C X => (LinearMap.mulRight ℂ (X.eval D)).comp (C.lin)
  | .smul c C => c • C.lin
  | .sw C => (swLin D).comp C.lin

/-- **[N.D3]** Filling a hole and evaluating is the linear map of the context. -/
theorem Ctx.eval_apply (C : Ctx V) (w : DiracWord V) :
    (C.apply w).eval D = C.lin D (w.eval D) := by
  induction C with
  | hole => rfl
  | mulL X C ih => simp [Ctx.apply, Ctx.lin, ih]
  | mulR C X ih => simp [Ctx.apply, Ctx.lin, ih]
  | smul c C ih => simp [Ctx.apply, Ctx.lin, ih]
  | sw C ih => simp [Ctx.apply, Ctx.lin, eval_sandwich_eq, ih]

/-- **[N.D3]** A split context acts as `X ↦ L X R`. -/
theorem Ctx.lin_of_split (C : Ctx V) {L R : DiracWord V} (h : C.split = some (L, R)) (X : A) :
    C.lin D X = L.eval D * X * R.eval D := by
  induction C generalizing L R with
  | hole =>
    simp only [Ctx.split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Ctx.lin]
  | mulL Y C ih =>
    simp only [Ctx.split, Option.map_eq_some_iff] at h
    obtain ⟨⟨L', R'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp [Ctx.lin, ih h', mul_assoc]
  | mulR C Y ih =>
    simp only [Ctx.split, Option.map_eq_some_iff] at h
    obtain ⟨⟨L', R'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp [Ctx.lin, ih h', mul_assoc]
  | smul c C ih =>
    simp only [Ctx.split, Option.map_eq_some_iff] at h
    obtain ⟨⟨L', R'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp [Ctx.lin, ih h', smul_mul_assoc]
  | sw C _ => simp [Ctx.split] at h

/-- **[N.D3]** `lr` of a context that splits. -/
theorem Ctx.lin_lr (C : Ctx V) (h : C.split.isSome) (X : A) :
    C.lin D X = C.lr.1.eval D * X * C.lr.2.eval D := by
  obtain ⟨⟨L, R⟩, hs⟩ := Option.isSome_iff_exists.1 h
  rw [C.lin_of_split D hs, Ctx.lr, hs]; rfl

end Linear

/-! ### Words with a symbolic transverse loop momentum -/

/-- **[N.D1] Dirac word with a symbolic `l̸_T`** (`lT`): the constructors of `DiracWord` plus the
transverse loop momentum. -/
inductive LWord (V : Type*) where
  | one
  | slash (v : V)
  | lT
  | smul (c : ℂ) (w : LWord V)
  | add (w w' : LWord V)
  | mul (w w' : LWord V)
  | sandwich (w : LWord V)

/-- **[N.D1]** Substituting a vector `l` for `l̸_T`. -/
def LWord.subst {V : Type*} (l : V) : LWord V → DiracWord V
  | .one => .one
  | .slash v => .slash v
  | .lT => .slash l
  | .smul c w => .smul c (w.subst l)
  | .add w w' => .add (w.subst l) (w'.subst l)
  | .mul w w' => .mul (w.subst l) (w'.subst l)
  | .sandwich w => .sandwich (w.subst l)

/-- **[N.D4] Expansion in powers of `l̸_T`:** `c0 + Σ_{C ∈ c1} C[l̸] + Σ_{(C, M) ∈ c2} C[l̸ M l̸]`,
valid when `ok`. -/
structure LPoly (V : Type*) where
  c0 : DiracWord V
  c1 : List (Ctx V)
  c2 : List (Ctx V × DiracWord V)
  ok : Bool

namespace LPoly

variable {V : Type*}

/-- **[N.D4]** The zero word `0 · 1`. -/
def zeroW : DiracWord V := .smul 0 .one

/-- **[N.D4]** Product of two expansions, truncated at degree 2 (`ok` records whether nothing
was lost and every degree-2 cross term has both `l̸` at the outer sandwich level). -/
def mul (p q : LPoly V) : LPoly V where
  c0 := .mul p.c0 q.c0
  c1 := p.c1.map (fun C => .mulR C q.c0) ++ q.c1.map (fun C => .mulL p.c0 C)
  c2 := p.c2.map (fun CM => (.mulR CM.1 q.c0, CM.2)) ++
    q.c2.map (fun CM => (.mulL p.c0 CM.1, CM.2)) ++
    p.c1.flatMap fun C => q.c1.map fun C' =>
      (.mulR (.mulL C.lr.1 .hole) C'.lr.2, .mul C.lr.2 C'.lr.1)
  ok := p.ok && q.ok && (p.c1.isEmpty || q.c2.isEmpty) && (p.c2.isEmpty || q.c1.isEmpty) &&
    (p.c2.isEmpty || q.c2.isEmpty) &&
    (p.c1.isEmpty || q.c1.isEmpty ||
      (p.c1.all (fun C => C.split.isSome) && q.c1.all (fun C => C.split.isSome)))

end LPoly

/-- **[N.D5] The expansion of a word in powers of `l̸_T`.** -/
def LWord.toPoly {V : Type*} : LWord V → LPoly V
  | .one => ⟨.one, [], [], true⟩
  | .slash v => ⟨.slash v, [], [], true⟩
  | .lT => ⟨LPoly.zeroW, [.hole], [], true⟩
  | .smul c w => let p := w.toPoly
      ⟨.smul c p.c0, p.c1.map (.smul c), p.c2.map fun CM => (.smul c CM.1, CM.2), p.ok⟩
  | .add w w' => let p := w.toPoly; let q := w'.toPoly
      ⟨.add p.c0 q.c0, p.c1 ++ q.c1, p.c2 ++ q.c2, p.ok && q.ok⟩
  | .mul w w' => LPoly.mul w.toPoly w'.toPoly
  | .sandwich w => let p := w.toPoly
      ⟨.sandwich p.c0, p.c1.map .sw, p.c2.map fun CM => (.sw CM.1, CM.2), p.ok⟩

section Exact

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.D4]** Value of an expansion at `l_T = l`. -/
def LPoly.evalv (l : V) (p : LPoly V) : A :=
  p.c0.eval D + (p.c1.map fun C => C.lin D (D.γ l)).sum +
    (p.c2.map fun CM => CM.1.lin D (D.γ l * CM.2.eval D * D.γ l)).sum

/-- **[N.D6.aux]** Linear maps commute with list sums. -/
theorem sum_map_lin {ι : Type*} (f : A →ₗ[ℂ] A) (l : List ι) (g : ι → A) :
    (l.map fun i => f (g i)).sum = f (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **[N.D6.aux]** Scalars commute with list sums. -/
theorem sum_map_smul' {ι : Type*} (l : List ι) (c : ℂ) (f : ι → A) :
    (l.map fun i => c • f i).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, smul_add]

/-- **[N.D6.aux]** Left multiplication commutes with list sums. -/
theorem sum_map_mul_left' {ι : Type*} (l : List ι) (a : A) (f : ι → A) :
    (l.map fun i => a * f i).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, mul_add]

/-- **[N.D6.aux]** Right multiplication commutes with list sums. -/
theorem sum_map_mul_right' {ι : Type*} (l : List ι) (a : A) (f : ι → A) :
    (l.map fun i => f i * a).sum = (l.map f).sum * a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, add_mul]

/-- **[N.D6.aux]** Sums of pointwise sums. -/
theorem sum_map_add' {ι : Type*} (l : List ι) (f g : ι → A) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; abel

/-- **[N.D6.aux]** Sum over a `flatMap`. -/
theorem sum_map_flatMap {ι κ : Type*} (l : List ι) (h : ι → List κ) (F : κ → A) :
    ((l.flatMap h).map F).sum = (l.map fun i => ((h i).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **[N.D6.aux]** Product of two list sums. -/
theorem sum_mul_sum {ι κ : Type*} (l : List ι) (m : List κ) (f : ι → A) (g : κ → A) :
    (l.map f).sum * (m.map g).sum = (l.map fun i => (m.map fun j => f i * g j).sum).sum := by
  rw [← sum_map_mul_right']
  exact congrArg List.sum (List.map_congr_left fun i _ => (sum_map_mul_left' m (f i) g).symm)

/-- **[N.D6] The expansion is exact:** if `ok`, the expansion evaluated at `l` is the word with
`l̸_T = l̸`, in every `DiracTraceRules d`. -/
theorem LWord.evalv_toPoly (l : V) (w : LWord V) (h : w.toPoly.ok = true) :
    w.toPoly.evalv D l = (w.subst l).eval D := by
  induction w with
  | one => simp [LWord.toPoly, LPoly.evalv, LWord.subst]
  | slash v => simp [LWord.toPoly, LPoly.evalv, LWord.subst]
  | lT => simp [LWord.toPoly, LPoly.evalv, LWord.subst, LPoly.zeroW, Ctx.lin]
  | smul c w ih =>
    simp only [LWord.toPoly] at h
    simp only [LWord.toPoly, LPoly.evalv, LWord.subst, eval_smul, List.map_map,
      Function.comp_def] at ih ⊢
    rw [← ih h]
    simp only [Ctx.lin, LinearMap.smul_apply, smul_add, sum_map_smul']
  | add w w' ih ih' =>
    simp only [LWord.toPoly, Bool.and_eq_true] at h
    simp only [LWord.toPoly, LPoly.evalv, LWord.subst, eval_add, List.map_append,
      List.sum_append] at ih ih' ⊢
    rw [← ih h.1, ← ih' h.2]
    abel
  | sandwich w ih =>
    simp only [LWord.toPoly] at h
    simp only [LWord.toPoly, LPoly.evalv, LWord.subst, eval_sandwich_eq, List.map_map,
      Function.comp_def] at ih ⊢
    rw [← ih h]
    simp only [Ctx.lin, LinearMap.comp_apply, map_add]
    rw [sum_map_lin (swLin D), sum_map_lin (swLin D)]
  | mul w w' ih ih' =>
    simp only [LWord.toPoly, LPoly.mul, Bool.and_eq_true, Bool.or_eq_true,
      List.isEmpty_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, h12⟩, h21⟩, h22⟩, hsplit⟩ := h
    simp only [LWord.toPoly, LWord.subst, eval_mul]
    rw [← ih hp, ← ih' hq]
    set p := w.toPoly
    set q := w'.toPoly
    simp only [LPoly.evalv, LPoly.mul, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Ctx.lin, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, eval_mul]
    -- vanishing products
    have e12 : (p.c1.map fun C => C.lin D (D.γ l)).sum *
        (q.c2.map fun CM => CM.1.lin D (D.γ l * CM.2.eval D * D.γ l)).sum = 0 := by
      rcases h12 with h | h <;> simp [h]
    have e21 : (p.c2.map fun CM => CM.1.lin D (D.γ l * CM.2.eval D * D.γ l)).sum *
        (q.c1.map fun C => C.lin D (D.γ l)).sum = 0 := by
      rcases h21 with h | h <;> simp [h]
    have e22 : (p.c2.map fun CM => CM.1.lin D (D.γ l * CM.2.eval D * D.γ l)).sum *
        (q.c2.map fun CM => CM.1.lin D (D.γ l * CM.2.eval D * D.γ l)).sum = 0 := by
      rcases h22 with h | h <;> simp [h]
    -- the cross term
    have e11 : (p.c1.map fun C => C.lin D (D.γ l)).sum * (q.c1.map fun C => C.lin D (D.γ l)).sum =
        ((p.c1.flatMap fun C => q.c1.map fun C' =>
          ((Ctx.mulR (Ctx.mulL C.lr.1 Ctx.hole) C'.lr.2 : Ctx V),
            DiracWord.mul C.lr.2 C'.lr.1)).map fun CM =>
              CM.1.lin D (D.γ l * CM.2.eval D * D.γ l)).sum := by
      rw [sum_map_flatMap, sum_mul_sum]
      rcases hsplit with (hn | hn) | ⟨hpa, hqa⟩
      · simp [hn]
      · simp [hn]
      · refine congrArg List.sum (List.map_congr_left fun C hC => ?_)
        simp only [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun C' hC' => ?_)
        simp only [List.map_map, Function.comp_apply, Ctx.lin, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.id_apply, eval_mul]
        rw [C.lin_lr D (hpa C hC), C'.lin_lr D (hqa C' hC')]
        simp only [mul_assoc]
    rw [← e11]
    simp only [add_mul, mul_add, e12, e21, e22, add_zero]
    simp only [sum_map_mul_left', sum_map_mul_right']
    abel

end Exact

/-! ### The transverse sandwich and the CDR reduction -/

/-- **[N.D7] Transverse sandwich** `γ_T^i M γ_{T,i} = γ^μ M γ_μ − n̸ M n̸̄ − n̸̄ M n̸`, for a null pair
`n`, `n̄` with `n·n̄ = 1` (`g^{μν} = n^μ n̄^ν + n̄^μ n^ν + g_T^{μν}`). -/
def sandwichT {V : Type*} (n nb : V) (M : DiracWord V) : DiracWord V :=
  .add (.sandwich M)
    (.smul (-1) (.add (.mul (.mul (.slash n) M) (.slash nb)) (.mul (.mul (.slash nb) M) (.slash n))))

/-- **[N.D9] CDR coefficient** `l_T²/(d − 2)` (`lsq = l_T·l_T = −|l_T|²`, metric (+,−,−,−)). -/
noncomputable def cdrCoeff (lsq d : ℂ) : ℂ := lsq / (d - 2)

/-- **[N.D9.aux]** The sum of a list of words (`0 · 1` for the empty list). -/
def wsum {V : Type*} : List (DiracWord V) → DiracWord V
  | [] => LPoly.zeroW
  | w :: ws => .add w (wsum ws)

/-- **[N.D9] The CDR-reduced word:** `w₀ + Σ_{(C, M)} C[κ · sandwichT(M)]` with
`κ = cdrCoeff lsq d`; the degree-1 part averages to zero. -/
def LPoly.cdr {V : Type*} (n nb : V) (κ : ℂ) (p : LPoly V) : DiracWord V :=
  .add p.c0 (wsum (p.c2.map fun CM => CM.1.apply (.smul κ (sandwichT n nb CM.2))))

/-- **[N.D9] CDR reduction of a word** with a symbolic `l̸_T` (`none` when the expansion is not
`ok`): evaluate it with `DiracWord.eval (DiracModelD.rules d)` (Q-M3, Q-G6 (a)). -/
noncomputable def LWord.cdr {V : Type*} (n nb : V) (lsq d : ℂ) (w : LWord V) :
    Option (DiracWord V) :=
  if w.toPoly.ok then some (w.toPoly.cdr n nb (cdrCoeff lsq d)) else none

/-- **[N.D9a] The CDR-reduced word as a polynomial in `l_T²`:** `(w₀, w₁)` with
`cdr = w₀ + l_T² · w₁` ([N.D9b]); `w₀`, `w₁` are free of `l_T` and are evaluated in
`DiracModelD.rules d`, the scalar functions of `l_T²` go to `radialDimReg` (G's GE.15). -/
noncomputable def LPoly.cdrSplit {V : Type*} (n nb : V) (d : ℂ) (p : LPoly V) :
    DiracWord V × DiracWord V :=
  (p.c0, wsum (p.c2.map fun CM => CM.1.apply (.smul (1 / (d - 2)) (sandwichT n nb CM.2))))

section Reduction

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.D9]** Value of a word sum. -/
theorem eval_wsum (ws : List (DiracWord V)) : (wsum ws).eval D = (ws.map (eval D)).sum := by
  induction ws with
  | nil => simp [wsum, LPoly.zeroW]
  | cons w ws ih => simp [wsum, ih]

/-- **[N.D9]** Value of the CDR-reduced word. -/
theorem eval_cdr (n nb : V) (κ : ℂ) (p : LPoly V) :
    (p.cdr n nb κ).eval D =
      p.c0.eval D + (p.c2.map fun CM => CM.1.lin D (κ • (sandwichT n nb CM.2).eval D)).sum := by
  simp only [LPoly.cdr, eval_add, eval_wsum, List.map_map, Function.comp_def, Ctx.eval_apply,
    eval_smul]

/-- **[N.D9b]** `cdr = w₀ + l_T² · w₁` for the split of [N.D9a]. -/
theorem eval_cdrSplit (n nb : V) (lsq : ℂ) (p : LPoly V) :
    (p.cdr n nb (cdrCoeff lsq d)).eval D =
      (p.cdrSplit n nb d).1.eval D + lsq • (p.cdrSplit n nb d).2.eval D := by
  rw [eval_cdr]
  simp only [LPoly.cdrSplit, eval_wsum, List.map_map, Function.comp_def, Ctx.eval_apply,
    eval_smul, ← sum_map_smul']
  congr 1
  refine congrArg List.sum (List.map_congr_left fun CM _ => ?_)
  rw [← map_smul, smul_smul, cdrCoeff, div_eq_mul_one_div]

/-- **[N.D8a] The transverse space has dimension `d − 2`:** `γ_T^i γ_{T,i} = d − 2`. -/
theorem eval_sandwichT_one (n nb : V) (hn : D.g n nb = 1) :
    (sandwichT n nb (.one : DiracWord V)).eval D = algebraMap ℂ A (d - 2) := by
  have h := D.anticomm n nb
  rw [hn] at h
  simp only [sandwichT, eval_add, eval_sandwich_one, eval_smul, eval_mul, eval_slash, eval_one,
    mul_one, h]
  rw [map_sub, neg_one_smul, ← sub_eq_add_neg, map_ofNat]

/-- **[N.D8b] A transverse vector:** `γ_T^i a̸ γ_{T,i} = −(d − 4) a̸` when `a·n = a·n̄ = 0`, as for
`d − 2` transverse dimensions. -/
theorem eval_sandwichT_slash (n nb a : V) (hn : D.g n nb = 1) (ha : D.g n a = 0)
    (hb : D.g nb a = 0) :
    (sandwichT n nb (.slash a)).eval D = (-(d - 4)) • D.γ a := by
  have h := D.anticomm n nb
  rw [hn, mul_one] at h
  have h1 : D.γ n * D.γ a = -(D.γ a * D.γ n) := by
    rw [D.slash_mul_slash, ha]; simp
  have h2 : D.γ nb * D.γ a = -(D.γ a * D.γ nb) := by
    rw [D.slash_mul_slash, hb]; simp
  have hsum : D.γ n * D.γ a * D.γ nb + D.γ nb * D.γ a * D.γ n =
      -(D.γ a * (D.γ n * D.γ nb + D.γ nb * D.γ n)) := by
    rw [h1, h2]; noncomm_ring
  simp only [sandwichT, eval_add, eval_sandwich_slash, eval_smul, eval_mul, eval_slash]
  rw [hsum, h, ← Algebra.commutes, ← Algebra.smul_def]
  module

end Reduction

/-! ### Justification at `d = 4`: CDR is the angular average -/

namespace FourD

open DiracModel4

/-- **[N.D10.aux]** Light-cone pair `n = e₀ + e₃`, `n̄ = (e₀ − e₃)/2`: null, `n·n̄ = 1`. -/
def nP : Fin 4 → ℂ := ![1, 0, 0, 1]

/-- **[N.D10.aux]** `n̄ = (e₀ − e₃)/2`. -/
noncomputable def nM : Fin 4 → ℂ := ![1 / 2, 0, 0, -1 / 2]

/-- **[N.D10.aux]** Transverse unit vectors `e₁`, `e₂`. -/
def e1 : Fin 4 → ℂ := ![0, 1, 0, 0]

/-- **[N.D10.aux]** `e₂`. -/
def e2 : Fin 4 → ℂ := ![0, 0, 1, 0]

/-- **[N.D10.aux]** `n·n̄ = 1`. -/
theorem g_nP_nM : DiracModel4.g nP nM = 1 := by
  simp [DiracModel4.g, nP, nM]; norm_num

/-- **[N.D10.aux]** In the four-dimensional model, `sandwichT M = −(γ₁ M γ₁ + γ₂ M γ₂)`. -/
theorem eval_sandwichT (M : DiracWord (Fin 4 → ℂ)) :
    (sandwichT nP nM M).eval (DiracModelD.rules 4) =
      -(DiracModel4.γ e1 * M.eval (DiracModelD.rules 4) * DiracModel4.γ e1 +
        DiracModel4.γ e2 * M.eval (DiracModelD.rules 4) * DiracModel4.γ e2) := by
  set X := M.eval (DiracModelD.rules 4)
  have hc : (DiracWord.sandwich M).eval (DiracModelD.rules 4) =
      ∑ μ, η μ • (DiracModel4.γ (Pi.single μ 1) * X * DiracModel4.γ (Pi.single μ 1)) := by
    change DiracModelD.contract 4 (DiracTraceRules.sandwich DiracModel4.γ X) = _
    rw [DiracModelD.contract_four, DiracModel4.contract_sandwich]
  have hn : nP = Pi.single 0 1 + Pi.single 3 1 := by
    funext i; fin_cases i <;> simp [nP]
  have hm : nM = (1 / 2 : ℂ) • (Pi.single 0 1 - Pi.single 3 1) := by
    funext i; fin_cases i <;> simp [nM] <;> norm_num
  have h1 : e1 = Pi.single 1 1 := by funext i; fin_cases i <;> simp [e1]
  have h2 : e2 = Pi.single 2 1 := by funext i; fin_cases i <;> simp [e2]
  simp only [sandwichT, eval_add, eval_smul, eval_mul, eval_slash, hc]
  change _ + (-1 : ℂ) • (DiracModel4.γ nP * X * DiracModel4.γ nM +
    DiracModel4.γ nM * X * DiracModel4.γ nP) = _
  rw [hn, hm, h1, h2]
  simp only [Fin.sum_univ_four, η, map_add, map_sub, map_smul]
  simp only [Fin.isValue, ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false, one_smul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul]
  module

/-- **[N.D10] CDR is the angular average at `d = 4`, for every real `l_T`.** Let
`l = a e₁ + b e₂` and `l⊥ = −b e₁ + a e₂` (its rotation by `π/2`). For every expansion `p`, the
average of its value over the orbit `{±l, ±l⊥}` is the CDR-reduced word evaluated in
`DiracModelD.rules 4`, with `l_T² = −(a² + b²)` and `d − 2 = 2`. The value is a trigonometric
polynomial of degree ≤ 2 in the angle of `l`, so the orbit average is also its full angular
average `(1/2π)∫ dθ` (the integral is the average over `θ ∈ [0, π/2)` of orbit averages, each of
which is this constant). With [N.D6] this applies to every word whose expansion is `ok`. -/
theorem cdr_eq_average (p : LPoly (Fin 4 → ℂ)) (a b : ℝ) :
    (1 / 4 : ℂ) • (p.evalv (DiracModelD.rules 4) ((a : ℂ) • e1 + (b : ℂ) • e2) +
        p.evalv (DiracModelD.rules 4) (-((a : ℂ) • e1 + (b : ℂ) • e2)) +
        p.evalv (DiracModelD.rules 4) ((-(b : ℂ)) • e1 + (a : ℂ) • e2) +
        p.evalv (DiracModelD.rules 4) (-((-(b : ℂ)) • e1 + (a : ℂ) • e2))) =
      (p.cdr nP nM (cdrCoeff (-((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) 4)).eval (DiracModelD.rules 4) := by
  set D := DiracModelD.rules 4
  set u : Fin 4 → ℂ := (a : ℂ) • e1 + (b : ℂ) • e2
  set w : Fin 4 → ℂ := (-(b : ℂ)) • e1 + (a : ℂ) • e2
  rw [eval_cdr]
  have hγ : ∀ v, D.γ v = DiracModel4.γ v := fun _ => rfl
  -- the degree-1 terms cancel between `l` and `−l`
  have hlin : ∀ v : Fin 4 → ℂ, (p.c1.map fun C => C.lin D (D.γ (-v))).sum =
      -(p.c1.map fun C => C.lin D (D.γ v)).sum := by
    intro v
    rw [← neg_one_smul ℂ (List.sum _), ← sum_map_smul']
    refine congrArg List.sum (List.map_congr_left fun C _ => ?_)
    rw [map_neg, map_neg, neg_one_smul]
  -- the degree-2 terms are even
  have hq : ∀ v : Fin 4 → ℂ,
      (p.c2.map fun CM => CM.1.lin D (D.γ (-v) * CM.2.eval D * D.γ (-v))).sum =
        (p.c2.map fun CM => CM.1.lin D (D.γ v * CM.2.eval D * D.γ v)).sum := by
    intro v
    refine congrArg List.sum (List.map_congr_left fun CM _ => ?_)
    rw [map_neg, neg_mul, mul_neg, neg_mul, neg_neg]
  -- `l` and `l⊥` together: the cross terms cancel
  have hpair : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, D.γ u * X * D.γ u + D.γ w * X * D.γ w =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) • (D.γ e1 * X * D.γ e1 + D.γ e2 * X * D.γ e2) := by
    intro X
    simp only [u, w, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul]
    module
  set Su := (p.c2.map fun CM => CM.1.lin D (D.γ u * CM.2.eval D * D.γ u)).sum with hSu
  set Sw := (p.c2.map fun CM => CM.1.lin D (D.γ w * CM.2.eval D * D.γ w)).sum with hSw
  set E1 := (p.c2.map fun CM => CM.1.lin D (D.γ e1 * CM.2.eval D * D.γ e1)).sum
  set E2 := (p.c2.map fun CM => CM.1.lin D (D.γ e2 * CM.2.eval D * D.γ e2)).sum
  have hs : Sw = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) • (E1 + E2) - Su := by
    rw [eq_sub_iff_add_eq, add_comm]
    simp only [Su, Sw, E1, E2]
    rw [← sum_map_add', ← sum_map_add', ← sum_map_smul']
    refine congrArg List.sum (List.map_congr_left fun CM _ => ?_)
    rw [← map_add, hpair, map_smul, map_add]
  -- the reduced side
  have hr : (p.c2.map fun CM => CM.1.lin D
      (cdrCoeff (-((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) 4 • (sandwichT nP nM CM.2).eval D)).sum =
      (-cdrCoeff (-((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) 4) • (E1 + E2) := by
    simp only [E1, E2]
    rw [← sum_map_add', ← sum_map_smul']
    refine congrArg List.sum (List.map_congr_left fun CM _ => ?_)
    rw [eval_sandwichT, map_smul, map_neg, map_add, hγ, hγ, smul_neg, neg_smul]
  simp only [LPoly.evalv, hlin, hq]
  rw [hr, ← hSu, ← hSw, hs]
  simp only [cdrCoeff]
  module

end FourD

end Chain

end DISFact
