import DISFact.Assembly.UVCancelVertexLeftLimit

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: the per-choice products (B62)

Assembly step 1 of `tt·(F − G) → 0` (B62, "assembly plan"): the `T₁V` amplitude per gluon choice
with the outer piece and the hard matrix in closed form, the four-gamma trace of the model, and the
base-term hypotheses of [R.15a.3.p3.h5zz4]/[R.15a.3.p3.h5zz5].
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz6] Four-gamma trace of the `4 × 4` model** ([F1.D4] for [GE.E5]) on slot
vectors: `tr(a̸ b̸ c̸ e̸) = 4 (a·b c·e − a·c b·e + a·e b·c)` with the light-cone products. -/
theorem trace_gamma_four (a b c e : LC) :
    Matrix.trace (DiracModel4.γ (GE.cvec a) * DiracModel4.γ (GE.cvec b) *
        DiracModel4.γ (GE.cvec c) * DiracModel4.γ (GE.cvec e)) =
      4 * ((LC.dot a b : ℂ) * (LC.dot c e : ℂ) - (LC.dot a c : ℂ) * (LC.dot b e : ℂ) +
        (LC.dot a e : ℂ) * (LC.dot b c : ℂ)) := by
  have h := DiracTraceRules.tr_four GE.D4 (GE.cvec a) (GE.cvec b) (GE.cvec c) (GE.cvec e)
  simp only [GE.D4, DiracModelD.rules] at h
  simpa [GE.g_cvec] using h

/-- **[R.15a.3.p3.h5zz7] The `T₁V` amplitude per gluon choice in closed form** (metric photon mode,
trivial insertions, no `l̸_T` on `L(5)`, `L(7)`): [R.15a.3.p3.h5z5] with the hard matrix
[R.15a.3.p3.h5zo] and the outer piece [R.15a.3.p3.h5zf]: `tr(C X γ⁻/2) · (i/den(p₂)) (i g) (n·p₂) γ⁺`,
`X = 2p̸₅p̸₇k̸ − 2k̸p̸₇p̸₅ + (2−d)p̸₇k̸p̸₅`. -/
theorem vertexLeft_amp_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d (GE.pairPieceLines t H η .metric [0, 2, 5, 7, 10] [(1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) a₀ b₀ =
      Matrix.trace (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))))) *
          ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 2 H.loops) : ℂ)) •
          DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) a₀ b₀ := by
  rw [vertexLeft_pairNestAmpD, vertexLeft_hard_T1V f t H η d c k hins hres h5 h7,
    vertexLeft_outer f t H η d .metric c _ hins hres]

/-- **[R.15a.3.p3.h5zz7]** [R.15a.3.p3.h5zz7] over `vertexLeftQ a f` ([R.15a.3.p3.h5z5],
[R.15a.3.p3.h5zo], [R.15a.3.p3.h5zf] over `vertexLeftQ`): `tr(C X γ⁻/2) · (i/den(p)) (i g) (n·p) γ⁺` with
`X = 2u̸v̸k̸ − 2k̸v̸u̸ + (2−d)v̸k̸u̸`, `(u, v) = (p₅, p₇)`, `p = p₂` on `vertexLeft` and `(u, v) = (p₇, p₈)`,
`p = p₆` on the antiquark graph (one shape for both, so [R.15a.3.p3.h5zz8] applies to both). -/
theorem vertexLeftQ_amp_T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir (cond a 8 5) = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d (GE.pairPieceLines t H η .metric (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) [cond a (0, 3) (1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) a₀ b₀ =
      Matrix.trace (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H (cond a 8 5)) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom (cond a 7 5) H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom (cond a 8 7) H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom (cond a 8 7) H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom (cond a 7 5) H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom (cond a 8 7) H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom (cond a 7 5) H.loops))))) *
          ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((Complex.I / Model.SM.feynmanDenom true (GE.sqD t H (cond a 6 2)) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom (cond a 6 2) H.loops) : ℂ)) •
          DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) a₀ b₀ := by
  rw [vertexLeftQ_pairNestAmpD, vertexLeftQ_hard_T1V a f t H η d c k hins hres h5 h7,
    vertexLeftQ_outer a f t H η d .metric c _ hins hres]
  cases a <;> rfl

/-- **[R.15a.3.p3.h5zz8] The trace of the `T₁V` hard matrix** ([R.15a.3.p3.h5zz7]) by
[R.15a.3.p3.h5zz6], `n̄ = (1, 0, 0)` (`γ⁻`): `tr(X γ⁻/2) = 2 (2 t(p₅,p₇,k) − 2 t(k,p₇,p₅) +
(2−d) t(p₇,k,p₅))`, `t(a,b,c) = a·b c·n̄ − a·c b·n̄ + a·n̄ b·c`. -/
theorem trace_T1V_hard (p₅ p₇ k : LC) (d : ℂ) :
    Matrix.trace (((2 : ℂ) • (DiracModel4.γ (GE.cvec p₅) * DiracModel4.γ (GE.cvec p₇) *
          DiracModel4.γ (GE.cvec k)) -
        (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec p₇) *
          DiracModel4.γ (GE.cvec p₅)) +
        (2 - d) • (DiracModel4.γ (GE.cvec p₇) * DiracModel4.γ (GE.cvec k) *
          DiracModel4.γ (GE.cvec p₅))) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) =
      2 * (2 * ((LC.dot p₅ p₇ : ℂ) * (LC.dot k ⟨1, 0, 0⟩ : ℂ) -
            (LC.dot p₅ k : ℂ) * (LC.dot p₇ ⟨1, 0, 0⟩ : ℂ) +
            (LC.dot p₅ ⟨1, 0, 0⟩ : ℂ) * (LC.dot p₇ k : ℂ)) -
          2 * ((LC.dot k p₇ : ℂ) * (LC.dot p₅ ⟨1, 0, 0⟩ : ℂ) -
            (LC.dot k p₅ : ℂ) * (LC.dot p₇ ⟨1, 0, 0⟩ : ℂ) +
            (LC.dot k ⟨1, 0, 0⟩ : ℂ) * (LC.dot p₇ p₅ : ℂ)) +
          (2 - d) * ((LC.dot p₇ k : ℂ) * (LC.dot p₅ ⟨1, 0, 0⟩ : ℂ) -
            (LC.dot p₇ p₅ : ℂ) * (LC.dot k ⟨1, 0, 0⟩ : ℂ) +
            (LC.dot p₇ ⟨1, 0, 0⟩ : ℂ) * (LC.dot k p₅ : ℂ))) := by
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  rw [hD, Matrix.mul_smul, Matrix.trace_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, trace_gamma_four, trace_gamma_four, trace_gamma_four]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz10] The `T₀T₁V` hard matrix with the gluon coefficient** ([R.15a.3.p3.h5zc],
[R.15a.3.p3.h5x]): with a single gluon term `(c, n̸, −k̸)` at `4` the hard matrix [GE.E24x] of the
metric photon mode is `c` times the flat matrix of `E[1..7]` (closed form [R.15a.3.p3.h5zt]). -/
theorem vertexLeft_pairHardMatD_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))]) (μT : Fin 12 → Fin 4) :
    GE.pairHardMatD t H η d .metric [0, 2, 5, 7, 10] μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  rw [vertexLeft_pairHardMatD f t H η d .metric _ _ hg μT, vertexLeft_pairHardLineD,
    vertexLeft_hard_T0T1V f t H hx η d c k hins hres h5 h7]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  generalize hY : GE.fsmul c
      ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_idx7_lT2 H hx]
  push_cast
  module

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz10]** [R.15a.3.p3.h5zz10] on the antiquark graph `vertexLeftQ true f`: the hard
matrix of the reversed chain is `c` times the flat matrix of `E[1..7]` (closed form
[R.15a.3.p3.h5zt], mirrored). -/
theorem antiVertexLeft_pairHardMatD_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))])
    (μT : Fin (CtGraphs.vertexLeftQ true f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d .metric [1, 11, 8, 6, 3] μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  rw [vertexLeftQ_pairHardMatD true f t H η d .metric _ _ hg μT,
    show GE.pairHardLineD t H η .metric [1, 11, 8, 6, 3] _ = _ from
      vertexLeftQ_pairHardLineD true f t H η .metric _,
    antiVertexLeft_hard_T0T1V f t H hx η d c k hins hres h8 h7]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.cond_true]
  generalize hY : GE.fsmul c
      ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7,
      FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_idx7_lT2_rev H hx]
  push_cast
  module

/-- **[R.15a.3.p3.h5zz10]** [R.15a.3.p3.h5zz10] over `vertexLeftQ a f` (`cases a`). -/
theorem vertexLeftQ_pairHardMatD_T0T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir (cond a 8 5) = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))])
    (μT : Fin (CtGraphs.vertexLeftQ a f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d .metric (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  cases a
  · exact vertexLeft_pairHardMatD_T0T1V f t H hx η d c k hins hres h5 h7 hg μT
  · exact antiVertexLeft_pairHardMatD_T0T1V f t H hx η d c k hins hres h5 h7 hg μT

/-- **[R.15a.3.p3.h5zz11] Six-gamma trace by expansion along the first vector** (assembly step A1,
for `tr(E[1..7] γ⁻/2)` of [R.15a.3.p3.h5zt]): `tr(a̸b̸c̸e̸f̸g̸) = a·b tr(c̸e̸f̸g̸) − a·c tr(b̸e̸f̸g̸) +
a·e tr(b̸c̸f̸g̸) − a·f tr(b̸c̸e̸g̸) + a·g tr(b̸c̸e̸f̸)` in any Dirac trace model. -/
theorem DiracTraceRules.tr_six_expand {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*}
    [Ring A] [Algebra ℂ A] (D : DiracTraceRules d V A) (a b c e f g : V) :
    D.tr (D.γ a * D.γ b * D.γ c * D.γ e * D.γ f * D.γ g) =
      D.g a b * D.tr (D.γ c * D.γ e * D.γ f * D.γ g) - D.g a c * D.tr (D.γ b * D.γ e * D.γ f * D.γ g) +
        D.g a e * D.tr (D.γ b * D.γ c * D.γ f * D.γ g) -
        D.g a f * D.tr (D.γ b * D.γ c * D.γ e * D.γ g) +
        D.g a g * D.tr (D.γ b * D.γ c * D.γ e * D.γ f) := by
  have sw : ∀ x (X : A), D.γ a * (D.γ x * X) = (2 * D.g a x) • X - D.γ x * (D.γ a * X) := by
    intro x X
    rw [← mul_assoc, D.slash_mul_slash, sub_mul, mul_assoc, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have sw1 : D.γ a * D.γ g = (2 * D.g a g) • (1 : A) - D.γ g * D.γ a := by
    rw [D.slash_mul_slash, Algebra.algebraMap_eq_smul_one]
  have key : D.γ a * (D.γ b * (D.γ c * (D.γ e * (D.γ f * D.γ g)))) =
      (2 * D.g a b) • (D.γ c * (D.γ e * (D.γ f * D.γ g))) -
        (2 * D.g a c) • (D.γ b * (D.γ e * (D.γ f * D.γ g))) +
        (2 * D.g a e) • (D.γ b * (D.γ c * (D.γ f * D.γ g))) -
        (2 * D.g a f) • (D.γ b * (D.γ c * (D.γ e * D.γ g))) +
        (2 * D.g a g) • (D.γ b * (D.γ c * (D.γ e * D.γ f))) -
        D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * D.γ a)))) := by
    rw [sw b, sw c, sw e, sw f, sw1]
    simp only [mul_sub, mul_smul_comm, mul_one]
    abel
  have hcyc : D.tr (D.γ b * (D.γ c * (D.γ e * (D.γ f * (D.γ g * D.γ a))))) =
      D.tr (D.γ a * (D.γ b * (D.γ c * (D.γ e * (D.γ f * D.γ g))))) := by
    rw [D.tr_mul_comm (D.γ a)]
    simp only [mul_assoc]
  have ht := congrArg D.tr key
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hcyc] at ht
  simp only [mul_assoc]
  linear_combination ht / 2

/-- **[R.15a.3.p3.h5zz9] The base term satisfies the term hypotheses** of [R.15a.3.p3.h5z6],
[R.15a.3.p3.h5zh], [R.15a.3.p3.h5zz4], [R.15a.3.p3.h5zz5]: no pair projection, identity line
substitutions, trivial insertions ([GE.12a]). -/
theorem GE.Term.base_hyps {Γ : CutGraph nf} (k : GE.Kin nf) (R : GE.MomentumRouting Γ) :
    (GE.Term.base k R).pairProj = [] ∧ (∀ h, (GE.Term.base k R).lsub h = GE.MomSub.id _) ∧
      ∀ h, (GE.Term.base k R).ins h = 1 :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

end DISFact
