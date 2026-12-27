import DISFact.Assembly.UVCancelVertexLeftProduct

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: per-σ scalar forms (B62, A1–A4)

The six-gamma trace of the `4 × 4` model, the `labelsPaired` guard of [GE.E26e] for `T₁V`, and the
pre-integrands of `T₁V` and `T₀T₁V` on `vertexLeft` as a sum over assignments of a scalar times the
target matrix element of `γ⁺`.
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz12] Six-gamma trace of the `4 × 4` model** (assembly step A1,
[R.15a.3.p3.h5zz11] with [R.15a.3.p3.h5zz6]): `tr(a̸b̸c̸e̸f̸g̸)` in light-cone dot products. -/
theorem trace_gamma_six (a b c e f g : LC) :
    Matrix.trace (DiracModel4.γ (GE.cvec a) * DiracModel4.γ (GE.cvec b) *
        DiracModel4.γ (GE.cvec c) * DiracModel4.γ (GE.cvec e) * DiracModel4.γ (GE.cvec f) *
        DiracModel4.γ (GE.cvec g)) =
      (LC.dot a b : ℂ) * (4 * ((LC.dot c e : ℂ) * (LC.dot f g : ℂ) - (LC.dot c f : ℂ) * (LC.dot e g : ℂ) +
          (LC.dot c g : ℂ) * (LC.dot e f : ℂ))) -
        (LC.dot a c : ℂ) * (4 * ((LC.dot b e : ℂ) * (LC.dot f g : ℂ) -
          (LC.dot b f : ℂ) * (LC.dot e g : ℂ) + (LC.dot b g : ℂ) * (LC.dot e f : ℂ))) +
        (LC.dot a e : ℂ) * (4 * ((LC.dot b c : ℂ) * (LC.dot f g : ℂ) -
          (LC.dot b f : ℂ) * (LC.dot c g : ℂ) + (LC.dot b g : ℂ) * (LC.dot c f : ℂ))) -
        (LC.dot a f : ℂ) * (4 * ((LC.dot b c : ℂ) * (LC.dot e g : ℂ) -
          (LC.dot b e : ℂ) * (LC.dot c g : ℂ) + (LC.dot b g : ℂ) * (LC.dot c e : ℂ))) +
        (LC.dot a g : ℂ) * (4 * ((LC.dot b c : ℂ) * (LC.dot e f : ℂ) -
          (LC.dot b e : ℂ) * (LC.dot c f : ℂ) + (LC.dot b f : ℂ) * (LC.dot c e : ℂ))) := by
  have h := DiracTraceRules.tr_six_expand GE.D4 (GE.cvec a) (GE.cvec b) (GE.cvec c) (GE.cvec e)
    (GE.cvec f) (GE.cvec g)
  simp only [GE.D4, DiracModelD.rules, Matrix.traceLinearMap_apply, GE.g_cvec, trace_gamma_four] at h
  exact h

/-- **[R.15a.3.p3.h5zz13] The `labelsPaired` guard of [GE.E26e] for `T₁V`** on `vertexLeft`
(single gluon term at `4`, either photon mode): every Lorentz label of the two pieces occurs twice
(the photon labels sit in the hard piece; the gluon ends are vectors). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexLeft_labelsPaired_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC) (x : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    (GE.pairPieceLines t H η pm [0, 2, 5, 7, 10] [(1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]).all GE.labelsPaired = true := by
  rw [vertexLeft_pairPieceLines]
  cases pm <;>
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7,
      GE.labelsPaired, GE.gPlusLine]

/-- **[R.15a.3.p3.h5zz13] The `labelsPaired` guard of [GE.E26e] for `T₁V`** on `vertexLeft`
(single gluon term at `4`, either photon mode): every Lorentz label of the two pieces occurs twice
(the photon labels sit in the hard piece; the gluon ends are vectors). -/
theorem vertexLeft_labelsPaired_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    (GE.pairPieceLines t H η pm [0, 2, 5, 7, 10] [(1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]).all GE.labelsPaired = true :=
  vertexLeft_labelsPaired_T1V_lin f t H η pm c k (GE.ltCoeff t H.dir 4) hins hres h5 h7

/-- **[R.15a.3.p3.h5zz13]** [R.15a.3.p3.h5zz13] on the antiquark graph `vertexLeftQ true f` (reversed
chain `1, 11, 8, 6, 3`, cut `(0, 3)`). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexLeft_labelsPaired_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC) (x : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    (GE.pairPieceLines t H η pm [1, 11, 8, 6, 3] [(0, 3)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]).all GE.labelsPaired = true := by
  rw [show GE.pairPieceLines t H η pm [1, 11, 8, 6, 3] [(0, 3)] _ = _ from
    vertexLeftQ_pairPieceLines true f t H η pm _]
  simp only [Bool.cond_true]
  cases pm <;>
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7,
      GE.labelsPaired, GE.gPlusLine, FieldKind.dual]

/-- **[R.15a.3.p3.h5zz13]** [R.15a.3.p3.h5zz13] on the antiquark graph `vertexLeftQ true f` (reversed
chain `1, 11, 8, 6, 3`, cut `(0, 3)`). -/
theorem antiVertexLeft_labelsPaired_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    (GE.pairPieceLines t H η pm [1, 11, 8, 6, 3] [(0, 3)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]).all GE.labelsPaired = true :=
  antiVertexLeft_labelsPaired_T1V_lin f t H η pm c k (GE.ltCoeff t H.dir 4) hins hres h8 h7

/-- **[R.15a.3.p3.h5zz13]** [R.15a.3.p3.h5zz13] over `vertexLeftQ a f` (`cases a`). -/
theorem vertexLeftQ_labelsPaired_T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (pm : GE.PhotonMode) (c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir (cond a 8 5) = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    (GE.pairPieceLines t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) [cond a (0, 3) (1, 4)]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]).all GE.labelsPaired = true := by
  cases a
  · exact vertexLeft_labelsPaired_T1V f t H η pm c k hins hres h5 h7
  · exact antiVertexLeft_labelsPaired_T1V f t H η pm c k hins hres h5 h7

/-- **[R.15a.3.p3.h5zz14] The `T₁V` pre-integrand per assignment** (assembly step A2) on
`vertexLeft` ([R.15a.3.p3.h5u], [R.15a.3.p3.h5zb], [R.15a.3.p3.h5zz13], [R.15a.3.p3.h5zz7],
[R.15a.3.p3.h5zv], [R.15a.3.p3.h5zf]): with the single K-gluon term `(c, n̸, −k̸)` at `4`
([R.15a.3.p3.h5z9]), each assignment contributes colour · target · `c (−a tr(C X γ⁻/2) +
b tr(C X' γ⁻/2)) · O · γ⁺[σ 1, σ 0]`, `X` the metric and `X'` the momenta hard matrix, `O` the outer
scalar `(i/den p₂)(i·4π)(n·p₂)`. -/
theorem vertexLeft_preIntegrandD_T1V_scalar (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t₁.ins h = 1) (hres : ∀ e, t₁.res e = none) (h5 : GE.ltCoeff t₁.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t₁.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₁.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₁.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₁ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (c * ((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) *
                Matrix.trace (((Complex.I * (t₁.factorTerm.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
                    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t₁.factorTerm H 5) η *
                      (Complex.I * (t₁.factorTerm.kin.charge f : ℂ))))) •
                  ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 5 H.loops)) *
                      DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
                    (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops)) *
                      DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 5 H.loops))) +
                    (2 - d) • (DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
                      DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 5 H.loops))))) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
              (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 *
                Matrix.trace (((Complex.I * (t₁.factorTerm.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
                    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t₁.factorTerm H 5) η *
                      (Complex.I * (t₁.factorTerm.kin.charge f : ℂ))))) •
                  (DiracModel4.γ (GE.cvec t₁.factorTerm.kin.projectorP) * DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops)) *
                    DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 5 H.loops)) *
                    DiracModel4.γ (GE.cvec t₁.factorTerm.kin.projectorP))) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) *
              ((Complex.I / Model.SM.feynmanDenom true (GE.sqD t₁.factorTerm H 2) η *
                (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t₁.factorTerm.propMom 2 H.loops) : ℂ)) •
              DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) := by
  rw [(vertexLeft_preIntegrandD f hb hpdf h₀ h₁ h₂ H η d).1]
  obtain ⟨p1, -⟩ := vertexLeft_pairProj f hb h₀ h₁ h₂
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexLeft f) [0, 2, 5, 7, 10] t₁.pairProj =
      some [(1, 4)] := by
    rw [p1, GE.pairCuts_singleton]
    rfl
  have hl : ([0, 2, 5, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  simp only [GE.preIntegrandPPN, hcut, hl, List.head?_cons]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 10 = 1 from rfl]
  rw [vertexLeft_chs f t₁.factorTerm H η _ hg]
  simp only [List.all_cons, List.all_nil, vertexLeft_labelsPaired_T1V f t₁.factorTerm H η _ c k hins hres h5 h7,
    Bool.and_true, if_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  rw [vertexLeft_pairNestAmpD, vertexLeft_pairNestAmpD, vertexLeft_hard_T1V f t₁.factorTerm H η d c k hins hres h5 h7,
    vertexLeft_hard_T1V_momenta f t₁.factorTerm H η d c k hins hres h5 h7, vertexLeft_outer f t₁.factorTerm H η d .metric c _ hins hres,
    vertexLeft_outer f t₁.factorTerm H η d .momenta c _ hins hres]
  try simp only [CtGraphs.colorFactorD_factorTerm, show t₁.factorTerm.kin.Q = t₁.kin.Q from rfl,
    show t₁.factorTerm.kin.i = t₁.kin.i from rfl]
  ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz14]** [R.15a.3.p3.h5zz14] on the antiquark graph `vertexLeftQ true f` (reversed
chain, cut `(0, 3)`): the hard matrices read `(p₇, p₈)` for `(p₅, p₇)`, the outer scalar
`(i/den p₆)(i·4π)(n·p₆)`, and the target entry is `γ⁺[σ 0, σ 1]` (label order reversed against
`vertexLeft`; a common factor of `T₁V` and `T₀T₁V`). -/
theorem antiVertexLeft_preIntegrandD_T1V_scalar (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t₁.ins h = 1) (hres : ∀ e, t₁.res e = none) (h8 : GE.ltCoeff t₁.factorTerm H.dir 8 = 0) (h7 : GE.ltCoeff t₁.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₁.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₁.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₁ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (c * ((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) *
                Matrix.trace (((Complex.I * (t₁.factorTerm.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
                    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t₁.factorTerm H 8) η *
                      (Complex.I * (t₁.factorTerm.kin.charge f : ℂ))))) •
                  ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops)) *
                      DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k)) -
                    (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 8 H.loops)) *
                      DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops))) +
                    (2 - d) • (DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) *
                      DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops))))) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
              (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 *
                Matrix.trace (((Complex.I * (t₁.factorTerm.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
                    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t₁.factorTerm H 8) η *
                      (Complex.I * (t₁.factorTerm.kin.charge f : ℂ))))) •
                  (DiracModel4.γ (GE.cvec t₁.factorTerm.kin.projectorP) * DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 8 H.loops)) *
                    DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t₁.factorTerm.propMom 7 H.loops)) *
                    DiracModel4.γ (GE.cvec t₁.factorTerm.kin.projectorP))) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) *
              ((Complex.I / Model.SM.feynmanDenom true (GE.sqD t₁.factorTerm H 6) η *
                (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t₁.factorTerm.propMom 6 H.loops) : ℂ)) •
              DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))
                (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
                (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) := by
  rw [(vertexLeftQ_preIntegrandD true f hb hpdf h₀ h₁ h₂ H η d).1]
  obtain ⟨p1, -⟩ := vertexLeftQ_pairProj true f hb h₀ h₁ h₂
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexLeftQ true f) [1, 11, 8, 6, 3] t₁.pairProj =
      some [(0, 3)] := by
    rw [p1, GE.pairCuts_singleton]
    rfl
  have hl : ([1, 11, 8, 6, 3] : List (Fin (CtGraphs.vertexLeftQ true f).g.nH)).getLast? = some 3 := rfl
  simp only [Bool.cond_true, GE.preIntegrandPPN, hcut, hl, List.head?_cons]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 3 = 0 from rfl]
  rw [vertexLeftQ_chs true f t₁.factorTerm H η _ hg]
  simp only [List.all_cons, List.all_nil, antiVertexLeft_labelsPaired_T1V f t₁.factorTerm H η _ c k hins hres h8 h7,
    Bool.and_true, if_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  have hA := fun pm => vertexLeftQ_pairNestAmpD true f t₁.factorTerm H η d pm
  simp only [Bool.cond_true] at hA
  rw [hA, hA, antiVertexLeft_hard_T1V f t₁.factorTerm H η d c k hins hres h8 h7,
    antiVertexLeft_hard_T1V_momenta f t₁.factorTerm H η d c k hins hres h8 h7,
    antiVertexLeft_outer f t₁.factorTerm H η d .metric c _ hins hres,
    antiVertexLeft_outer f t₁.factorTerm H η d .momenta c _ hins hres]
  try simp only [CtGraphs.colorFactorD_factorTerm, show t₁.factorTerm.kin.Q = t₁.kin.Q from rfl,
    show t₁.factorTerm.kin.i = t₁.kin.i from rfl]
  ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz15] The `T₀T₁V` hard matrix with the gluon coefficient, momenta photon
mode** (as [R.15a.3.p3.h5zz10]; closed form [R.15a.3.p3.h5zu]). -/
theorem vertexLeft_pairHardMatD_T0T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))]) (μT : Fin 12 → Fin 4) :
    GE.pairHardMatD t H η d .momenta [0, 2, 5, 7, 10] μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  rw [vertexLeft_pairHardMatD f t H η d .momenta _ _ hg μT, vertexLeft_pairHardLineD,
    vertexLeft_hard_T0T1V_momenta f t H hx η d c k hins hres h5 h7]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  generalize hY : GE.fsmul c
      ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_vec7_lT2 H hx]
  push_cast
  module

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zz15]** The `T₀T₁V` hard matrix with the gluon coefficient, momenta photon
mode** on the antiquark graph `vertexLeftQ true f` (reversed chain; closed form [R.15a.3.p3.h5zu], mirrored). -/
theorem antiVertexLeft_pairHardMatD_T0T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hg : GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k)))]) 
    (μT : Fin (CtGraphs.vertexLeftQ true f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d .momenta [1, 11, 8, 6, 3] μT =
      c • GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) := by
  rw [vertexLeftQ_pairHardMatD true f t H η d .momenta _ _ hg μT,
    show GE.pairHardLineD t H η .momenta [1, 11, 8, 6, 3] _ = _ from
      vertexLeftQ_pairHardLineD true f t H η .momenta _,
    antiVertexLeft_hard_T0T1V_momenta f t H hx η d c k hins hres h8 h7]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.cond_true]
  generalize hY : GE.fsmul c
      ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7,
      FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_vec7_lT2_rev H hx]
  push_cast
  module

/-- **[R.15a.3.p3.h5zz16] The `T₀T₁V` pre-integrand per assignment** (assembly step A3) on
`vertexLeft` ([R.15a.3.p3.h5z6], [R.15a.3.p3.h5zz10], [R.15a.3.p3.h5zz15], [R.15a.3.p3.h5zi]): with
the single K-gluon term `(c, n̸, −k̸)` at `4` (`k = k̂`, [R.15a.3.p3.h5z9]), each assignment
contributes `T₁V`'s colour · target · `c (−a tr(M γ⁻/2) + b tr(M' γ⁻/2)) · (γ⁺/2)[σ 1, σ 0]`,
`M`, `M'` the flat matrices of `E[1..7]` (closed forms [R.15a.3.p3.h5zt], [R.15a.3.p3.h5zu]). -/
theorem vertexLeft_preIntegrandD_T0T1V_scalar (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins : ∀ h, t₂.ins h = 1) (hres : ∀ e, t₂.res e = none) (h5 : GE.ltCoeff t₂.factorTerm H.dir 5 = 0)
    (h7 : GE.ltCoeff t₂.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₂.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (c * ((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) *
                Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t₂.factorTerm H η .metric [0, 2, 5, 7, 10]
                    [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
                      .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
              (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 *
                Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t₂.factorTerm H η .momenta [0, 2, 5, 7, 10]
                    [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
                      .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) *
              ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) := by
  rw [vertexLeft_preIntegrandD_trace (hres := hres₁) f hb hpdf h₀ h₁ h₂ H η d, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [vertexLeft_pairHardMatD_T0T1V f t₂.factorTerm H hx η d c k hins hres h5 h7 hg,
    vertexLeft_pairHardMatD_T0T1V_momenta f t₂.factorTerm H hx η d c k hins hres h5 h7 hg,
    vertexLeft_outer_T0T1V f t₁ H.loops η hins₁ hres₁]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **[R.15a.3.p3.h5zz16]** [R.15a.3.p3.h5zz16] on the antiquark graph `vertexLeftQ true f`
(reversed chain; target entry `(γ⁺/2)[σ 0, σ 1]`, the same label order as [R.15a.3.p3.h5zz14]'s
antiquark form). -/
theorem antiVertexLeft_preIntegrandD_T0T1V_scalar (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins : ∀ h, t₂.ins h = 1) (hres : ∀ e, t₂.res e = none) (h8 : GE.ltCoeff t₂.factorTerm H.dir 8 = 0)
    (h7 : GE.ltCoeff t₂.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₂.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (c * ((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) *
                Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t₂.factorTerm H η .metric [1, 11, 8, 6, 3]
                    [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
                      .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
              (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 *
                Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t₂.factorTerm H η .momenta [1, 11, 8, 6, 3]
                    [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
                      .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) *
              ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
                (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
                (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) := by
  have hO := vertexLeftQ_outer_T0T1V true f t₁ H.loops η hins₁ hres₁
  rw [vertexLeftQ_preIntegrandD_trace (hres := hres₁) true f hb hpdf h₀ h₁ h₂ H η d, Finset.mul_sum, Finset.mul_sum]
  simp only [Bool.cond_true] at hO ⊢
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [antiVertexLeft_pairHardMatD_T0T1V f t₂.factorTerm H hx η d c k hins hres h8 h7 hg,
    antiVertexLeft_pairHardMatD_T0T1V_momenta f t₂.factorTerm H hx η d c k hins hres h8 h7 hg, hO]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **[R.15a.3.p3.h5zz17] The `T₁V` scalar per assignment** ([R.15a.3.p3.h5zz14]): gluon
coefficient `c` times the photon-mode combination `−a tr(C X γ⁻/2) + b tr(C X' γ⁻/2)` of the hard traces
times the outer scalar `(i/den p₂)(i·4π)(n·p₂)` (the factor of `γ⁺`); `ab = (a, b)` the photon split. -/
noncomputable def vertexLeftS1 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) : ℂ :=
  let C : ℂ := Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η * (Complex.I * (t.kin.charge f : ℂ))))
  c * ((-ab.1) * Matrix.trace ((C • ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
          DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
        (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
          DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
        (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
          DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
      ab.2 * Matrix.trace ((C • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
          DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
          DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η *
      (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 2 H.loops) : ℂ))

/-- **[R.15a.3.p3.h5zz17]** The `T₁V` scalar per assignment on the antiquark graph `vertexLeftQ true f`
([R.15a.3.p3.h5zz14], antiquark form): the hard traces read `(p₇, p₈)` for `(p₅, p₇)`, the outer scalar
`(i/den p₆)(i·4π)(n·p₆)`. -/
noncomputable def antiVertexLeftS1 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) : ℂ :=
  let C : ℂ := Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η * (Complex.I * (t.kin.charge f : ℂ))))
  c * ((-ab.1) * Matrix.trace ((C • ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
          DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k)) -
        (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) *
          DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
        (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) *
          DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
      ab.2 * Matrix.trace ((C • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
          DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) *
          DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η *
      (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 6 H.loops) : ℂ))

/-- **[R.15a.3.p3.h5zz18] The `T₀T₁V` scalar per assignment** ([R.15a.3.p3.h5zz16]): gluon
coefficient `c` times `−a tr(M γ⁻/2) + b tr(M' γ⁻/2)`, `M`, `M'` the flat matrices of `E[1..7]` (the
factor of `γ⁺/2`). -/
noncomputable def vertexLeftS2 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) : ℂ :=
  c * ((-ab.1) * Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
      ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) +
    ab.2 * Matrix.trace (GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) *
      ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))))

/-- **[R.15a.3.p3.h5zz19] `F − G` per assignment** (assembly step A4, first part) on
`vertexLeft`: by [R.15a.3.p3.h5zz14] and [R.15a.3.p3.h5zz16] the two pre-integrands share the label,
colour and target factors and the target matrix element of `γ⁺`; their difference is
`Σσ colour · target · (S₁ − S₂/2) · γ⁺[σ 1, σ 0]` ([R.15a.3.p3.h5zz17], [R.15a.3.p3.h5zz18]). -/
theorem vertexLeft_preIntegrandD_sub (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c₁ c₂ : ℂ)
    (k₁ k₂ : LC) (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins₂ : ∀ h, t₂.ins h = 1) (hres₂ : ∀ e, t₂.res e = none)
    (h5₁ : GE.ltCoeff t₁.factorTerm H.dir 5 = 0) (h7₁ : GE.ltCoeff t₁.factorTerm H.dir 7 = 0)
    (h5₂ : GE.ltCoeff t₂.factorTerm H.dir 5 = 0) (h7₂ : GE.ltCoeff t₂.factorTerm H.dir 7 = 0)
    (hg₁ : GE.gluonTermsD t₁.factorTerm H η 4 = [(c₁, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₁.factorTerm H 4 k₁)))])
    (hg₂ : GE.gluonTermsD t₂.factorTerm H η 4 = [(c₂, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k₂)))]) :
    GE.preIntegrandD t₁ H η d - GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            ((vertexLeftS1 f t₁.factorTerm H η d c₁ k₁ (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) -
                vertexLeftS2 f t₂.factorTerm H η d c₂ k₂
                  (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) / 2) *
              DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) := by
  rw [vertexLeft_preIntegrandD_T1V_scalar f hb hpdf h₀ h₁ h₂ H η d c₁ k₁ hins₁ hres₁ h5₁ h7₁ hg₁,
    vertexLeft_preIntegrandD_T0T1V_scalar f hb hpdf h₀ h₁ h₂ H hx η d c₂ k₂ hins₁ hres₁ hins₂ hres₂ h5₂ h7₂ hg₂,
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  simp only [vertexLeftS1, vertexLeftS2, Matrix.smul_apply, smul_eq_mul, hD]
  ring

/-- **[R.15a.3.p3.h5zz20] The DIS base term satisfies the term hypotheses** (step 6 of the B62
assembly): the term of [GE.19] is `Term.base` with the UV subtraction list set (`uvSub := uvSubsOf R`),
so [R.15a.3.p3.h5zz9] holds for it as well (the update does not touch `pairProj`, `lsub`, `ins`,
`gnum`); the hypotheses of [R.15a.3.p3.h5z9] (no K-mark at `4`), [R.15a.3.p3.h5zh] and
[R.15a.3.p3.h5zz14]/[R.15a.3.p3.h5zz16] follow, and the DIS kinematics has no PDF. -/
theorem GE.Term.base_uvSub_hyps {Γ : CutGraph nf} (k : GE.Kin nf) (R : GE.MomentumRouting Γ)
    (U : List (GE.UVSub Γ)) :
    ({ GE.Term.base k R with uvSub := U } : GE.Term Γ).pairProj = [] ∧
      (∀ h, ({ GE.Term.base k R with uvSub := U } : GE.Term Γ).lsub h = GE.MomSub.id _) ∧
      ({ GE.Term.base k R with uvSub := U } : GE.Term Γ).ins = (fun _ => 1) ∧
      ∀ h, ({ GE.Term.base k R with uvSub := U } : GE.Term Γ).gnum h = .feynman :=
  ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- **[R.15a.3.p3.h5zz21] The DIS kinematics has no PDF** ([GE.19]): the hypothesis `hpdf` of
[R.15a.3.p3.h5u], [R.15a.3.p3.h5zz14], [R.15a.3.p3.h5zz16] for the base term of [GE.19]. -/
theorem GE.disKin_pdf (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) : (GE.disKin th ct T i x Q μ).pdf = none :=
  rfl

/-- **[R.15a.3.p3.h5zz22] The four-gamma trace polynomial** of [R.15a.3.p3.h5zz6]:
`4 (a·b c·e − a·c b·e + a·e b·c)` in light-cone dot products. -/
noncomputable def lcTr4 (a b c e : LC) : ℂ :=
  4 * ((LC.dot a b : ℂ) * (LC.dot c e : ℂ) - (LC.dot a c : ℂ) * (LC.dot b e : ℂ) +
    (LC.dot a e : ℂ) * (LC.dot b c : ℂ))

/-- **[R.15a.3.p3.h5zz22]** The six-gamma trace polynomial of [R.15a.3.p3.h5zz12]: expansion along
`a` into four-gamma traces [R.15a.3.p3.h5zz11]. -/
noncomputable def lcTr6 (a b c e f g : LC) : ℂ :=
  (LC.dot a b : ℂ) * lcTr4 c e f g - (LC.dot a c : ℂ) * lcTr4 b e f g +
    (LC.dot a e : ℂ) * lcTr4 b c f g - (LC.dot a f : ℂ) * lcTr4 b c e g +
    (LC.dot a g : ℂ) * lcTr4 b c e f

/-- **[R.15a.3.p3.h5zz22]** [R.15a.3.p3.h5zz6] and [R.15a.3.p3.h5zz12] with [R.15a.3.p3.h5zz22]'s
polynomials. -/
theorem trace_gamma_four_six (a b c e f g : LC) :
    Matrix.trace (DiracModel4.γ (GE.cvec a) * DiracModel4.γ (GE.cvec b) *
        DiracModel4.γ (GE.cvec c) * DiracModel4.γ (GE.cvec e)) = lcTr4 a b c e ∧
    Matrix.trace (DiracModel4.γ (GE.cvec a) * DiracModel4.γ (GE.cvec b) *
        DiracModel4.γ (GE.cvec c) * DiracModel4.γ (GE.cvec e) * DiracModel4.γ (GE.cvec f) *
        DiracModel4.γ (GE.cvec g)) = lcTr6 a b c e f g :=
  ⟨trace_gamma_four a b c e, trace_gamma_six a b c e f g⟩

/-- **[R.15a.3.p3.h5zz23] The `T₁V` scalar in dot products** (assembly step A4, `T₁V` side):
[R.15a.3.p3.h5zz17] with the traces evaluated by [R.15a.3.p3.h5zz22] (`n̄ = (1, 0, 0)`), at any `η`:
`S₁ = c (−a C ½(2 tr₄(p₅,p₇,k,n̄) − 2 tr₄(k,p₇,p₅,n̄) + (2−d) tr₄(p₇,k,p₅,n̄)) +
b C ½ tr₆(P,p₇,k,p₅,P,n̄)) · (i/den p₂)(i·4π)(n·p₂)`. -/
theorem vertexLeftS1_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) :
    vertexLeftS1 f t H η d c k ab =
      c * ((-ab.1) * ((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
            (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
              (Complex.I * (t.kin.charge f : ℂ))))) *
          ((1 / 2 : ℂ) * (2 * lcTr4 (t.propMom 5 H.loops) (t.propMom 7 H.loops) k ⟨1, 0, 0⟩ -
            2 * lcTr4 k (t.propMom 7 H.loops) (t.propMom 5 H.loops) ⟨1, 0, 0⟩ +
            (2 - d) * lcTr4 (t.propMom 7 H.loops) k (t.propMom 5 H.loops) ⟨1, 0, 0⟩))) +
        ab.2 * ((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
            (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
              (Complex.I * (t.kin.charge f : ℂ))))) *
          ((1 / 2 : ℂ) * lcTr6 t.kin.projectorP (t.propMom 7 H.loops) k (t.propMom 5 H.loops) t.kin.projectorP
            ⟨1, 0, 0⟩))) *
      (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η *
        (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 2 H.loops) : ℂ)) := by
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  have h4 := fun a b c e => (trace_gamma_four_six a b c e a a).1
  have h6 := fun a b c e f g => (trace_gamma_four_six a b c e f g).2
  simp only [vertexLeftS1, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, h4, h6, smul_eq_mul]
  ring

/-- **[R.15a.3.p3.h5zz23]** [R.15a.3.p3.h5zz23] on the antiquark graph `vertexLeftQ true f`
(`antiVertexLeftS1` in dot products). -/
theorem antiVertexLeftS1_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ) :
    antiVertexLeftS1 f t H η d c k ab =
      c * ((-ab.1) * ((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
            (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η *
              (Complex.I * (t.kin.charge f : ℂ))))) *
          ((1 / 2 : ℂ) * (2 * lcTr4 (t.propMom 7 H.loops) (t.propMom 8 H.loops) k ⟨1, 0, 0⟩ -
            2 * lcTr4 k (t.propMom 8 H.loops) (t.propMom 7 H.loops) ⟨1, 0, 0⟩ +
            (2 - d) * lcTr4 (t.propMom 8 H.loops) k (t.propMom 7 H.loops) ⟨1, 0, 0⟩))) +
        ab.2 * ((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
            (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η *
              (Complex.I * (t.kin.charge f : ℂ))))) *
          ((1 / 2 : ℂ) * lcTr6 t.kin.projectorP (t.propMom 8 H.loops) k (t.propMom 7 H.loops) t.kin.projectorP
            ⟨1, 0, 0⟩))) *
      (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η *
        (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 6 H.loops) : ℂ)) := by
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  have h4 := fun a b c e => (trace_gamma_four_six a b c e a a).1
  have h6 := fun a b c e f g => (trace_gamma_four_six a b c e f g).2
  simp only [antiVertexLeftS1, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, h4, h6, smul_eq_mul]
  ring

end DISFact
