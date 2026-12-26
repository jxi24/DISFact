import DISFact.Assembly.UVCancelVertexLeftFlat

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: hard matrices in closed form (B62)

Continues `UVCancelVertexLeftFlat.lean`: the hard matrix `E[1..7]` of `T₀T₁V` (two `l̸_T` atoms,
one `l_reg²` term from the CDR pair with a fresh label) in the metric and the momenta photon mode,
and `E[1..5]` of `T₁V` in the momenta mode ([R.15a.3.p3.h5zo] did the metric mode). Scheme
`H.extra = false` (`r = 0`, [GE.E24g]).
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zp]** [GE.E24g] of a line of five slashed vectors plus one `l̸_T` term in the
middle place (any coefficient): the odd `l̸_T` term drops out. -/
theorem GE.flatMatD_vec5_lT1 {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d c c' : ℂ)
    (P a b e : Fin 4 → ℂ) :
    GE.flatMatD H d [(c, [.vec P, .vec a, .vec b, .vec e, .vec P]),
        (c', [.vec P, .vec a, .lT, .vec e, .vec P])] =
      c • (DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ P) := by
  by_cases hc : c = 0 <;> by_cases hc' : c' = 0 <;> cases hx : H.extra <;>
    simp [GE.flatMatD, hc, hc', hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc,
      List.findSome?_cons]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zq]** [GE.E24g] (`r = 0`) of the metric seven-atom line
`γ^μ a̸ (b̸ | l̸_T) e̸ γ_μ (f̸ | l̸_T) g̸` (four terms): the one-`l̸_T` terms drop out; the
degree-0 part is `c₀ (2e̸a̸b̸ − 2b̸a̸e̸ + (2 − d)a̸b̸e̸) f̸ g̸`; the two-`l̸_T` term gives
`l_reg² c₃/(d − 2) (γ^ν … γ_ν − n̸ … n̸̄ − n̸̄ … n̸)` with a fresh label `ν`, reduced. -/
theorem GE.flatMatD_idx7_lT2 {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = false)
    (d c₀ c₁ c₂ c₃ : ℂ) (a b e f g : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.idx 12, .vec a, .vec b, .vec e, .idx 12, .vec f, .vec g]),
        (c₁, [.idx 12, .vec a, .vec b, .vec e, .idx 12, .lT, .vec g]),
        (c₂, [.idx 12, .vec a, .lT, .vec e, .idx 12, .vec f, .vec g]),
        (c₃, [.idx 12, .vec a, .lT, .vec e, .idx 12, .lT, .vec g])] =
      c₀ • ((2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ f * DiracModel4.γ g) - (2 : ℂ) • (DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ f * DiracModel4.γ g) +
          (2 - d) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ f * DiracModel4.γ g)) +
        (H.lsq : ℂ) • (c₃ / (d - 2)) •
          ((2 * (d - 2)) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ g) + ((d - 2) * (d - 4)) • (DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ g) -
            (2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ FourD.nP * DiracModel4.γ FourD.nM * DiracModel4.γ g) +
            (2 : ℂ) • (DiracModel4.γ FourD.nP * DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ FourD.nM * DiracModel4.γ g) +
            (d - 2) • (DiracModel4.γ a * DiracModel4.γ FourD.nP * DiracModel4.γ e * DiracModel4.γ FourD.nM * DiracModel4.γ g) -
            (2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ FourD.nM * DiracModel4.γ FourD.nP * DiracModel4.γ g) +
            (2 : ℂ) • (DiracModel4.γ FourD.nM * DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ FourD.nP * DiracModel4.γ g) +
            (d - 2) • (DiracModel4.γ a * DiracModel4.γ FourD.nM * DiracModel4.γ e * DiracModel4.γ FourD.nP * DiracModel4.γ g)) := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;>
    by_cases h3 : c₃ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, h2, h3, hx, Chain.uncrossSplit,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    module

/-- **[R.15a.3.p3.h5zr]** [GE.E24g] (`r = 0`) of the momenta-mode seven-atom line
`P̸ a̸ (b̸ | l̸_T) e̸ P̸ (f̸ | l̸_T) g̸` (four terms): degree 0 `c₀ P̸a̸b̸e̸P̸f̸g̸`; the two-`l̸_T` term
gives `l_reg² c₃/(d − 2) (γ^ν … γ_ν − n̸ … n̸̄ − n̸̄ … n̸)`, reduced. -/
theorem GE.flatMatD_vec7_lT2 {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = false)
    (d c₀ c₁ c₂ c₃ : ℂ) (P a b e f g : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.vec P, .vec a, .vec b, .vec e, .vec P, .vec f, .vec g]),
        (c₁, [.vec P, .vec a, .vec b, .vec e, .vec P, .lT, .vec g]),
        (c₂, [.vec P, .vec a, .lT, .vec e, .vec P, .vec f, .vec g]),
        (c₃, [.vec P, .vec a, .lT, .vec e, .vec P, .lT, .vec g])] =
      c₀ • (DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ P * DiracModel4.γ f * DiracModel4.γ g) +
        (H.lsq : ℂ) • (c₃ / (d - 2)) •
          ((2 : ℂ) • (DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ P * DiracModel4.γ e * DiracModel4.γ g) + (d - 2) • (DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ P * DiracModel4.γ g) -
            DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ FourD.nP * DiracModel4.γ e * DiracModel4.γ P * DiracModel4.γ FourD.nM * DiracModel4.γ g -
            DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ FourD.nM * DiracModel4.γ e * DiracModel4.γ P * DiracModel4.γ FourD.nP * DiracModel4.γ g) := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;>
    by_cases h3 : c₃ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, h2, h3, hx, Chain.uncrossSplit,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    module

/-- **[R.15a.3.p3.h5zs]** [GE.E24g] of a sixteen-term line whose terms `3, 4, 7, …, 16` vanish. -/
theorem GE.flatMatD_sixteen_zero {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d c₀ c₁ c₂ c₃ : ℂ)
    (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 : List (Chain.Atom (Fin 4 → ℂ))) :
    GE.flatMatD H d [(c₀, w1), (c₁, w2), (0, w3), (0, w4), (c₂, w5), (c₃, w6), (0, w7), (0, w8),
        (0, w9), (0, w10), (0, w11), (0, w12), (0, w13), (0, w14), (0, w15), (0, w16)] =
      GE.flatMatD H d [(c₀, w1), (c₁, w2), (c₂, w5), (c₃, w6)] :=
  GE.flatMatD_filter_congr H d (by simp [List.filter_cons])

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zt] The hard matrix of `T₀T₁V` in closed form** ([R.15a.3.p3.h5z6]) on
`vertexLeft`, metric photon mode, scheme `r = 0`, trivial insertions, no `l̸_T` on `L(5)`, `L(7)`
([R.15a.3.p3.h5zk]), K-gluon end `−k̸` at vertex `4`, `n̸` at vertex `3`:
`E[1..7] = V(2) L(7) V(4) L(5) V(1) L(2) V(3) = C γ^μ p̸₇ k̸ p̸₅ γ_μ p̸₂ n̸` plus the `l̸_T` parts of
`k̸` (coefficient `ltCoeff 4`) and of `p̸₂` (`ltCoeff 2`), reduced by [R.15a.3.p3.h5zq]
(`C = (i e_f)² (i g)² (i/den(p₅)) (i/den(p₂))`). -/
theorem vertexLeft_hard_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 2 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 2 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir)) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 2 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir))) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2) / (d - 2)) •
          ((2 * (d - 2)) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir)) + ((d - 2) * (d - 4)) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir)) -
            (2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec wilsonDir)) +
            (2 : ℂ) • (DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec wilsonDir)) +
            (d - 2) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec wilsonDir)) -
            (2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec wilsonDir)) +
            (2 : ℂ) • (DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec wilsonDir)) +
            (d - 2) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec wilsonDir))) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_idx7_lT2 H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zu] The hard matrix of `T₀T₁V`, momenta photon mode** (as
[R.15a.3.p3.h5zt], photon vertices `P̸`), reduced by [R.15a.3.p3.h5zr]. -/
theorem vertexLeft_hard_T0T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 2 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir)) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2) / (d - 2)) •
          ((2 : ℂ) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec wilsonDir)) + (d - 2) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec wilsonDir)) -
            DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec wilsonDir) -
            DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec wilsonDir)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7] at hY
  rw [← hY, GE.flatMatD_sixteen_zero, GE.flatMatD_vec7_lT2 H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

/-- **[R.15a.3.p3.h5zv] The hard matrix of `T₁V`, momenta photon mode** (as [R.15a.3.p3.h5zo],
photon vertices `P̸`, any scheme): `E[1..5] = C P̸ p̸₇ k̸ p̸₅ P̸`, the `l̸_T` part of `k̸` drops out
([R.15a.3.p3.h5zp]). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexLeft_hard_T1V_momenta_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_vec5_lT1]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zv] The hard matrix of `T₁V`, momenta photon mode** (as [R.15a.3.p3.h5zo],
photon vertices `P̸`, any scheme): `E[1..5] = C P̸ p̸₇ k̸ p̸₅ P̸`, the `l̸_T` part of `k̸` drops out
([R.15a.3.p3.h5zp]). -/
theorem vertexLeft_hard_T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) :=
  vertexLeft_hard_T1V_momenta_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h5 h7

/-- **[R.15a.3.p3.h5zw]** `η ↦ i / (p² + i0 η)` is continuous at `η = 0` when `p² ≠ 0`. -/
theorem feynmanDenom_inv_continuousAt (left : Bool) (p2 : ℂ) (hp : p2 ≠ 0) :
    ContinuousAt (fun η : ℝ => Complex.I / Model.SM.feynmanDenom left p2 η) 0 := by
  unfold Model.SM.feynmanDenom
  fun_prop (disch := simp [hp])

/-- **[R.15a.3.p3.h5zw3]** Continuity at `η = 0` of the scalar shape of [R.15a.3.p3.h5zo]/
[R.15a.3.p3.h5zv]: `c₁ (c₂ (i/den(p₅) c₄)) • A`, `p₅² ≠ 0`. -/
theorem continuousAt_hard_shape1 (c₁ c₂ c₄ p5 : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) (h5 : p5 ≠ 0) :
    ContinuousAt (fun η : ℝ =>
      (c₁ * (c₂ * (Complex.I / Model.SM.feynmanDenom true p5 η * c₄))) • A) 0 := by
  unfold Model.SM.feynmanDenom
  fun_prop (disch := simp [h5])

/-- **[R.15a.3.p3.h5zz] The `η → 0` limit of the `T₁V` hard matrix** (both photon modes,
[R.15a.3.p3.h5zo], [R.15a.3.p3.h5zv]): continuous at `η = 0` off `den(p₅) = 0`. -/
theorem vertexLeft_hard_T1V_continuousAt (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) (hd5 : GE.sqD t H 5 ≠ 0)
    (pm : GE.PhotonMode) :
    ContinuousAt (fun η : ℝ => GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 5).foldr GE.fmul GE.fone)) 0 := by
  cases pm
  · simp only [vertexLeft_hard_T1V f t H _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape1 _ _ _ _ _ hd5
  · simp only [vertexLeft_hard_T1V_momenta f t H _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape1 _ _ _ _ _ hd5

/-- **[R.15a.3.p3.h5zs]** [R.15a.3.p3.h5zs] with the nonzero terms at `1, 3, 9, 11` (the order of the
reversed chain of the antiquark graph). -/
theorem GE.flatMatD_sixteen_zero_rev {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d c₀ c₁ c₂ c₃ : ℂ)
    (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 : List (Chain.Atom (Fin 4 → ℂ))) :
    GE.flatMatD H d [(c₀, w1), (0, w2), (c₁, w3), (0, w4), (0, w5), (0, w6), (0, w7), (0, w8),
        (c₂, w9), (0, w10), (c₃, w11), (0, w12), (0, w13), (0, w14), (0, w15), (0, w16)] =
      GE.flatMatD H d [(c₀, w1), (c₁, w3), (c₂, w9), (c₃, w11)] :=
  GE.flatMatD_filter_congr H d (by simp [List.filter_cons])

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zq]** [R.15a.3.p3.h5zq] for the mirrored seven-atom line
`g̸ (f̸ | l̸_T) γ^μ a̸ (b̸ | l̸_T) e̸ γ_μ` (reversed chain of the antiquark graph): the degree-0 part is
`c₀ g̸ f̸ (2e̸a̸b̸ − 2b̸a̸e̸ + (2 − d)a̸b̸e̸)`, the two-`l̸_T` term `l_reg² c₃/(d − 2) g̸ (…)`. -/
theorem GE.flatMatD_idx7_lT2_rev {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = false)
    (d c₀ c₁ c₂ c₃ : ℂ) (a b e f g : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.vec g, .vec f, .idx 12, .vec a, .vec b, .vec e, .idx 12]),
        (c₁, [.vec g, .vec f, .idx 12, .vec a, .lT, .vec e, .idx 12]),
        (c₂, [.vec g, .lT, .idx 12, .vec a, .vec b, .vec e, .idx 12]),
        (c₃, [.vec g, .lT, .idx 12, .vec a, .lT, .vec e, .idx 12])] =
      c₀ • ((2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ f * DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ b) - (2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ f * DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ e) +
          (2 - d) • (DiracModel4.γ g * DiracModel4.γ f * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e)) +
        (H.lsq : ℂ) • (c₃ / (d - 2)) •
          ((2 * (d - 2)) • (DiracModel4.γ g * DiracModel4.γ e * DiracModel4.γ a) + ((d - 2) * (d - 4)) • (DiracModel4.γ g * DiracModel4.γ a * DiracModel4.γ e) -
            (2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ FourD.nP * DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ FourD.nM) +
            (2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ FourD.nP * DiracModel4.γ FourD.nM * DiracModel4.γ a * DiracModel4.γ e) +
            (d - 2) • (DiracModel4.γ g * DiracModel4.γ FourD.nP * DiracModel4.γ a * DiracModel4.γ FourD.nM * DiracModel4.γ e) -
            (2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ FourD.nM * DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ FourD.nP) +
            (2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ FourD.nM * DiracModel4.γ FourD.nP * DiracModel4.γ a * DiracModel4.γ e) +
            (d - 2) • (DiracModel4.γ g * DiracModel4.γ FourD.nM * DiracModel4.γ a * DiracModel4.γ FourD.nP * DiracModel4.γ e)) := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;>
    by_cases h3 : c₃ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, h2, h3, hx, Chain.uncrossSplit,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    module

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zt]** [R.15a.3.p3.h5zt] on the antiquark graph `vertexLeftQ true f`: the reversed
hard line `E[1..7] = V(3) L(6) V L(8) V L(11) V = C n̸ p̸₆ γ^μ p̸₈ k̸ p̸₇ γ_μ` plus the `l̸_T` parts of `p̸₆`
(`ltCoeff 6`) and `k̸` (`ltCoeff 4`), reduced by [R.15a.3.p3.h5zq] (mirrored form). -/
theorem antiVertexLeft_hard_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • ((2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)))) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 6) / (d - 2)) •
          ((2 * (d - 2)) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops))) + ((d - 2) * (d - 4)) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) -
            (2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ FourD.nM) +
            (2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nP * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
            (d - 2) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) -
            (2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ FourD.nP) +
            (2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nM * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
            (d - 2) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)))) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7, FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_idx7_lT2_rev H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zv]** [R.15a.3.p3.h5zv] on the antiquark graph `vertexLeftQ true f`:
`E[3..7] = C P̸ p̸₈ k̸ p̸₇ P̸` ([R.15a.3.p3.h5zp]). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexLeft_hard_T1V_momenta_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7, FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_vec5_lT1]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zv]** [R.15a.3.p3.h5zv] on the antiquark graph `vertexLeftQ true f`:
`E[3..7] = C P̸ p̸₈ k̸ p̸₇ P̸` ([R.15a.3.p3.h5zp]). -/
theorem antiVertexLeft_hard_T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η *
            (Complex.I * (t.kin.charge f : ℂ))))) • (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) :=
  antiVertexLeft_hard_T1V_momenta_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h8 h7

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zr]** [R.15a.3.p3.h5zr] for the mirrored momenta-mode seven-atom line
`g̸ (f̸ | l̸_T) P̸ a̸ (b̸ | l̸_T) e̸ P̸` (reversed chain of the antiquark graph). -/
theorem GE.flatMatD_vec7_lT2_rev {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = false)
    (d c₀ c₁ c₂ c₃ : ℂ) (P a b e f g : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.vec g, .vec f, .vec P, .vec a, .vec b, .vec e, .vec P]),
        (c₁, [.vec g, .vec f, .vec P, .vec a, .lT, .vec e, .vec P]),
        (c₂, [.vec g, .lT, .vec P, .vec a, .vec b, .vec e, .vec P]),
        (c₃, [.vec g, .lT, .vec P, .vec a, .lT, .vec e, .vec P])] =
      c₀ • (DiracModel4.γ g * DiracModel4.γ f * DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e * DiracModel4.γ P) +
        (H.lsq : ℂ) • (c₃ / (d - 2)) •
          ((2 : ℂ) • (DiracModel4.γ g * DiracModel4.γ a * DiracModel4.γ P * DiracModel4.γ e * DiracModel4.γ P) + (d - 2) • (DiracModel4.γ g * DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ e * DiracModel4.γ P) -
            DiracModel4.γ g * DiracModel4.γ FourD.nP * DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ FourD.nM * DiracModel4.γ e * DiracModel4.γ P -
            DiracModel4.γ g * DiracModel4.γ FourD.nM * DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ FourD.nP * DiracModel4.γ e * DiracModel4.γ P) := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;>
    by_cases h3 : c₃ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, h2, h3, hx, Chain.uncrossSplit,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    module

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.h5zu]** [R.15a.3.p3.h5zu] on the antiquark graph `vertexLeftQ true f`: the reversed
hard line `E[1..7] = C n̸ p̸₆ P̸ p̸₈ k̸ p̸₇ P̸` plus the `l̸_T` parts, reduced by the mirrored [R.15a.3.p3.h5zr]. -/
theorem antiVertexLeft_hard_T0T1V_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) +
        (H.lsq : ℂ) • (((Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η) * (Complex.I * (t.kin.charge f : ℂ)) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) * GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 6) / (d - 2)) •
          ((2 : ℂ) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) + (d - 2) • (DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) -
            DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP) -
            DiracModel4.γ (GE.cvec wilsonDir) * DiracModel4.γ FourD.nM * DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ FourD.nP * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .momenta [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7, FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_sixteen_zero_rev, GE.flatMatD_vec7_lT2_rev H hx]
  refine congrArg₂ (· + ·) (congrArg (fun z : ℂ => z • _) ?_)
    (congrArg (fun z : ℂ => (H.lsq : ℂ) • (z / (d - 2)) • _) ?_) <;>
  · push_cast
    ring

/-- **[R.15a.3.p3.h5zz]** [R.15a.3.p3.h5zz] over `vertexLeftQ a f` (`cases a`; antiquark graph:
[R.15a.3.p3.h5zo]/[R.15a.3.p3.h5zv] in their reversed-chain form): the `T₁V` hard matrix of
[R.15a.3.p3.h5w] is continuous at `η = 0` off `den(propMom (cond a 8 5)) = 0`. -/
theorem vertexLeftQ_hard_T1V_continuousAt (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir (cond a 8 5) = 0) (h7 : GE.ltCoeff t H.dir 7 = 0)
    (hd5 : GE.sqD t H (cond a 8 5) ≠ 0) (pm : GE.PhotonMode) :
    ContinuousAt (fun η : ℝ => GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η pm
        (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) (cond a 3 1) (cond a 7 5)).foldr GE.fmul GE.fone)) 0 := by
  cases a
  · exact vertexLeft_hard_T1V_continuousAt f t H d c k hins hres h5 h7 hd5 pm
  cases pm
  · simp only [cond_true, antiVertexLeft_hard_T1V f t H _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape1 _ _ _ _ _ hd5
  · simp only [cond_true, antiVertexLeft_hard_T1V_momenta f t H _ d c k hins hres h5 h7]
    exact continuousAt_hard_shape1 _ _ _ _ _ hd5

end DISFact
