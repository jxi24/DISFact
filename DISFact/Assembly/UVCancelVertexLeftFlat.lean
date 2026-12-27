import DISFact.Assembly.UVCancelVertexLeftFactors

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: gluon choices and flat matrices (B62)

Continues `UVCancelVertexLeftFactors.lean`: on `vertexLeft` the only gluon line is `3`–`4`
(representative `4`, no end at the target), so with [R.15a.3.p3.h5z9] the choice lists `chs` of
[GE.E26d]/[GE.E26e] are single one-entry choices.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5za] Gluon lines of `vertexLeftQ a f`** ([GE.E24a], [GE.E24j], [GE.E24k]): the
only gluon line is `3`–`4` with representative `4`; it has no end at the target. -/
theorem vertexLeftQ_gluonReps (a : Bool) (f : Fin nf) :
    GE.innerGluonReps (Γ := CtGraphs.vertexLeftQ a f) = [4] ∧
      GE.tgtGluonReps (Γ := CtGraphs.vertexLeftQ a f) = [] := by
  cases a <;> constructor <;>
    simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps,
      List.finRange_succ, FieldKind.dual]

/-- **[R.15a.3.p3.h5za]** [R.15a.3.p3.h5za] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_gluonReps (f : Fin nf) :
    GE.innerGluonReps (Γ := CtGraphs.vertexLeft f) = [4] ∧
      GE.tgtGluonReps (Γ := CtGraphs.vertexLeft f) = [] :=
  vertexLeftQ_gluonReps false f

/-- **[R.15a.3.p3.h5zb] The choice list `chs` of [GE.E26d]/[GE.E26e] on `vertexLeftQ a f`** when the
gluon line `3`–`4` has a single term `x` at `4` (as for `T₁V`, `T₀T₁V`, [R.15a.3.p3.h5z9]): one
choice `[(4, x)]`. -/
theorem vertexLeftQ_chs (a : Bool) (f : Fin nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin (CtGraphs.vertexLeftQ a f).g.nH → Fin 4) :
    (((GE.innerGluonReps (Γ := CtGraphs.vertexLeftQ a f)).map fun h =>
        (GE.gluonTermsD t H η h).map fun x => (h, x)).sections).map
          (fun ch => ch ++ (GE.tgtGluonReps (Γ := CtGraphs.vertexLeftQ a f)).map (GE.tgtGluonEntry μT)) =
      [[(4, x)]] := by
  obtain ⟨h1, h2⟩ := vertexLeftQ_gluonReps a f
  rw [h1, h2]
  simp [hx, List.sections]

/-- **[R.15a.3.p3.h5zb]** [R.15a.3.p3.h5zb] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_chs (f : Fin nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin 12 → Fin 4) :
    (((GE.innerGluonReps (Γ := CtGraphs.vertexLeft f)).map fun h =>
        (GE.gluonTermsD t H η h).map fun x => (h, x)).sections).map
          (fun ch => ch ++ (GE.tgtGluonReps (Γ := CtGraphs.vertexLeft f)).map (GE.tgtGluonEntry μT)) =
      [[(4, x)]] :=
  vertexLeftQ_chs false f t H η x hx μT

/-- **[R.15a.3.p3.h5zc] The hard matrix [GE.E24x] on `vertexLeftQ a f`** with a single gluon term
`x` at `4`: the flat matrix of the one hard line of the choice `[(4, x)]`. -/
theorem vertexLeftQ_pairHardMatD (a : Bool) (f : Fin nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (hs : List (Fin (CtGraphs.vertexLeftQ a f).g.nH)) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin (CtGraphs.vertexLeftQ a f).g.nH → Fin 4) :
    GE.pairHardMatD t H η d pm hs μT = GE.flatMatD H d (GE.pairHardLineD t H η pm hs [(4, x)]) := by
  obtain ⟨h1, h2⟩ := vertexLeftQ_gluonReps a f
  unfold GE.pairHardMatD
  rw [h1, h2]
  simp [hx, List.sections]

/-- **[R.15a.3.p3.h5zc]** [R.15a.3.p3.h5zc] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_pairHardMatD (f : Fin nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (hs : List (Fin 12)) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin 12 → Fin 4) :
    GE.pairHardMatD t H η d pm hs μT = GE.flatMatD H d (GE.pairHardLineD t H η pm hs [(4, x)]) :=
  vertexLeftQ_pairHardMatD false f t H η d pm hs x hx μT

/-- **[R.15a.3.p3.h5zd]** [GE.E24g] of a line of three slashed vectors plus one `l̸_T` term in the
middle place (any coefficient): the odd `l̸_T` term drops out under CDR. -/
theorem GE.flatMatD_vec3_lT1 {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d c c' : ℂ) (a b e : Fin 4 → ℂ) :
    GE.flatMatD H d [(c, [.vec a, .vec b, .vec e]), (c', [.vec a, .lT, .vec e])] =
      c • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e) := by
  by_cases hc : c = 0 <;> by_cases hc' : c' = 0 <;> cases hx : H.extra <;>
    simp [GE.flatMatD, hc, hc', hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc,
      List.findSome?_cons]

/-- **[R.15a.3.p3.h5ze]** `γ⁺ k̸ γ⁺ = 2 k⁺ γ⁺` (`k⁺ = n·k`, `n = (0, 1, 0)`; `γ⁺γ⁺ = 0`). -/
theorem gPlus_slash_gPlus (k : LC) :
    DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) * DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) =
      ((2 : ℂ) * (LC.dot ⟨0, 1, 0⟩ k : ℂ)) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  set a := DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
  set b := DiracModel4.γ (GE.cvec k)
  have h := DiracModel4.anticomm (GE.cvec ⟨0, 1, 0⟩) (GE.cvec k)
  have hs := DiracModel4.slash_mul_self (GE.cvec ⟨0, 1, 0⟩)
  rw [GE.g_cvec] at h hs
  have e : a * b * a = (a * b + b * a) * a - b * (a * a) := by noncomm_ring
  have h0 : (LC.dot ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ : ℂ) = 0 := by simp [LC.dot]
  rw [e, h, hs, h0, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, zero_smul, mul_zero,
    sub_zero]

/-- **[R.15a.3.p3.h5zf] The outer collinear piece of `T₁V`** ([R.15a.3.p3.h5z5]) on `vertexLeft`
(trivial insertions) when the gluon `3`–`4` carries `n^μ` at vertex `3`
([R.15a.3.p3.h5z7]): `L(10) γ⁺/2 L(2) V(3) L(0) = (i/den(k)) (i g) (n·k) γ⁺`, `k` the momentum of
the line `3`–`1` (`g = 4π`, the quark–gluon coupling of [GE.E24c]). The `l̸_T` part of `L(2)` drops
out ([R.15a.3.p3.h5zd]), and `γ⁺ k̸ γ⁺ = 2 k⁺ γ⁺` ([R.15a.3.p3.h5ze]). -/
theorem vertexLeft_outer (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode) (c : ℂ)
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 0).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 6 8).foldr
          GE.fmul GE.fone))) =
      (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 2 H.loops) : ℂ)) •
        DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  have hl : GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 0).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 6 8).foldr
          GE.fmul GE.fone)) =
      [(2⁻¹ * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩), Chain.Atom.vec (GE.cvec (t.propMom 2 H.loops)),
            Chain.Atom.vec (GE.cvec wilsonDir)]),
        (2⁻¹ * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η * GE.ltCoeff t H.dir 2 *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩), Chain.Atom.lT, Chain.Atom.vec (GE.cvec wilsonDir)])] := by
    simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ, GE.gPlusLine,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, Model.SM.lineRule,
      Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj]
  have hw : wilsonDir = ⟨0, 1, 0⟩ := rfl
  rw [hl]
  rw [GE.flatMatD_vec3_lT1]
  rw [hw, gPlus_slash_gPlus, smul_smul]
  refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) ?_
  ring

/-- **[R.15a.3.p3.h5zg] The approximation keeps the insertions** ([RG.11.d8]): every term of
`approxTerm A t` has `t`'s insertions `ins` (momentum projection, K-gluon marks, on-shell hard map
and pair projection do not touch them). -/
theorem approxTerm_support_ins {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.ins = t.ins := by
  set P : Set (GE.Term Γ) := {u | u.ins = t.ins} with hP
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ P := by
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _
        (by simp [hP, addPair, kGluonsExcept, momProj, onShellHard])
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _
            (by simp [hP, addPair, kGluonsExcept, momProj, onShellHard])
      · exact Finsupp.single_mem_supported ℂ _
          (by simp [hP, kGluonsExcept, momProj, onShellHard])
    · exact Finsupp.single_mem_supported ℂ _
        (by simp [hP, kGluonsExcept, momProj, onShellHard])
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15a.3.p3.h5zg]** (residue rules, after #211) Every term in the support of
`approxTerm A t` has `t`'s residue rules `res` (the approximators do not touch them). -/
theorem approxTerm_support_res {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.res = t.res := by
  set P : Set (GE.Term Γ) := {u | u.res = t.res} with hP
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ P := by
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _
        (by simp [hP, addPair, kGluonsExcept, momProj, onShellHard])
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _
            (by simp [hP, addPair, kGluonsExcept, momProj, onShellHard])
      · exact Finsupp.single_mem_supported ℂ _
          (by simp [hP, kGluonsExcept, momProj, onShellHard])
    · exact Finsupp.single_mem_supported ℂ _
        (by simp [hP, kGluonsExcept, momProj, onShellHard])
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15a.3.p3.h5zh] Trivial insertions of `T₁V` and `T₀T₁V`** ([R.15a.3.p3.h5zg]): if the base
term has `ins = 1` (as `Term.base`), so do `t₁ ∈ approxTerm A₁ b` and `t₂ ∈ approxTerm A₁ t₀`,
`t₀ ∈ approxTerm A₀ b`. This discharges the hypothesis of [R.15a.3.p3.h5zf]. -/
theorem approxTerm_nested_ins_one {Γ : CutGraph nf} {A₀ A₁ : Finset (Fin Γ.g.nV)}
    {b t₀ t₁ t₂ : GE.Term Γ} (hb : b.ins = fun _ => 1)
    (h₀ : t₀ ∈ (approxTerm A₀ b).support) (h₁ : t₁ ∈ (approxTerm A₁ b).support)
    (h₂ : t₂ ∈ (approxTerm A₁ t₀).support) :
    (∀ h, t₁.ins h = 1) ∧ ∀ h, t₂.ins h = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [approxTerm_support_ins A₁ b t₁ h₁, hb]
  · rw [approxTerm_support_ins A₁ t₀ t₂ h₂, approxTerm_support_ins A₀ b t₀ h₀, hb]

/-- **[R.15a.3.p3.h5zi] The outer piece of `T₀T₁V`** ([R.15a.3.p3.h5z6]) on `vertexLeft` (trivial
insertions): both quark lines `L(10)` (line `2`–`0`) and `L(0)` (line `0`–`3`) end at the target,
so [GE.E10a] gives the unit matrix and `L(10) γ⁺/2 L(0) = γ⁺/2`. -/
theorem vertexLeft_outer_T0T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (ℓ : GE.FullLoop (CtGraphs.vertexLeft f)) (η : ℝ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.quarkLineMat t ℓ η 10 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t ℓ η 0 = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  simp (config := {decide := true}) [GE.quarkLineMat, hins, hres]

/-- **[R.15a.3.p3.h5zj]** [GE.E21a] `ltCoeff` vanishes on a line whose substitution has zero
transverse scales (the `l_T` direction of `dir` is projected away). -/
theorem GE.ltCoeff_eq_zero_of_perp {Γ : CutGraph nf} (t : GE.Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (h : Fin Γ.g.nH) (hp : ∀ j k, (t.lsub h j k).perp = 0) : GE.ltCoeff t dir h = 0 := by
  have key : ∀ ℓ ℓ' : GE.FullLoop Γ, (∀ k, (ℓ k).plus = 0) → (∀ k, (ℓ k).minus = 0) →
      (∀ k, (ℓ' k).plus = 0) → (∀ k, (ℓ' k).minus = 0) → t.propMom h ℓ = t.propMom h ℓ' := by
    intro ℓ ℓ' h1 h2 h3 h4
    simp only [GE.Term.propMom]
    congr 1
    funext j
    simp [GE.MomSub.apply, GE.CompScale.apply, hp, h1, h2, h3, h4]
  have e1 := key (fun k => ⟨0, 0, ((dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩) (fun _ => ⟨0, 0, 0⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  simp only [GE.ltCoeff, e1, sub_self]
  simp

/-- **[R.15a.3.p3.h5zk] No `l̸_T` on the hard quark lines of `T₁V`, `T₀T₁V`** on `vertexLeft`
([RG.11.d5], [R.15a.3.p3.h4z10]): in every term of `approxTerm {0, 3} t` the lines `1`–`4` (`L(5)`)
and `4`–`2` (`L(7)`) carry the hard substitution on all loops (every loop flows into `{0, 3}`),
which projects the transverse part away, so their `ltCoeff` vanishes. -/
theorem vertexLeft_ltCoeff_hard (f : Fin nf) {t u : GE.Term (CtGraphs.vertexLeft f)}
    (hu : u ∈ (approxTerm {0, 3} t).support) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) :
    GE.ltCoeff u dir 5 = 0 ∧ GE.ltCoeff u dir 7 = 0 := by
  have hl := (approxTerm_support_subs _ t u hu).2
  have hI := CtGraphs.inflowLoops_vertexLeft_targetVertex f t.route
  constructor <;> refine GE.ltCoeff_eq_zero_of_perp _ _ _ fun j k => ?_ <;>
    simp (config := {decide := true}) [hl, momProj, GE.MomSub.comp, hardSub, hI,
      GE.CompScale.collinear, apply_ite GE.CompScale.perp]

/-- **[R.15a.3.p3.h5zl]** [GE.E24g] of the metric line `c γ^μ a̸ b̸ e̸ γ_μ` plus one `l̸_T` term in
the middle (any coefficient; it drops out under CDR): `c (2 e̸a̸b̸ − 2 b̸a̸e̸ + (2 − d) a̸b̸e̸)`. -/
theorem GE.flatMatD_idx_vec3_lT {Γ : CutGraph nf} (H : GE.HardSplit Γ) (j : ℕ) (d c c' : ℂ)
    (a b e : Fin 4 → ℂ) :
    GE.flatMatD H d [(c, [.idx j, .vec a, .vec b, .vec e, .idx j]),
        (c', [.idx j, .vec a, .lT, .vec e, .idx j])] =
      c • ((2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ b) -
        (2 : ℂ) • (DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ e) +
        (2 - d) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e)) := by
  have he : Chain.elimN d 5 (c, [Chain.Atom.idx j, .vec a, .vec b, .vec e, .idx j]) =
      [(c * 2, [.vec e, .vec a, .vec b]), (-(c * 2), [.vec b, .vec a, .vec e]),
        (c * 2, [.vec a, .vec b, .vec e]), (-(c * d), [.vec a, .vec b, .vec e])] := by
    simp [Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, List.findSome?_cons]
  by_cases hc : c = 0 <;> by_cases hc' : c' = 0 <;> cases hx : H.extra <;>
    simp [GE.flatMatD, hc, hc', hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      he, mul_assoc] <;>
    module

/-- **[R.15a.3.p3.h5zm]** [GE.E24g] ignores zero-coefficient terms: two lines with the same nonzero
terms have the same flat matrix. -/
theorem GE.flatMatD_filter_congr {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d : ℂ)
    {ts ts' : List (Chain.FTerm (Fin 4 → ℂ))}
    (h : ts.filter (fun t => decide (t.1 ≠ 0)) = ts'.filter (fun t => decide (t.1 ≠ 0))) :
    GE.flatMatD H d ts = GE.flatMatD H d ts' := by
  simp only [GE.flatMatD, h]

/-- **[R.15a.3.p3.h5zn]** [GE.E24g] of an eight-term line whose terms `2, 4, …, 8` vanish. -/
theorem GE.flatMatD_eight_zero {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d c c' : ℂ)
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : List (Chain.Atom (Fin 4 → ℂ))) :
    GE.flatMatD H d [(c, w₁), (0, w₂), (c', w₃), (0, w₄), (0, w₅), (0, w₆), (0, w₇), (0, w₈)] =
      GE.flatMatD H d [(c, w₁), (c', w₃)] :=
  GE.flatMatD_filter_congr H d (by simp [List.filter_cons])

/-- **[R.15a.3.p3.h5zo] The hard matrix of `T₁V` in closed form** ([R.15a.3.p3.h5z5]) on
`vertexLeft`, metric photon mode, trivial insertions, no `l̸_T` on `L(5)`, `L(7)`
([R.15a.3.p3.h5zk]), K-gluon end `−k̸` at vertex `4` ([R.15a.3.p3.h5z9]):
`E[1..5] = V(2) L(7) V(4) L(5) V(1) = C γ^μ p̸₇ k̸ p̸₅ γ_μ` (`L(7)` is the cut line `4`–`2`, numerator
only; `C = (i e_f)² (i g) (i/den(p₅))`), reduced in `d` dimensions by [R.15a.3.p3.h5zl]; the `l̸_T`
part of `k̸` drops out. Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexLeft_hard_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)))) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 1 5).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, h7] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_idx_vec3_lT]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zo] The hard matrix of `T₁V` in closed form** ([R.15a.3.p3.h5z5]) on
`vertexLeft`, metric photon mode, trivial insertions, no `l̸_T` on `L(5)`, `L(7)`
([R.15a.3.p3.h5zk]), K-gluon end `−k̸` at vertex `4` ([R.15a.3.p3.h5z9]):
`E[1..5] = V(2) L(7) V(4) L(5) V(1) = C γ^μ p̸₇ k̸ p̸₅ γ_μ` (`L(7)` is the cut line `4`–`2`, numerator
only; `C = (i e_f)² (i g) (i/den(p₅))`), reduced in `d` dimensions by [R.15a.3.p3.h5zl]; the `l̸_T`
part of `k̸` drops out. -/
theorem vertexLeft_hard_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir 5 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [0, 2, 5, 7, 10]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 1 5).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)))) :=
  vertexLeft_hard_T1V_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h5 h7

/-- **[R.15a.3.p3.h5zf]** [R.15a.3.p3.h5zf] on the antiquark graph `vertexLeftQ true f` (reversed
chain `1, 11, 8, 6, 3`, [R.15a.3.p3.h5w]): the outer piece `E[0..2] γ⁺ E[8..8] = L(3) V(3) L(6) γ⁺/2 L(1)
= (i/den(p₆)) (i g) (n·p₆) γ⁺` (`n̸ p̸₆ γ⁺`, `p₆ = propMom 6`, the line `3`–`1` read at its `.quark`
half-edge `6`). -/
theorem antiVertexLeft_outer (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode) (c : ℂ)
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 2).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [1, 11, 8, 6, 3]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 8 8).foldr
          GE.fmul GE.fone))) =
      (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom 6 H.loops) : ℂ)) •
        DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  have hl : GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 2).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm [1, 11, 8, 6, 3]
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 8 8).foldr
          GE.fmul GE.fone)) =
      [(2⁻¹ * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec wilsonDir), Chain.Atom.vec (GE.cvec (t.propMom 6 H.loops)),
            Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩)]),
        (2⁻¹ * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η * GE.ltCoeff t H.dir 6 *
            (Complex.I * ((4 * Real.pi : ℝ) : ℂ))),
          [Chain.Atom.vec (GE.cvec wilsonDir), Chain.Atom.lT, Chain.Atom.vec (GE.cvec ⟨0, 1, 0⟩)])] := by
    simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, GE.gPlusLine,
      FieldKind.dual]
    constructor <;> ring
  have hw : wilsonDir = ⟨0, 1, 0⟩ := rfl
  rw [hl, GE.flatMatD_vec3_lT1, hw, gPlus_slash_gPlus, smul_smul]
  refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) ?_
  ring

/-- **[R.15a.3.p3.h5zf]** [R.15a.3.p3.h5zf] over `vertexLeftQ a f` (`cases a`: [R.15a.3.p3.h5zf] on
`vertexLeft`, its antiquark form above): the outer piece of [R.15a.3.p3.h5w] is
`(i/den(p)) (i g) (n·p) γ⁺`, `p` the outer gluon-adjacent line (`propMom 2`, antiquark graph `propMom 6`). -/
theorem vertexLeftQ_outer (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode) (c : ℂ)
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) 0 (cond a 2 0)).foldr GE.fmul GE.fone)
      (GE.fmul GE.gPlusLine
        ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
          [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])], e₂))]) (cond a 8 6) 8).foldr
          GE.fmul GE.fone))) =
      (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H (cond a 6 2)) η *
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (LC.dot wilsonDir (t.propMom (cond a 6 2) H.loops) : ℂ)) •
        DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  cases a
  · exact vertexLeft_outer f t H η d pm c e₂ hins hres
  · exact antiVertexLeft_outer f t H η d pm c e₂ hins hres

/-- **[R.15a.3.p3.h5zi]** [R.15a.3.p3.h5zi] over `vertexLeftQ a f`: the target lines of
[R.15a.3.p3.h5z6] (`L(10)`, `L(0)`; antiquark graph `L(3)`, `L(1)`) give `γ⁺/2`. -/
theorem vertexLeftQ_outer_T0T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (ℓ : GE.FullLoop (CtGraphs.vertexLeftQ a f)) (η : ℝ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) :
    GE.quarkLineMat t ℓ η (cond a 3 10) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t ℓ η (cond a 1 0) = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  cases a <;> simp (config := {decide := true}) [GE.quarkLineMat, hins, hres]

/-- **[R.15a.3.p3.h5zk]** [R.15a.3.p3.h5zk] over `vertexLeftQ a f`: no `l̸_T` on the hard lines
`L(5)` (antiquark graph: `L(8)`) and the cut line `L(7)` (read at the left half-edge `7` on both). -/
theorem vertexLeftQ_ltCoeff_hard (a : Bool) (f : Fin nf) {t u : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hu : u ∈ (approxTerm {0, 3} t).support) (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) :
    GE.ltCoeff u dir (cond a 8 5) = 0 ∧ GE.ltCoeff u dir 7 = 0 := by
  cases a
  · exact vertexLeft_ltCoeff_hard f hu dir
  have hl := (approxTerm_support_subs _ t u hu).2
  have hI := CtGraphs.inflowLoops_vertexLeftQ_targetVertex true f t.route
  constructor <;> refine GE.ltCoeff_eq_zero_of_perp _ _ _ fun j k => ?_ <;>
    simp (config := {decide := true}) [hl, momProj, GE.MomSub.comp, hardSub, hI,
      GE.CompScale.collinear, apply_ite GE.CompScale.perp]

/-- **[R.15a.3.p3.h5zo]** [R.15a.3.p3.h5zo] on the antiquark graph `vertexLeftQ true f`: the hard
piece `E[3..7] = V L(8) V L(11) V = C γ^μ p̸₈ k̸ p̸₇ γ_μ` of [R.15a.3.p3.h5w] (`L(8)` read at
`propMom 8`, the cut line `L(11)` at its left half-edge `7`; `C` as on `vertexLeft` with `den(p₈)`). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexLeft_hard_T1V_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)))) := by
  generalize hY : (GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])])))]) 3 7).foldr GE.fmul GE.fone = Y
  simp (config := {decide := true}) [GE.chainElemsD, GE.elemSlice, GE.quarkLineD, GE.vertexLineD,
      GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h8, h7,
      FieldKind.dual] at hY
  rw [← hY, GE.flatMatD_eight_zero, GE.flatMatD_idx_vec3_lT]
  refine congrArg (fun z : ℂ => z • _) ?_
  push_cast
  ring

/-- **[R.15a.3.p3.h5zo]** [R.15a.3.p3.h5zo] on the antiquark graph `vertexLeftQ true f`: the hard
piece `E[3..7] = V L(8) V L(11) V = C γ^μ p̸₈ k̸ p̸₇ γ_μ` of [R.15a.3.p3.h5w] (`L(8)` read at
`propMom 8`, the cut line `L(11)` at its left half-edge `7`; `C` as on `vertexLeft` with `den(p₈)`). -/
theorem antiVertexLeft_hard_T1V (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : GE.ltCoeff t H.dir 8 = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric [1, 11, 8, 6, 3]
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) 3 7).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k)) -
          (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
          (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) *
            DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)))) :=
  antiVertexLeft_hard_T1V_lin f t H η d c k (GE.ltCoeff t H.dir 4) hins hres h8 h7

/-- **[R.15a.3.p3.h5zo]** [R.15a.3.p3.h5zo] over `vertexLeftQ a f` (`cases a`): the hard piece of
[R.15a.3.p3.h5w] is `C (2 e̸a̸b̸ − 2 b̸a̸e̸ + (2 − d) a̸b̸e̸)` ([R.15a.3.p3.h5zl]) with `(a, b, e) = (p₇, k, p₅)` on
`vertexLeft` and `(p₈, k, p₇)` on the antiquark graph (reversed chain), `C` with `den(propMom (cond a 8 5))`. -/
theorem vertexLeftQ_hard_T1V (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t H.dir (cond a 8 5) = 0) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d ((GE.elemSlice (GE.chainElemsD t H η .metric (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
        [(4, (c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t H 4 k))))]) (cond a 3 1) (cond a 7 5)).foldr GE.fmul GE.fone) =
      (Complex.I * (t.kin.charge f : ℂ) * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) *
          (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H (cond a 8 5)) η *
            (Complex.I * (t.kin.charge f : ℂ))))) •
        cond a
          ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
              DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k)) -
            (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) *
              DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))) +
            (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 8 H.loops)) * DiracModel4.γ (GE.cvec k) *
              DiracModel4.γ (GE.cvec (t.propMom 7 H.loops))))
          ((2 : ℂ) • (DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)) *
              DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k)) -
            (2 : ℂ) • (DiracModel4.γ (GE.cvec k) * DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) *
              DiracModel4.γ (GE.cvec (t.propMom 5 H.loops))) +
            (2 - d) • (DiracModel4.γ (GE.cvec (t.propMom 7 H.loops)) * DiracModel4.γ (GE.cvec k) *
              DiracModel4.γ (GE.cvec (t.propMom 5 H.loops)))) := by
  cases a
  · exact vertexLeft_hard_T1V f t H η d c k hins hres h5 h7
  · exact antiVertexLeft_hard_T1V f t H η d c k hins hres h5 h7

end DISFact
