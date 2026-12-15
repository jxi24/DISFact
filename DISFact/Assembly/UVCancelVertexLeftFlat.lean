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

/-- **[R.15a.3.p3.h5za] Gluon lines of `vertexLeft`** ([GE.E24a], [GE.E24j], [GE.E24k]): the only
gluon line is `3`–`4` with representative `4`; it has no end at the target. -/
theorem vertexLeft_gluonReps (f : Fin nf) :
    GE.innerGluonReps (Γ := CtGraphs.vertexLeft f) = [4] ∧
      GE.tgtGluonReps (Γ := CtGraphs.vertexLeft f) = [] := by
  constructor <;>
    simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps,
      List.finRange_succ]

/-- **[R.15a.3.p3.h5zb] The choice list `chs` of [GE.E26d]/[GE.E26e] on `vertexLeft`** when the
gluon line `3`–`4` has a single term `x` at `4` (as for `T₁V`, `T₀T₁V`, [R.15a.3.p3.h5z9]): one
choice `[(4, x)]`. -/
theorem vertexLeft_chs (f : Fin nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin 12 → Fin 4) :
    (((GE.innerGluonReps (Γ := CtGraphs.vertexLeft f)).map fun h =>
        (GE.gluonTermsD t H η h).map fun x => (h, x)).sections).map
          (fun ch => ch ++ (GE.tgtGluonReps (Γ := CtGraphs.vertexLeft f)).map (GE.tgtGluonEntry μT)) =
      [[(4, x)]] := by
  obtain ⟨h1, h2⟩ := vertexLeft_gluonReps f
  rw [h1, h2]
  simp [hx, List.sections]

/-- **[R.15a.3.p3.h5zc] The hard matrix [GE.E24x] on `vertexLeft`** with a single gluon term `x`
at `4`: the flat matrix of the one hard line of the choice `[(4, x)]`. -/
theorem vertexLeft_pairHardMatD (f : Fin nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (hs : List (Fin 12)) (x : ℂ × GE.GEnd × GE.GEnd)
    (hx : GE.gluonTermsD t H η 4 = [x]) (μT : Fin 12 → Fin 4) :
    GE.pairHardMatD t H η d pm hs μT = GE.flatMatD H d (GE.pairHardLineD t H η pm hs [(4, x)]) := by
  obtain ⟨h1, h2⟩ := vertexLeft_gluonReps f
  unfold GE.pairHardMatD
  rw [h1, h2]
  simp [hx, List.sections]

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
    (e₂ : GE.GEnd) (hins : ∀ h, t.ins h = 1) :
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
      GE.ctVertexLineD, hins, GE.matLine, GE.findField, List.finRange_succ, GE.gPlusLine,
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
    (ℓ : GE.FullLoop (CtGraphs.vertexLeft f)) (η : ℝ) (hins : ∀ h, t.ins h = 1) :
    GE.quarkLineMat t ℓ η 10 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t ℓ η 0 = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  simp (config := {decide := true}) [GE.quarkLineMat, hins]

end DISFact
