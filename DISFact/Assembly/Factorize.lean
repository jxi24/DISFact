import DISFact.Assembly.AssemblyBornClassify
import DISFact.Assembly.AssemblyBornRelabel
import DISFact.Assembly.Coefficient
import DISFact.Assembly.CtGraphs
import DISFact.Assembly.CtClassify
import DISFact.Assembly.CtClassifyLegs
import DISFact.Assembly.CtGraphsRegroup
import DISFact.Assembly.CtHandbagRelabelApproxEval
import DISFact.Assembly.CtHandbagRelabelRegion
import DISFact.Assembly.CtHandbagRelabelValue
import DISFact.Assembly.CtKeep
import DISFact.Assembly.OrderOneClassify
import DISFact.Assembly.OrderOnePdf
import DISFact.Assembly.OrderOneTargetOnlyReduce
import DISFact.Assembly.OrderOneWard
import DISFact.Assembly.PartnerIdentity
import DISFact.Assembly.PartnerIdentityAntiProjectedHi
import DISFact.Assembly.PartnerIdentityIntegrable
import DISFact.Assembly.PartnerIdentityLimit
import DISFact.Assembly.PartnerIdentityProjectedHi
import DISFact.Assembly.PartnerIdentityValues
import DISFact.Assembly.UVCancel
import DISFact.Assembly.UVCancelNonCt
import DISFact.Subtraction.Remainder
import DISFact.Regions.TargetTop

/-!
# Chapter 8 — PDFs and coefficient functions: assembly (P4)

After the Ward identity (P1), the sum of the subtraction terms `C_R Γ` over all DIS cut graphs
with `gPower = k` and their regions reorganizes into `∑_{j ≤ k/2} ∑_a C^{(j)}_{i,a} ⊗
f^{(k−2j)}_{a}`, with the target-independent coefficients of [A.1] (powers of `a_s`) and the
MS-bar PDFs of [R.11] (powers of `g_s/(4π)`; decision Q-D6, 2026-12-02).
-/

namespace DISFact

open Filter Set Topology MeasureTheory Asymptotics

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.d1.d3] Parton of a field label** (quark and antiquark keep their flavor; every other
species is mapped to the gluon). -/
def partonOfField {nf : ℕ} : FieldKind nf → Parton nf
  | .quark f => .quark f
  | .antiquark f => .antiquark f
  | _ => .gluon

/-- **[P4.d1.d4] Parton entering `H` from `A`**: the species at the `A` end of a quark or
antiquark attachment on the left of the cut, if there is one, else the gluon (field label read at
the `A` end, convention to be matched with [GE.14], asked of Agent G on PR #14). -/
noncomputable def partonIn (Γ : CutGraph th.nf) (A : Finset (Fin Γ.g.nV)) : Parton th.nf :=
  open Classical in
  match ((Γ.attachments A true).filter fun h => CutGraph.isQuarkLike (Γ.g.field h)).toList with
  | h :: _ => partonOfField (Γ.g.field h)
  | [] => .gluon

/-- **[P4.d1.d5] Order of the collinear subgraph** in powers of `a_s`: half the `g_s` power of its
vertices. -/
def collinearOrder (Γ : CutGraph th.nf) (A : Finset (Fin Γ.g.nV)) : ℕ :=
  (∑ v ∈ A, (Γ.g.kind v).gPower) / 2

/-- **[P4.d1.d6] Scaled kernel** `c · Z` of a coefficient function. -/
def CoeffFn.scale (c : ℂ) (Z : CoeffFn) : CoeffFn :=
  ⟨c * Z.delta, fun z => c * Z.plus z, fun z => c * Z.reg z⟩

/-- **[P4.d1.d12] Target-leg self-energy vertices** of a cut graph: the vertices of the sets `W`
that violate the hard-part clause [RG.5a] for the collinear set of the target vertices, i.e. a set
of non-target vertices without a photon vertex, joined to the rest of the graph only by uncut lines
to the target and by one uncut hard line `h` (a self-energy on a target leg). Introduced with the
change of [P4.d1.d7] (B65 P4.d1.2 (B), project lead 2026-12-14). -/
noncomputable def targetSelfEnergyVertices (Γ : CutGraph th.nf) : Finset (Fin Γ.g.nV) :=
  open Classical in
  let A₀ : Finset (Fin Γ.g.nV) := Finset.univ.filter fun v => Γ.g.kind v = .target
  Finset.univ.filter fun v => ∃ h W, Γ.g.vtx h ∉ A₀ ∧ Γ.g.vtx (Γ.g.pair h) ∉ A₀ ∧ ¬ Γ.IsCut h ∧
    W ⊆ A₀ᶜ ∧ Γ.g.vtx h ∈ W ∧ Γ.g.vtx (Γ.g.pair h) ∉ W ∧
    (∀ e, e ≠ h → e ≠ Γ.g.pair h → Γ.g.vtx e ∈ W →
      Γ.g.vtx (Γ.g.pair e) ∉ A₀ → Γ.g.vtx (Γ.g.pair e) ∈ W) ∧
    ¬ ((∃ u ∈ W, (Γ.g.kind u).photonFlavor.isSome) ∨
        (∃ e, Γ.g.vtx e ∈ W ∧ Γ.g.vtx (Γ.g.pair e) ∈ A₀ ∧ Γ.IsCut e)) ∧
    v ∈ W

/-- **[P4.d1.d7] MS-bar PDF counterterm of one term** for the collinear vertex set `A` at the
factorization scale `μf` (Collins (2011) §10.1.4; [H2.d4] `pdfRenEps`): for `A` of order
`m = collinearOrder A ≥ 1`, the sum over partons `b` of the term with `A` replaced by
`[a_s(μf)^m]_{a_s(μr)^m} · Z^{(m)}_{ab}(ε)` convolved with the tree-level `A_b` ([GE.11c]); `a` is
the parton entering `H` [P4.d1.d4]. `0` if `A` has no QCD vertex. The lower-order pieces
`0 < j < m` of `pdfRenEps` do not occur at one loop (`m ≤ 1`).
Old → new (B65 P4.d1.2 (B), project lead 2026-12-14): `m = collinearOrder A` →
`m = collinearOrder (A \ targetSelfEnergyVertices)` [P4.d1.d12], the collinear order of `A`
without the target-leg self-energy vertices. -/
noncomputable def pdfCtTerm (ren : MSbarScheme th D) (Γ : CutGraph th.nf)
    (A : Finset (Fin Γ.g.nV)) (μr μf : ℝ) (t : GE.Term Γ) : GE.GraphExpr Γ :=
  if collinearOrder Γ (A \ targetSelfEnergyVertices Γ) = 0 then 0 else
    ∑ b : Parton th.nf, Finsupp.single
      { t with pdfCt := some ⟨A, b, fun ε => CoeffFn.scale
          (ren.couplingPow (collinearOrder Γ (A \ targetSelfEnergyVertices Γ))
            (collinearOrder Γ (A \ targetSelfEnergyVertices Γ)) ε (μf / μr))
          (ren.Z (collinearOrder Γ (A \ targetSelfEnergyVertices Γ)) (partonIn Γ A) b ε)⟩ } 1

/-- **[P4.d1.d8] PDF-counterterm map** `K_R` of region `R`: the linear extension of
[P4.d1.d7] for `A(R)`. -/
noncomputable def pdfCtMap (ren : MSbarScheme th D) (Γ : CutGraph th.nf) (R : Region Γ)
    (μr μf : ℝ) : GE.GraphExpr Γ →ₗ[ℂ] GE.GraphExpr Γ :=
  Finsupp.linearCombination ℂ (pdfCtTerm ren Γ R.A μr μf)

/-- **[P4.d1.d9] Region term with the renormalizing approximator** `T_R + K_R` (Collins (2011)
§10.1.4: "we define the approximator to include such renormalization"):
`C_R^ren Γ = (T_R + K_R)(Γ − ∑_{R'<R} C_{R'}^ren Γ)`. -/
noncomputable def regionTermExprRen (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) : GE.GraphExpr Γ :=
  Subtraction.subtractionTerm
    (fun R' => (approx T Γ R' x Q + pdfCtMap ren Γ R' μr μf).toAddMonoidHom)
    (GE.disExpr th ren.ct T Γ i x Q μr) R

/-- **[P4.d1.1] MS-bar PDF counterterm of a region term** at the factorization scale `μf`
(Collins (2011) §10.1.4: the approximator includes the renormalization of the collinear factor):
`evalD D (C_R − C_R^ren) ε`, with `C_R` built with `approx` [RG.13.d1] and `C_R^ren` with the
renormalizing approximator `T_R + K_R` [P4.d1.d9]. So `regionTermValue = evalD D C_R^ren`. -/
noncomputable def regionPdfCt (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) (ε : ℂ) : ℂ :=
  GE.evalD D (regionTermExpr th ren.ct T Γ i x Q μr R -
    regionTermExprRen ren T Γ i x Q μr μf R) ε

/-- **[P4.d1] Dim-reg value of a subtraction term.** The value at `d = 4 − 2ε` of
`C_R Γ` integrated with the dim-reg functional `D`, with the approximator including the MS-bar
renormalization of the parton densities at the factorization scale `μf` (Collins (2011)
§10.1.4: "we define the approximator to include such renormalization"). Needs a `d`-dimensional
extension of the integrands of [G.35] (`NOTES/blockers.md` B1).

`C_R Γ` is built from the same integrand as the remainder: the `d`-dimensional extension of
`disIntegrand` [G.35] with its integrand-level UV subtractions (decision of the project lead,
2026-12-03, B12 option (iii)). Old → new (B65 (c), lead 2026-12-14): the subtraction identity
and PDF-counterterm cancellation per graph → the corresponding identities summed
over the cut graphs at a fixed order [P4.d1.2], [P4.d1.3].

**Body** (decision of the project lead, 2026-12-03, B18 option S1): the dim-reg evaluation
[GE.17] of the region term's graph expression [RG.13.d1], minus the PDF counterterm
[P4.d1.1]; equivalently the dim-reg value of the region term built with the renormalizing
approximator ([P4.d1.4]). The identity above is [P4.d1.3]. -/
noncomputable def regionTermValue (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) (ε : ℂ) : ℂ :=
  GE.evalD D (regionTermExpr th ren.ct T Γ i x Q μr R) ε -
    regionPdfCt ren T Γ i x Q μr μf R ε

/-- **[P4.d1.d2] Dim-reg value of the remainder** `DR[Γ − ∑_R C_R Γ]`: the dim-reg evaluation
[GE.17] of the remainder's graph expression [RG.15.d1]. -/
noncomputable def regionRemainderValue (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) : ℂ :=
  GE.evalD D (regionRemainderExpr th ren.ct T Γ i x Q μr) ε

/-- **[P4.d1.4]** The region value is the dim-reg value of the region term built with the
renormalizing approximator. -/
theorem regionTermValue_eq_ren (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) (ε : ℂ) :
    regionTermValue ren T Γ i x Q μr μf R ε =
      GE.evalD D (regionTermExprRen ren T Γ i x Q μr μf R) ε := by
  simp [regionTermValue, regionPdfCt, map_sub]

/-- **[P4.d1.d10] PDF-counterterm terms:** graph expressions all of whose terms carry a
PDF-counterterm replacement ([GE.11c]). -/
def pdfCtExprs (Γ : CutGraph th.nf) : Submodule ℂ (GE.GraphExpr Γ) :=
  Finsupp.supported ℂ ℂ {t : GE.Term Γ | t.pdfCt.isSome}

/-- **[P4.d1.5]** The approximator maps PDF-counterterm terms to PDF-counterterm terms: it never
changes a term's `pdfCt`. -/
theorem approx_mem_pdfCtExprs (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (R : Region Γ)
    (x Q : ℝ) {e : GE.GraphExpr Γ} (he : e ∈ pdfCtExprs Γ) :
    approx T Γ R x Q e ∈ pdfCtExprs Γ := by
  have hterm : ∀ t : GE.Term Γ, t.pdfCt.isSome → approxTerm R.A t ∈ pdfCtExprs Γ := by
    intro t ht
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _
        (by simpa [addPair, kGluonsExcept, momProj, onShellHard] using ht)
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _
            (by simpa [addPair, kGluonsExcept, momProj, onShellHard] using ht)
      · exact Finsupp.single_mem_supported ℂ _ (by simpa [kGluonsExcept, momProj, onShellHard] using ht)
    · exact Finsupp.single_mem_supported ℂ _ (by simpa [kGluonsExcept, momProj, onShellHard] using ht)
  rw [approx, Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun t ht =>
    Submodule.smul_mem _ _ (hterm t ((Finsupp.mem_supported ℂ e).mp he (Finsupp.mem_support_iff.mpr ht)))

/-- **[P4.d1.6]** The PDF-counterterm map lands in the PDF-counterterm terms. -/
theorem pdfCtMap_mem_pdfCtExprs (ren : MSbarScheme th D) (Γ : CutGraph th.nf) (R : Region Γ)
    (μr μf : ℝ) (e : GE.GraphExpr Γ) : pdfCtMap ren Γ R μr μf e ∈ pdfCtExprs Γ := by
  have hterm : ∀ t : GE.Term Γ, pdfCtTerm ren Γ R.A μr μf t ∈ pdfCtExprs Γ := by
    intro t
    unfold pdfCtTerm
    split
    · exact Submodule.zero_mem _
    · exact Submodule.sum_mem _ fun _ _ => Finsupp.single_mem_supported ℂ _ (by simp)
  rw [pdfCtMap, Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun t _ => Submodule.smul_mem _ _ (hterm t)

/-- **[P4.d1.19] No PDF counterterm at collinear order `0`:** if `A(R)` without the target-leg
self-energy vertices [P4.d1.d12] has collinear order `0`, then `K_R = 0`. -/
theorem pdfCtMap_eq_zero_of_order (ren : MSbarScheme th D) (Γ : CutGraph th.nf) (R : Region Γ)
    (μr μf : ℝ) (h0 : collinearOrder Γ (R.A \ targetSelfEnergyVertices Γ) = 0) :
    pdfCtMap ren Γ R μr μf = 0 := by
  have ht : pdfCtTerm ren Γ R.A μr μf = 0 := by
    funext t
    simp [pdfCtTerm, h0]
  rw [pdfCtMap, ht]
  exact Finsupp.linearCombination_zero _ _ _

/-- **[P4.d1.9] No PDF counterterm for the all-hard region:** if `A(R)` consists of target
vertices only, `collinearOrder A(R) = 0` and `K_R = 0` (hypothesis `hK` of [P4.d1.8]). -/
theorem pdfCtMap_eq_zero_of_target (ren : MSbarScheme th D) (Γ : CutGraph th.nf) (R : Region Γ)
    (μr μf : ℝ) (hR : ∀ v ∈ R.A, Γ.g.kind v = .target) : pdfCtMap ren Γ R μr μf = 0 := by
  refine pdfCtMap_eq_zero_of_order ren Γ R μr μf ?_
  unfold collinearOrder
  rw [Finset.sum_eq_zero fun v hv => by rw [hR v (Finset.mem_sdiff.mp hv).1]; rfl, Nat.zero_div]

/-- **[P4.d1.10]** Composing with the hard-part substitution [RG.11.d4] keeps the plus part
[GE.E33l] of a substitution: the plus entries of `hardSub` are those of the identity. -/
theorem plusPart_hardSub_comp {Γ : CutGraph th.nf} (ρ : GE.MomentumRouting Γ)
    (A : Finset (Fin Γ.g.nV)) (τ : GE.MomSub Γ) :
    ((hardSub ρ A).comp τ).plusPart = τ.plusPart := by
  funext j k
  simp only [GE.MomSub.plusPart, GE.MomSub.comp]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp only [hardSub]
    split_ifs <;> simp [GE.CompScale.collinear]
  · intro m _ hm
    simp [hardSub, Ne.symm hm]
  · simp

/-- **[P4.d1.11] One approximated piece of a PDF-counterterm term has the term's value**
([GE.15h]): if `A ⊆ p.A` for the term's PDF-counterterm replacement `p`, the momentum projection
[RG.11.d5], the on-shell hard kinematics [RG.11.d13] and the K-gluons [RG.11.d6] of `A` keep the
dim-reg value. -/
theorem termEvalD_kGluonsExcept_momProj {Γ : CutGraph th.nf} (A : Finset (Fin Γ.g.nV))
    (S : Finset (Fin Γ.g.nH)) (t : GE.Term Γ) {p : GE.PdfCt Γ} (hp : t.pdfCt = some p)
    (hA : A ⊆ p.A) :
    GE.termEvalD D (kGluonsExcept A S (onShellHard (momProj A t))) = GE.termEvalD D t := by
  classical
  refine GE.termEvalD_eq_of_hard D (by simp [hp]) rfl rfl rfl ?_ (fun _ _ _ _ => rfl) ?_
  · intro p' _ h _
    simp only [kGluonsExcept, onShellHard, momProj]
    split_ifs
    · exact plusPart_hardSub_comp _ _ _
    · rfl
  · intro p' hp' h hh
    obtain rfl : p = p' := Option.some_injective _ (hp.symm.trans hp')
    simp only [kGluonsExcept, onShellHard, momProj]
    split_ifs with hc
    · exfalso
      obtain ⟨hmem, -, -⟩ := hc
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hh.2 (hA hmem.2)
    · rfl

/-- **[P4.d1.12]** A collinear pair projection [RG.11.d7] does not change the dim-reg value of a
PDF-counterterm term ([GE.15h]: pair projections are not read). -/
theorem termEvalD_addPair {Γ : CutGraph th.nf} (q : GE.PairProj Γ) (u : GE.Term Γ)
    (hu : u.pdfCt.isSome) : GE.termEvalD D (addPair q u) = GE.termEvalD D u :=
  GE.termEvalD_eq_of_hard D hu rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- **[P4.d1.13] `T_R` keeps the value of a PDF-counterterm term** ((iii) of [P4.d1.8], per term):
if `A ⊆ p.A` for the term's replacement `p`, and the approximation [RG.11.d8] of `A` is a single
term with coefficient `1` (a quark or antiquark attachment on some side, or exactly one uncut
gluon attachment on each side), then `evalD (approxTerm A t) = evalD t`. -/
theorem evalD_approxTerm_eq {Γ : CutGraph th.nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    {p : GE.PdfCt Γ} (hp : t.pdfCt = some p) (hA : A ⊆ p.A)
    (h1 : (quarkAttach Γ A true).Nonempty ∨ (quarkAttach Γ A false).Nonempty ∨
      ((physGluonAttach Γ A true).card = 1 ∧ (physGluonAttach Γ A false).card = 1)) :
    GE.evalD D (approxTerm A t) = GE.termEvalD D t := by
  have hs : ∀ S, (kGluonsExcept A S (onShellHard (momProj A t))).pdfCt.isSome := by
    intro S; simp [kGluonsExcept, onShellHard, momProj, hp]
  unfold approxTerm
  split
  · rw [GE.evalD_single, one_smul, termEvalD_addPair _ _ (hs _),
      termEvalD_kGluonsExcept_momProj A _ t hp hA]
  · rename_i hl hr
    have hl' : quarkAttach Γ A true = ∅ := Finset.toList_eq_nil.mp hl
    have hr' : quarkAttach Γ A false = ∅ := Finset.toList_eq_nil.mp hr
    rcases h1 with h | h | ⟨hgl, hgr⟩
    · simp [hl'] at h
    · simp [hr'] at h
    · split_ifs
      · obtain ⟨gl, hgl⟩ := Finset.card_eq_one.mp hgl
        obtain ⟨gr, hgr⟩ := Finset.card_eq_one.mp hgr
        rw [hgl, hgr, Finset.sum_singleton, Finset.sum_singleton, GE.evalD_single, one_smul,
          termEvalD_addPair _ _ (hs _), termEvalD_kGluonsExcept_momProj A _ t hp hA]
      · rw [GE.evalD_single, one_smul, termEvalD_kGluonsExcept_momProj A _ t hp hA]
  · rw [GE.evalD_single, one_smul, termEvalD_kGluonsExcept_momProj A _ t hp hA]

/-- **[P4.d1.d11] PDF-counterterm terms above `A`:** graph expressions all of whose terms carry
a PDF-counterterm replacement ([GE.11c]) whose replaced vertex set contains `A`. -/
def pdfCtExprsAbove (Γ : CutGraph th.nf) (A : Finset (Fin Γ.g.nV)) :
    Submodule ℂ (GE.GraphExpr Γ) :=
  Finsupp.supported ℂ ℂ {t : GE.Term Γ | ∃ p, t.pdfCt = some p ∧ A ⊆ p.A}

/-- **[P4.d1.14]** The approximator maps PDF-counterterm terms above `A` to such terms (as
[P4.d1.5]: it never changes a term's `pdfCt`). -/
theorem approx_mem_pdfCtExprsAbove (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (R : Region Γ)
    (x Q : ℝ) (A : Finset (Fin Γ.g.nV)) {e : GE.GraphExpr Γ} (he : e ∈ pdfCtExprsAbove Γ A) :
    approx T Γ R x Q e ∈ pdfCtExprsAbove Γ A := by
  have hterm : ∀ t : GE.Term Γ, (∃ p, t.pdfCt = some p ∧ A ⊆ p.A) →
      approxTerm R.A t ∈ pdfCtExprsAbove Γ A := by
    intro t ht
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _
        (by simpa [addPair, kGluonsExcept, momProj, onShellHard] using ht)
    · split_ifs
      · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
          Finsupp.single_mem_supported ℂ _
            (by simpa [addPair, kGluonsExcept, momProj, onShellHard] using ht)
      · exact Finsupp.single_mem_supported ℂ _
          (by simpa [kGluonsExcept, momProj, onShellHard] using ht)
    · exact Finsupp.single_mem_supported ℂ _
        (by simpa [kGluonsExcept, momProj, onShellHard] using ht)
  rw [approx, Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun t ht =>
    Submodule.smul_mem _ _ (hterm t
      ((Finsupp.mem_supported ℂ e).mp he (Finsupp.mem_support_iff.mpr ht)))

/-- **[P4.d1.15]** The PDF-counterterm map of `R` lands in the PDF-counterterm terms above any
`A ⊆ A(R)`. -/
theorem pdfCtMap_mem_pdfCtExprsAbove (ren : MSbarScheme th D) (Γ : CutGraph th.nf) (R : Region Γ)
    (μr μf : ℝ) {A : Finset (Fin Γ.g.nV)} (hA : A ⊆ R.A) (e : GE.GraphExpr Γ) :
    pdfCtMap ren Γ R μr μf e ∈ pdfCtExprsAbove Γ A := by
  have hterm : ∀ t : GE.Term Γ, pdfCtTerm ren Γ R.A μr μf t ∈ pdfCtExprsAbove Γ A := by
    intro t
    unfold pdfCtTerm
    split
    · exact Submodule.zero_mem _
    · exact Submodule.sum_mem _ fun _ _ => Finsupp.single_mem_supported ℂ _ ⟨_, rfl, hA⟩
  rw [pdfCtMap, Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun t _ => Submodule.smul_mem _ _ (hterm t)

/-- **[P4.d1.16]** At a top region `H`, `C_R − C_R^ren` consists of PDF-counterterm terms above
`A(H)` (as [P4.d1.7]; every `A(R')` contains `A(H)`). -/
theorem regionTermExpr_sub_ren_mem_above (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) {H : Region Γ} (hH : IsTop H)
    (R : Region Γ) :
    regionTermExpr th ren.ct T Γ i x Q μr R - regionTermExprRen ren T Γ i x Q μr μf R ∈
      pdfCtExprsAbove Γ H.A := by
  have := Subtraction.subtractionTerm_sub_add_mem
    (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (fun R' => (pdfCtMap ren Γ R' μr μf).toAddMonoidHom) (pdfCtExprsAbove Γ H.A).toAddSubgroup
    (fun R' e he => approx_mem_pdfCtExprsAbove T Γ R' x Q H.A he)
    (fun R' e => pdfCtMap_mem_pdfCtExprsAbove ren Γ R' μr μf (hH R') e)
    (GE.disExpr th ren.ct T Γ i x Q μr) R
  have heq : (fun R' => (approx T Γ R' x Q + pdfCtMap ren Γ R' μr μf).toAddMonoidHom) =
      fun R' => (approx T Γ R' x Q).toAddMonoidHom + (pdfCtMap ren Γ R' μr μf).toAddMonoidHom := by
    funext R'
    ext e
    rfl
  rw [regionTermExpr, regionTermExprRen, heq]
  exact this

/-- **[P4.d1.17] (iii) of [P4.d1.8] from [P4.d1.13]:** if the approximation of `A` is a single
term with coefficient `1` (hypothesis `h1` of [P4.d1.13]), then `evalD ∘ T_R = evalD` on the
PDF-counterterm terms above `A(R)`. -/
theorem evalD_approx_eq_of_above (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (R : Region Γ)
    (x Q : ℝ)
    (h1 : (quarkAttach Γ R.A true).Nonempty ∨ (quarkAttach Γ R.A false).Nonempty ∨
      ((physGluonAttach Γ R.A true).card = 1 ∧ (physGluonAttach Γ R.A false).card = 1))
    {e : GE.GraphExpr Γ} (he : e ∈ pdfCtExprsAbove Γ R.A) :
    GE.evalD D (approx T Γ R x Q e) = GE.evalD D e := by
  conv_rhs => rw [← Finsupp.sum_single e]
  rw [approx, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht => ?_
  obtain ⟨p, hp, hA⟩ := (Finsupp.mem_supported ℂ e).mp he (Finset.mem_coe.mpr ht)
  rw [map_smul, evalD_approxTerm_eq R.A t hp hA h1, GE.evalD_single]

/-- **[P4.d1.7] The PDF counterterm of a region term is the value of PDF-counterterm terms only:**
`C_R − C_R^ren` lies in [P4.d1.d10] ([I.5] with [P4.d1.5], [P4.d1.6]). So [P4.d1.2] is a statement
about the dim-reg evaluation of PDF-counterterm terms alone. -/
theorem regionTermExpr_sub_ren_mem (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) :
    regionTermExpr th ren.ct T Γ i x Q μr R - regionTermExprRen ren T Γ i x Q μr μf R ∈
      pdfCtExprs Γ := by
  have := Subtraction.subtractionTerm_sub_add_mem
    (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (fun R' => (pdfCtMap ren Γ R' μr μf).toAddMonoidHom) (pdfCtExprs Γ).toAddSubgroup
    (fun R' e he => approx_mem_pdfCtExprs T Γ R' x Q he)
    (fun R' e => pdfCtMap_mem_pdfCtExprs ren Γ R' μr μf e) (GE.disExpr th ren.ct T Γ i x Q μr) R
  have heq : (fun R' => (approx T Γ R' x Q + pdfCtMap ren Γ R' μr μf).toAddMonoidHom) =
      fun R' => (approx T Γ R' x Q).toAddMonoidHom + (pdfCtMap ren Γ R' μr μf).toAddMonoidHom := by
    funext R'
    ext e
    rfl
  rw [regionTermExpr, regionTermExprRen, heq]
  exact this

/-- **[P4.d1.8] Reduction of [P4.d1.2] to the top region** (region-terms agent, 2026-12-06): if
the regions of `Γ` have a top element `H` (the all-hard region), its PDF-counterterm map vanishes
(`K_H = 0`), and the dim-reg value of PDF-counterterm terms is invariant under `T_H`, then the PDF
counterterms cancel over the regions. With `E_R = C_R − C_R^ren`: `E_H = −T_H(∑_{R<H} E_R)`, and
`∑_{R<H} E_R` consists of PDF-counterterm terms [P4.d1.7]. -/
theorem sum_regionPdfCt_eq_zero_of_isTop (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) {H : Region Γ} (hH : IsTop H)
    (hK : pdfCtMap ren Γ H μr μf = 0)
    (hT : ∀ e ∈ pdfCtExprsAbove Γ H.A, GE.evalD D (approx T Γ H x Q e) ε = GE.evalD D e ε) :
    ∑ R : Region Γ, regionPdfCt ren T Γ i x Q μr μf R ε = 0 := by
  classical
  set E : Region Γ → GE.GraphExpr Γ := fun R =>
    regionTermExpr th ren.ct T Γ i x Q μr R - regionTermExprRen ren T Γ i x Q μr μf R with hEdef
  have hE : E H = -approx T Γ H x Q (∑ R ∈ Finset.univ.filter (· < H), E R) := by
    simp only [hEdef, regionTermExpr, regionTermExprRen]
    rw [Subtraction.subtractionTerm_eq, Subtraction.subtractionTerm_eq, Subtraction.beforeRegion,
      Subtraction.beforeRegion]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.add_apply, hK, LinearMap.zero_apply,
      add_zero, Finset.sum_sub_distrib, map_sub]
    abel
  have hmem : ∑ R ∈ Finset.univ.filter (· < H), E R ∈ pdfCtExprsAbove Γ H.A :=
    Submodule.sum_mem _ fun R _ => regionTermExpr_sub_ren_mem_above ren T Γ i x Q μr μf hH R
  have hfilt : Finset.univ.filter (· < H) = Finset.univ.erase H := by
    ext R
    simp [lt_iff_le_and_ne, hH R]
  calc ∑ R : Region Γ, regionPdfCt ren T Γ i x Q μr μf R ε
      = ∑ R : Region Γ, GE.evalD D (E R) ε := rfl
    _ = GE.evalD D (E H) ε + ∑ R ∈ Finset.univ.erase H, GE.evalD D (E R) ε :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ H)).symm
    _ = 0 := by
        rw [hE, map_neg, Pi.neg_apply, hT _ hmem, hfilt, map_sum, Finset.sum_apply,
          neg_add_cancel]

/-- **[P4.d1.18] [P4.d1.2] at a target-only top region with one parton per side:** if the
regions of `Γ` have a top element `H` whose `A(H)` consists of target vertices ([P4.d1.9]: `K_H = 0`)
and whose approximation is a single term ([P4.d1.17]), the PDF counterterms cancel over the
regions. If `Γ` has no region at all, the sum is empty. -/
theorem sum_regionPdfCt_eq_zero_of_top_target (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) {H : Region Γ} (hH : IsTop H)
    (htgt : ∀ v ∈ H.A, Γ.g.kind v = .target)
    (h1 : (quarkAttach Γ H.A true).Nonempty ∨ (quarkAttach Γ H.A false).Nonempty ∨
      ((physGluonAttach Γ H.A true).card = 1 ∧ (physGluonAttach Γ H.A false).card = 1)) :
    ∑ R : Region Γ, regionPdfCt ren T Γ i x Q μr μf R ε = 0 :=
  sum_regionPdfCt_eq_zero_of_isTop ren T Γ i x Q μr μf ε hH
    (pdfCtMap_eq_zero_of_target ren Γ H μr μf htgt)
    fun e he => congrFun (evalD_approx_eq_of_above T Γ H x Q h1 he) ε

/-- **[P4.d1.20] No PDF counterterm in any region:** if `K_R = 0` for every region, then
`C_R = C_R^ren` and every PDF counterterm [P4.d1.1] vanishes. -/
theorem regionPdfCt_eq_zero_of_pdfCtMap (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ)
    (hK : ∀ R : Region Γ, pdfCtMap ren Γ R μr μf = 0) (R : Region Γ) :
    regionPdfCt ren T Γ i x Q μr μf R ε = 0 := by
  have heq : (fun R' => (approx T Γ R' x Q + pdfCtMap ren Γ R' μr μf).toAddMonoidHom) =
      fun R' => (approx T Γ R' x Q).toAddMonoidHom := by
    funext R'
    rw [hK R', add_zero]
  rw [regionPdfCt, regionTermExprRen, heq, regionTermExpr, sub_self, map_zero]
  rfl

/-- **[P4.d1.21] A target-leg self-energy carries most of the `g_s` power:** in a DIS graph
with `gPower ≤ 2` whose singleton target fails the hard-part clause [RG.5a], every `A(R)` without
the target-leg self-energy vertices [P4.d1.d12] has collinear order `0`, so `K_R = 0`. -/
theorem pdfCtMap_eq_zero_of_targetSelfEnergy (ren : MSbarScheme th D) {Γ : CutGraph th.nf}
    (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) {t : Fin Γ.g.nV}
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = t) (hSE : ¬ Γ.NoTargetSelfEnergy {t})
    (μr μf : ℝ) (R : Region Γ) : pdfCtMap ren Γ R μr μf = 0 := by
  classical
  have hm : ∀ v, v ∈ ({t} : Finset (Fin Γ.g.nV)) ↔ Γ.g.kind v = .target := fun v => by
    simp [ht v]
  -- a target-leg self-energy vertex with positive `g_s` power
  obtain ⟨v₀, hv₀, hp⟩ : ∃ v₀ ∈ targetSelfEnergyVertices Γ, 1 ≤ (Γ.g.kind v₀).gPower := by
    by_contra hcon
    refine hSE fun h h1 h2 h3 W hW h4 h5 h6 => ?_
    by_contra hC
    refine hcon ⟨Γ.g.vtx h, ?_, ?_⟩
    · simp only [targetSelfEnergyVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [hm] at h1 h2 h6 hC
      refine ⟨h, W, h1, h2, h3, fun u hu => ?_, h4, h5, h6, hC, h4⟩
      have := hW hu
      simp only [Finset.mem_compl, hm] at this
      simpa using this
    · have hnt : Γ.g.vtx h ≠ t := by simpa using h1
      have hnp : ¬ ((Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome) := fun hp =>
        hC (Or.inl ⟨_, h4, hp⟩)
      have hct := hD.wf.ct_pos (Γ.g.vtx h)
      have hpdf := hD.no_pdfOp (Γ.g.vtx h)
      have htg : Γ.g.kind (Γ.g.vtx h) ≠ .target := fun he => hnt ((ht _).1 he)
      cases hk' : Γ.g.kind (Γ.g.vtx h) <;>
        simp_all [VertexKind.gPower, VertexKind.ctOrder, VertexKind.photonFlavor] <;> omega
  refine pdfCtMap_eq_zero_of_order ren Γ R μr μf (Nat.div_eq_of_lt ?_)
  have hsub : R.A \ targetSelfEnergyVertices Γ ⊆ Finset.univ.erase v₀ := fun v hv =>
    Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hv).2 (he ▸ hv₀), Finset.mem_univ _⟩
  have htot := Finset.add_sum_erase Finset.univ (fun v => (Γ.g.kind v).gPower) (Finset.mem_univ v₀)
  have hle := Finset.sum_le_sum_of_subset (f := fun v => (Γ.g.kind v).gPower) hsub
  have hG : Γ.g.gPower = ∑ v, (Γ.g.kind v).gPower := rfl
  omega

/-- **[P4.d1.2] PDF counterterm cancellation.** Old → new (B65 (c), lead
2026-12-14): cancellation over the regions of a single graph → cancellation over
the regions and cut graphs of a fixed order. Proof graph by graph: a graph without regions has an
empty sum; if the singleton target satisfies the hard-part clause [RG.5a], the top region is
target-only ([RG.T10], [P4.d1.18]); otherwise the graph has a target-leg self-energy and every
`K_R = 0` ([P4.d1.21], [P4.d1.20]; this uses [P4.d1.d7] as changed by B65 P4.d1.2 (B)). -/
theorem sum_regionPdfCt_eq_zero (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) :
    ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ, regionPdfCt ren T Γ i x Q μr μf R ε = 0 := by
  classical
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hD, hkΓ⟩ := hΓ
  have hk2 : Γ.g.gPower ≤ 2 := hkΓ ▸ hk
  obtain ⟨t, ht⟩ := hD.exists_target
  by_cases hSE : Γ.NoTargetSelfEnergy {t}
  · rcases isEmpty_or_nonempty (Region Γ) with hR | hR
    · simp
    obtain ⟨R⟩ := hR
    obtain ⟨H, hH, htgt, h1⟩ := hD.exists_top_target hk2 R fun t' ht' => by
      rw [(ht t').1 ht']; exact hSE
    exact sum_regionPdfCt_eq_zero_of_top_target ren T Γ i x Q μr μf ε hH htgt h1
  · exact Finset.sum_eq_zero fun R _ => regionPdfCt_eq_zero_of_pdfCtMap ren T Γ i x Q μr μf ε
      (pdfCtMap_eq_zero_of_targetSelfEnergy ren hD hk2 ht hSE μr μf) R

/-- **[P4.d1.3] One-loop subtraction identity.** Old → new (B65 (c), lead 2026-12-14):
the region values and remainder reproduce the graph value per graph → they
reproduce the DIS sum at fixed order. The bare identity holds graph by graph by
[I.1] and linearity of [GE.17]. The PDF counterterms cancel by [P4.d1.2]. -/
theorem sum_regionTermValue_add_remainderValue (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) :
    (∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) +
      (∑ Γ ∈ disGraphs th.nf k, regionRemainderValue ren T Γ i x Q μr ε) =
        ren.disSum T k i x Q μr ε := by
  have h (Γ : CutGraph th.nf) :
      (∑ R : Region Γ, GE.evalD D (regionTermExpr th ren.ct T Γ i x Q μr R) ε) +
        regionRemainderValue ren T Γ i x Q μr ε =
          disGraphValue th D ren.ct T Γ i x Q μr ε := by
    simpa [regionRemainderValue, regionTermExpr, regionRemainderExpr, disGraphValue] using
      Subtraction.sum_map_subtractionTerm_add_map_remainder
        (fun R => (approx T Γ R x Q).toAddMonoidHom) (GE.disExpr th ren.ct T Γ i x Q μr)
        ((Pi.evalAddMonoidHom (fun _ : ℂ => ℂ) ε).comp (GE.evalD D).toAddMonoidHom)
  simp only [regionTermValue, Finset.sum_sub_distrib, sum_regionPdfCt_eq_zero ren T hk,
    sub_zero, ← Finset.sum_add_distrib, MSbarScheme.disSum]
  exact Finset.sum_congr rfl fun Γ _ => h Γ

/-- **[R.15a.1] (c2.0) Dim-reg continuity of the remainder of one forward graph** (B21 (c2.0)):
from [R.15a.d4] (the H5 clause `dimReg`), for all large `Q` the `d`-extended remainders
[R.15a.d2] of the cuts of `G` tend, as `ε → 0`, to the 4-d remainder integral [RG.15] of `G`.
Dominated convergence on the outer variables; pointwise, the transverse values converge by the
continuity of the family, of `Ω_{2−2ε}` ([P0.6a]-type analyticity, `analyticAt_sphereArea`) and by
[P0.3] at `ε = 0`. -/
theorem tendsto_sum_remainderValueDExt_of_dimReg {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {k : ℕ} {i : StructFn} {x : Ioo (0 : ℝ) 1} {μr : ℝ}
    {G : FGraph th.nf} (h : DimRegContinuityAt ren T k i x μr G) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ren.ct T ⟨G, s⟩ i x Q μr ε)
        (𝓝[≠] 0)
        (𝓝 (∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
          ∂fwdMeasure G)) := by
  filter_upwards [h] with Q ⟨Ω, _, ν, f, A, g, hg, hae, hbd, heq, h0⟩
  rw [h0]
  refine Tendsto.congr' (heq.mono fun ε hε => hε.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence g (hbd.mono fun ε h => h.1)
    (hbd.mono fun ε h => h.2) hg ?_
  filter_upwards [hae] with ω ⟨hT, _, hint⟩
  rw [← DR.radialDR_eq_radialIntegral (A 0 ω) one_pos hint]
  unfold transverseValueD
  refine Tendsto.mul ?_ hT
  have hc : ContinuousAt (fun ε : ℂ => DR.sphereArea (2 - 2 * ε)) 0 := by
    have := (DR.analyticAt_sphereArea (2 - 2 * 0)).continuousAt
    exact this.comp (f := fun ε : ℂ => 2 - 2 * ε) (by fun_prop)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simpa using this

/-- **[R.15a.2] (c2.0) summed over graphs:** for all large `Q`, the `d`-extended remainders
[R.15a.d2], summed over the DIS cut graphs with `gPower = k ≤ 2`, tend to the sum over forward
graphs of the 4-d remainder integrals; from H5 `dimReg` and [R.15a.1], regrouped by [RG.12i]. -/
theorem tendsto_sum_remainderValueDExt {ren : MSbarScheme th D} {T : TargetSubgraph th.nf}
    {hLR : LeadingRegions.InclusiveDIS ren T} (hPC : ApproximatorBounds ren T hLR) {k : ℕ}
    (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, remainderValueDExt D th ren.ct T Γ i x Q μr ε)
        (𝓝[≠] 0)
        (𝓝 (∑ G ∈ forwardGraphs th.nf k,
          ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
            ∂fwdMeasure G)) := by
  have hall : ∀ᶠ Q in atTop, ∀ G ∈ forwardGraphs th.nf k,
      Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G,
          remainderValueDExt D th ren.ct T ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
          ∂fwdMeasure G)) :=
    (Filter.eventually_all_finset _).2 fun G hG =>
      tendsto_sum_remainderValueDExt_of_dimReg (hPC.dimReg k hk i x μr hμr G hG)
  filter_upwards [hall] with Q hQ
  simp_rw [sum_disGraphs_eq_sum_forwardGraphs th.nf k]
  exact tendsto_finsetSum _ hQ

/-- **[R.15a.3.p2d] A counterterm graph has `gPower ≥ 2`** (B54): a counterterm vertex has order
`j ≥ 1` ([G.14] `ct_pos`) and coupling power `2j` or more ([G.9]). So for `k < 2` no DIS cut graph
with `gPower = k` has a counterterm vertex. -/
theorem two_le_of_mem_disGraphs_hasCt {nf k : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf k)
    (hct : GE.hasCt (Γ := Γ) = true) : 2 ≤ k := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hD, rfl⟩ := hΓ
  simp only [GE.hasCt, List.any_eq_true, List.mem_finRange, true_and] at hct
  obtain ⟨v, hv⟩ := hct
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hv
  have h1 := hD.wf.ct_pos v j hj
  have hv2 : 2 ≤ (Γ.g.kind v).gPower := by
    cases hk : Γ.g.kind v <;> simp_all [VertexKind.ctOrder, VertexKind.gPower] <;> omega
  calc 2 ≤ (Γ.g.kind v).gPower := hv2
    _ ≤ Γ.g.gPower := by
      unfold FGraph.gPower
      exact Finset.single_le_sum (f := fun w => (Γ.g.kind w).gPower)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

/-- **[R.15a.3.p2k] Dim-reg value of the region terms of a DIS cut graph** (B61, decision (i) for
[R.15a.3.p2e], project lead 2026-12-09): `∑_R DR[C_R Γ]`, the dim-reg values [GE.17] of the
subtraction terms [RG.13.d1] summed over the regions of `Γ`. Since B61 (a) the pair-projected
terms have the `d`-dimensional value [GE.E26c], so this is no longer `0` for the counterterm
handbags (`ctCurrent`: `δ₁ ×` the projected Born term). -/
noncomputable def regionValueD (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) : ℂ :=
  ∑ R, GE.evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr R) ε

/-- **[R.15a.3.keep.h7]** A graph failing `Keep` has no region [RG.5], so its region-term value
[R.15a.3.p2k] is `0`. -/
theorem regionValueD_eq_zero_of_not_keep (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hk : ¬ Keep Γ) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    regionValueD ct T Γ i x Q μr ε = 0 := by
  haveI : IsEmpty (Region Γ) := ⟨fun R => hk (keep_of_region R)⟩
  simp [regionValueD]

/-- **[R.15a.3.p2l] The UV value of a counterterm graph's remainder** (B61, decision (i) for
[R.15a.3.p2e]): for a DIS cut graph with a counterterm vertex, [R.15a.d1b] is the whole dim-reg
value of every term, so the UV value [R.15a.d1] of its remainder is its own dim-reg value [GE.17]
minus the region-term value [R.15a.3.p2k] (by [I.3]). -/
theorem remainderUVValueD_ct_eq (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hct : GE.hasCt (Γ := Γ) = true) (i : StructFn) (x Q μr : ℝ)
    (ε : ℂ) :
    remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
      GE.evalD radialDimReg (GE.disExpr th ct T Γ i x Q μr) ε -
        regionValueD ct T Γ i x Q μr ε := by
  have h1 : termUVValueD (th := th) radialDimReg (Γ := Γ) = GE.termEvalD radialDimReg := by
    funext t ε'
    simp [termUVValueD, hct]
  have h2 : remainderUVValueD radialDimReg th ct T Γ i x Q μr =
      GE.evalD radialDimReg (regionRemainderExpr th ct T Γ i x Q μr) := by
    rw [remainderUVValueD, h1]
    rfl
  have h3 := Subtraction.map_remainder_eq (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr) (GE.evalD radialDimReg (Γ := Γ)).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at h3
  rw [h2, regionRemainderExpr, h3]
  simp [regionValueD, regionTermExpr, Finset.sum_apply]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2h] Classification of the counterterm graphs at `gPower = 2`** (B54, step 1):
a DIS cut graph with a counterterm vertex and `gPower = 2` that is not a labelling [R.15a.3.c9] of
one of the eight counterterm handbags [R.15a.3.c1]–[R.15a.3.c4], [R.15a.3.c10]–[R.15a.3.c13] has
dim-reg value `0`: outside the
chain scope [GE.E24] (`ctGluon`, `ctGhost`, four target legs), or an on-shell insertion [GE.E27b]
(`ctQuark` on the cut line). Precedent: [GE.E33ac]. The same holds for its region terms
[R.15a.3.p2k] (B61, decision (i) for [R.15a.3.p2e], project lead 2026-12-09; old statement: only
the graph's own value `= 0`). The antiquark-flow handbags [R.15a.3.c10]–[c13] were added to `hnot`
by B63, decision (A), project lead 2026-12-14 (old `hnot`: the quark-flow [c1]–[c4] only).
`hkeep` ([R.15a.3.keep], at most one quark-like target leg per side) was added by B67, Codex
proposal approved by the project lead 2026-12-14 (the four-target-leg current-counterterm graphs are
higher twist and enter [R.15a]/[R.15] through [R.15a.3.E]). -/
theorem evalD_disExpr_ct_of_not_mem_labellings (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 2)
    (hct : GE.hasCt (Γ := Γ) = true) (hkeep : Keep Γ)
    (hnot : ∀ f, Γ ∉ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.ctQuarkLeft f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.ctQuarkRight f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.antiCtCurrentRight f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f) ∧
      Γ ∉ CtGraphs.labellings (CtGraphs.antiCtQuarkRight f))
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    GE.evalD radialDimReg (GE.disExpr th ren.ct T Γ i x Q μr) ε = 0 ∧
      regionValueD ren.ct T Γ i x Q μr ε = 0 := by
  -- the unique counterterm vertex [R.15a.3.p2h.h7]
  obtain ⟨v, hv, hpow⟩ := CtGraphs.ctVertex_of_mem_disGraphs_two hΓ hct
  rcases hv with ⟨f, hvf⟩ | hvg
  · -- `ctCurrent` / `ctQuark`: `target_cut` and `hkeep` give one quark-like target leg per
    -- side [R.15a.3.p2h.h12]; the classification leaves the eight handbags (excluded by `hnot`)
    -- and the cut-line insertion [R.15a.3.p2h.h2]
    obtain ⟨hD, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
    rcases hvf with hvc | hvq
    · exfalso
      rcases CtGraphs.mem_labellings_of_ctCurrent hD hkeep v f hvc hpow with h | h | h | h
      exacts [(hnot f).1 h, (hnot f).2.1 h, (hnot f).2.2.2.2.1 h, (hnot f).2.2.2.2.2.1 h]
    · rcases CtGraphs.ctQuark_cases hD hkeep v f hvq hpow with h | h | h | h | h
      · exact ((hnot f).2.2.1 h).elim
      · exact ((hnot f).2.2.2.1 h).elim
      · exact ((hnot f).2.2.2.2.2.2.1 h).elim
      · exact ((hnot f).2.2.2.2.2.2.2 h).elim
      · have hos := CtGraphs.evalD_disExpr_and_regions_of_onShellInsertion ren.ct T i x Q μr ε
          (fun R _ => h (GE.disKin th ren.ct T i x Q μr) R)
        exact hos
  · -- `ctGluon` / `ctGhost`: outside every chain construction [R.15a.3.p2h.h4]
    exact CtGraphs.evalD_disExpr_and_regions_of_ctGluon_or_ctGhost ren.ct T i x Q μr ε v 1 hvg

/-- **[R.15a.3.p2i.r1] Relabelling invariance of the counterterm handbags' region
terms** (second conjunct of [R.15a.3.p2i]; B61 decision (i), B63 (A)): each labelling of a
counterterm handbag has the region sum [R.15a.3.p2k] of the representative. Route: the
bijection `Region Γ ≃ Region (Γ.relabel σV σH)` and compatibility of the approximators. -/
theorem regionValueD_ctHandbag_relabel (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) {Γ₀ : CutGraph th.nf}
    (h₀ : Γ₀ = CtGraphs.ctCurrentLeft f ∨ Γ₀ = CtGraphs.ctCurrentRight f ∨
      Γ₀ = CtGraphs.ctQuarkLeft f ∨ Γ₀ = CtGraphs.ctQuarkRight f ∨
      Γ₀ = CtGraphs.antiCtCurrentLeft f ∨ Γ₀ = CtGraphs.antiCtCurrentRight f ∨
      Γ₀ = CtGraphs.antiCtQuarkLeft f ∨ Γ₀ = CtGraphs.antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    regionValueD ren.ct T (Γ₀.relabel σV σH) i x Q μr ε =
      regionValueD ren.ct T Γ₀ i x Q μr ε := by
  -- both region sums are single approximated terms ([R.15a.3.p2i.r1.h14])
  obtain ⟨A₀, hA₀, h1, h2⟩ :=
    CtGraphs.sum_regionTerm_ctHandbag_relabel radialDimReg ren.ct T f h₀ σV σH i x Q μr ε
  unfold regionValueD
  rw [h1, h2]
  -- the dim-reg value of `T_{σV A₀}` of the labelling is that of `T_{A₀}Γ₀`
  -- ([R.15a.3.p2i.r1.h65] with [R.15a.3.p2i.r1.h66], per handbag [R.15a.3.p2i.r1.h67]–[h70])
  rcases h₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hA : A₀ = {0} := CtGraphs.region_A_ctCurrentLeft f ⟨A₀, hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_ctCurrentLeft radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0} := CtGraphs.region_A_ctCurrentRight f ⟨A₀, hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_ctCurrentRight radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0, 3} := CtGraphs.region_A_ctQuarkLeft f ⟨A₀, hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_ctQuarkLeft radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0, 3} := CtGraphs.region_A_ctQuarkRight f ⟨A₀, hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_ctQuarkRight radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0} := CtGraphs.region_A_ctCurrentLeft f
      ⟨A₀, (CutGraph.isRegion_dual_fields (CtGraphs.ctCurrentLeft f) A₀).mp hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_antiCtCurrentLeft radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0} := CtGraphs.region_A_ctCurrentRight f
      ⟨A₀, (CutGraph.isRegion_dual_fields (CtGraphs.ctCurrentRight f) A₀).mp hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_antiCtCurrentRight radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0, 3} := CtGraphs.region_A_ctQuarkLeft f
      ⟨A₀, (CutGraph.isRegion_dual_fields (CtGraphs.ctQuarkLeft f) A₀).mp hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_antiCtQuarkLeft radialDimReg ren.ct T f σV σH i x Q μr ε
  · have hA : A₀ = {0, 3} := CtGraphs.region_A_ctQuarkRight f
      ⟨A₀, (CutGraph.isRegion_dual_fields (CtGraphs.ctQuarkRight f) A₀).mp hA₀⟩
    subst hA
    exact CtGraphs.evalD_approx_relabel_antiCtQuarkRight radialDimReg ren.ct T f σV σH i x Q μr ε

/-- **[R.15a.3.p2i] Relabelling invariance of the counterterm handbags' values** (B54,
step 2): each labelling [R.15a.3.c9] of a counterterm handbag has the dim-reg value of the
representative, and so has the sum of its region terms [R.15a.3.p2k] (B61, decision (i) for
[R.15a.3.p2e], project lead 2026-12-09; old statement: only the graph's own value).
Precedent: [GE.E33ab] `pdfTreeLabellings_value`. `h₀` covers the antiquark-flow handbags
[R.15a.3.c10]–[c13] since B63, decision (A), project lead 2026-12-14 (old: [c1]–[c4] only). -/
theorem evalD_disExpr_ctHandbag_relabel (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) {Γ₀ : CutGraph th.nf}
    (h₀ : Γ₀ = CtGraphs.ctCurrentLeft f ∨ Γ₀ = CtGraphs.ctCurrentRight f ∨
      Γ₀ = CtGraphs.ctQuarkLeft f ∨ Γ₀ = CtGraphs.ctQuarkRight f ∨
      Γ₀ = CtGraphs.antiCtCurrentLeft f ∨ Γ₀ = CtGraphs.antiCtCurrentRight f ∨
      Γ₀ = CtGraphs.antiCtQuarkLeft f ∨ Γ₀ = CtGraphs.antiCtQuarkRight f)
    (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    GE.evalD radialDimReg (GE.disExpr th ren.ct T (Γ₀.relabel σV σH) i x Q μr) ε =
      GE.evalD radialDimReg (GE.disExpr th ren.ct T Γ₀ i x Q μr) ε ∧
    regionValueD ren.ct T (Γ₀.relabel σV σH) i x Q μr ε =
      regionValueD ren.ct T Γ₀ i x Q μr ε :=
  ⟨CtGraphs.evalD_disExpr_ctHandbag_relabel_eq radialDimReg ren.ct T f h₀ σV σH i x Q μr ε,
    regionValueD_ctHandbag_relabel ren T f h₀ σV σH i x Q μr ε⟩

/-- **[R.15a.3.p2j] The partner identity** (B53 route (i), B54 steps 3–4): for a valid
MS-bar scheme and a target with [H3] collinear scaling, for all large `Q` and `ε` near `0`, the
labelling class of the `ctCurrent` handbag and that of its `ctQuark` partner (same side) have
opposite summed values. Route: the chain of the `ctQuark` graph is `−k²/(k² + iη)` times the
`ctCurrent` chain at fixed `η` (target legs amputated, [GE.E22]); `δ₁ = δ₂` ([H2.w]); the
`η → 0` limit by [R.15a.3.p2g], with the tree integrand integrable by the [H3] decay bound.
The same partner identity holds for the region terms [R.15a.3.p2k] (B61, decision (i) for
[R.15a.3.p2e], project lead 2026-12-09; old statement: the first two conjuncts only): the
`ctCurrent` handbag has the single region `A = {target}`, value `δ₁ ×` the projected Born term;
its `ctQuark` partner has just `A = {target, ctQuark}`, with collinear factor
`−δ₂ k²/(k² + iη) ×` the target, hence `−δ₂ ×` the projected Born term after `η → 0`
([GE.E26e], [GE.15.pex3]). Old → new (B65 (c), lead 2026-12-14): the target-only
region and the nested term in the `ctQuark` proof are replaced by the single
`{target, ctQuark}` region. The identity has the same four conjuncts. -/
theorem ctHandbag_partner_sum_eq_zero (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((CtGraphs.labellings (CtGraphs.ctCurrentLeft f)).card *
          GE.evalD radialDimReg (GE.disExpr th ren.ct T (CtGraphs.ctCurrentLeft f) i x Q μr) ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkLeft f)).card *
          GE.evalD radialDimReg (GE.disExpr th ren.ct T (CtGraphs.ctQuarkLeft f) i x Q μr) ε
          = 0) ∧
      ((CtGraphs.labellings (CtGraphs.ctCurrentRight f)).card *
          GE.evalD radialDimReg (GE.disExpr th ren.ct T (CtGraphs.ctCurrentRight f) i x Q μr) ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkRight f)).card *
          GE.evalD radialDimReg (GE.disExpr th ren.ct T (CtGraphs.ctQuarkRight f) i x Q μr) ε
          = 0) ∧
      ((CtGraphs.labellings (CtGraphs.ctCurrentLeft f)).card *
          regionValueD ren.ct T (CtGraphs.ctCurrentLeft f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkLeft f)).card *
          regionValueD ren.ct T (CtGraphs.ctQuarkLeft f) i x Q μr ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.ctCurrentRight f)).card *
          regionValueD ren.ct T (CtGraphs.ctCurrentRight f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkRight f)).card *
          regionValueD ren.ct T (CtGraphs.ctQuarkRight f) i x Q μr ε = 0) := by
  -- The first two conjuncts follow from [R.15a.3.p2j.h104] and the integrability
  -- [R.15a.3.p2j.h125]; the last two use the single region on each graph.
  suffices hI : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((∀ R' : GE.MomentumRouting (CtGraphs.ctCurrentLeft f), Integrable
            (fun ℓ' => GE.termEvalDAt (GE.Term.base (GE.disKin th ren.ct T i x Q μr) R') false 0 0
              ℓ' 0 ε)
            (GE.pinMeasure (GE.pinPlus (GE.Term.base (GE.disKin th ren.ct T i x Q μr) R')))) ∧
        (∀ R' : GE.MomentumRouting (CtGraphs.ctCurrentRight f), Integrable
            (fun ℓ' => GE.termEvalDAt (GE.Term.base (GE.disKin th ren.ct T i x Q μr) R') false 0 0
              ℓ' 0 ε)
            (GE.pinMeasure (GE.pinPlus (GE.Term.base (GE.disKin th ren.ct T i x Q μr) R'))))) ∧
      (((CtGraphs.labellings (CtGraphs.ctCurrentLeft f)).card *
          regionValueD ren.ct T (CtGraphs.ctCurrentLeft f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkLeft f)).card *
          regionValueD ren.ct T (CtGraphs.ctQuarkLeft f) i x Q μr ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.ctCurrentRight f)).card *
          regionValueD ren.ct T (CtGraphs.ctCurrentRight f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkRight f)).card *
          regionValueD ren.ct T (CtGraphs.ctQuarkRight f) i x Q μr ε = 0)) by
    filter_upwards [CtGraphs.partner_sum_eventually_of_integrable radialDimReg ren.ct T f i μr
      x.2.1 (hren.ct_ward f) (hI.mono fun _ hQ => hQ.mono fun _ h => h.1), hI] with Q h12 h34
    filter_upwards [h12, h34] with ε h h'
    exact ⟨h.1, h.2, h'.2.1, h'.2.2⟩
  -- (i) integrability: [R.15a.3.p2j.h125] from [H3] `hT`, for every `Q` and `ε`.
  suffices h34 : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((CtGraphs.labellings (CtGraphs.ctCurrentLeft f)).card *
          regionValueD ren.ct T (CtGraphs.ctCurrentLeft f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkLeft f)).card *
          regionValueD ren.ct T (CtGraphs.ctQuarkLeft f) i x Q μr ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.ctCurrentRight f)).card *
          regionValueD ren.ct T (CtGraphs.ctCurrentRight f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkRight f)).card *
          regionValueD ren.ct T (CtGraphs.ctQuarkRight f) i x Q μr ε = 0) by
    filter_upwards [h34] with Q hQ
    filter_upwards [hQ] with ε hε
    exact ⟨CtGraphs.integrable_ctCurrent_dis ren.ct T hT f i x.2.1 Q μr ε, hε⟩
  -- (ii) Rewrite each graph's region sum using [h138]–[h141].
  suffices hR : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((CtGraphs.labellings (CtGraphs.ctCurrentLeft f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
            (GE.disExpr th ren.ct T (CtGraphs.ctCurrentLeft f) i x Q μr)) ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkLeft f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0, 3})
              (GE.disExpr th ren.ct T (CtGraphs.ctQuarkLeft f) i x Q μr)) ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.ctCurrentRight f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
            (GE.disExpr th ren.ct T (CtGraphs.ctCurrentRight f) i x Q μr)) ε +
        (CtGraphs.labellings (CtGraphs.ctQuarkRight f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0, 3})
              (GE.disExpr th ren.ct T (CtGraphs.ctQuarkRight f) i x Q μr)) ε = 0) by
    filter_upwards [hR] with Q hQ
    filter_upwards [hQ] with ε hε
    unfold regionValueD
    rw [CtGraphs.sum_regionTerm_ctCurrentLeft, CtGraphs.sum_regionTerm_ctCurrentRight,
      CtGraphs.sum_regionTerm_ctQuarkLeft, CtGraphs.sum_regionTerm_ctQuarkRight]
    exact hε
  -- (iii) the partner identity of the projected terms ([R.15a.3.p2j.h242], [h243]) with the
  -- integrability of `T_{0}Γ_cur` ([R.15a.3.p2j.h252], [h255]) and `δ₁ = δ₂` ([H2.w]).
  obtain ⟨Rl, hRl, -⟩ := CtGraphs.routing_ctQuarkLeft f
  obtain ⟨Rr, hRr, -⟩ := CtGraphs.routing_ctQuarkRight f
  obtain ⟨Rl', hRl', -⟩ := CtGraphs.routing_ctCurrentLeft f
  obtain ⟨Rr', hRr', -⟩ := CtGraphs.routing_ctCurrentRight f
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with Q hQ
  filter_upwards [hren.ct_ward f] with ε hw
  obtain ⟨hA, hAP⟩ := CtGraphs.factorKin_neg_q_plus_mem (GE.disKin th ren.ct T i x Q μr)
    x.2.1 x.2.2
  exact ⟨CtGraphs.partner_sum_projected_left_of_integrable radialDimReg ren.ct T f i μr ε x.2.1 hQ
      hw hRl hRl' (CtGraphs.integrable_termEvalDAt_target_ctCurrentLeft f _ rfl hT Rl' hRl' rfl hA
        hAP ε),
    CtGraphs.partner_sum_projected_right_of_integrable radialDimReg ren.ct T f i μr ε x.2.1 hQ
      hw hRr hRr' (CtGraphs.integrable_termEvalDAt_target_ctCurrentRight f _ rfl hT Rr' hRr' rfl hA
        hAP ε)⟩

/-- **[R.15a.3.p2m] The antiquark-flow partner identity** (B63, decision (A), project lead
2026-12-14): [R.15a.3.p2j] for the antiquark-flow handbags [R.15a.3.c10]–[R.15a.3.c13]. Same route
as [R.15a.3.p2j]; the open chain is the antiquark one (`[1, 5, 3]`-type, as [H.B1]), the B49 sign
decision applies. -/
theorem ctHandbag_partner_sum_eq_zero_anti (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f)).card *
          GE.evalD radialDimReg
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentLeft f) i x Q μr) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f)).card *
          GE.evalD radialDimReg (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkLeft f) i x Q μr) ε
          = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)).card *
          GE.evalD radialDimReg
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentRight f) i x Q μr) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkRight f)).card *
          GE.evalD radialDimReg (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkRight f) i x Q μr) ε
          = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f)).card *
          regionValueD ren.ct T (CtGraphs.antiCtCurrentLeft f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f)).card *
          regionValueD ren.ct T (CtGraphs.antiCtQuarkLeft f) i x Q μr ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)).card *
          regionValueD ren.ct T (CtGraphs.antiCtCurrentRight f) i x Q μr ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkRight f)).card *
          regionValueD ren.ct T (CtGraphs.antiCtQuarkRight f) i x Q μr ε = 0) := by
  suffices h : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f)).card *
          GE.evalD radialDimReg
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentLeft f) i x Q μr) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f)).card *
          GE.evalD radialDimReg
            (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkLeft f) i x Q μr) ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)).card *
          GE.evalD radialDimReg
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentRight f) i x Q μr) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkRight f)).card *
          GE.evalD radialDimReg
            (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkRight f) i x Q μr) ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentLeft f) i x Q μr)) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkLeft f) i x Q μr)) ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentRight f) i x Q μr)) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkRight f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkRight f) i x Q μr)) ε = 0) by
    filter_upwards [h] with Q hQ
    filter_upwards [hQ] with ε hε
    unfold regionValueD
    rw [CtGraphs.sum_regionTerm_antiCtCurrentLeft, CtGraphs.sum_regionTerm_antiCtCurrentRight,
      CtGraphs.sum_regionTerm_antiCtQuarkLeft, CtGraphs.sum_regionTerm_antiCtQuarkRight]
    exact hε
  have hP : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentLeft f) i x Q μr)) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkLeft f) i x Q μr)) ε = 0) ∧
      ((CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtCurrentRight f) i x Q μr)) ε +
        (CtGraphs.labellings (CtGraphs.antiCtQuarkRight f)).card *
          GE.evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (GE.disExpr th ren.ct T (CtGraphs.antiCtQuarkRight f) i x Q μr)) ε = 0) := by
    obtain ⟨RL, hRL, _⟩ := CtGraphs.routing_antiCtQuarkLeft f
    obtain ⟨RR, hRR, _⟩ := CtGraphs.routing_antiCtQuarkRight f
    obtain ⟨RCL, hRCL, _⟩ := CtGraphs.routing_antiCtCurrentLeft f
    obtain ⟨RCR, hRCR, _⟩ := CtGraphs.routing_antiCtCurrentRight f
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
    filter_upwards [hren.ct_ward f] with ε hw
    obtain ⟨hA, hAP⟩ := CtGraphs.factorKin_neg_q_plus_mem (GE.disKin th ren.ct T i x Q μr)
      x.2.1 x.2.2
    exact ⟨CtGraphs.partner_sum_projected_anti_left_of_integrable radialDimReg ren.ct T f i μr ε
        x.2.1 hQ.ne' hw hRL hRCL
        (CtGraphs.integrable_termEvalDAt_target_antiCtCurrentLeft f _ rfl hT RCL hRCL rfl hA hAP ε),
      CtGraphs.partner_sum_projected_anti_right_of_integrable radialDimReg ren.ct T f i μr ε
        x.2.1 hQ.ne' hw hRR hRCR
        (CtGraphs.integrable_termEvalDAt_target_antiCtCurrentRight f _ rfl hT RCR hRCR rfl hA hAP ε)⟩
  filter_upwards [hP, eventually_gt_atTop (0 : ℝ)] with Q hQ hQ0
  filter_upwards [hQ, hren.ct_ward f] with ε hε hw
  have hm := CtGraphs.disKin_q_minus_ne_zero ren.ct T i μr x.2.1 hQ0.ne'
  have hA := CtGraphs.disKin_q_plus_neg ren.ct T i Q μr x.2.1
  exact ⟨CtGraphs.partner_sum_bare_anti_left_of_integrable radialDimReg ren.ct T f i x Q μr ε hw hm
      (fun R' => CtGraphs.integrable_termEvalDAt_antiCtCurrentLeft f _ rfl hT hA rfl R' ε),
    CtGraphs.partner_sum_bare_anti_right_of_integrable radialDimReg ren.ct T f i x Q μr ε hw hm
      (fun R' => CtGraphs.integrable_termEvalDAt_antiCtCurrentRight f _ rfl hT hA rfl R' ε),
    hε.1, hε.2⟩

/-- **[R.15a.3.p2f] The counterterm graphs' own values and region terms cancel** (B53 route
(i), B54; region terms added by B61, decision (i) for [R.15a.3.p2e], project lead 2026-12-09, old
statement: the first conjunct only): for a
valid MS-bar scheme and a target with [H3] collinear scaling, for all large `Q` the dim-reg values
[GE.17] of the DIS cut graphs with a counterterm vertex and `gPower = 2` sum to `0` near `ε = 0`.
Route (B54 "Remaining work"): classification up to relabelling (handbag with `ctCurrent` at a
photon vertex, `ctQuark` on a `k` line, `ctQuark` on the cut line with value `0` [GE.E27b], all
others outside [GE.E24]); relabelling invariance of the value; the chain of the `ctQuark` graph is
`−k²/(k² + iη)` times that of its `ctCurrent` partner at fixed `η`; `δ₁ = δ₂` ([H2.w]); dominated
convergence in `η → 0` with `|k²/(k² + iη)| ≤ 1` and the [H3] decay bound. Remaining step: regroup
the sum by [R.15a.3.p2h] (other graphs `0`), [R.15a.3.p2i] (each labelling class is `card × value`)
and [R.15a.3.p2j], [R.15a.3.p2m] (partners cancel); the labelling sets are disjoint (different
counterterm legs). Eight classes per flavor since B63 (A) (proof only; statement unchanged).
The second conjunct, the region terms [R.15a.3.p2k], regroups the same way.
Restricted to the `Keep` graphs [R.15a.3.keep] by B67 (Codex proposal approved by the project
lead 2026-12-14; old statement: both sums over all counterterm graphs at `gPower = 2`). -/
theorem sum_ctGraphs_evalD_eq_zero (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
          (fun Γ => GE.hasCt (Γ := Γ) = true),
          GE.evalD radialDimReg (GE.disExpr th ren.ct T Γ i x Q μr) ε = 0) ∧
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
          (fun Γ => GE.hasCt (Γ := Γ) = true),
          regionValueD ren.ct T Γ i x Q μr ε = 0 := by
  classical
  have hJ := Filter.eventually_all.mpr fun f => ctHandbag_partner_sum_eq_zero ren hren T hT f i x hμr
  have hJa := Filter.eventually_all.mpr fun f =>
    ctHandbag_partner_sum_eq_zero_anti ren hren T hT f i x hμr
  filter_upwards [hJ, hJa] with Q hQ hQa
  filter_upwards [Filter.eventually_all.mpr hQ, Filter.eventually_all.mpr hQa] with ε hε hεa
  have hnot (Γ : CutGraph th.nf) (h : ∀ f c, Γ ∉ CtGraphs.labellings (CtGraphs.repAll f c)) (f) :
      Γ ∉ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.ctQuarkLeft f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.ctQuarkRight f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.antiCtCurrentRight f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.antiCtQuarkLeft f) ∧
        Γ ∉ CtGraphs.labellings (CtGraphs.antiCtQuarkRight f) :=
    ⟨h f 0, h f 1, h f 2, h f 3, h f 4, h f 5, h f 6, h f 7⟩
  have hrel (f : Fin th.nf) (c : Fin 8) {Γ : CutGraph th.nf}
      (hΓ : Γ ∈ CtGraphs.labellings (CtGraphs.repAll f c)) :
      ∃ σV σH, Γ = (CtGraphs.repAll f c).relabel σV σH := by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact ⟨σ.1, σ.2, rfl⟩
  rw [sum_filter_keep_filter, sum_filter_keep_filter]
  refine ⟨CtGraphs.sum_filter_eq_zero_of_pairs_repAll _ ?_ ?_ ?_,
    CtGraphs.sum_filter_eq_zero_of_pairs_repAll _ ?_ ?_ ?_⟩
  · intro Γ hΓ h
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
    split_ifs with hk
    · exact (evalD_disExpr_ct_of_not_mem_labellings ren T hm hc hk (hnot Γ h) i x Q μr ε).1
    · rfl
  · intro f c Γ hΓ
    rw [if_pos (keep_of_mem_labellings_repAll hΓ), if_pos (keep_repAll f c)]
    obtain ⟨σV, σH, rfl⟩ := hrel f c hΓ
    exact (evalD_disExpr_ctHandbag_relabel ren T f (CtGraphs.repAll_cases f c) σV σH i x Q μr ε).1
  · simp only [keep_repAll, if_true]
    exact fun f => ⟨⟨(hε f).1, (hε f).2.1⟩, (hεa f).1, (hεa f).2.1⟩
  · intro Γ hΓ h
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
    split_ifs with hk
    · exact (evalD_disExpr_ct_of_not_mem_labellings ren T hm hc hk (hnot Γ h) i x Q μr ε).2
    · rfl
  · intro f c Γ hΓ
    rw [if_pos (keep_of_mem_labellings_repAll hΓ), if_pos (keep_repAll f c)]
    obtain ⟨σV, σH, rfl⟩ := hrel f c hΓ
    exact (evalD_disExpr_ctHandbag_relabel ren T f (CtGraphs.repAll_cases f c) σV σH i x Q μr ε).2
  · simp only [keep_repAll, if_true]
    exact fun f => ⟨⟨(hε f).2.2.1, (hε f).2.2.2⟩, (hεa f).2.2.1, (hεa f).2.2.2⟩

/-- **[R.15a.3.p2e] The region terms of the counterterm graphs cancel in the sum** (B54; restated
by B61, decision (i), project lead 2026-12-09): for a valid MS-bar scheme and a target with [H3]
collinear scaling, for all large `Q` and `ε` near `0`, the UV values [R.15a.d1] of the
remainders of the DIS cut graphs with a counterterm vertex and `gPower = 2`, region terms
included, sum to the sum of the graphs' own dim-reg values [GE.17]. Old statement (TODO, false
after B61 (a)): for each such graph separately, the UV value of its remainder is its own value
(its region terms total `0`); the `ctCurrent` handbag's region term is `δ₁ ×` the projected Born
term, which cancels only against the `ctQuark` partner's ([R.15a.3.p2j]). Proof: [R.15a.3.p2l]
for each graph and the second conjunct of [R.15a.3.p2f]. -/
theorem sum_ctGraphs_remainderUVValueD_eq_sum_evalD (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
          GE.evalD radialDimReg (GE.disExpr th ren.ct T Γ i x Q μr) ε := by
  filter_upwards [sum_ctGraphs_evalD_eq_zero ren hren T hT i x hμr] with Q hQ
  filter_upwards [hQ] with ε hε
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have key : ∀ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε -
          GE.evalD radialDimReg (GE.disExpr th ren.ct T Γ i x Q μr) ε =
        -regionValueD ren.ct T Γ i x Q μr ε := by
    intro Γ hΓ
    rw [remainderUVValueD_ct_eq ren.ct T (Finset.mem_filter.mp hΓ).2]
    ring
  classical
  have hrv : ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
      regionValueD ren.ct T Γ i x Q μr ε = 0 := by
    rw [← hε.2, sum_filter_keep_filter]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    split_ifs with hk
    · rfl
    · exact regionValueD_eq_zero_of_not_keep ren.ct T hk i x Q μr ε
  rw [Finset.sum_congr rfl key, Finset.sum_neg_distrib, hrv, neg_zero]

/-- **[R.15a.3.p2] Counterterm graphs cancel pairwise** (B53 item 2, route (i)): for a
valid MS-bar scheme and all large `Q`, the dim-reg UV-subtraction values [R.15a.d1] of the DIS cut
graphs with a counterterm vertex, which are their whole dim-reg values ([R.15a.d1b]), sum to `0` on
a punctured neighbourhood of `ε = 0`. Proof route: the `ctQuark` insertion on the uncut target
line is `−δ₂ ×` the tree chain ([R.15a.3.p1]), the `ctCurrent` graph `+δ₁ ×` the same chain, the
insertion on the cut line is an on-shell insertion (value `0`, [GE.E27b]), and `δ₁ = δ₂` ([H2.w]);
the partners are paired on labeled-graph classes with their multiplicities (label factor
`1/(nV! nH!)`), also for the approximated terms of [RG.15.d1]. The target's [H3] collinear
scaling `hT` is needed (B54, decision (A) of the lead, 2026-12-08): the pairs cancel only after
`η → 0` under the integral. Proof: no counterterm graph for `k < 2` ([R.15a.3.p2d]); for `k = 2`
[R.15a.3.p2e] (region terms cancel between the graphs, B61 (i)) and [R.15a.3.p2f].
Restricted to the `Keep` graphs [R.15a.3.keep] by B67 (Codex proposal approved by the project
lead 2026-12-14; old statement: the sum over all counterterm graphs at `gPower = k`). -/
theorem sum_ctGraphs_remainderUVValueD_eq_zero (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hLR : LeadingRegions.InclusiveDIS ren T)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ ((disGraphs th.nf k).filter (fun Γ => Keep Γ)).filter
          (fun Γ => GE.hasCt (Γ := Γ) = true),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε = 0 := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine Eventually.of_forall fun Q => Eventually.of_forall fun ε => ?_
    refine Finset.sum_eq_zero fun Γ hΓ => ?_
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
    exact absurd (two_le_of_mem_disGraphs_hasCt (Finset.mem_filter.mp hm).1 hc) (by omega)
  obtain rfl : k = 2 := le_antisymm hk hk2
  filter_upwards [sum_ctGraphs_evalD_eq_zero ren hren T hT i x hμr] with Q hQ
  filter_upwards [hQ] with ε hε
  -- [R.15a.3.p2e] on the `Keep` graphs: [R.15a.3.p2l] for each graph, then [R.15a.3.p2f]
  have key : ∀ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
      (fun Γ => GE.hasCt (Γ := Γ) = true),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        GE.evalD radialDimReg (GE.disExpr th ren.ct T Γ i x Q μr) ε -
          regionValueD ren.ct T Γ i x Q μr ε := fun Γ hΓ =>
    remainderUVValueD_ct_eq ren.ct T (Finset.mem_filter.mp hΓ).2 i x Q μr ε
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, hε.1, hε.2, sub_zero]

/-- **[R.15a.3.p3] (TODO) The UV subtractions of the graphs without counterterm vertices cancel in
the limit** (B53 items 1, 3 and route (ii)): for the hypotheses of [R.15a] and all large `Q`, the
values [R.15a.d1] summed over the DIS cut graphs with `gPower = k` and no counterterm vertex tend
to `0`. Proof route: each `uvSub` entry is `P(ε)/ε ∫A₀ + o(1)` ([R.15a.3.h13]; exact where `A_ε`
is affine in `ε`, [R.15a.3.h10]), and the `l⁺`-integrated vertex and self-energy coefficients
`½γ^μ`, `−½p̸` (B38, 2026-12-08) cancel between partner graphs at each outer point (Ward
identity), also for the approximated terms of [RG.15.d1]. Restricted to the `Keep` graphs
[R.15a.3.keep] by B67 (Codex proposal approved by the project lead 2026-12-14; old statement: the
sum over all graphs without counterterm vertex at `gPower = k`). -/
theorem tendsto_sum_nonCtGraphs_remainderUVValueD (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf k).filter (fun Γ => Keep Γ)).filter
          (fun Γ => ¬ GE.hasCt (Γ := Γ) = true),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 0) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- `k ≤ 1`: no `uvSub` entry, each term is `0` for every `ε` [R.15a.3.p3.h3]
    refine Eventually.of_forall fun Q => tendsto_const_nhds.congr fun ε => ?_
    refine (Finset.sum_eq_zero fun Γ hΓ => ?_).symm
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hΓ
    rw [remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ren.ct T i x Q μr
      (by simpa using hc) fun R _ => uvSubsOf_eq_nil_of_lowOrder (by omega)
        (Finset.mem_filter.mp hm).1 R]
    rfl
  obtain rfl : k = 2 := le_antisymm hk hk2
  -- `k = 2`: the vertex and self-energy poles cancel between partner graphs (B62);
  -- closed form of each graph's value: [R.15a.3.p3.h2]
  sorry

/-- **[R.15a.3] B21 (c2.i)–(c2.iii): the dim-reg values of the UV subtractions vanish in
the sum over graphs.** For the hypotheses of [R.15a] and all large `Q`, the dim-reg values
[R.15a.d1] of the UV subtractions of the remainders, summed over all DIS cut graphs with
`gPower = k` (counterterm graphs included), tend to `0` as `ε → 0`. By the decomposition of
`NOTES/blockers/B21.md` this is `DR[(1 − T_H)(s + Γ_ct)] − DR[(1 − T_H) s_c] → 0`: (c2.i), (c2.ii)
[G.35s.5a] at the real and on-shell kinematics, (c2.iii) `T_H`-invariance of `s_c`.
Restricted to the `Keep` graphs [R.15a.3.keep] by B67 (Codex proposal approved by the project
lead 2026-12-14; old statement: the sum over all DIS cut graphs at `gPower = k`); the other graphs
are [R.15a.3.E]. -/
theorem tendsto_sum_remainderUVValueD (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => Keep Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 0) := by
  filter_upwards [sum_ctGraphs_remainderUVValueD_eq_zero ren hren T hT hLR hk i x hμr,
    tendsto_sum_nonCtGraphs_remainderUVValueD ren hren T hT hfin hLR hPC hk i x hμr]
    with Q h2 h3
  have h2' : Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf k).filter (fun Γ => Keep Γ)).filter
      (fun Γ => GE.hasCt (Γ := Γ) = true),
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (h2.mono fun ε h => h.symm)
  have := h2'.add h3
  rw [add_zero] at this
  refine this.congr fun ε => ?_
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- **[R.15a.3.E.h1] The low-order case of [R.15a.3.E]** (B67): at `gPower = k ≤ 1` a DIS cut
graph has no counterterm vertex ([R.15a.3.p2d]) and no [GE.19a] entry ([R.15c.1.h38]), so the UV
value [R.15a.d1] of every graph, in particular of every graph failing [R.15a.3.keep], is `0`
([R.15a.3.p3.h1]) for every `ε`. -/
theorem sum_notKeep_remainderUVValueD_lowOrder (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {k : ℕ} (hk : k ≤ 1) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
      remainderUVValueD D th ct T Γ i x Q μr ε = 0 := by
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  have hm := (Finset.mem_filter.mp hΓ).1
  have hc : GE.hasCt (Γ := Γ) = false := by
    by_contra h
    have := two_le_of_mem_disGraphs_hasCt hm (Bool.not_eq_false _ ▸ h)
    omega
  rw [remainderUVValueD_eq_zero_of_uvSubsOf_nil D ct T i x Q μr hc
    fun R _ => uvSubsOf_eq_nil_of_lowOrder hk hm R]
  rfl

/-- **[R.15a.3.E.h2] (TODO) The order-two case of [R.15a.3.E]** (B67, "Scope of E"): for the
hypotheses of [R.15a] and all large `Q`, the values [R.15a.d1] summed over the DIS cut graphs with
`gPower = 2` failing [R.15a.3.keep] tend to `0`. These are the four-leg cat's-ears family [G.45]
with a current vertex loop or a target-leg self-energy (ordinary graphs) or a `ctCurrent`/`ctQuark`
insertion (counterterm graphs, nonzero pole by B67); the poles cancel only jointly, per UV
subgraph, not identically. -/
theorem tendsto_sum_notKeep_remainderUVValueD_two (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 0) := by
  sorry

/-- **[R.15a.3.E] The UV values of the graphs failing `Keep` vanish in the limit** (B67,
Codex proposal approved by the project lead 2026-12-14, "Full-sum bridge"): for the hypotheses of
[R.15a] and all large `Q`, the values [R.15a.d1] summed over the DIS cut graphs with `gPower = k`
and more than one quark-like target leg on some side (the complement of [R.15a.3.keep]) tend to
`0`. **Proof:** `0` for every `ε` at `k ≤ 1` ([R.15a.3.E.h1]); `k = 2` is [R.15a.3.E.h2] (TODO,
planned route: joint UV matching of the omitted counterterm graphs and the ordinary four-leg graphs;
fallback, per the decision: a power bound carried into [P5.1a] via [P3]). -/
theorem tendsto_sum_notKeep_remainderUVValueD (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 0) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine Eventually.of_forall fun Q => tendsto_const_nhds.congr fun ε => ?_
    exact (sum_notKeep_remainderUVValueD_lowOrder radialDimReg ren.ct T (by omega) i x Q μr
      ε).symm
  · obtain rfl : k = 2 := le_antisymm hk hk2
    exact tendsto_sum_notKeep_remainderUVValueD_two ren hren T hT hfin hLR hPC i x hμr

/-- **[R.15a] B21 condition 2: the dim-reg remainders tend to the 4-d remainders.** For a
target obeying H3, H1 finiteness, H4 and H5, `k ≤ 2` and all large `Q`: the dim-reg values
[P4.d1.d2] of the remainders `Γ − ∑_R C_R Γ`, summed over the DIS cut graphs with `gPower = k`,
tend as `ε → 0` to the integrals of the 4-d remainders [RG.15], summed over the cuts of each
forward graph ([RG.12g], B21 (A), B25 (i)).

This is condition 2 of B21 (decision of the project lead, 2026-12-04, option (b)) in the form
[R.15] needs: the dim-reg values drop the integrand-level UV subtractions `s` (`termEvalD` is `0`
on `uvSub` terms) and use the counterterm graphs instead, while [RG.15] keeps `s` and gives the
counterterm graphs integrand `0` ([G.35]). So it holds iff `DR[r_d] → ∫ r` for the remainder `r`
and `DR[(1 − T_H)(s + Γ_ct)] − DR[(1 − T_H) C_c s] → 0` summed over graphs (`NOTES/blockers/B21.md`,
"Condition 2 as a Lean statement"). The sum over all graphs is needed: a counterterm graph is a
different forward graph from its parent, and the pole of `DR[(1 − T_H)Γ_ct]` cancels only against
its parent's.

**Proof:** `DR[rem] = DR[r_d] + DR[s]` by [R.15a.d2]; (c2.0) [R.15a.2] from the H5 clause `dimReg`
(project lead, 2026-12-07, B21 (c2.0) option (a)) and (c2.i)–(c2.iii) [R.15a.3] (TODO).

**All-orders:** one-loop, like [R.15] (#53).

B67 (Codex proposal approved by the project lead 2026-12-14, "Full-sum bridge"): the summed
source carries `− E ε`, `E` the UV values of the graphs failing [R.15a.3.keep] ([R.15a.3.E]); old
statement: the source without `− E ε`. -/
theorem tendsto_sum_regionRemainderValue (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, regionRemainderValue ren T Γ i x Q μr ε -
          ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε)
        (𝓝[≠] 0)
        (𝓝 (∑ G ∈ forwardGraphs th.nf k,
          ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
            ∂fwdMeasure G)) := by
  filter_upwards [tendsto_sum_remainderValueDExt hPC hk i x hμr,
    tendsto_sum_remainderUVValueD ren hren T hT hfin hLR hPC hk i x hμr] with Q h1 h2
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun ε => ?_
  rw [eq_sub_iff_add_eq, add_assoc, Finset.sum_filter_add_sum_filter_not,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  simp [remainderValueDExt, regionRemainderValue]

/-- **[R.15] Split of the structure function at one loop.** For a target obeying H3, H1
finiteness, H4 and H5, `k ≤ 2` (decision Q-D6, 2026-12-02) and all large `Q`: the dim-reg
subtraction terms, summed over graphs and regions, converge as `ε → 0` to the structure function
at `g_s` power `k` minus the integrals of the remainders over the light-front loop variables
`(k⁺, k_T)` ([G.31]) against the cut measure `cutMeasure Γ = volume` ([G.31a]; decision Q-D1,
2026-12-02, and `NOTES/design-lightfront.md` §1–§2), with each loop's `k⁻` integral already done
(by residues, [G.35b], or by the cut `δ⁺`, [LF.10]). (The PDF counterterms in the region terms
cancel in the sum over the regions of each graph, and the remainder is an unregulated, `d = 4`
integrand; beyond one loop see `NOTES/blockers.md` B1.)

Restated (decision of the project lead, 2026-12-03, B12; `NOTES/report-agent-M-B12.md` §1.2):
H4 and H5 are hypotheses, `x : Ioo 0 1`, the split holds `∀ᶠ Q in atTop` (H5 gives integrability
of the remainder only for large `Q`; at a `Q` where it is not integrable `∫` is Lebesgue's junk
`0`, [B12.v1]), and the existence of the `ε`-limit is asserted (`Tendsto` instead of
`limUnder`). The UV subtractions of `disIntegrand` [G.35], with their finite compensators,
reproduce the MS-bar counterterms at one loop (option (iii′) of B12, decision of the project lead,
2026-12-04; [G.35s.5]), so no finite-renormalization term appears.

Restated per forward graph (decisions of the project lead, 2026-12-04, B21 condition 1 option (A)
and B25 option (i)): the remainder is integrated summed over the cuts of each forward graph `G`
([RG.12g]) at the loop variables shared by its cuts, against `fwdMeasure G` ([RG.12e]), because
per cut graph it is not integrable (B21).

On-shell hard kinematics (B24 (a); the region-terms agent's mapping (d), accepted by the project
lead on #11, comment 7430891784): the region terms evaluate their hard parts at `k̂⁺`, fixed by
putting the hard cut final state on shell ([RG.11.d13], [GE.E14m]), and the blob at
`(k̂⁺, k⁻_exact, k_T)`. The exact solve at the coordinate `k⁺` covers only `k⁻ > −q⁻` of the blob's
`k⁻` integral. The tail `k⁻ ≤ −q⁻` is power suppressed (H3) and is absorbed into this remainder,
by the same decision.

**Proof** (B21 condition 2, Part B): `F` is the limit of `disSum` (H1 `dis_finite`), the summed
region terms are the DIS sum minus the summed remainders ([P4.d1.3]), and the dim-reg remainders converge by
[R.15a], the only open input.

B67 (Codex proposal approved by the project lead 2026-12-14, "Full-sum bridge"): the summed
source carries `+ E ε`, `E` the UV values of the graphs failing [R.15a.3.keep] ([R.15a.3.E]); old
statement: the source without `+ E ε`.

**All-orders:** one-loop split with a 4-d remainder (#48); restate without `k ≤ 2` once H4/H5 do
(#53). -/
theorem F_eq_remainder_add_regionTerms (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => (∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) +
          ∑ Γ ∈ (disGraphs th.nf k).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0)
        (𝓝 (F ren T k i x Q μr -
          ∑ G ∈ forwardGraphs th.nf k,
            ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
              ∂fwdMeasure G)) := by
  filter_upwards [tendsto_sum_regionRemainderValue ren hren T hT hfin hLR hPC hk i x hμr,
    eventually_gt_atTop (0 : ℝ)] with Q hrem hQ
  obtain ⟨L, hL⟩ := hfin.dis_finite k hk i x Q μr x.2.1 x.2.2 hQ hμr
  have hF : Tendsto (ren.disSum T k i x Q μr) (𝓝[≠] 0) (𝓝 (F ren T k i x Q μr)) :=
    tendsto_nhds_limUnder ⟨L, hL⟩
  refine (hF.sub hrem).congr fun ε => ?_
  rw [← sum_regionTermValue_add_remainderValue ren T hk i x Q μr μf ε]
  ring

/-- **[P4.h8.h2]** A graph below order two carries no PDF counterterm in any region,
since every collinear vertex set has total coupling power below two. -/
theorem regionPdfCt_eq_zero_of_gPower_lt_two (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hΓ : Γ.g.gPower < 2) (i : StructFn)
    (x Q μr μf : ℝ) (ε : ℂ) (R : Region Γ) : regionPdfCt ren T Γ i x Q μr μf R ε = 0 := by
  classical
  refine regionPdfCt_eq_zero_of_pdfCtMap ren T Γ i x Q μr μf ε (fun S => ?_) R
  apply pdfCtMap_eq_zero_of_order
  unfold collinearOrder
  apply Nat.div_eq_of_lt
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _ => Nat.zero_le (Γ.g.kind v).gPower)).trans_lt hΓ

/-- **[P4.h7.h93]** A Born labelling has one subtraction term, its target projection.
The target has zero collinear order, so the PDF counterterm vanishes. -/
private theorem sum_regionTermValue_of_mem_bornLabellings (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} {a : Parton th.nf}
    (hΓ : Γ ∈ bornLabellings a) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) :
    (∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      GE.evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
        (GE.disExpr th ren.ct T Γ i x Q μr)) ε := by
  classical
  have h0 := bornLabellings_subset a hΓ
  obtain ⟨r⟩ := nonempty_region_of_mem_bornLabellings hΓ
  have hall (R : Region Γ) : R = r :=
    Subtype.ext ((born_region_eq_target h0 R).trans (born_region_eq_target h0 r).symm)
  have hp : Γ.g.gPower < 2 := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h0
    omega
  simp only [regionTermValue, regionPdfCt_eq_zero_of_gPower_lt_two ren T hp, sub_zero]
  rw [CtGraphs.sum_evalD_regionTermExpr, CtGraphs.sum_subtractionTerm_one _ _ r hall,
    LinearMap.toAddMonoidHom_coe, born_region_eq_target h0 r]

/-- **[P4.h7]** The weighted Born convolution equals the order-zero region sum at positive
Bjorken fraction and nonzero hard scale, away from the pole of the Born projector. -/
theorem sum_regionTermValue_born (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μr μf : ℝ) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    (∑ Γ ∈ disGraphs th.nf 0, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      (i.weight x : ℂ) * ∑ a : Parton th.nf,
        conv (coeff ren 0 i a (μr / Q) (μf / Q)) (pdf ren T 0 a μf μr) x := by
  classical
  let V (Γ : CutGraph th.nf) := ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε
  have hsum : ∑ Γ ∈ disGraphs th.nf 0, V Γ = ∑ a : Parton th.nf, ∑ Γ ∈ bornLabellings a, V Γ := by
    rw [← Finset.sum_biUnion]
    · symm
      refine Finset.sum_subset (fun Γ hΓ => ?_) (fun Γ hΓ hout => ?_)
      · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hΓ
        exact bornLabellings_subset a ha
      · apply Finset.sum_eq_zero
        intro R _
        obtain ⟨f, hf | hf⟩ := born_labellings_of_region hΓ R
        · exact (hout (Finset.mem_biUnion.mpr ⟨.quark f, Finset.mem_univ _, hf⟩)).elim
        · exact (hout (Finset.mem_biUnion.mpr ⟨.antiquark f, Finset.mem_univ _, hf⟩)).elim
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun Γ ha hb => hab (eq_of_mem_bornLabellings ha hb)
  change ∑ Γ ∈ disGraphs th.nf 0, V Γ = _
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coeff_tree_eq_delta, conv, Pi.zero_apply, zero_mul, zero_div,
    intervalIntegral.integral_zero, mul_zero, add_zero, sub_zero, sum_disTree_eq_sum_bornLabellings]
  simp only [V]
  cases a with
  | quark f =>
      rw [show bornLabellings (.quark f) = CtGraphs.labellings (handbag f) from rfl,
        (sum_bornHandbagLabellings_delta th f i).1, (pdf_tree_eq_collins ren hren T f μf μr x).1,
        Finset.sum_congr rfl (fun Γ (hΓ : Γ ∈ CtGraphs.labellings (handbag f)) =>
          sum_regionTermValue_of_mem_bornLabellings ren T (a := .quark f) hΓ i x Q μr μf ε),
        sum_evalD_target_bornHandbag_labellings D ren.ct T hT f i μr ε x.2.1 x.2.2 hQ hε,
        mul_assoc]
  | antiquark f =>
      rw [show bornLabellings (.antiquark f) = CtGraphs.labellings (GE.antiHandbagB f) from rfl,
        (sum_bornHandbagLabellings_delta th f i).2, (pdf_tree_eq_collins ren hren T f μf μr x).2,
        Finset.sum_congr rfl (fun Γ (hΓ : Γ ∈ CtGraphs.labellings (GE.antiHandbagB f)) =>
          sum_regionTermValue_of_mem_bornLabellings ren T (a := .antiquark f) hΓ i x Q μr μf ε),
        sum_evalD_target_bornAntiHandbag_labellings D ren.ct T hT f i μr ε x.2.1 x.2.2 hQ hε,
        mul_assoc]
  | gluon => simp [bornLabellings]

/-- **[P4.h7.h94]** The Born case of P4 follows from the exact matching near zero regulator. -/
theorem tendsto_sum_regionTermValue_born (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf 0, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ a : Parton th.nf,
          conv (coeff ren 0 i a (μr / Q) (μf / Q)) (pdf ren T 0 a μf μr) x)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_ne_nhdsWithin (s := ({0} : Set ℂ)ᶜ)
    (show (0 : ℂ) ≠ 1 by norm_num)] with ε hε
  apply sum_regionTermValue_born ren hren T hT i x hQ.ne' μr μf
  intro he
  apply hε
  linear_combination -(1 / 2 : ℂ) * he

/-- **[P4.h8.h16]** Once the order-one region sum has been identified with the
Born pairing with the bare order-one PDF, [P4.h5] gives its regulator limit. -/
theorem tendsto_sum_regionTermValue_one_of_ward (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {K : ℕ} (hfin : ren.FiniteFor T K)
    (hk : 1 ≤ K) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ}
    (hμr : 0 < μr) (hμf : 0 < μf)
    (hward : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) * ∑ a : Parton th.nf,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
            ren.pdfBare T 1 a μr ε x) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ a : Parton th.nf,
          conv (coeff ren 0 i a (μr / Q) (μf / Q)) (pdf ren T 1 a μf μr) x)) := by
  filter_upwards [hward] with Q hQ
  refine ((tendsto_sum_conv_coeff_tree ren hren T hT hfin hk i x (μr / Q) (μf / Q)
    hμf hμr).const_mul (i.weight x : ℂ)).congr' ?_
  filter_upwards [hQ] with ε hε
  rw [conv_coeff_tree_pdfRenEps_one ren hren T i x μf μr (μr / Q) (μf / Q) ε, hε]

/-- **[P4.h8.s1.z] Order-one DIS graphs outside the cut-adjacent and target-only classes.** An
order-one DIS graph that is no relabelling of a cut-adjacent representative [P4.h8.d1] nor of a
target-only representative [P4.h8.d5] has a vanishing region sum: it has no region, since a graph
with a region is in one of the classes ([P4.h8.s1.z2], [P4.h8.s1.z30]).

Old → new (B90 (A), project lead 2026-12-22): without the hypothesis `hn'` (the target-only classes
were claimed to vanish) → with it; the equality now holds for all `Q` and `ε`. -/
theorem sum_regionTermValue_one_eq_zero_of_not_adjacent (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μr μf : ℝ) (ε : ℂ) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 1)
    (hn : ∀ f left anti, Γ ∉ CtGraphs.labellings (orderOneAdjacentGraph f left anti))
    (hn' : ∀ f left anti, Γ ∉ CtGraphs.labellings (targetOnlyDIS f left anti)) :
    ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε = 0 := by
  rcases isEmpty_or_nonempty (Region Γ) with hR | hR
  · exact Fintype.sum_empty _
  · obtain ⟨f, left, anti, h⟩ := exists_mem_targetOnlyDISLabellings hΓ hR.some
      (isTargetOnlyInsertion_of_not_adjacent hΓ hR.some hn)
    exact absurd h (hn' f left anti)

/-- **[P4.h8.s1] DIS-side classification at order one.** The order-one region sum is the sum
over the labelling classes of the cut-adjacent representatives [P4.h8.d1] plus the sum over those
of the target-only representatives [P4.h8.d5], both indexed by flavour, fermion orientation and
side. The classes lie in `disGraphs nf 1` ([P4.h8.s1.m10], [P4.h8.s1.z19]) and are disjoint
([P4.h8.s1.m9], [P4.h8.s1.z24], [P4.h8.s1.z25]); every other graph contributes `0` ([P4.h8.s1.z]).

Old → new (B90 (A), project lead 2026-12-22): the cut-adjacent classes only, for large `Q` and small
`ε` → plus the explicit sum over the target-only classes, for all `Q` and `ε`. -/
theorem sum_regionTermValue_one_eq_adjacent (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (ε : ℂ) :
    (∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      (∑ p : Fin th.nf × Bool, ∑ left : Bool,
        ∑ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph p.1 left p.2),
          ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) +
      ∑ p : Fin th.nf × Bool, ∑ left : Bool,
        ∑ Γ ∈ CtGraphs.labellings (targetOnlyDIS p.1 left p.2),
          ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε := by
  classical
  let L₁ : (Fin th.nf × Bool) × Bool → Finset (CutGraph th.nf) := fun q =>
    CtGraphs.labellings (orderOneAdjacentGraph q.1.1 q.2 q.1.2)
  let L₂ : (Fin th.nf × Bool) × Bool → Finset (CutGraph th.nf) := fun q =>
    CtGraphs.labellings (targetOnlyDIS q.1.1 q.2 q.1.2)
  let V : CutGraph th.nf → ℂ := fun Γ =>
    ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε
  have h := sum_eq_add_of_disjoint_of_zero (disGraphs th.nf 1) L₁ L₂ V
    (fun a b Γ hi hj => by
      obtain ⟨h1, h2, h3⟩ := eq_of_mem_orderOneAdjacentLabellings hi hj
      exact Prod.ext (Prod.ext h1.symm h3.symm) h2.symm)
    (fun a b Γ hi hj => by
      obtain ⟨h1, h2, h3⟩ := eq_of_mem_targetOnlyDISLabellings hi hj
      exact Prod.ext (Prod.ext h1.symm h3.symm) h2.symm)
    (fun _ _ _ h => not_mem_adjacent_of_mem_targetOnlyDIS h)
    (fun _ => orderOneAdjacentLabellings_subset _ _ _)
    (fun _ => targetOnlyDISLabellings_subset _ _ _)
    (fun Γ hΓ h1 h2 => sum_regionTermValue_one_eq_zero_of_not_adjacent ren T i x Q μr μf ε hΓ
      (fun f l a => h1 ((f, a), l)) (fun f l a => h2 ((f, a), l)))
  exact h.trans (congrArg₂ (· + ·)
    (Fintype.sum_prod_type' (f := fun p left => ∑ Γ ∈ L₁ (p, left), V Γ))
    (Fintype.sum_prod_type' (f := fun p left => ∑ Γ ∈ L₂ (p, left), V Γ)))

/-- **[P4.h8.s2] PDF-side classification at order one.** The Born pairing with the
order-one bare PDF is the sum over the labelling classes of the one-emission Wilson
representatives [P4.h8.d2] plus the sum over those of the target-only representatives [P4.h8.d6].
The gluon Born coefficient vanishes (no gluon Born labelling, [P4.h7.h89]); for a quark or antiquark
the order-one PDF graphs regroup by [P4.h8.s2.m10].

Old → new (B90 (A), project lead 2026-12-22): the Wilson classes only → plus the explicit sum over
the target-only classes. -/
theorem sum_born_pdfBare_one_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ a : Parton th.nf, (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
          ren.pdfBare T 1 a μr ε x) =
        (∑ p : Fin th.nf × Bool,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph p.1 left p.2),
              pdfGraphValue th D ren.ct T
                (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ x μr ε) +
        ∑ p : Fin th.nf × Bool,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (targetOnlyPDF p.1 left p.2),
              pdfGraphValue th D ren.ct T
                (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ x μr ε := by
  filter_upwards [eventually_all.2 fun p : Fin th.nf × Bool =>
    sum_pdfGraphs_one_eq_wilson ren hren T hT x μr p.1 p.2] with ε hε
  rw [sum_parton_eq, sum_disTree_eq_sum_bornLabellings th .gluon i, ← Finset.sum_add_distrib]
  simp only [bornLabellings, Finset.sum_empty, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MSbarScheme.pdfBare, hε p, mul_add]

/-- **[P4.h8.s3] (TODO) Family matching at order one.** For each flavour and fermion
orientation, the cut-adjacent region terms, summed over both emission sides, equal the weight
times the Born coefficient times the one-emission Wilson graphs. Remaining work: labelling
orbits [P4.h8.h4]/[P4.h8.h5], region [P4.h8.h6], colour [P4.h8.h9]/[P4.h8.h10], cut weights
[P4.h8.h11]/[P4.h8.h12], contraction [P4.h8.h13]/[P4.h8.h14], and the regulator limits: DIS
side by the rescaling [P4.h8.h15], Wilson side by [P4.h8.w17] with [P4.h8.w12]. -/
theorem sum_regionTermValue_adjacent_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (f : Fin th.nf) (anti : Bool) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph f left anti),
          ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) *
          ((∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if anti then Parton.antiquark f else Parton.quark f) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left anti),
              pdfGraphValue th D ren.ct T
                (if anti then Parton.antiquark f else Parton.quark f) Γ x μr ε) := by
  sorry

/-- **[P4.h8.s4.h7]** The region sum of a labelling of [P4.h8.d5] is the value of its single
projected term, equal to that of the representative at `A = {target, qqg}` ([P4.h8.s4.h4],
[P4.h8.s4.h5]; no PDF counterterm below order two [P4.h8.h2]; relabelling [P4.h8.r1]). -/
theorem sum_regionTermValue_targetOnly_labelling (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) {x Q : ℝ} (hx : 0 < x)
    (hx1 : x < 1) (hQ : Q ≠ 0) (μr μf : ℝ) (ε : ℂ) (f : Fin th.nf) (left anti : Bool)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ CtGraphs.labellings (targetOnlyDIS f left anti)) :
    (∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      GE.evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := targetOnlyDIS f left anti) ({0, 3} : Finset (Fin 4)))
        (GE.disExpr th ren.ct T (targetOnlyDIS f left anti) i x Q μr)) ε := by
  classical
  have hp : Γ.g.gPower < 2 := by
    have h0 := targetOnlyDISLabellings_subset f left anti hΓ
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h0
    omega
  simp only [regionTermValue, regionPdfCt_eq_zero_of_gPower_lt_two ren T hp, sub_zero]
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  rw [CtGraphs.sum_regionTerm_relabel_of_unique D ren.ct T (targetOnlyDIS f left anti) σV σH
    (isRegion_targetOnlyDIS f left anti) (targetOnlyDIS_region_eq f left anti)]
  exact evalD_orderOne_relabel D ren.ct T hT f (.inr ⟨left, anti, rfl⟩)
    (isRegion_targetOnlyDIS f left anti) σV σH i hx hx1 hQ μr ε

/-- **[P4.h8.s4] Matching of the target-only classes** (B90 (A)). For each flavour, fermion
orientation and side, the DIS region sums of the target-only labellings are the weight times the
Born coefficient times the values of the PDF target-only labellings. Both classes have `4! · 10!`
labellings ([P4.h8.s4.h1], [P4.h8.s4.h2]) with label-independent values ([P4.h8.s4.h7],
[P4.h8.r2]); the representatives match by [P4.h8.s4.h6] (BLOCKED: B92). -/
theorem sum_regionTermValue_targetOnly_eq (ren : MSbarScheme th D)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μr μf : ℝ) {ε : ℂ} (hε : (4 - 2 * ε : ℂ) ≠ 2)
    (f : Fin th.nf) (left anti : Bool) :
    (∑ Γ ∈ CtGraphs.labellings (targetOnlyDIS f left anti),
        ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
      (i.weight x : ℂ) *
        ((∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
            (if anti then Parton.antiquark f else Parton.quark f) Γ i).delta) *
          ∑ Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti),
            pdfGraphValue th D ren.ct T
              (if anti then Parton.antiquark f else Parton.quark f) Γ x μr ε) := by
  classical
  have hborn : (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
      (if anti then Parton.antiquark f else Parton.quark f) Γ i).delta) =
        (th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1) := by
    rw [sum_disTree_eq_sum_bornLabellings]
    cases anti
    · exact (sum_bornHandbagLabellings_delta th f i).1
    · exact (sum_bornHandbagLabellings_delta th f i).2
  have hpdf : ∀ Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti),
      pdfGraphValue th D ren.ct T (if anti then Parton.antiquark f else Parton.quark f) Γ x μr ε =
        pdfGraphValue th D ren.ct T (if anti then Parton.antiquark f else Parton.quark f)
          (targetOnlyPDF f left anti) x μr ε := by
    intro Γ hΓ
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact pdfGraphValue_orderOne_relabel D ren.ct T hT f anti (.inr ⟨left, rfl⟩) σV σH x μr ε
  rw [Finset.sum_congr rfl fun Γ hΓ => sum_regionTermValue_targetOnly_labelling ren T hT i
      x.2.1 x.2.2 hQ μr μf ε f left anti hΓ, Finset.sum_congr rfl hpdf, Finset.sum_const,
    Finset.sum_const, card_targetOnlyDISLabellings, card_targetOnlyPDFLabellings, hborn,
    evalD_targetOnlyDIS_eq_pdf D ren.ct T hT f left anti i x hQ μr hε]
  simp only [nsmul_eq_mul]
  ring

/-- **[P4.h8] Labelled order-one Ward matching.** At order one the region sum of the
DIS graphs equals the Born pairing with the bare order-one PDF, `i.weight x · Σ_a Bᵢₐ
pdfBare₁,a(x)`, for large `Q` and small nonzero `ε`. Assembled from the DIS-side
classification [P4.h8.s1], the PDF-side classification [P4.h8.s2], the family matching
[P4.h8.s3] (TODO) and the target-only matching [P4.h8.s4] (route in NOTES/blockers/P4.md, Resume). -/
theorem sum_regionTermValue_one_ward (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) :
    ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∑ Γ ∈ disGraphs th.nf 1, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) * ∑ a : Parton th.nf,
          (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
            ren.pdfBare T 1 a μr ε x := by
  have h3 : ∀ᶠ Q in atTop, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Bool,
      (∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph p.1 left p.2),
          ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε) =
        (i.weight x : ℂ) *
          ((∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th
              (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ i).delta) *
            ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph p.1 left p.2),
              pdfGraphValue th D ren.ct T
                (if p.2 then Parton.antiquark p.1 else Parton.quark p.1) Γ x μr ε) := by
    filter_upwards [eventually_all.2 fun p : Fin th.nf × Bool =>
      sum_regionTermValue_adjacent_eq_wilson ren hren T hT i x μr μf p.1 p.2] with Q hQ
    exact eventually_all.2 hQ
  have hd : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (4 - 2 * ε : ℂ) ≠ 2 := by
    filter_upwards [eventually_ne_nhdsWithin (s := ({0} : Set ℂ)ᶜ)
      (show (0 : ℂ) ≠ 1 by norm_num)] with ε hε he
    exact hε (by linear_combination -(1 / 2 : ℂ) * he)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h3] with Q hQ h3
  filter_upwards [hd, h3, sum_born_pdfBare_one_eq_wilson ren hren T hT i x μr] with ε hε h3 h2
  rw [sum_regionTermValue_one_eq_adjacent, h2, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => h3 p)
    (Finset.sum_congr rfl fun p _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun left _ =>
    sum_regionTermValue_targetOnly_eq ren T hT i x hQ.ne' μr μf hε p.1 left p.2

/-- **[P4] (TODO) Assembly into `C ⊗ f`.** For every target obeying H3, for all large `Q`, the
sum over graphs with `gPower = k` of the dim-reg subtraction terms (with MS-bar PDF
renormalization at `μf`) tends, as `ε → 0`, to the `(g_s/4π)^k` term of the product of
coefficients (powers of `a_s`) and PDFs (powers of `g_s/(4π)`), decision Q-D6, 2026-12-02,
times the weight `i.weight x` ([G.3a]: `x` for `F2`; decision of the project lead,
2026-12-04, B26). -/
theorem tendsto_sum_regionTermValue (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {K : ℕ} (hfin : ren.FiniteFor T K) {k : ℕ} (hk : k ≤ K)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)) := by
  by_cases h0 : k = 0
  · subst k
    simpa using tendsto_sum_regionTermValue_born ren hren T hT i x μr μf
  by_cases h1 : k = 1
  · subst k
    simpa using tendsto_sum_regionTermValue_one_of_ward ren hren T hT hfin hk i x hμr hμf
      (sum_regionTermValue_one_ward ren hren T hT i x μr μf)
  · sorry


/-- **[P5.1a] P5.1 for one instance, from [R.15], [P4] and [P3].** For one target obeying H3, H1
finiteness, H4 and H5, one `k ≤ 2`, `i`, `x` and positive scales, the structure function minus
`i.weight x · ∑_j ∑_a coeff ⊗ pdf` ([G.3a], B26) is `O((m/Q)^p log^N(Q/m))`. The two
`ε`-limits ([R.15], restated by
decision of the project lead, 2026-12-03, and [P4]) agree by uniqueness of limits, and [P3]
bounds the remainder. What P5.1 adds: the choice `C := coeff ren` before the target, and
`CoeffFn.Regular`.

**All-orders:** `k ≤ 2` and `FiniteFor T 2` only because H4/H5 and R.15 are one-loop (#53). -/
theorem oneLoop_bound_of_R15_P4_P3 (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨p, hp, N, hO⟩ := remainder_bound ren T hLR hPC hk i x hμr
  refine ⟨p, hp, N, hO.congr' ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [F_eq_remainder_add_regionTerms ren hren T hT hfin hLR hPC hk i x hμr hμf,
    tendsto_sum_regionTermValue ren hren T hT hfin hk i x hμr hμf,
    tendsto_sum_notKeep_remainderUVValueD ren hren T hT hfin hLR hPC hk i x hμr] with Q h1 h2 h3
  have h1' := h1.sub h3
  simp only [add_sub_cancel_right, sub_zero] at h1'
  linear_combination -(tendsto_nhds_unique h1' h2)

end DISFact
