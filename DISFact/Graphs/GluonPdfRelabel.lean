import DISFact.Graphs.GluonPdfLookups
import DISFact.Graphs.GluonPdfMixed
import DISFact.Graphs.GluonPdfColour
import DISFact.Graphs.GluonPdfFlip
import DISFact.Graphs.GluonPdfWilson
import DISFact.Assembly.CtHandbagRelabelRouting

/-! # [G.38] Label transport for the single-endpoint PDF assignment sum -/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** Fixing dummy Wilson indices commutes with the half-edge permutation. -/
theorem gluonPdfIndex_relabel (σ : Assign Γ) :
    gluonPdfIndex (fun j => σ (e.symm j) : Assign (Γ.relabel v e)) ↔ gluonPdfIndex σ := by
  unfold gluonPdfIndex
  rw [tgtSpinOnly_unrelabel]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    have hh := h (e i)
    change Γ.g.field (e.symm (e i)) = .eikonal →
      col3 (Γ.g.field (e.symm (e i))) (σ (e.symm (e i))).2 = 0 at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hh hi
  · intro h i
    exact h (e.symm i)

/-- **[G.38]** The line test uses both orientations, so swapping which
end has the smaller half-edge number does not affect the product. -/
theorem gluonPdfLinesMatch_relabel (σ : Assign Γ) :
    gluonPdfLinesMatch (fun j => σ (e.symm j) : Assign (Γ.relabel v e)) ↔
      gluonPdfLinesMatch σ := by
  let a (i : Fin Γ.g.nH) := adjOf (Γ.g.field i) (σ i).2
  let c (i : Fin Γ.g.nH) := col3 (Γ.g.field i) (σ i).2
  change (∀ j, Γ.g.field (e.symm j) ≠ .eikonal →
    a (e.symm j) = a (e.symm (e (Γ.g.pair (e.symm j)))) ∧
    c (e.symm j) = c (e.symm (e (Γ.g.pair (e.symm j))))) ↔ _
  simp only [Equiv.symm_apply_apply]
  constructor
  · intro h i
    have hi := h (e i)
    rw [Equiv.symm_apply_apply] at hi
    exact hi
  · intro h i
    exact h (e.symm i)

/-- **[G.38]** Reindex the entire optional sum. The hypothesis concerns
the local tensor evaluation on admissible assignments only. A failed
contraction is preserved as well as a successful value. -/
theorem gluonPdfSum_relabel (F : Assign Γ → Option ℂ)
    (F' : Assign (Γ.relabel v e) → Option ℂ)
    (h : ∀ σ : Assign Γ, gluonPdfIndex σ → F' (fun j => σ (e.symm j)) = F σ) :
    gluonPdfSum (Γ.relabel v e) F' = gluonPdfSum Γ F := by
  classical
  let E : Assign Γ ≃ Assign (Γ.relabel v e) :=
    Equiv.piCongrLeft' (fun i => HIdx Γ i) e
  have hi (σ : Assign Γ) : gluonPdfIndex (E σ) ↔ gluonPdfIndex σ :=
    gluonPdfIndex_relabel v e σ
  have hv (σ : Assign Γ) (hs : gluonPdfIndex σ) : F' (E σ) = F σ := h σ hs
  unfold gluonPdfSum
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have ho : (∀ τ, gluonPdfIndex τ → (F' τ).isSome = true) ↔
      (∀ σ, gluonPdfIndex σ → (F σ).isSome = true) := by
    constructor
    · intro H σ hs
      rw [← hv σ hs]
      exact H _ ((hi σ).2 hs)
    · intro H τ
      obtain ⟨σ, rfl⟩ := E.surjective τ
      intro hs
      rw [hv σ ((hi σ).1 hs)]
      exact H σ ((hi σ).1 hs)
  simp only [ho]
  split
  · apply congrArg some
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    refine Fintype.sum_equiv E _ _ fun σ => ?_
    by_cases hs : gluonPdfIndex σ
    · simp only [ite_eq_left hs, ite_eq_left ((hi σ).2 hs), hv σ hs]
    · simp only [ite_eq_right hs, ite_eq_right (mt (hi σ).1 hs)]
  · rfl

/-- **[G.38]** Relabelling the routing preserves every operator term,
including its two signed coefficients and the transverse scalar product. -/
theorem gluonOpTerms_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel v e))
    (H : HardSplit (Γ.relabel v e)) (K : ℝ) (l r : Fin Γ.g.nH) :
    gluonOpTerms (Term.base k R) H K (e l) (e r) =
      gluonOpTerms (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ K l r := by
  simp only [gluonOpTerms]
  erw [propMom_base_unrelabel (σV := v) k R l H.loops,
    propMom_base_unrelabel (σV := v) k R r H.loops,
    ltCoeff_base_unrelabel (σV := v) k R H.dir l,
    ltCoeff_base_unrelabel (σV := v) k R H.dir r]

/-- **[GE.E25]** Full colour transport when no antisymmetric three-gluon
vertex is present. There is no bound on the Wilson emission count. -/
theorem gluonColorD_relabel_of_no_ggg (wf : Γ.g.WellFormed) (σ : Assign Γ)
    (i j : Fin Γ.g.nH) (hi : Γ.g.kind (Γ.g.vtx i) = .pdfOp .gluon)
    (hj : Γ.g.kind (Γ.g.vtx j) = .pdfOp .gluon) (no3 : ∀ x, Γ.g.kind x ≠ .ggg) :
    gluonColorD (fun h => σ (e.symm h) : Assign (Γ.relabel v e)) (e i) (e j) =
      gluonColorD σ i j := by
  classical
  unfold gluonColorD
  refine if_congr (gluonPdfLinesMatch_relabel v e σ) ?_ rfl
  refine congrArg₂ (· * ·) (wilsonColor_relabel v e wf σ i j hi hj) ?_
  exact (Fintype.prod_equiv v _ _ fun x =>
    (gluonPdfVertexColor_relabel v e wf σ x (no3 x)).symm).symm


/-- **[G.38]** The complete assignment sum for two target legs on
opposite sides, no cubic vertices and no closed quark walks. Each
internal gluon keeps its chosen orientation. The relabelled graph
uses the supplied routing and the original graph its pullback. -/
theorem gluonPdfSum_oriented (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (no3 : ∀ x, Γ.g.kind x ≠ .ggg)
    (hr : ∀ i : Fin Γ.g.nH, Γ.g.field i = .gluon →
      Γ.g.kind (Γ.g.vtx i) ≠ .target → Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target →
      (e i < e (Γ.g.pair i) ↔ i < Γ.g.pair i))
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (K : ℝ) (l r : Fin Γ.g.nH)
    (hl : Γ.g.kind (Γ.g.vtx l) = .pdfOp .gluon)
    (hright : Γ.g.kind (Γ.g.vtx r) = .pdfOp .gluon)
    (w : Fin Γ.g.nV) {a c : Fin Γ.g.nH} (hp : (hList Γ w).Perm [a,c])
    (hleft : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hfar : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    (gluonPdfSum (Γ.relabel v e) fun τ =>
      (lorentzNetD (Term.base k S) J η d τ K (e l) (e r)).map fun L =>
        gluonColorD τ (e l) (e r) * targetFactor (Term.base k S) τ J.loops (v w) * L) =
    (gluonPdfSum Γ fun σ =>
      (lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r).map fun L =>
        gluonColorD σ l r * targetFactor (Term.base k S.unrelabel) σ J.loops w * L) := by
  apply gluonPdfSum_relabel v e
  intro σ _
  have hL := GluonNet.lorentz_oriented v e wf hk ha no3 hr k S J η d σ K l r ok
  have hC := gluonColorD_relabel_of_no_ggg v e wf σ l r hl hright no3
  have hT := targetFactor_unrelabel_two (σV := v) (σH := e) k S σ J.loops w hp hleft hfar
  erw [← hL,hC,hT]

/-- **[G.38]** All labellings of the non-cubic two-leg assignment sum
at order at most two, including reversed propagators and tadpoles. -/
theorem gluonPdfSum_nonCubic (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (power : Γ.g.gPower ≤ 2)
    (no3 : ∀ x, Γ.g.kind x ≠ .ggg)
    (k : Kin nf) (kg : k.gaugeParam = 1) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (K : ℝ) (l r : Fin Γ.g.nH)
    (hl : Γ.g.kind (Γ.g.vtx l) = .pdfOp .gluon)
    (hright : Γ.g.kind (Γ.g.vtx r) = .pdfOp .gluon)
    (w : Fin Γ.g.nV) {a c : Fin Γ.g.nH} (hp : (hList Γ w).Perm [a,c])
    (hleft : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hfar : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    (gluonPdfSum (Γ.relabel v e) fun τ =>
      (lorentzNetD (Term.base k S) J η d τ K (e l) (e r)).map fun L =>
        gluonColorD τ (e l) (e r) * targetFactor (Term.base k S) τ J.loops (v w) * L) =
    (gluonPdfSum Γ fun σ =>
      (lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r).map fun L =>
        gluonColorD σ l r * targetFactor (Term.base k S.unrelabel) σ J.loops w * L) := by
  apply gluonPdfSum_relabel v e
  intro σ _
  have hL := GluonNet.lorentz_pdf_relabel v e pdf hk power no3 k kg S J η d σ K l r ok
  have hC := gluonColorD_relabel_of_no_ggg v e pdf.wf σ l r hl hright no3
  have hT := targetFactor_unrelabel_two (σV := v) (σH := e) k S σ J.loops w hp hleft hfar
  erw [← hL,hC,hT]

/-- **[G.38]** The bare assignment sum transports for every supported
order-two gluon PDF graph with a covariant target factor. The
coupling bound and Q-TLEG exclude the mixed vertex case. -/
theorem gluonPdfSum_pdf (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (power : Γ.g.gPower ≤ 2)
    (k : Kin nf) (kg : k.gaugeParam = 1) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (K : ℝ) (l r : Fin Γ.g.nH)
    (hl : Γ.g.kind (Γ.g.vtx l) = .pdfOp .gluon)
    (hright : Γ.g.kind (Γ.g.vtx r) = .pdfOp .gluon)
    (w : Fin Γ.g.nV)
    (target : ∀ σ : Assign Γ, gluonPdfIndex σ →
      targetFactor (Term.base k S) (fun i => σ (e.symm i) : Assign (Γ.relabel v e)) J.loops (v w) =
        targetFactor (Term.base k S.unrelabel) σ J.loops w)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    (gluonPdfSum (Γ.relabel v e) fun τ =>
      (lorentzNetD (Term.base k S) J η d τ K (e l) (e r)).map fun L =>
        gluonColorD τ (e l) (e r) * targetFactor (Term.base k S) τ J.loops (v w) * L) =
    (gluonPdfSum Γ fun σ =>
      (lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r).map fun L =>
        gluonColorD σ l r * targetFactor (Term.base k S.unrelabel) σ J.loops w * L) := by
  apply gluonPdfSum_relabel v e
  intro σ hs
  have hT := target σ hs
  by_cases no3 : ∀ x, Γ.g.kind x ≠ .ggg
  · have hL := GluonNet.lorentz_pdf_relabel v e pdf hk power no3 k kg S J η d σ K l r ok
    have hC := gluonColorD_relabel_of_no_ggg v e pdf.wf σ l r hl hright no3
    erw [← hL,hC,hT]
  obtain ⟨y,hy⟩ := not_forall.mp no3
  replace hy := not_not.mp hy
  have nqq := GluonCycles.no_mixed pdf hk power hy
  have nq := GluonCycles.no_quarks pdf hk nqq
  have hL := GluonNet.cubic_lorentz_relabel v e pdf.wf nqq nq k kg S J η d σ K l r ok
  exact coloured_assignment v e pdf.wf σ l r hl hright (gluonPdfLinesMatch_relabel v e σ) hT hL

/-- **[G.38]** All graph-dependent factors of the bare pre-integrand
transport for arbitrary target arity. The target must respect the
induced ordering of its own slots on admissible assignments. -/
theorem gluonOpPre_relabel_of_target (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target)
    (target : ∀ σ : Assign Γ, gluonPdfIndex σ →
      targetFactor (Term.base k S) (fun i => σ (e.symm i) : Assign (Γ.relabel v e)) J.loops (v w) =
        targetFactor (Term.base k S.unrelabel) σ J.loops w) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  apply gluonPre_of_sum v e pdf k S J η d w hw
  intro hk power kg K l r hl hr ok
  exact gluonPdfSum_pdf v e pdf hk power k kg S J η d K l r hl hr w target ok

/-- **[G.38]** Arbitrary relabelling of the staged bare gluon PDF
pre-integrand for two target legs on opposite sides of the cut. This
includes unsupported inputs, which return none in both labellings. -/
theorem gluonOpPre_relabel (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target)
    {a c : Fin Γ.g.nH} (hp : (hList Γ w).Perm [a,c])
    (hleft : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hfar : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  apply gluonOpPre_relabel_of_target v e pdf k S J η d w hw
  intro σ _
  exact targetFactor_unrelabel_two (σV := v) (σH := e) k S σ J.loops w hp hleft hfar

end DISFact.GE
