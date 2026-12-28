import DISFact.Assembly.PdfTwoGraphs
import DISFact.Assembly.PdfTwoVanish
import DISFact.Assembly.UVCatEarsN1EtaChain
import DISFact.Assembly.PdfChainGluonMem
import DISFact.Assembly.PdfChainGluonPre

/-!
# [P4.h12.a3.g] The pre-integrand of the virtual quark–Wilson line PDF graphs

The graphs `mixG f false true true` and `mixG f false false false` [P4.h10.c.d42] in the half-edges of [P4.h13.reg.c.y.d1]: the gluon between
quark line and Wilson line is uncut. The pre-integrand is `C_F` times the target density, the eikonal factor, the gluon and the uncut quark
line.
-/

namespace DISFact.WilsonOne

open Complex Chain _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

variable {nf : ℕ}

/-- **[P4.h12.a3.g.d1]** The virtual PDF graph left of the cut. -/
abbrev virLeftG (f : Fin nf) : CutGraph nf := wilsonG f ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] (by decide) true true

/-- **[P4.h12.a3.g.d2]** The virtual PDF graph right of the cut. -/
abbrev virRightG (f : Fin nf) : CutGraph nf := wilsonG f ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8] (by decide) false false

/-- **[P4.h12.a3.g.h1]** They are the graphs of the PDF sum [P4.h10.c.4]. -/
theorem virG_eq (f : Fin nf) : virLeftG f = chainWilsonGraph f false ∧ virRightG f = PdfTwo.mixG f false false false := ⟨rfl, rfl⟩

section Pre

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h12.a3.g.h2]** The uncut gluon in Feynman gauge. -/
theorem gluonTermsD_wilson_uncut (p8 : p 8 = 11) (hcut : Canon.isCut (wilsonG f p hp sx sy) (8 : Fin 12) = false)
    (t : Term (wilsonG f p hp sx sy)) (H : HardSplit (wilsonG f p hp sx sy)) (η : ℝ)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GEnd, gluonTermsD t H η (8 : Fin 12) =
      [(Chain.sideConj sx (-I) / Model.SM.feynmanDenom sx (sqD t H (8 : Fin 12)) η, .label, .label), (0, e, e)] := by
  refine ⟨.lin (momLine t H (8 : Fin 12) (t.propMom (8 : Fin 12) H.loops)), ?_⟩
  have h9 : t.gnum ((wilsonG f p hp sx sy).g.pair (8 : Fin 12)) = .feynman := (congrArg t.gnum p8).trans g11
  have hs : (wilsonG f p hp sx sy).side ((wilsonG f p hp sx sy).g.vtx (8 : Fin 12)) = sx := rfl
  simp only [gluonTermsD, hcut, g8, h9, hξ, hs]
  simp

/-- **[P4.h12.a3.g.h3]** The quark-gluon vertex does not read the coefficient of the gluon term. -/
theorem vertex_wilson_coeff (t : Term (wilsonG f p hp sx sy)) (H : HardSplit (wilsonG f p hp sx sy)) (pm : PhotonMode)
    (p8 : p 8 = 11) (p11 : p 11 = 8) (c : ℂ) :
    vertexLineD t pm [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++ ctVertexLineD t H pm (10 : Fin 12) =
      [(Chain.sideConj sy (I * (4 * Real.pi : ℝ)), [.vec (cvec wilsonDir)])] := by
  have hf : findField (wilsonG f p hp sx sy) (4 : Fin 5) .gluon 0 = some (11 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ]
  simp (config := {decide := true}) [vertexLineD, ctVertexLineD, hf, p8, p11, Model.SM.lineRule, fsmul]
  refine Eq.trans (b := Chain.sideConj sy (I * ((4 * Real.pi : ℝ) : ℂ))) rfl ?_
  push_cast
  rfl

/-- **[P4.h12.a3.g.h4]** The same for the Wilson vertex. -/
theorem eikVertex_wilson_coeff (p8 : p 8 = 11) {c : ℂ} :
    (((List.finRange (wilsonG f p hp sx sy).g.nV).filter fun v => (wilsonG f p hp sx sy).g.kind v == .eikonalG).map
      (eikVertexD [((8 : Fin 12), (c, .label, .label))])).prod = Chain.sideConj sx (I * (4 * Real.pi : ℝ)) := by
  have hE : ((List.finRange (wilsonG f p hp sx sy).g.nV).filter fun v => (wilsonG f p hp sx sy).g.kind v == .eikonalG) =
      [(3 : Fin 5)] := by simp (config := {decide := true}) [List.finRange_succ]
  have hf : findField (wilsonG f p hp sx sy) (3 : Fin 5) .gluon 0 = some (8 : Fin 12) := by
    simp (config := {decide := true}) [findField, hList, List.finRange_succ]
  rw [hE]
  simp (config := {decide := true}) [eikVertexD, hf, p8]

/-- **[P4.h12.a3.g.h5]** A gluon term with coefficient `0` gives a line with coefficients `0`. -/
theorem pdfLineD_zero_coeff {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (h : Fin Γ.g.nH) (e : GEnd) : ∀ y ∈ pdfLineD t H η hs₁ hs₂ s [(h, (0, e, e))], y.1 = 0 := by
  intro y hy
  unfold pdfLineD fsmul at hy
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
  simp

/-- **[P4.h12.a3.g.d3]** The factor of the chain: `−(4π)² · 2S⁺` over the denominators of the gluon and of the quark line `S`. -/
noncomputable def virGraphFac {Γ : CutGraph nf} (b : Bool) (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (e g : Fin Γ.g.nH) : ℂ :=
  -(4 * Real.pi : ℂ) ^ 2 * (2 * (t.propMom e H.loops).plus) *
    (Model.SM.feynmanDenom b (sqD t H g) η * Model.SM.feynmanDenom b (sqD t H e) η)⁻¹

/-- **[P4.h12.a3.g.h6]** The couplings of the two vertices on the same side of the cut, with the gluon and the quark propagator. -/
theorem coupling_same (s : Bool) (a D E : ℂ) :
    2 * a * ((Chain.sideConj s (-I) / D * Chain.sideConj s (I * (4 * Real.pi : ℝ)) * (Chain.sideConj s I / E)) *
      Chain.sideConj s (I * (4 * Real.pi : ℝ))) = -(4 * Real.pi : ℂ) ^ 2 * (2 * a) * (D * E)⁻¹ := by
  have h4 : I ^ 4 = 1 := I_pow_four
  cases s <;> simp only [Chain.sideConj, Bool.false_eq_true, ↓reduceIte, Complex.star_def, map_mul, map_neg,
    conj_I, conj_ofReal, div_eq_mul_inv, mul_inv] <;> push_cast <;>
    linear_combination (-(16 * Real.pi ^ 2 * (2 * a) * D⁻¹ * E⁻¹) : ℂ) * h4

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.g.l1]** The Dirac matrix [GE.E32f] of `virLeftG`, Feynman gauge. -/
theorem pdfMatD_virLeftG (t : Term (virLeftG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .feynman) (hξ : t.kin.gaugeParam = 1)
    (H : HardSplit (virLeftG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    pdfMatD t H η d [(0 : Fin 12), (10 : Fin 12)] [(4 : Fin 12)] 1 =
      virGraphFac true t H η (10 : Fin 12) (8 : Fin 12) • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) := by
  obtain ⟨e, he⟩ := gluonTermsD_wilson_uncut (f := f) (sx := true) (sy := true) rfl rfl t H η g8 g11 hξ
  have L0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have L4 := line_target t hins H η (ho := (4 : Fin 12)) rfl
  have L10 := line_prop t hins hres H η (ho := (10 : Fin 12)) rfl rfl
  have V := fun c => vertex_wilson_coeff t H .metric rfl rfl c
  have hsec : ((([(8 : Fin 12)] : List (Fin 12)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections) =
      [[((8 : Fin 12), (Chain.sideConj true (-I) / Model.SM.feynmanDenom true (sqD t H (8 : Fin 12)) η, .label, .label))],
        [((8 : Fin 12), (0, e, e))]] := by
    simp only [List.map_cons, List.map_nil, he]
    rfl
  unfold pdfMatD
  rw [gluonReps_wilson rfl rfl, hsec, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    flatMatD_append_zero H d _ _ (pdfLineD_zero_coeff t H η _ _ _ _ _)]
  refine Eq.trans (congrArg (flatMatD H d) ?_) ((flatMatD_rungFlat H hx
    (Chain.sideConj true (-I) / Model.SM.feynmanDenom true (sqD t H (8 : Fin 12)) η *
      Chain.sideConj true (I * (4 * Real.pi : ℝ)) * propFac t H η (10 : Fin 12)) (ltCoeff t H.dir (10 : Fin 12))
    (Chain.sideConj true (I * (4 * Real.pi : ℝ))) (t.propMom (10 : Fin 12) H.loops)).trans
      (congrArg (· • _) (coupling_same true _ _ _)))
  unfold pdfLineD
  rw [eikVertex_wilson_coeff rfl]
  have hE1 : ∀ c : ℂ, chainElemsD t H η .metric [(0 : Fin 12), (10 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
      [quarkLineD t H η (10 : Fin 12), vertexLineD t .metric [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++
        ctVertexLineD t H .metric (10 : Fin 12), quarkLineD t H η (0 : Fin 12)] := fun _ => rfl
  have hE2 : ∀ c : ℂ, chainElemsD t H η .metric [(4 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
      [quarkLineD t H η (4 : Fin 12)] := fun _ => rfl
  rw [hE1, hE2, L0, L4, L10, V]
  generalize propFac t H η _ = pf
  generalize Chain.sideConj _ (-I) / Model.SM.feynmanDenom _ _ η = s₀
  simp [fmul, fsmul, fone, pdfJunction, wilsonDir]
  try first | (constructor <;> ring) | ring

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.g.r1]** The Dirac matrix [GE.E32f] of `virRightG`, Feynman gauge. -/
theorem pdfMatD_virRightG (t : Term (virRightG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (g8 : t.gnum (8 : Fin 12) = .feynman) (g11 : t.gnum (11 : Fin 12) = .feynman) (hξ : t.kin.gaugeParam = 1)
    (H : HardSplit (virRightG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    pdfMatD t H η d [(0 : Fin 12)] [(4 : Fin 12), (10 : Fin 12)] 1 =
      virGraphFac false t H η (4 : Fin 12) (8 : Fin 12) • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩)) := by
  obtain ⟨e, he⟩ := gluonTermsD_wilson_uncut (f := f) (sx := false) (sy := false) rfl rfl t H η g8 g11 hξ
  have L0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have L4 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have L10 := line_target t hins H η (ho := (10 : Fin 12)) rfl
  have V := fun c => vertex_wilson_coeff t H .metric rfl rfl c
  have hsec : ((([(8 : Fin 12)] : List (Fin 12)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections) =
      [[((8 : Fin 12), (Chain.sideConj false (-I) / Model.SM.feynmanDenom false (sqD t H (8 : Fin 12)) η, .label, .label))],
        [((8 : Fin 12), (0, e, e))]] := by
    simp only [List.map_cons, List.map_nil, he]
    rfl
  unfold pdfMatD
  rw [gluonReps_wilson rfl rfl, hsec, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    flatMatD_append_zero H d _ _ (pdfLineD_zero_coeff t H η _ _ _ _ _)]
  refine Eq.trans (congrArg (flatMatD H d) ?_) ((flatMatD_rungFlat H hx
    (Chain.sideConj false (-I) / Model.SM.feynmanDenom false (sqD t H (8 : Fin 12)) η *
      Chain.sideConj false (I * (4 * Real.pi : ℝ)) * propFac t H η (4 : Fin 12)) (ltCoeff t H.dir (4 : Fin 12))
    (Chain.sideConj false (I * (4 * Real.pi : ℝ))) (t.propMom (4 : Fin 12) H.loops)).trans
      (congrArg (· • _) (coupling_same false _ _ _)))
  unfold pdfLineD
  rw [eikVertex_wilson_coeff rfl]
  have hE1 : ∀ c : ℂ, chainElemsD t H η .metric [(4 : Fin 12), (10 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
      [quarkLineD t H η (10 : Fin 12), vertexLineD t .metric [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) ++
        ctVertexLineD t H .metric (10 : Fin 12), quarkLineD t H η (4 : Fin 12)] := fun _ => rfl
  have hE2 : ∀ c : ℂ, chainElemsD t H η .metric [(0 : Fin 12)] [((8 : Fin 12), (c, .label, .label))] =
      [quarkLineD t H η (0 : Fin 12)] := fun _ => rfl
  rw [hE1, hE2, L0, L4, L10, V]
  generalize propFac t H η _ = pf
  generalize Chain.sideConj _ (-I) / Model.SM.feynmanDenom _ _ η = s₀
  simp [fmul, fsmul, fone, pdfJunction, wilsonDir]
  try first | (constructor <;> ring) | ring

/-- **[P4.h12.a3.g.h7]** The chains of the two graphs [GE.E32], for every term without pair projections. -/
theorem virLeftG_pdfChain (f : Fin nf) (t : Term (virLeftG f)) (ξ : ℝ)
    (hk : t.kin.pdf = some (.quark f, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ([(0 : Fin 12), (10 : Fin 12)], [(4 : Fin 12)], 1) := by
  simp [pdfChain, hk, hp, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange, List.find?]
  rfl

/-- **[P4.h12.a3.g.h7]** Right of the cut. -/
theorem virRightG_pdfChain (f : Fin nf) (t : Term (virRightG f)) (ξ : ℝ)
    (hk : t.kin.pdf = some (.quark f, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ([(0 : Fin 12)], [(4 : Fin 12), (10 : Fin 12)], 1) := by
  simp [pdfChain, hk, hp, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange, List.find?]
  rfl

/-- **[P4.h12.a3.g.h8]** Eikonal factor of the graph right of the cut: the segment `5` sees the gluon at the quark line. -/
theorem eikLinesD_virRightG (f : Fin nf) (t : Term (virRightG f)) (H : HardSplit (virRightG f)) (η : ℝ) :
    eikLinesD t H η = Model.SM.eikonalProp false (t.propMom (11 : Fin 12) H.loops).plus η := by
  have h2 := eikOuterGluons_one (Γ := virRightG f) (v := (2 : Fin 5)) (w := (3 : Fin 5))
    (e := (5 : Fin 12)) (e' := (6 : Fin 12)) (g := (8 : Fin 12)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have h3 : eikEmissions (Γ := virRightG f) (5 : Fin 12) = [(11 : Fin 12)] := by simp [eikEmissions, h2]
  have h5 : eikPropagatorPlus t H (5 : Fin 12) = (t.propMom (11 : Fin 12) H.loops).plus := by
    simp [eikPropagatorPlus, eikPlusAt, h3]
  have hr : (Finset.univ.filter fun h : Fin 12 => h < (virRightG f).g.pair h ∧
      ((virRightG f).g.field h == .eikonal) = true) = {3, 5} := by
    ext h; fin_cases h <;> simp
  change (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < (virRightG f).g.pair h ∧
      ((virRightG f).g.field h == .eikonal) = true), _) = _
  rw [hr, Finset.prod_insert (by decide), Finset.prod_singleton, ← h5]
  simp [Canon.isCut]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.g.l] Pre-integrand of the virtual PDF graph left of the cut**, uncut quark line `10`. -/
theorem preIntegrandD_virLeftG (t : Term (virLeftG f)) {ξ : ℝ} (hpdf : t.kin.pdf = some (.quark f, ξ)) (hpp : t.pairProj = [])
    (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (hg : ∀ h, t.gnum h = .feynman) (hb : t.blobMap = none) (hξ : t.kin.gaugeParam = 1)
    (H : HardSplit (virLeftG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) {m : LC}
    (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp true (t.factorTerm.propMom (8 : Fin 12) H.loops).plus η *
        (virGraphFac true t.factorTerm H η (10 : Fin 12) (8 : Fin 12) * (4 / 3 * t.kin.T.treeQuarkDensity f m)) :=
  preIntegrandD_wilson rfl rfl t hpdf hb H η d (virLeftG_pdfChain f t ξ hpdf hpp) rfl rfl (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_wilson f _ ![0, 2, 1, 1, 2, 2, 1, 2, 0, 0, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e3 := hc 3 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      simp at e0 e1 e2 e3 e5
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (pdfMatD_virLeftG t.factorTerm hins hres (hg _) (hg _) hξ H hx η d)
    (eikLinesD_chainWilson_virtual f t.factorTerm H η) m0 m1

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.g.r] Pre-integrand of the virtual PDF graph right of the cut**, uncut quark line `4`. -/
theorem preIntegrandD_virRightG (t : Term (virRightG f)) {ξ : ℝ} (hpdf : t.kin.pdf = some (.quark f, ξ)) (hpp : t.pairProj = [])
    (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (hg : ∀ h, t.gnum h = .feynman) (hb : t.blobMap = none) (hξ : t.kin.gaugeParam = 1)
    (H : HardSplit (virRightG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) {m : LC}
    (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      Model.SM.eikonalProp false (t.factorTerm.propMom (11 : Fin 12) H.loops).plus η *
        (virGraphFac false t.factorTerm H η (4 : Fin 12) (8 : Fin 12) * (4 / 3 * t.kin.T.treeQuarkDensity f m)) :=
  preIntegrandD_wilson rfl rfl t hpdf hb H η d (virRightG_pdfChain f t ξ hpdf hpp) rfl rfl (by
      refine closedFermionLoops_of_uncut (a := false) rfl ?_
      simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ])
    (colourSum_wilson f _ ![0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 2, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e3 := hc 3 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      simp at e0 e1 e3 e4 e5
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (pdfMatD_virRightG t.factorTerm hins hres (hg _) (hg _) hξ H hx η d)
    (eikLinesD_virRightG f t.factorTerm H η) m0 m1

end Pre

end DISFact.WilsonOne
