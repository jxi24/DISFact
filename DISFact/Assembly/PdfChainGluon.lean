import DISFact.Assembly.PdfTwoEmission

/-! # Wilson-line gluons from the quark chain (B94, project lead 2026-12-22)

Checks of [GE.E32d] on the one-loop quark PDF graphs with one gluon between the quark line and the Wilson
line: the eikonal denominator is the gluon's plus momentum, as in Collins (9.11) (virtual) and (9.14)
(real). `scripts/b94_eikonal_momentum.py` checks that these rules give the splitting function. -/

namespace DISFact

open _root_.DISFact.GE

variable {nf : ℕ}

/-- **[GE.E32m]** Plus component of a routed line momentum. -/
theorem lineMomentum_plus {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH)
    (L : FullLoop Γ) :
    (lineMomentum R q h L).plus =
      ∑ j, (R.loopCoeff h j : ℝ) * (L j).plus + R.qCoeff h * q.plus := by
  simp [lineMomentum, lcAdd, zlin, lcZsmul]

/-- **[GE.E32m]** The plus momentum of a line is antisymmetric under exchange of its ends. -/
theorem lineMomentum_plus_pair {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH)
    (L : FullLoop Γ) :
    (lineMomentum R q (Γ.g.pair h) L).plus = -(lineMomentum R q h L).plus := by
  simp only [lineMomentum_plus, R.pair_loop, R.pair_q, Pi.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, neg_add]

/-- **[GE.E32m]** Plus momentum is conserved at a vertex without a photon. -/
theorem sum_lineMomentum_plus {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (v : Fin Γ.g.nV)
    (hv : (Γ.g.kind v).photonFlavor = none) (L : FullLoop Γ) :
    ∑ h ∈ Γ.g.halfEdgesAt v, (lineMomentum R q h L).plus = 0 := by
  have hq : ∑ h ∈ Γ.g.halfEdgesAt v, (R.qCoeff h : ℝ) = 0 := by
    have h := R.cons_q v
    unfold qSource at h
    rw [hv] at h
    exact_mod_cast h
  have hl (j : Fin Γ.g.loops) : ∑ h ∈ Γ.g.halfEdgesAt v, (R.loopCoeff h j : ℝ) = 0 := by
    have h := congrFun (R.cons_loop v) j
    simp only [Finset.sum_apply, Pi.zero_apply] at h
    exact_mod_cast h
  simp only [lineMomentum_plus, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hl, hq, zero_mul, Finset.sum_const_zero, add_zero]

/-- **[GE.E32m]** One-loop quark PDF graph with a gluon from the quark line (vertex `4`, left of the cut) to
the Wilson line (vertex `3`). `real = false`: vertex `3` left of the cut, the virtual graph of Collins
Fig. 9.2(a). `real = true`: vertex `3` right of the cut, the gluon is cut, Fig. 9.2(b). -/
abbrev chainWilsonGraph (f : Fin nf) (real : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (.quark f), .pdfOp (.quark f), .eikonalG, .qqg f]
      pair := ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .antiquark f, .eikonal, .quark f, .eikonal,
        .eikonal, .eikonal, .gluon, .antiquark f, .quark f, .gluon] }
  side := ![true, true, false, !real, true]

/-- **[GE.E32m]** Both graphs are in the scope of the PDF chain [GE.E32]. -/
theorem chainWilsonGraph_pdfChain (f : Fin nf) (real : Bool) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (chainWilsonGraph f real)) :
    pdfChain (Term.base k R) = some ([(0 : Fin 12), (10 : Fin 12)], [(4 : Fin 12)], 1) := by
  simp [pdfChain, Term.base, hk, hList, walkQuark, nextQuark, findField, isPdfOp, List.finRange,
    List.find?]
  try rfl

/-- **[GE.E32m]** The uncut Wilson segment of the virtual graph (`3`) and of the real graph (`5`) sees the
chain gluon: at the Wilson line on the left, at the quark line on the right. -/
theorem chainWilsonGraph_emissions (f : Fin nf) :
    eikEmissions (Γ := chainWilsonGraph f false) (3 : Fin 12) = [(8 : Fin 12)] ∧
      eikEmissions (Γ := chainWilsonGraph f true) (5 : Fin 12) = [(11 : Fin 12)] := by
  have h1 := eikOuterGluons_one (Γ := chainWilsonGraph f false) (v := (1 : Fin 5)) (w := (3 : Fin 5))
    (e := (3 : Fin 12)) (e' := (7 : Fin 12)) (g := (8 : Fin 12)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 := eikOuterGluons_one (Γ := chainWilsonGraph f true) (v := (2 : Fin 5)) (w := (3 : Fin 5))
    (e := (5 : Fin 12)) (e' := (6 : Fin 12)) (g := (8 : Fin 12)) (Nat.le_of_ble_eq_true rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl
  constructor
  · simp [eikEmissions, h1]
  · simp [eikEmissions, h2]

/-- **[GE.E32m]** The representatives of the two Wilson segments of `chainWilsonGraph`. -/
private theorem chainWilson_reps (f : Fin nf) (real : Bool) :
    (Finset.univ.filter fun h : Fin 12 => h < (chainWilsonGraph f real).g.pair h ∧
      ((chainWilsonGraph f real).g.field h == .eikonal) = true) = {3, 5} := by
  ext h; fin_cases h <;> simp

/-- **[GE.E32m] Eikonal factor, virtual gluon from the quark line:** `i/(p⁺ + iη)`, `p⁺` the gluon's plus
momentum out of the Wilson line. -/
theorem eikLinesD_chainWilson_virtual (f : Fin nf) (t : Term (chainWilsonGraph f false))
    (H : HardSplit (chainWilsonGraph f false)) (η : ℝ) :
    eikLinesD t H η =
      Model.SM.eikonalProp true (t.propMom (8 : Fin 12) H.loops).plus η := by
  have h3 : eikPropagatorPlus t H (3 : Fin 12) = (t.propMom (8 : Fin 12) H.loops).plus := by
    simp [eikPropagatorPlus, eikPlusAt, (chainWilsonGraph_emissions f).1]
  change (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < (chainWilsonGraph f false).g.pair h ∧
      ((chainWilsonGraph f false).g.field h == .eikonal) = true), _) = _
  rw [chainWilson_reps, Finset.prod_insert (by decide), Finset.prod_singleton, ← h3]
  simp [Canon.isCut]

/-- **[GE.E32m] Eikonal factor, real gluon from the quark line** (Wilson vertex right of the cut):
`−i/(p⁺ − iη)`, `p⁺` the cut gluon's plus momentum out of the quark line. -/
theorem eikLinesD_chainWilson_real (f : Fin nf) (t : Term (chainWilsonGraph f true))
    (H : HardSplit (chainWilsonGraph f true)) (η : ℝ) :
    eikLinesD t H η =
      Model.SM.eikonalProp false (t.propMom (11 : Fin 12) H.loops).plus η := by
  have h5 : eikPropagatorPlus t H (5 : Fin 12) = (t.propMom (11 : Fin 12) H.loops).plus := by
    simp [eikPropagatorPlus, eikPlusAt, (chainWilsonGraph_emissions f).2]
  change (∏ h ∈ Finset.univ.filter (fun h : Fin 12 => h < (chainWilsonGraph f true).g.pair h ∧
      ((chainWilsonGraph f true).g.field h == .eikonal) = true), _) = _
  rw [chainWilson_reps, Finset.prod_insert (by decide), Finset.prod_singleton, ← h5]
  simp [Canon.isCut]

/-- **[GE.E32m]** Plus momentum of a propagator of a base term [GE.12a]. -/
private theorem propMom_base_plus {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    ((Term.base k R).propMom h L).plus = (lineMomentum R k.q h L).plus := by
  simp [Term.propMom, Term.base, MomSub.id_apply]

/-- **[GE.E32m]** Sum over the three half-edges of the quark-gluon vertex. -/
private theorem sum_vertex_four (F : Fin 12 → ℝ) :
    ∑ h ∈ ({9, 10, 11} : Finset (Fin 12)), F h = F 9 + (F 10 + F 11) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **[GE.E32m]** Momentum conservation at the quark-gluon vertex: with `p⁺` the plus momentum of the quark
out of the target (half-edge `0`) and `k⁺` that of the quark into the operator (half-edge `10`), the
gluon leaves the quark line with `p⁺ − k⁺`. -/
theorem chainWilson_gluon_plus (f : Fin nf) (real : Bool) (k : Kin nf)
    (R : MomentumRouting (chainWilsonGraph f real)) (L : FullLoop (chainWilsonGraph f real)) :
    ((Term.base k R).propMom (11 : Fin 12) L).plus =
      ((Term.base k R).propMom (0 : Fin 12) L).plus -
        ((Term.base k R).propMom (10 : Fin 12) L).plus := by
  have hs := sum_lineMomentum_plus R k.q (4 : Fin 5) rfl L
  have hv : (chainWilsonGraph f real).g.halfEdgesAt (4 : Fin 5) = ({9, 10, 11} : Finset (Fin 12)) := by
    ext h; fin_cases h <;> simp [FGraph.halfEdgesAt]
  rw [hv] at hs
  have hs := (sum_vertex_four fun h => (lineMomentum R k.q h L).plus).symm.trans hs
  have h9 := lineMomentum_plus_pair R k.q (0 : Fin 12) L
  change (lineMomentum R k.q (9 : Fin 12) L).plus = _ at h9
  rw [propMom_base_plus, propMom_base_plus, propMom_base_plus]
  linarith

/-- **[GE.E32m] Collins's denominators:** `i/(−(p⁺ − k⁺) + iη)` for the virtual graph ((9.11), where the
quark momentum is `l`) and `−i/((p⁺ − k⁺) − iη)` for the real graph ((9.14)), `p⁺` the target quark's and
`k⁺` the operator quark's plus momentum. The relative sign gives the cancellation at `k⁺ → p⁺`. -/
theorem eikLinesD_chainWilson_collins (f : Fin nf) (k : Kin nf) (η : ℝ)
    (Rv : MomentumRouting (chainWilsonGraph f false)) (Hv : HardSplit (chainWilsonGraph f false))
    (Rr : MomentumRouting (chainWilsonGraph f true)) (Hr : HardSplit (chainWilsonGraph f true)) :
    eikLinesD (Term.base k Rv) Hv η = Model.SM.eikonalProp true
        (-(((Term.base k Rv).propMom (0 : Fin 12) Hv.loops).plus -
          ((Term.base k Rv).propMom (10 : Fin 12) Hv.loops).plus)) η ∧
      eikLinesD (Term.base k Rr) Hr η = Model.SM.eikonalProp false
        (((Term.base k Rr).propMom (0 : Fin 12) Hr.loops).plus -
          ((Term.base k Rr).propMom (10 : Fin 12) Hr.loops).plus) η := by
  constructor
  · rw [eikLinesD_chainWilson_virtual, ← chainWilson_gluon_plus]
    congr 1
    rw [propMom_base_plus, propMom_base_plus]
    exact lineMomentum_plus_pair Rv k.q (11 : Fin 12) Hv.loops
  · rw [eikLinesD_chainWilson_real, ← chainWilson_gluon_plus]

end DISFact
