import DISFact.Assembly.HardKernelRealValue
import DISFact.Assembly.OrderTwoRegions
import DISFact.Assembly.StruckLineCheck

/-!
# `disOneLoop` on the order-two counterterm graphs of a quark target (P4.h13)

* `disOneLoop_ctCurrentLeft`, `disOneLoop_ctCurrentRight`: `ct(ctCurrent f 1) ×` Born, one per side: `2 δ₁ B δ(1−z)`.
* `disOneLoop_ctCutLeft`, `disOneLoop_ctCutRight`: the cut-line `ctQuark`, `−½ ct(ctQuark f 1) ×` Born each (B94-2):
  `−δ₂ B δ(1−z)`.

Born is `e_f²/(nV! nH!)`, the labelling factor of the counterterm graph. This is the `2δ₁ − δ₂` of `F̂` in
`NOTES/design-p4-k2-kernel.md` §1 on the partonic side.
-/

namespace DISFact.HardKernelReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Contraction without gluon -/

/-- **[P4.h13.z1] Colour and spin contraction of a single quark line:** `3/6 · tr(p̸ M)`. -/
theorem quarkContraction_line (t : Term Γ) (f : Fin nf) {a b : Fin Γ.g.nH} (hab : a ≠ b)
    (hq : ∀ h, Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f)
    (hT : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ↔ h = a ∨ h = b)
    (hone : ∀ σ : Assign Γ, (∀ h, colAt σ h = colAt σ a) → colorFactorD t σ = 1)
    (hzero : ∀ σ : Assign Γ, colorFactorD t σ ≠ 0 → ∀ h, colAt σ h = colAt σ a)
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    quarkContraction t a b M = 1 / 2 * (DiracModel4.γ (cvec (momentum 1)) * M).trace := by
  classical
  have hC : ∀ h, Coloured f (Γ.g.field h) := fun h => (hq h).elim .inl fun e => .inr (.inl e)
  have hng : ∀ h, Γ.g.field h ≠ .gluon := fun h => by rcases hq h with e | e <;> rw [e] <;> simp
  let E : Fin 4 × Fin 4 × Fin 3 → Assign Γ := fun x h =>
    fillIdx (Γ.g.field h) (if h = a then x.1 else if h = b then x.2.1 else 0) x.2.2 0
  have cE : ∀ x h, colAt (E x) h = x.2.2 := fun x h => col3_fillIdx (hq h) _ _ _
  have sE : ∀ x h, spin4 (Γ.g.field h) (E x h).1 =
      if h = a then x.1 else if h = b then x.2.1 else 0 := fun x h => spin4_fillIdx (hC h) _ _ _
  have hsum : quarkContraction t a b M =
      ∑ x : Fin 4 × Fin 4 × Fin 3, quarkDensity 1 x.1 x.2.1 x.2.2 x.2.2 * M x.2.1 x.1 := by
    unfold quarkContraction
    rw [Finset.sum_filter]
    symm
    refine Fintype.sum_of_injective E ?_ _ _ ?_ ?_
    · intro x y hxy
      have e1 := (sE x a).symm.trans ((congrArg (fun σ : Assign Γ => spin4 _ (σ a).1) hxy).trans (sE y a))
      have e2 := (sE x b).symm.trans ((congrArg (fun σ : Assign Γ => spin4 _ (σ b).1) hxy).trans (sE y b))
      have e3 := (cE x a).symm.trans ((congrArg (fun σ : Assign Γ => colAt σ a) hxy).trans (cE y a))
      simp only [ite_true, hab.symm, ite_false] at e1 e2
      exact Prod.ext e1 (Prod.ext e2 e3)
    · intro σ hσ
      by_contra hne
      have hs : tgtSpinOnly σ := by
        by_contra hs
        exact hne (ite_eq_right hs)
      rw [ite_eq_left hs] at hne
      have hc := hzero σ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      refine hσ ⟨(spin4 _ (σ a).1, spin4 _ (σ b).1, colAt σ a), ?_⟩
      funext h
      refine eq_fillIdx (hC h) (σ h) ?_ (fun _ => hc h) (fun e => absurd e (hng h))
      by_cases ha : h = a
      · subst ha; simp
      by_cases hb : h = b
      · subst hb; simp [ha]
      · simp only [ha, hb, ite_false]
        exact hs h fun e => ((hT h).1 e).elim ha hb
    · intro x
      have hs : tgtSpinOnly (E x) := by
        intro h hh
        rw [sE, ite_eq_right fun e => hh ((hT h).2 (.inl e)), ite_eq_right fun e => hh ((hT h).2 (.inr e))]
      have ca := cE x a
      have cb := cE x b
      have sa := sE x a
      have sb := sE x b
      simp only [ite_true, hab.symm, ite_false] at sa sb
      unfold colAt at ca cb
      rw [ite_eq_left hs, hone _ fun h => (cE x h).trans (cE x a).symm]
      dsimp only
      rw [sa, sb, ca, cb, one_mul]
  have hT' : (DiracModel4.γ (cvec (momentum 1)) * M).trace =
      ∑ s, ∑ r, DiracModel4.slashM (cvec (momentum 1)) s r * M r s := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rfl
  rw [hsum, hT', Finset.mul_sum]
  simp only [Fintype.sum_prod_type, quarkDensity, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

/-- **[P4.h13.z2]** [G.37.E28] for a chain without gluons whose word is `γ^ρ k̸ γ_ρ` with coefficient `C`. -/
theorem quarkDISNumerator_line (t : Term Γ) (f : Fin nf) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {a b : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} {C : ℂ} {k : LC}
    (hoc : openChain t = some (a :: hs)) (hgr : gluonReps (Γ := Γ) = [])
    (hb : Γ.g.pair ((a :: hs).getLast (by simp)) = b)
    (hcl : closedFermionLoops (Γ := Γ) = 0)
    (hL : Lead (chainLineD t H η .metric (a :: hs) []) C
      [.idx Γ.g.nH, .vec (cvec k), .idx Γ.g.nH])
    (hcon : ∀ M, quarkContraction t a b M = 1 / 2 * (DiracModel4.γ (cvec (momentum 1)) * M).trace) :
    quarkDISNumerator t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (C * ((photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).1 * (d - 2) *
          (2 * (LC.dot (momentum 1) k : ℝ)))) := by
  have hch : (((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
      (chainLineD t H η .metric (a :: hs))) = chainLineD t H η .metric (a :: hs) [] := by
    simp only [hgr, List.map_nil, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have e : quarkDISNumerator t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * quarkContraction t a b
          ((-(photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).1) • flatMatD H d
              (chainLineD t H η .metric (a :: hs) []) +
            (photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).2 •
              flatMatD H d ((chainLineD t H η .metric (a :: hs) []).map
                fun u => (u.1, u.2.map (photonSub Γ.g.nH)))) := by
    rw [← hch, ← hb]
    unfold quarkDISNumerator
    rw [hoc]
    rfl
  have hp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  have m1 : flatMatD H d [(C, [.idx Γ.g.nH, .vec (cvec k), .idx Γ.g.nH])] =
      (C * (2 - d)) • DiracModel4.γ (cvec k) := by
    by_cases hC : C = 0 <;> cases hx : H.extra <;>
      simp [flatMatD, hC, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
        Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
        Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
        List.findSome?_cons, Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost,
        Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel,
        Chain.cpair, Chain.cpairRev, mul_assoc]
    all_goals module
  have m2 : flatMatD H d [(C, [.vec (cvec (momentum 1)), .vec (cvec k), .vec (cvec (momentum 1))])] =
      DiracModel4.γ (cvec (momentum 1)) * (C • (DiracModel4.γ (cvec k) *
        DiracModel4.γ (cvec (momentum 1)))) := by
    by_cases hC : C = 0 <;> cases hx : H.extra <;>
      simp [flatMatD, hC, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
        Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
        Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
        List.findSome?_cons, Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost,
        Chain.Atom.label?, mul_assoc]
  have hw : ([.idx Γ.g.nH, .vec (cvec k), .idx Γ.g.nH] : List (Chain.Atom (Fin 4 → ℂ))).map
      (photonSub Γ.g.nH) = [.vec (cvec (momentum 1)), .vec (cvec k), .vec (cvec (momentum 1))] := by
    simp [photonSub]
  rw [e, hcl, hcon, hL.flatMatD H d, (hL.map (List.map (photonSub Γ.g.nH))).flatMatD H d, hw, m1, m2,
    mul_add, Matrix.trace_add]
  simp only [mul_smul_comm, Matrix.trace_smul, trace_left_zero, trace2, g_cvec, smul_eq_mul, pow_zero,
    mul_one, mul_zero, add_zero]
  ring

/-! ### Residue rules and counterterm vertices in the chain -/

/-- **[P4.h13.z3]** A `ctCurrent` vertex in the metric mode. -/
theorem lead_ctCurrent (t : Term Γ) (H : HardSplit Γ) {ho : Fin Γ.g.nH} {f : Fin nf} {n : ℕ}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .ctCurrent f n) (hg : findField Γ (Γ.g.vtx ho) .gluon 0 = none) :
    Lead (vertexLineD t .metric [] (Γ.g.vtx ho) ++ ctVertexLineD t H .metric ho)
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) (I * (t.kin.charge f : ℂ))) [.idx Γ.g.nH] := by
  refine ⟨[], ?_, by simp⟩
  simp [vertexLineD, ctVertexLineD, hk, hg, fsmul]

/-- **[P4.h13.z3]** A `ctQuark` vertex. -/
theorem lead_ctQuark (t : Term Γ) {H : HardSplit Γ} (hH : H.dir = 0) {ho : Fin Γ.g.nH} {f : Fin nf} {n : ℕ}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .ctQuark f n) (hg : findField Γ (Γ.g.vtx ho) .gluon 0 = none) :
    Lead (vertexLineD t .metric [] (Γ.g.vtx ho) ++ ctVertexLineD t H .metric ho)
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I) [.vec (cvec (t.vertexMom ho H.loops))] := by
  have h := (lead_momLine t hH ho (t.vertexMom ho H.loops)).fsmul
    (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I)
  rw [mul_one] at h
  have e : vertexLineD t .metric [] (Γ.g.vtx ho) ++ ctVertexLineD t H .metric ho =
      GE.fsmul (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I) (momLine t H ho (t.vertexMom ho H.loops)) := by
    simp [vertexLineD, ctVertexLineD, hk, hg, fsmul]
  rw [e]; exact h

/-- **[P4.h13.z4]** The rule `cut` [GE.11g] on a cut line whose outgoing half-edge is left of the cut. -/
theorem lead_resCut (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hs : Γ.side (Γ.g.vtx ho) = true) (hr : t.res ho = some .cut) :
    Lead (quarkLineD t H η ho) 1 [] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    (((Lead.single 1 []).fsmul 1).fmul (Lead.single 1 [])))
  simp only [mul_one, List.append_nil] at h
  simpa only [quarkLineD, hT, hc, hs, hr, Bool.false_eq_true, ite_false, ite_true, hins, matLine_one,
    fone] using h

/-- **[P4.h13.z4]** The rule `prop` [GE.11g] on the uncut on-shell line. -/
theorem lead_resProp (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = false) (hr : t.res ho = some .prop) :
    Lead (quarkLineD t H η ho) (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I) [] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    (((Lead.single 1 []).fsmul (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I)).fmul (Lead.single 1 [])))
  simp only [mul_one, one_mul, List.append_nil] at h
  simpa only [quarkLineD, hT, hc, hr, Bool.false_eq_true, ite_false, hins, matLine_one,
    fone] using h

/-- **[P4.h13.z5]** Chain of three lines. -/
theorem lead_chain3 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {h0 h1 h2 : Fin Γ.g.nH} {l1 v1 v2 : ℂ}
    {a1 b1 b2 : List (Chain.Atom (Fin 4 → ℂ))}
    (L0 : Lead (quarkLineD t H η h0) 1 []) (L1 : Lead (quarkLineD t H η h1) l1 a1)
    (L2 : Lead (quarkLineD t H η h2) 1 [])
    (V1 : Lead (vertexLineD t .metric [] (Γ.g.vtx h1) ++ ctVertexLineD t H .metric h1) v1 b1)
    (V2 : Lead (vertexLineD t .metric [] (Γ.g.vtx h2) ++ ctVertexLineD t H .metric h2) v2 b2) :
    Lead (chainLineD t H η .metric [h0, h1, h2] []) (v2 * (l1 * v1)) (b2 ++ (a1 ++ b1)) := by
  have h := (L2.fmul (V2.fmul (L1.fmul (V1.fmul (L0.fmul (Lead.single (V := Fin 4 → ℂ) 1 [])))))).fsmul 1
  simp only [List.nil_append, List.append_nil, one_mul, mul_one] at h
  simpa only [chainLineD, chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr_cons,
    List.foldr_nil, List.map_nil, List.prod_nil, fone] using h

/-- **[P4.h13.z5]** Chain of four lines. -/
theorem lead_chain4 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {h0 h1 h2 h3 : Fin Γ.g.nH} {l1 l2 v1 v2 v3 : ℂ}
    {a1 a2 b1 b2 b3 : List (Chain.Atom (Fin 4 → ℂ))}
    (L0 : Lead (quarkLineD t H η h0) 1 []) (L1 : Lead (quarkLineD t H η h1) l1 a1)
    (L2 : Lead (quarkLineD t H η h2) l2 a2) (L3 : Lead (quarkLineD t H η h3) 1 [])
    (V1 : Lead (vertexLineD t .metric [] (Γ.g.vtx h1) ++ ctVertexLineD t H .metric h1) v1 b1)
    (V2 : Lead (vertexLineD t .metric [] (Γ.g.vtx h2) ++ ctVertexLineD t H .metric h2) v2 b2)
    (V3 : Lead (vertexLineD t .metric [] (Γ.g.vtx h3) ++ ctVertexLineD t H .metric h3) v3 b3) :
    Lead (chainLineD t H η .metric [h0, h1, h2, h3] []) (v3 * (l2 * (v2 * (l1 * v1))))
      (b3 ++ (a2 ++ (b2 ++ (a1 ++ b1)))) := by
  have h := (L3.fmul (V3.fmul (L2.fmul (V2.fmul (L1.fmul (V1.fmul (L0.fmul
    (Lead.single (V := Fin 4 → ℂ) 1 [])))))))).fsmul 1
  simp only [List.nil_append, List.append_nil, one_mul, mul_one] at h
  simpa only [chainLineD, chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr_cons,
    List.foldr_nil, List.map_nil, List.prod_nil, fone] using h

/-! ### The endpoint value -/

/-- **[P4.h13.z6]** One loop: the target leg fixes it. -/
theorem externalPoint_one (R : MomentumRouting Γ) {a b : Fin Γ.g.nH} (hl : Γ.g.loops = 1)
    (hpm : ∀ j h, R.loopCoeff h j = R.loopCoeff a j ∨ R.loopCoeff h j = -R.loopCoeff a j)
    (hT : (List.finRange Γ.g.nH).filter (fun h => Γ.g.kind (Γ.g.vtx h) == .target) = [a, b])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false) (q : LC) :
    ∃ L : FullLoop Γ, PartonicEval.externalPoint R q = some (a, b, L) ∧
      lineMomentum R q a L = momentum 1 := by
  have fr : ∀ n : ℕ, n = 1 → ∃ j : Fin n, List.finRange n = [j] := by rintro _ rfl; exact ⟨0, rfl⟩
  obtain ⟨j, hj⟩ := fr _ hl
  have h1 : R.loopCoeff a j = 1 ∨ R.loopCoeff a j = -1 := by
    have hc := congrFun (R.coord_loop j) j
    rw [Pi.single_eq_same] at hc
    rcases hpm j (R.coord j) with h | h <;> rw [h] at hc <;> omega
  have hk : (List.finRange Γ.g.loops).find? (fun k => R.loopCoeff a k == 1 || R.loopCoeff a k == -1) =
      some j := by
    rw [hj]
    rcases h1 with h | h <;> simp [h]
  exact ⟨_, externalPoint_eq R q hT ha hb hk, lineMomentum_pinExternal R q (momentum 1) a j _
    (by rcases h1 with h | h <;> rw [h] <;> decide)⟩

/-- **[P4.h13.z7.all]** The endpoint value [G.37.E32] of a tree term whose numerator is `C ×` the word `γ^ρ K̸ γ_ρ`,
`K = p + q`, `F₁` and `F₂`. -/
theorem disEndpoint_line_all {sf : StructFn} (t : Term Γ) (L : FullLoop Γ) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1)
    (hQt : t.kin.Q = Q) (hq : t.kin.q = photonMom 1 0 1 Q) (hi : t.kin.i = sf)
    (htree : hardShape t.route = .tree) (hgp : Γ.g.gPower = 2) (hct : ctOrderSum (Γ := Γ) = 1) {C : ℂ}
    (hnum : quarkDISNumerator t ⟨0, L, 0, false⟩ 0 (4 - 2 * ε) =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (C * ((photonSplit (4 - 2 * ε) (momentum 1) t.kin.q t.kin.Q t.kin.i).1 * (4 - 2 * ε - 2) *
          (2 * (LC.dot (momentum 1) (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q))) : ℝ))))) :
    disEndpoint radialDimReg t L ε = partonicTreeDelta Γ (bornWeight sf * (ctCoeff t ε * C)) := by
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : LC.dot (momentum 1) (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q))) = Q ^ 2 / 2 := by
    rw [photonMom_eq]; simp [LC.dot, momentum, lcAdd, lcZsmul]
  have hF : ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast Nat.factorial_ne_zero _)
  unfold disEndpoint
  rw [htree]
  dsimp only
  rw [hnum, hQt, hq, hi, photonSplit_all sf one_pos hQ h1, photonA_one, hd, hgp, hct]
  generalize bornWeight sf = w
  simp only [oneParticleCut, partonicTreeDelta, CoeffFn.mk.injEq, and_self, and_true]
  rw [show FR.couplingFactor t.kin.μ ε (2 - 2 * 1) = 1 by simp [FR.couplingFactor]]
  generalize ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) = F at hF ⊢
  have h22 : (2 - 2 * ε : ℂ) ≠ 0 := by
    rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  rw [show (4 - 2 * ε - 2 : ℂ) = 2 - 2 * ε by ring]
  push_cast
  field_simp
  try ring

/-- **[P4.h13.z7]** The endpoint value [G.37.E32] of a tree term whose numerator is `C ×` the word `γ^ρ K̸ γ_ρ`,
`K = p + q`, for `F₂`. -/
theorem disEndpoint_line (t : Term Γ) (L : FullLoop Γ) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1)
    (hQt : t.kin.Q = Q) (hq : t.kin.q = photonMom 1 0 1 Q) (hi : t.kin.i = .F2)
    (htree : hardShape t.route = .tree) (hgp : Γ.g.gPower = 2) (hct : ctOrderSum (Γ := Γ) = 1) {C : ℂ}
    (hnum : quarkDISNumerator t ⟨0, L, 0, false⟩ 0 (4 - 2 * ε) =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (C * ((photonSplit (4 - 2 * ε) (momentum 1) t.kin.q t.kin.Q t.kin.i).1 * (4 - 2 * ε - 2) *
          (2 * (LC.dot (momentum 1) (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q))) : ℝ))))) :
    disEndpoint radialDimReg t L ε = partonicTreeDelta Γ (ctCoeff t ε * C) := by
  simpa only [bornWeight_F2, one_mul] using disEndpoint_line_all t L hQ h1 hQt hq hi htree hgp hct hnum

/-! ### The current counterterm -/

/-- **[P4.h13.z8]** No uncut internal line, no insertion. -/
theorem insertions_of_no_uncut (R : MomentumRouting Γ)
    (h : ∀ u, Γ.g.kind (Γ.g.vtx u) ≠ .target → Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target →
      Canon.isCut Γ u = true) :
    externalInsertion R = false ∧ ∀ t : Term Γ, t.route = R → onShellInsertion t = false := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [Bool.eq_false_iff]
    intro H
    simp only [externalInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, beq_iff_eq] at H
    obtain ⟨u, ⟨⟨⟨⟨u1, u2⟩, u3⟩, -⟩, -⟩⟩ := H
    rw [h u u1 u2] at u3
    exact absurd u3 (by decide)
  · rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', bne_iff_ne] at H
    obtain ⟨u, ⟨⟨⟨⟨u3, u1⟩, u2⟩, -⟩, -⟩⟩ := H
    rw [h u u1 u2] at u3
    exact absurd u3 (by decide)

/-- **[P4.h13.z9.all]** The one-particle branch of [G.37.E33]. -/
theorem disOneLoop_one_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) {e a b : Fin Γ.g.nH}
    (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {L : FullLoop Γ}
    (hL : PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L)) :
    disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε =
      disEndpoint radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos) L ε := by
  classical
  have hcond : ¬ ((externalInsertion R || onShellInsertion (disTerm th ct R sf Q μ 1 hQ one_pos)) =
      true) := by
    rw [hext, hon _ rfl]; decide
  unfold disOneLoop
  rw [dite_eq_left hQ, ite_eq_left ⟨hD, hlegs⟩]
  simp only [hR]
  rw [ite_eq_right hcond]
  simp only [hcut, disTerm_q, hL]

/-- **[P4.h13.z9]** The one-particle branch of [G.37.E33]. -/
theorem disOneLoop_one {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) {e a b : Fin Γ.g.nH}
    (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {L : FullLoop Γ}
    (hL : PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L)) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε :=
  disOneLoop_one_all .F2 ct f hR hD hlegs hext hon hcut μ hQ ε hL

/-- **[P4.h13.z9.all]** The cut-line branch [G.37.E32r] of [G.37.E33]. -/
theorem disOneLoop_cutCt_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = true) (hG : th.gaugeParam = 1)
    {e a b : Fin Γ.g.nH} (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ)
    {L : FullLoop Γ} (hL : PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L)) {t' : Term Γ}
    (hs : struckCt (disTerm th ct R sf Q μ 1 hQ one_pos) = some t') {c : ℂ}
    (hv : disEndpoint radialDimReg t' L ε = partonicTreeDelta Γ c) :
    disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = partonicTreeDelta Γ (1 / 2 * c) := by
  classical
  have hcond : (externalInsertion R || onShellInsertion (disTerm th ct R sf Q μ 1 hQ one_pos)) =
      true := by
    rw [hext, hon _ rfl]; decide
  have hg : ¬ ((externalInsertion R ||
      decide ((disTerm th ct R sf Q μ 1 hQ one_pos).kin.gaugeParam ≠ 1)) = true) := by
    have : (disTerm th ct R sf Q μ 1 hQ one_pos).kin.gaugeParam = 1 := hG
    rw [hext, this]; simp
  unfold disOneLoop
  rw [dite_eq_left hQ, ite_eq_left ⟨hD, hlegs⟩]
  simp only [hR]
  rw [ite_eq_left hcond]
  unfold disCutCt
  rw [ite_eq_right hg]
  simp only [hs, hcut, disTerm_q, hL, hv]
  simp only [partonicTreeDelta, Pi.zero_apply, mul_zero, CoeffFn.mk.injEq]
  exact ⟨by ring, rfl, rfl⟩

/-- **[P4.h13.z9]** The cut-line branch [G.37.E32r] of [G.37.E33]. -/
theorem disOneLoop_cutCt {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = true) (hG : th.gaugeParam = 1)
    {e a b : Fin Γ.g.nH} (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ)
    {L : FullLoop Γ} (hL : PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L)) {t' : Term Γ}
    (hs : struckCt (disTerm th ct R .F2 Q μ 1 hQ one_pos) = some t') {c : ℂ}
    (hv : disEndpoint radialDimReg t' L ε = partonicTreeDelta Γ c) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = partonicTreeDelta Γ (1 / 2 * c) :=
  disOneLoop_cutCt_all .F2 ct f hR hD hlegs hext hon hG hcut μ hQ ε hL hs hv

/-- **[P4.h13.z10]** The line after the photon carries `K = p + q`. -/
theorem lineMomentum_K (R : MomentumRouting Γ) {q : LC} {L : FullLoop Γ} {h a : Fin Γ.g.nH}
    (h0 : lineMomentum R q a L = momentum 1) (hl : R.loopCoeff h = R.loopCoeff a)
    (hq : R.qCoeff h = R.qCoeff a + 1) :
    lineMomentum R q h L = lcAdd (momentum 1) (lcZsmul 1 q) := by
  rw [lineMomentum_shift R q L 1 hl hq, h0]

/-- **[P4.h13.z17]** The colour `δ` of a current, `ctCurrent` or `ctQuark` vertex with quark half-edge `o` and antiquark
half-edge `i`. -/
theorem vertexColor_two (t : Term Γ) (f : Fin nf) (σ : Assign Γ) {v : Fin Γ.g.nV} {o i : Fin Γ.g.nH}
    (hk : Γ.g.kind v = .current f ∨ Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (ho : findField Γ v (.quark f) 0 = some o) (hi : findField Γ v (.antiquark f) 0 = some i) :
    vertexColor t σ v = if colAt σ o = colAt σ i then 1 else 0 := by
  rcases hk with hk | hk | hk <;>
    simp [vertexColor, hk, isPdfOp, slotHE, Model.SM.slotKinds, Model.SM.lineRule, slotField, ho, hi,
      Matrix.one_apply, colAt] <;>
    split_ifs with hc <;> simp [hc]

/-- **[P4.h13.z17]** -/
theorem vertexColor_ne_zero (t : Term Γ) (f : Fin nf) {σ : Assign Γ} {v : Fin Γ.g.nV} {o i : Fin Γ.g.nH}
    (hk : Γ.g.kind v = .current f ∨ Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (ho : findField Γ v (.quark f) 0 = some o) (hi : findField Γ v (.antiquark f) 0 = some i)
    (h : vertexColor t σ v ≠ 0) : colAt σ o = colAt σ i := by
  by_contra hc
  exact h ((vertexColor_two t f σ hk ho hi).trans (ite_eq_right hc))

/-- **[P4.h13.z17]** Equal colours on all half-edges. -/
theorem vertexColor_line (t : Term Γ) (f : Fin nf) (_hq : ∀ h, Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f)
    {σ : Assign Γ} {a : Fin Γ.g.nH} (hσ : ∀ h, colAt σ h = colAt σ a) (v : Fin Γ.g.nV)
    (hk : Γ.g.kind v = .target ∨ Γ.g.kind v = .current f ∨ Γ.g.kind v = .ctCurrent f 1 ∨
      Γ.g.kind v = .ctQuark f 1)
    (ho : ∃ o, findField Γ v (.quark f) 0 = some o) (hi : ∃ i, findField Γ v (.antiquark f) 0 = some i) :
    vertexColor t σ v = 1 := by
  rcases hk with hk | hk
  · simp [vertexColor, hk]
  · obtain ⟨o, ho⟩ := ho
    obtain ⟨i, hi⟩ := hi
    rw [vertexColor_two t f σ hk ho hi, hσ o, hσ i]
    simp

/-- **[P4.h13.z15]** An uncut internal line routed like a cut line is an on-shell insertion. -/
theorem onShellInsertion_of_same (t : Term Γ) {u k : Fin Γ.g.nH} (hu : Canon.isCut Γ u = false)
    (hu1 : Γ.g.kind (Γ.g.vtx u) ≠ .target) (hu2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target)
    (hu3 : Γ.g.field u ≠ .eikonal) (hk : Canon.isCut Γ k = true) (hk1 : Γ.g.field k ≠ .eikonal)
    (hl : t.route.loopCoeff u = t.route.loopCoeff k) (hq : t.route.qCoeff u = t.route.qCoeff k) :
    onShellInsertion t = true := by
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.not_eq_true', bne_iff_ne, beq_iff_eq, List.all_eq_true, forall_const, Bool.or_eq_true]
  exact ⟨u, ⟨⟨⟨hu, hu1⟩, hu2⟩, hu3⟩, k, ⟨hk, hk1⟩, .inl ⟨fun j => congrFun hl j, hq⟩⟩

/-- **[P4.h13.z15]** Vertex momenta of a base term. -/
theorem vertexMom_base (kin : Kin nf) (R : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base kin R).vertexMom h L = lineMomentum R kin.q h L := by
  simp [Term.vertexMom, Term.base, MomSub.id_apply]

/-- **[P4.h13.z13]** The struck line with `ctQuark` right of the cut ([R.15a.3.c14] is the left one). -/
abbrev ctCutRightG (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![3, 4, 7, 0, 1, 6, 5, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false, false]

/-- **[P4.h13.z13]** They are the representatives [P4.h10.a.d11]. -/
theorem ctStruck_eq (f : Fin nf) :
    ctStruck f true false = ctCutLeft f ∧ ctStruck f false false = ctCutRightG f := by
  have hF : (ctStruck f true false).g.field = (ctCutLeft f).g.field := by
    funext h; fin_cases h <;> rfl
  constructor
  · exact congrArg (fun F : Fin 8 → FieldKind nf => ({
      g :=
        { nV := 4
          nH := 8
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
          kind := ![.target, .current f, .current f, .ctQuark f 1]
          pair := ![3, 4, 7, 0, 1, 6, 5, 2]
          pair_invol := by decide
          field := F }
      side := ![true, true, false, true] } : CutGraph nf)) hF
  · exact congrArg (fun F : Fin 8 → FieldKind nf => ({
      g :=
        { nV := 4
          nH := 8
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
          kind := ![.target, .current f, .current f, .ctQuark f 1]
          pair := ![3, 4, 7, 0, 1, 6, 5, 2]
          pair_invol := by decide
          field := F }
      side := ![true, true, false, false] } : CutGraph nf)) hF

/-- **[P4.h13.z16]** The residue term [GE.E27r] of the right cut-line counterterm. -/
theorem struckCt_ctCutRightG (f : Fin nf) (t : Term (ctCutRightG f))
    (hl : t.route.loopCoeff 6 = t.route.loopCoeff 2) (hq : t.route.qCoeff 6 = t.route.qCoeff 2) :
    struckCt t = some (t.withRes fun h => if h = 2 then some .cut else if h = 6 then some .prop else none) := by
  have hg : (ctCutRightG f).g.gPower = 2 := by
    simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hs : struckLines t = [(2, 6)] := by
    unfold struckLines
    rw [ite_eq_left hg]
    change ([2] : List (Fin 8)).flatMap (fun c =>
      (([2, 6] : List (Fin 8)).filter fun u => !Canon.isCut (ctCutRightG f) u &&
        t.route.qCoeff u == t.route.qCoeff c &&
        (List.finRange (ctCutRightG f).g.loops).all fun j =>
          t.route.loopCoeff u j == t.route.loopCoeff c j).map fun u => (c, u)) = _
    have h2 : Canon.isCut (ctCutRightG f) 2 = true := rfl
    have h6 : Canon.isCut (ctCutRightG f) 6 = false := rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
      List.filter_nil, h2, h6, hl, hq, beq_self_eq_true, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ite_false]
    simp
  unfold struckCt
  rw [hs]
  simp (config := {decide := true})

/-- **[P4.h13.z14]** `ctCutLeft` is a DIS graph. -/
theorem ctCutLeft_isDIS (f : Fin nf) : (ctCutLeft f).IsDIS where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig <;> exact .inl rfl
      ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
  no_eikonal := by intro v; fin_cases v <;> simp
  no_pdfOp := by intro v a; fin_cases v <;> simp
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  target_cut := by
    intro v hv s; fin_cases v <;> simp at hv
    cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
  photon_reach := by
    intro v hv; fin_cases v
    · simp at hv
    · exact ⟨1, f, rfl, .refl⟩
    · exact ⟨2, f, rfl, .refl⟩
    · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩
  no_target_leg := fun X hX => by
    obtain ⟨h, hh, ht⟩ := hX.target_line
    have hv := hX.vertex_ok _ hh
    fin_cases h <;> simp [CutGraph.LegVertexOK] at hv ht

/-- **[P4.h13.z14]** `ctCutRightG` is a DIS graph. -/
theorem ctCutRightG_isDIS (f : Fin nf) : (ctCutRightG f).IsDIS where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig <;> exact .inl rfl
      ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
  no_eikonal := by intro v; fin_cases v <;> simp
  no_pdfOp := by intro v a; fin_cases v <;> simp
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  target_cut := by
    intro v hv s; fin_cases v <;> simp at hv
    cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
  photon_reach := by
    intro v hv; fin_cases v
    · simp at hv
    · exact ⟨1, f, rfl, .refl⟩
    · exact ⟨2, f, rfl, .refl⟩
    · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩
  no_target_leg := fun X hX => by
    obtain ⟨h, hh, ht⟩ := hX.target_line
    have hv := hX.vertex_ok _ hh
    fin_cases h <;> simp [CutGraph.LegVertexOK] at hv ht

section Current

variable (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
  {ε : ℂ} (h1 : ‖ε‖ < 1)

include hQ h1

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.z11a.all]** The same for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCurrentLeft_all (sf : StructFn) (R : MomentumRouting (ctCurrentLeft f)) :
    ∃ L : FullLoop (ctCurrentLeft f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCurrentLeft f) (.quark f) ∧ cutReps (Γ := ctCurrentLeft f) = [2] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCurrentLeft f), t.route = R → onShellInsertion t = false) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos) L ε =
        partonicTreeDelta (ctCurrentLeft f) (bornWeight sf * (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2)) := by
  have hpm := fun j h => loopCoeff_pm_ctCurrentLeft f R j h
  have htree : hardShape R = .tree := hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    fun j => loopCoeff_ne_zero_of_pm R j 0 (hpm j)
  have hT : (List.finRange (ctCurrentLeft f).g.nH).filter (fun h =>
      (ctCurrentLeft f).g.kind ((ctCurrentLeft f).g.vtx h) == .target) = [0, 1] := by
    simp (config := {decide := true}) [List.finRange_succ]
  obtain ⟨L, hL, hL0⟩ := externalPoint_one R (by simp [FGraph.loops]) hpm hT rfl rfl (photonMom 1 0 1 Q)
  obtain ⟨hext, hon⟩ := insertions_of_no_uncut R fun u => by
    fin_cases u <;> simp [Canon.isCut]
  have hcut : cutReps (Γ := ctCurrentLeft f) = [2] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  refine ⟨L, hL, legs_of hT rfl rfl rfl rfl, hcut, hext, hon, htree, ?_⟩
  set t := disTerm th ct R sf Q μ 1 hQ one_pos with ht
  have hq : t.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R sf Q μ 1 hQ one_pos
  have hK : t.propMom 2 L = lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)) := by
    refine (propMom_base t.kin R 2 L).trans ?_
    rw [hq]
    refine lineMomentum_K R hL0 (funext fun j => ?_) ?_
    · have e1 := congrFun (R.cons_loop 1) j
      have p0 := congrFun (R.pair_loop 0) j
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e1 p0
      omega
    · have e1 := R.cons_q 1
      have p0 := R.pair_q 0
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e1 p0
      omega
  have hLd := lead_chain3 t ⟨0, L, 0, false⟩ 0
    (lead_target t (fun _ => rfl) _ 0 (ho := 0) rfl)
    (lead_cut t (fun _ => rfl) (fun _ => rfl) rfl 0 (ho := 2) rfl rfl rfl)
    (lead_target t (fun _ => rfl) _ 0 (ho := 4) rfl)
    (lead_ctCurrent t _ (ho := 2) (f := f) (n := 1) rfl
      (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]))
    (lead_current t _ [] (ho := 4) (f := f) rfl)
  have hc : ctCoeff t ε = ct (.ctCurrent f 1) ε := by
    simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]; rfl
  have hC : Chain.sideConj ((ctCurrentLeft f).side ((ctCurrentLeft f).g.vtx 4)) (I * (t.kin.charge f : ℂ)) *
      (1 * Chain.sideConj ((ctCurrentLeft f).side ((ctCurrentLeft f).g.vtx 2)) (I * (t.kin.charge f : ℂ))) =
      (th.charge f : ℂ) ^ 2 := by
    change star (I * (th.charge f : ℂ)) * (1 * (I * (th.charge f : ℂ))) = _
    simp
    linear_combination (-(th.charge f : ℂ) ^ 2) * I_sq
  rw [hC] at hLd
  rw [disEndpoint_line_all (sf := sf) t L hQ h1 rfl hq rfl htree
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]) (C := (th.charge f : ℂ) ^ 2) ?_, hc]
  rw [← hK]
  refine quarkDISNumerator_line t f _ 0 _ (a := 0) (b := 1) (hs := [2, 4]) ?_ ?_ rfl ?_ hLd ?_
  · simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, ht, disTerm, Term.base, disKin]
  · simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  · refine quarkContraction_line t f (by simp) (fun h => by fin_cases h <;> simp)
      (fun h => by fin_cases h <;> simp) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · refine (colorFactorD_ctCurrentLeft f t.kin R σ).trans (ite_eq_left ?_)
      simp only [hσ 1, hσ 2, hσ 3, hσ 4, hσ 5, and_self]
    · have h' := colorFactorD_ctCurrentLeft f t.kin R σ
      have hc : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧ colAt σ 2 = colAt σ 5 ∧
          colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
        by_contra hc; exact hσ (h'.trans (ite_eq_right hc))
      obtain ⟨x1, x2, x3, x4, x5⟩ := hc
      intro h; fin_cases h <;> grind

/-- **[P4.h13.z11a]** The same for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCurrentLeft (R : MomentumRouting (ctCurrentLeft f)) :
    ∃ L : FullLoop (ctCurrentLeft f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCurrentLeft f) (.quark f) ∧ cutReps (Γ := ctCurrentLeft f) = [2] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCurrentLeft f), t.route = R → onShellInsertion t = false) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε =
        partonicTreeDelta (ctCurrentLeft f) (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using endpoint_ctCurrentLeft_all th ct f μ hQ h1 .F2 R

/-- **[P4.h13.z11.all] The left current counterterm:** `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrentLeft_all (sf : StructFn) :
    disOneLoop th radialDimReg ct (.quark f) (ctCurrentLeft f) sf Q μ ε =
      partonicTreeDelta (ctCurrentLeft f) (bornWeight sf * (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2)) := by
  have hD : (ctCurrentLeft f).IsDIS := ((Set.Finite.mem_toFinset _).1 (ctCurrentLeft_mem_disGraphs f)).1
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCurrentLeft f) rfl
    (canonicalRouting_isSome _ hD.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  obtain ⟨L, hL, hlegs, hcut, hext, hon, -, hv⟩ := endpoint_ctCurrentLeft_all th ct f μ hQ h1 sf R
  exact (disOneLoop_one_all sf ct f hR hD hlegs hext hon hcut μ hQ ε hL).trans hv

/-- **[P4.h13.z11] The left current counterterm:** `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrentLeft :
    disOneLoop th radialDimReg ct (.quark f) (ctCurrentLeft f) .F2 Q μ ε =
      partonicTreeDelta (ctCurrentLeft f) (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_ctCurrentLeft_all th ct f μ hQ h1 .F2

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.z12a.all]** The same for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCurrentRight_all (sf : StructFn) (R : MomentumRouting (ctCurrentRight f)) :
    ∃ L : FullLoop (ctCurrentRight f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCurrentRight f) (.quark f) ∧ cutReps (Γ := ctCurrentRight f) = [2] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCurrentRight f), t.route = R → onShellInsertion t = false) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos) L ε =
        partonicTreeDelta (ctCurrentRight f) (bornWeight sf * (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2)) := by
  have hpm := fun j h => loopCoeff_pm_ctCurrentRight f R j h
  have htree : hardShape R = .tree := hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    fun j => loopCoeff_ne_zero_of_pm R j 0 (hpm j)
  have hT : (List.finRange (ctCurrentRight f).g.nH).filter (fun h =>
      (ctCurrentRight f).g.kind ((ctCurrentRight f).g.vtx h) == .target) = [0, 1] := by
    simp (config := {decide := true}) [List.finRange_succ]
  obtain ⟨L, hL, hL0⟩ := externalPoint_one R (by simp [FGraph.loops]) hpm hT rfl rfl (photonMom 1 0 1 Q)
  obtain ⟨hext, hon⟩ := insertions_of_no_uncut R fun u => by
    fin_cases u <;> simp [Canon.isCut]
  have hcut : cutReps (Γ := ctCurrentRight f) = [2] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  refine ⟨L, hL, legs_of hT rfl rfl rfl rfl, hcut, hext, hon, htree, ?_⟩
  set t := disTerm th ct R sf Q μ 1 hQ one_pos with ht
  have hq : t.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R sf Q μ 1 hQ one_pos
  have hK : t.propMom 2 L = lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)) := by
    refine (propMom_base t.kin R 2 L).trans ?_
    rw [hq]
    refine lineMomentum_K R hL0 (funext fun j => ?_) ?_
    · have e1 := congrFun (R.cons_loop 1) j
      have p0 := congrFun (R.pair_loop 0) j
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e1 p0
      omega
    · have e1 := R.cons_q 1
      have p0 := R.pair_q 0
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e1 p0
      omega
  have hLd := lead_chain3 t ⟨0, L, 0, false⟩ 0
    (lead_target t (fun _ => rfl) _ 0 (ho := 0) rfl)
    (lead_cut t (fun _ => rfl) (fun _ => rfl) rfl 0 (ho := 2) rfl rfl rfl)
    (lead_target t (fun _ => rfl) _ 0 (ho := 4) rfl)
    (lead_current t _ [] (ho := 2) (f := f) rfl)
    (lead_ctCurrent t _ (ho := 4) (f := f) (n := 1) rfl
      (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]))
  have hc : ctCoeff t ε = ct (.ctCurrent f 1) ε := by
    simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]; rfl
  have hC : Chain.sideConj ((ctCurrentRight f).side ((ctCurrentRight f).g.vtx 4)) (I * (t.kin.charge f : ℂ)) *
      (1 * Chain.sideConj ((ctCurrentRight f).side ((ctCurrentRight f).g.vtx 2)) (I * (t.kin.charge f : ℂ))) =
      (th.charge f : ℂ) ^ 2 := by
    change star (I * (th.charge f : ℂ)) * (1 * (I * (th.charge f : ℂ))) = _
    simp
    linear_combination (-(th.charge f : ℂ) ^ 2) * I_sq
  rw [hC] at hLd
  rw [disEndpoint_line_all (sf := sf) t L hQ h1 rfl hq rfl htree
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]) (C := (th.charge f : ℂ) ^ 2) ?_, hc]
  rw [← hK]
  refine quarkDISNumerator_line t f _ 0 _ (a := 0) (b := 1) (hs := [2, 4]) ?_ ?_ rfl ?_ hLd ?_
  · simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, ht, disTerm, Term.base, disKin]
  · simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  · refine quarkContraction_line t f (by simp) (fun h => by fin_cases h <;> simp)
      (fun h => by fin_cases h <;> simp) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · refine (colorFactorD_ctCurrentRight f t.kin R σ).trans (ite_eq_left ?_)
      simp only [hσ 1, hσ 2, hσ 3, hσ 4, hσ 5, and_self]
    · have h' := colorFactorD_ctCurrentRight f t.kin R σ
      have hc : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧ colAt σ 2 = colAt σ 5 ∧
          colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
        by_contra hc; exact hσ (h'.trans (ite_eq_right hc))
      obtain ⟨x1, x2, x3, x4, x5⟩ := hc
      intro h; fin_cases h <;> grind

/-- **[P4.h13.z12a]** The same for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCurrentRight (R : MomentumRouting (ctCurrentRight f)) :
    ∃ L : FullLoop (ctCurrentRight f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCurrentRight f) (.quark f) ∧ cutReps (Γ := ctCurrentRight f) = [2] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCurrentRight f), t.route = R → onShellInsertion t = false) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε =
        partonicTreeDelta (ctCurrentRight f) (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using endpoint_ctCurrentRight_all th ct f μ hQ h1 .F2 R

/-- **[P4.h13.z12.all] The right current counterterm:** `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrentRight_all (sf : StructFn) :
    disOneLoop th radialDimReg ct (.quark f) (ctCurrentRight f) sf Q μ ε =
      partonicTreeDelta (ctCurrentRight f) (bornWeight sf * (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2)) := by
  have hD : (ctCurrentRight f).IsDIS := ((Set.Finite.mem_toFinset _).1 (ctCurrentRight_mem_disGraphs f)).1
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCurrentRight f) rfl
    (canonicalRouting_isSome _ hD.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  obtain ⟨L, hL, hlegs, hcut, hext, hon, -, hv⟩ := endpoint_ctCurrentRight_all th ct f μ hQ h1 sf R
  exact (disOneLoop_one_all sf ct f hR hD hlegs hext hon hcut μ hQ ε hL).trans hv

/-- **[P4.h13.z12] The right current counterterm:** `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrentRight :
    disOneLoop th radialDimReg ct (.quark f) (ctCurrentRight f) .F2 Q μ ε =
      partonicTreeDelta (ctCurrentRight f) (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_ctCurrentRight_all th ct f μ hQ h1 .F2

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.z18a.all]** The endpoint value of the residue term for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCutLeft_all (sf : StructFn) (R : MomentumRouting (ctCutLeft f)) :
    ∃ L : FullLoop (ctCutLeft f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCutLeft f) (.quark f) ∧ cutReps (Γ := ctCutLeft f) = [6] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCutLeft f), t.route = R → onShellInsertion t = true) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg ((disTerm th ct R sf Q μ 1 hQ one_pos).withRes (ctCutLeftRes f)) L ε =
        partonicTreeDelta (ctCutLeft f) (bornWeight sf * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2)) := by
  have eqs : ∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j ∧ R.loopCoeff 3 j = -R.loopCoeff 0 j ∧
      R.loopCoeff 2 j = R.loopCoeff 0 j ∧ R.loopCoeff 7 j = -R.loopCoeff 0 j ∧
      R.loopCoeff 6 j = R.loopCoeff 0 j ∧ R.loopCoeff 5 j = -R.loopCoeff 0 j ∧
      R.loopCoeff 4 j = R.loopCoeff 0 j := by
    intro j
    have e0 := congrFun (R.cons_loop 0) j
    have e1 := congrFun (R.cons_loop 1) j
    have e2 := congrFun (R.cons_loop 2) j
    have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    have p2 := congrFun (R.pair_loop 2) j
    have p5 := congrFun (R.pair_loop 5) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e0 e1 e2 e3 p0 p2 p5
    omega
  have qeqs : R.qCoeff 1 = -R.qCoeff 0 ∧ R.qCoeff 2 = R.qCoeff 0 + 1 ∧ R.qCoeff 6 = R.qCoeff 0 + 1 ∧
      R.qCoeff 7 = -(R.qCoeff 0 + 1) ∧ R.qCoeff 5 = -(R.qCoeff 0 + 1) := by
    have e0 := R.cons_q 0
    have e1 := R.cons_q 1
    have e3 := R.cons_q 3
    have p0 := R.pair_q 0
    have p2 := R.pair_q 2
    have p5 := R.pair_q 5
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e0 e1 e3 p0 p2 p5
    omega
  have hpm : ∀ j h, R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
    intro j h
    obtain ⟨x1, x3, x2, x7, x6, x5, x4⟩ := eqs j
    fin_cases h
    exacts [.inl rfl, .inr x1, .inl x2, .inr x3, .inl x4, .inr x5, .inl x6, .inr x7]
  have hl62 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun j => by
    obtain ⟨-, -, x2, -, x6, -, -⟩ := eqs j; rw [x2, x6]
  have hq62 : R.qCoeff 6 = R.qCoeff 2 := by omega
  have htree : hardShape R = .tree := hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    fun j => loopCoeff_ne_zero_of_pm R j 0 (hpm j)
  have hT : (List.finRange (ctCutLeft f).g.nH).filter (fun h =>
      (ctCutLeft f).g.kind ((ctCutLeft f).g.vtx h) == .target) = [0, 1] := by
    simp (config := {decide := true}) [List.finRange_succ]
  obtain ⟨L, hL, hL0⟩ := externalPoint_one R (by simp [FGraph.loops]) hpm hT rfl rfl (photonMom 1 0 1 Q)
  have hext : externalInsertion R = false := by
    have hj0 : ∃ j : Fin (ctCutLeft f).g.loops, R.loopCoeff 0 j ≠ 0 :=
      ⟨⟨0, by simp [FGraph.loops]⟩, loopCoeff_ne_zero_of_pm R _ 0 (hpm _)⟩
    obtain ⟨j, hj⟩ := hj0
    obtain ⟨x1, x3, x2, x7, x6, x5, x4⟩ := eqs j
    obtain ⟨q1, q2, q6, q7, q5⟩ := qeqs
    have p0 := R.pair_q 0
    have p1 := R.pair_q 1
    simp at p0 p1
    rw [Bool.eq_false_iff]
    intro H
    simp only [externalInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, beq_iff_eq, List.all_eq_true, forall_const,
      Bool.or_eq_true] at H
    obtain ⟨u, ⟨⟨⟨⟨u1, u2⟩, u3⟩, -⟩, k, ⟨kT, -⟩, hsame⟩⟩ := H
    have hsame' : (R.qCoeff u = R.qCoeff k ∧ R.loopCoeff u j = R.loopCoeff k j) ∨
        (R.qCoeff u = -R.qCoeff k ∧ R.loopCoeff u j = -R.loopCoeff k j) := by
      rcases hsame with ⟨x, y⟩ | ⟨x, y⟩
      · exact .inl ⟨x, y j⟩
      · exact .inr ⟨x.trans (R.pair_q k), (y j).trans (congrFun (R.pair_loop k) j)⟩
    clear hsame
    fin_cases u <;> simp [Canon.isCut] at u1 u2 u3 <;> fin_cases k <;> simp at kT hsame' <;> omega
  have hon : ∀ t : Term (ctCutLeft f), t.route = R → onShellInsertion t = true := by
    rintro t rfl
    exact onShellInsertion_of_same t (u := 2) (k := 6) rfl (by simp) (by simp) (by simp) rfl (by simp)
      hl62.symm hq62.symm
  have hcut : cutReps (Γ := ctCutLeft f) = [6] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  refine ⟨L, hL, legs_of hT rfl rfl rfl rfl, hcut, hext, hon, htree, ?_⟩
  set t0 := disTerm th ct R sf Q μ 1 hQ one_pos with ht0
  have hq : t0.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R sf Q μ 1 hQ one_pos
  have hK : t0.vertexMom 6 L = lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)) := by
    refine (vertexMom_base t0.kin R 6 L).trans ?_
    rw [hq]
    exact lineMomentum_K R hL0 (funext fun j => (eqs j).2.2.2.2.1) qeqs.2.2.1
  set r : Fin (ctCutLeft f).g.nH → Option (LineRes (ctCutLeft f)) := ctCutLeftRes f with hr
  have hLd := lead_chain4 (t0.withRes r) ⟨0, L, 0, false⟩ 0
    (lead_target (t0.withRes r) (fun _ => rfl) _ 0 (ho := 0) rfl)
    (lead_resProp (t0.withRes r) (fun _ => rfl) _ 0 (ho := 2) rfl rfl rfl)
    (lead_resCut (t0.withRes r) (fun _ => rfl) _ 0 (ho := 6) rfl rfl rfl rfl)
    (lead_target (t0.withRes r) (fun _ => rfl) _ 0 (ho := 4) rfl)
    (lead_current (t0.withRes r) _ [] (ho := 2) (f := f) rfl)
    (lead_ctQuark (t0.withRes r) (H := ⟨0, L, 0, false⟩) rfl (ho := 6) (f := f) (n := 1) rfl
      (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]))
    (lead_current (t0.withRes r) _ [] (ho := 4) (f := f) rfl)
  have hc : ctCoeff (t0.withRes r) ε = ct (.ctQuark f 1) ε := by
    simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]; rfl
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -(th.charge f : ℂ) ^ 2 := ⟨_, rfl⟩
  replace hLd : Lead (chainLineD (t0.withRes r) ⟨0, L, 0, false⟩ 0 .metric [0, 2, 6, 4] []) C
      [.idx (ctCutLeft f).g.nH, .vec (cvec (t0.vertexMom 6 L)), .idx (ctCutLeft f).g.nH] := by
    convert hLd using 1
    swap
    · rfl
    rw [hC]
    change _ = star (I * (th.charge f : ℂ)) * (1 * (I * (I * (I * (th.charge f : ℂ)))))
    simp
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 4 = 1 from I_pow_four]
    try ring
  rw [← hC, disEndpoint_line_all (sf := sf) (t0.withRes r) L hQ h1 rfl hq rfl htree
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]) (C := C) ?_, hc]
  rw [← hK]
  refine quarkDISNumerator_line (t0.withRes r) f _ 0 _ (a := 0) (b := 1) (hs := [2, 6, 4]) ?_ ?_ rfl ?_ hLd ?_
  · simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, ht0, disTerm, Term.base, disKin, Term.withRes]
  · simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  · refine quarkContraction_line (t0.withRes r) f (by simp) (fun h => by fin_cases h <;> simp)
      (fun h => by fin_cases h <;> simp) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rw [colorFactorD_eq_vertexLine]
      refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun v _ => ?_)
        (Finset.prod_eq_one fun h _ => ?_)).trans (one_mul 1)
      · exact vertexColor_line (t0.withRes r) f (fun h => by fin_cases h <;> simp) hσ v
          (by fin_cases v <;> simp) (by fin_cases v <;> simp (config := {decide := true}) [findField, hList,
            List.finRange_succ]) (by fin_cases v <;> simp (config := {decide := true}) [findField, hList,
            List.finRange_succ])
      · rw [lineColor_quark (f := f) σ (by fin_cases h <;> simp)]
        exact ite_eq_left ((hσ h).trans (hσ _).symm)
    · rw [colorFactorD_eq_vertexLine] at hσ
      have hV := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hσ)
      have hLn := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hσ)
      have ln : ∀ h : Fin 8, h < (ctCutLeft f).g.pair h → colAt σ h = colAt σ ((ctCutLeft f).g.pair h) := by
        intro h hlt
        by_contra hc
        exact hLn h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          ((lineColor_quark (f := f) σ (by fin_cases h <;> simp)).trans (ite_eq_right hc))
      have x0 := ln 0 (by simp [Fin.lt_def])
      have x1 := ln 1 (by simp [Fin.lt_def])
      have x2 := ln 2 (by simp [Fin.lt_def])
      have x5 := ln 5 (by simp [Fin.lt_def])
      have y1 := vertexColor_ne_zero (t0.withRes r) f (v := 1) (o := 2) (i := 3) (by simp)
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ])
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) (hV 1 (Finset.mem_univ _))
      have y2 := vertexColor_ne_zero (t0.withRes r) f (v := 2) (o := 4) (i := 5) (by simp)
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ])
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) (hV 2 (Finset.mem_univ _))
      have y3 := vertexColor_ne_zero (t0.withRes r) f (v := 3) (o := 6) (i := 7) (by simp)
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ])
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) (hV 3 (Finset.mem_univ _))
      simp at x0 x1 x2 x5
      intro h; fin_cases h <;> grind

/-- **[P4.h13.z18a]** The endpoint value of the residue term for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCutLeft (R : MomentumRouting (ctCutLeft f)) :
    ∃ L : FullLoop (ctCutLeft f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCutLeft f) (.quark f) ∧ cutReps (Γ := ctCutLeft f) = [6] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCutLeft f), t.route = R → onShellInsertion t = true) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg ((disTerm th ct R .F2 Q μ 1 hQ one_pos).withRes (ctCutLeftRes f)) L ε =
        partonicTreeDelta (ctCutLeft f) (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using endpoint_ctCutLeft_all th ct f μ hQ h1 .F2 R

/-- **[P4.h13.z18.all] The cut-line `ctQuark` left of the cut:** `−½ ct(ctQuark f 1) ×` Born. -/
theorem disOneLoop_ctCutLeft_all (sf : StructFn) (hG : th.gaugeParam = 1) :
    disOneLoop th radialDimReg ct (.quark f) (ctCutLeft f) sf Q μ ε =
      partonicTreeDelta (ctCutLeft f) (1 / 2 * (bornWeight sf * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2))) := by
  have hD := ctCutLeft_isDIS f
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCutLeft f) rfl
    (canonicalRouting_isSome _ hD.wf (Nat.zero_lt_succ 3) (by simp [qSource, Fin.sum_univ_succ]))
  obtain ⟨L, hL, hlegs, hcut, hext, hon, -, hv⟩ := endpoint_ctCutLeft_all th ct f μ hQ h1 sf R
  exact disOneLoop_cutCt_all sf ct f hR hD hlegs hext hon hG hcut μ hQ ε hL (struckCt_ctCutLeft f _) hv

/-- **[P4.h13.z18] The cut-line `ctQuark` left of the cut:** `−½ ct(ctQuark f 1) ×` Born. -/
theorem disOneLoop_ctCutLeft (hG : th.gaugeParam = 1) :
    disOneLoop th radialDimReg ct (.quark f) (ctCutLeft f) .F2 Q μ ε =
      partonicTreeDelta (ctCutLeft f) (1 / 2 * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2)) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_ctCutLeft_all th ct f μ hQ h1 .F2 hG

omit hQ h1 in
/-- **[P4.h13.z16a]** The two lines at the right cut-line counterterm have the same routing. -/
theorem coeff_two_six_ctCutRightG (R : MomentumRouting (ctCutRightG f)) :
    R.loopCoeff 6 = R.loopCoeff 2 ∧ R.qCoeff 6 = R.qCoeff 2 := by
  refine ⟨?_, ?_⟩
  · funext j
    have e3 := congrFun (R.cons_loop 3) j
    have p2 := congrFun (R.pair_loop 2) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 p2
    omega
  · have e3 := R.cons_q 3
    have p2 := R.pair_q 2
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e3 p2
    omega

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.z19a.all]** The endpoint value of the residue term for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCutRight_all (sf : StructFn) (R : MomentumRouting (ctCutRightG f)) :
    ∃ L : FullLoop (ctCutRightG f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCutRightG f) (.quark f) ∧ cutReps (Γ := ctCutRightG f) = [2] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCutRightG f), t.route = R → onShellInsertion t = true) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg ((disTerm th ct R sf Q μ 1 hQ one_pos).withRes (fun h => if h = 2 then some .cut else if h = 6 then some .prop else none)) L ε =
        partonicTreeDelta (ctCutRightG f) (bornWeight sf * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2)) := by
  have eqs : ∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j ∧ R.loopCoeff 3 j = -R.loopCoeff 0 j ∧
      R.loopCoeff 2 j = R.loopCoeff 0 j ∧ R.loopCoeff 7 j = -R.loopCoeff 0 j ∧
      R.loopCoeff 6 j = R.loopCoeff 0 j ∧ R.loopCoeff 5 j = -R.loopCoeff 0 j ∧
      R.loopCoeff 4 j = R.loopCoeff 0 j := by
    intro j
    have e0 := congrFun (R.cons_loop 0) j
    have e1 := congrFun (R.cons_loop 1) j
    have e2 := congrFun (R.cons_loop 2) j
    have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    have p2 := congrFun (R.pair_loop 2) j
    have p5 := congrFun (R.pair_loop 5) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e0 e1 e2 e3 p0 p2 p5
    omega
  have qeqs : R.qCoeff 1 = -R.qCoeff 0 ∧ R.qCoeff 2 = R.qCoeff 0 + 1 ∧ R.qCoeff 6 = R.qCoeff 0 + 1 ∧
      R.qCoeff 7 = -(R.qCoeff 0 + 1) ∧ R.qCoeff 5 = -(R.qCoeff 0 + 1) := by
    have e0 := R.cons_q 0
    have e1 := R.cons_q 1
    have e3 := R.cons_q 3
    have p0 := R.pair_q 0
    have p2 := R.pair_q 2
    have p5 := R.pair_q 5
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e0 e1 e3 p0 p2 p5
    omega
  have hpm : ∀ j h, R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
    intro j h
    obtain ⟨x1, x3, x2, x7, x6, x5, x4⟩ := eqs j
    fin_cases h
    exacts [.inl rfl, .inr x1, .inl x2, .inr x3, .inl x4, .inr x5, .inl x6, .inr x7]
  have hl62 : R.loopCoeff 6 = R.loopCoeff 2 := funext fun j => by
    obtain ⟨-, -, x2, -, x6, -, -⟩ := eqs j; rw [x2, x6]
  have hq62 : R.qCoeff 6 = R.qCoeff 2 := by omega
  have htree : hardShape R = .tree := hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    fun j => loopCoeff_ne_zero_of_pm R j 0 (hpm j)
  have hT : (List.finRange (ctCutRightG f).g.nH).filter (fun h =>
      (ctCutRightG f).g.kind ((ctCutRightG f).g.vtx h) == .target) = [0, 1] := by
    simp (config := {decide := true}) [List.finRange_succ]
  obtain ⟨L, hL, hL0⟩ := externalPoint_one R (by simp [FGraph.loops]) hpm hT rfl rfl (photonMom 1 0 1 Q)
  have hext : externalInsertion R = false := by
    have hj0 : ∃ j : Fin (ctCutRightG f).g.loops, R.loopCoeff 0 j ≠ 0 :=
      ⟨⟨0, by simp [FGraph.loops]⟩, loopCoeff_ne_zero_of_pm R _ 0 (hpm _)⟩
    obtain ⟨j, hj⟩ := hj0
    obtain ⟨x1, x3, x2, x7, x6, x5, x4⟩ := eqs j
    obtain ⟨q1, q2, q6, q7, q5⟩ := qeqs
    have p0 := R.pair_q 0
    have p1 := R.pair_q 1
    simp at p0 p1
    rw [Bool.eq_false_iff]
    intro H
    simp only [externalInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, beq_iff_eq, List.all_eq_true, forall_const,
      Bool.or_eq_true] at H
    obtain ⟨u, ⟨⟨⟨⟨u1, u2⟩, u3⟩, -⟩, k, ⟨kT, -⟩, hsame⟩⟩ := H
    have hsame' : (R.qCoeff u = R.qCoeff k ∧ R.loopCoeff u j = R.loopCoeff k j) ∨
        (R.qCoeff u = -R.qCoeff k ∧ R.loopCoeff u j = -R.loopCoeff k j) := by
      rcases hsame with ⟨x, y⟩ | ⟨x, y⟩
      · exact .inl ⟨x, y j⟩
      · exact .inr ⟨x.trans (R.pair_q k), (y j).trans (congrFun (R.pair_loop k) j)⟩
    clear hsame
    fin_cases u <;> simp [Canon.isCut] at u1 u2 u3 <;> fin_cases k <;> simp at kT hsame' <;> omega
  have hon : ∀ t : Term (ctCutRightG f), t.route = R → onShellInsertion t = true := by
    rintro t rfl
    exact onShellInsertion_of_same t (u := 6) (k := 2) rfl (by simp) (by simp) (by simp) rfl (by simp)
      hl62 hq62
  have hcut : cutReps (Γ := ctCutRightG f) = [2] := by
    simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  refine ⟨L, hL, legs_of hT rfl rfl rfl rfl, hcut, hext, hon, htree, ?_⟩
  set t0 := disTerm th ct R sf Q μ 1 hQ one_pos with ht0
  have hq : t0.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R sf Q μ 1 hQ one_pos
  have hK : t0.vertexMom 6 L = lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)) := by
    refine (vertexMom_base t0.kin R 6 L).trans ?_
    rw [hq]
    exact lineMomentum_K R hL0 (funext fun j => (eqs j).2.2.2.2.1) qeqs.2.2.1
  set r : Fin (ctCutRightG f).g.nH → Option (LineRes (ctCutRightG f)) := fun h => if h = 2 then some .cut else if h = 6 then some .prop else none with hr
  have hLd := lead_chain4 (t0.withRes r) ⟨0, L, 0, false⟩ 0
    (lead_target (t0.withRes r) (fun _ => rfl) _ 0 (ho := 0) rfl)
    (lead_resCut (t0.withRes r) (fun _ => rfl) _ 0 (ho := 2) rfl rfl rfl rfl)
    (lead_resProp (t0.withRes r) (fun _ => rfl) _ 0 (ho := 6) rfl rfl rfl)
    (lead_target (t0.withRes r) (fun _ => rfl) _ 0 (ho := 4) rfl)
    (lead_current (t0.withRes r) _ [] (ho := 2) (f := f) rfl)
    (lead_ctQuark (t0.withRes r) (H := ⟨0, L, 0, false⟩) rfl (ho := 6) (f := f) (n := 1) rfl
      (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]))
    (lead_current (t0.withRes r) _ [] (ho := 4) (f := f) rfl)
  have hc : ctCoeff (t0.withRes r) ε = ct (.ctQuark f 1) ε := by
    simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]; rfl
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -(th.charge f : ℂ) ^ 2 := ⟨_, rfl⟩
  replace hLd : Lead (chainLineD (t0.withRes r) ⟨0, L, 0, false⟩ 0 .metric [0, 2, 6, 4] []) C
      [.idx (ctCutRightG f).g.nH, .vec (cvec (t0.vertexMom 6 L)), .idx (ctCutRightG f).g.nH] := by
    convert hLd using 1
    swap
    · rfl
    rw [hC]
    change _ = star (I * (th.charge f : ℂ)) * (star I * (star I * (1 * (I * (th.charge f : ℂ)))))
    simp
    ring_nf
    simp only [I_sq, show (I : ℂ) ^ 4 = 1 from I_pow_four]
    try ring
  rw [← hC, disEndpoint_line_all (sf := sf) (t0.withRes r) L hQ h1 rfl hq rfl htree
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]) (C := C) ?_, hc]
  rw [← hK]
  refine quarkDISNumerator_line (t0.withRes r) f _ 0 _ (a := 0) (b := 1) (hs := [2, 6, 4]) ?_ ?_ rfl ?_ hLd ?_
  · simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, ht0, disTerm, Term.base, disKin, Term.withRes]
  · simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  · refine quarkContraction_line (t0.withRes r) f (by simp) (fun h => by fin_cases h <;> simp)
      (fun h => by fin_cases h <;> simp) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rw [colorFactorD_eq_vertexLine]
      refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun v _ => ?_)
        (Finset.prod_eq_one fun h _ => ?_)).trans (one_mul 1)
      · exact vertexColor_line (t0.withRes r) f (fun h => by fin_cases h <;> simp) hσ v
          (by fin_cases v <;> simp) (by fin_cases v <;> simp (config := {decide := true}) [findField, hList,
            List.finRange_succ]) (by fin_cases v <;> simp (config := {decide := true}) [findField, hList,
            List.finRange_succ])
      · rw [lineColor_quark (f := f) σ (by fin_cases h <;> simp)]
        exact ite_eq_left ((hσ h).trans (hσ _).symm)
    · rw [colorFactorD_eq_vertexLine] at hσ
      have hV := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hσ)
      have hLn := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hσ)
      have ln : ∀ h : Fin 8, h < (ctCutRightG f).g.pair h → colAt σ h = colAt σ ((ctCutRightG f).g.pair h) := by
        intro h hlt
        by_contra hc
        exact hLn h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          ((lineColor_quark (f := f) σ (by fin_cases h <;> simp)).trans (ite_eq_right hc))
      have x0 := ln 0 (by simp [Fin.lt_def])
      have x1 := ln 1 (by simp [Fin.lt_def])
      have x2 := ln 2 (by simp [Fin.lt_def])
      have x5 := ln 5 (by simp [Fin.lt_def])
      have y1 := vertexColor_ne_zero (t0.withRes r) f (v := 1) (o := 2) (i := 3) (by simp)
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ])
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) (hV 1 (Finset.mem_univ _))
      have y2 := vertexColor_ne_zero (t0.withRes r) f (v := 2) (o := 4) (i := 5) (by simp)
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ])
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) (hV 2 (Finset.mem_univ _))
      have y3 := vertexColor_ne_zero (t0.withRes r) f (v := 3) (o := 6) (i := 7) (by simp)
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ])
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) (hV 3 (Finset.mem_univ _))
      simp at x0 x1 x2 x5
      intro h; fin_cases h <;> grind

/-- **[P4.h13.z19a]** The endpoint value of the residue term for every routing, before the case distinction of [G.37.E33]. -/
theorem endpoint_ctCutRight (R : MomentumRouting (ctCutRightG f)) :
    ∃ L : FullLoop (ctCutRightG f), PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (0, 1, L) ∧
      partonicTreeLegs (ctCutRightG f) (.quark f) ∧ cutReps (Γ := ctCutRightG f) = [2] ∧ externalInsertion R = false ∧
      (∀ t : Term (ctCutRightG f), t.route = R → onShellInsertion t = true) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg ((disTerm th ct R .F2 Q μ 1 hQ one_pos).withRes (fun h => if h = 2 then some .cut else if h = 6 then some .prop else none)) L ε =
        partonicTreeDelta (ctCutRightG f) (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using endpoint_ctCutRight_all th ct f μ hQ h1 .F2 R

/-- **[P4.h13.z19.all] The cut-line `ctQuark` right of the cut:** `−½ ct(ctQuark f 1) ×` Born. -/
theorem disOneLoop_ctCutRight_all (sf : StructFn) (hG : th.gaugeParam = 1) :
    disOneLoop th radialDimReg ct (.quark f) (ctCutRightG f) sf Q μ ε =
      partonicTreeDelta (ctCutRightG f) (1 / 2 * (bornWeight sf * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2))) := by
  have hD := ctCutRightG_isDIS f
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCutRightG f) rfl
    (canonicalRouting_isSome _ hD.wf (Nat.zero_lt_succ 3) (by simp [qSource, Fin.sum_univ_succ]))
  obtain ⟨L, hL, hlegs, hcut, hext, hon, -, hv⟩ := endpoint_ctCutRight_all th ct f μ hQ h1 sf R
  have hsc : struckCt (disTerm th ct R sf Q μ 1 hQ one_pos) = some ((disTerm th ct R sf Q μ 1 hQ one_pos).withRes
      (fun h => if h = 2 then some .cut else if h = 6 then some .prop else none)) := by
    obtain ⟨e1, e2⟩ := coeff_two_six_ctCutRightG th f R
    exact struckCt_ctCutRightG f _ e1 e2
  exact disOneLoop_cutCt_all sf ct f hR hD hlegs hext hon hG hcut μ hQ ε hL hsc hv

/-- **[P4.h13.z19] The cut-line `ctQuark` right of the cut:** `−½ ct(ctQuark f 1) ×` Born. -/
theorem disOneLoop_ctCutRight (hG : th.gaugeParam = 1) :
    disOneLoop th radialDimReg ct (.quark f) (ctCutRightG f) .F2 Q μ ε =
      partonicTreeDelta (ctCutRightG f) (1 / 2 * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2)) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_ctCutRight_all th ct f μ hQ h1 .F2 hG

end Current

end DISFact.HardKernelReal
