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
    mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    trace_left_zero, mul_smul_comm, Matrix.trace_smul, trace2, g_cvec]
  simp only [smul_eq_mul, pow_zero, mul_one, mul_zero, add_zero]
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
  rw [hnum, hQt, hq, hi, photonSplit_F2 one_pos hQ h1, hd, hgp, hct]
  simp only [oneParticleCut, partonicTreeDelta, CoeffFn.mk.injEq, and_self, and_true]
  rw [show FR.couplingFactor t.kin.μ ε (2 - 2 * 1) = 1 by simp [FR.couplingFactor]]
  generalize ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) = F at hF ⊢
  have h22 : (2 - 2 * ε : ℂ) ≠ 0 := by
    rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  rw [show (4 - 2 * ε - 2 : ℂ) = 2 - 2 * ε by ring]
  push_cast
  field_simp
  try ring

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

/-- **[P4.h13.z9]** The one-particle branch of [G.37.E33]. -/
theorem disOneLoop_one {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) {e a b : Fin Γ.g.nH}
    (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {L : FullLoop Γ}
    (hL : PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L)) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε := by
  classical
  have hcond : ¬ ((externalInsertion R || onShellInsertion (disTerm th ct R .F2 Q μ 1 hQ one_pos)) =
      true) := by
    rw [hext, hon _ rfl]; decide
  unfold disOneLoop
  rw [dite_eq_left hQ, ite_eq_left ⟨hD, hlegs⟩]
  simp only [hR]
  rw [ite_eq_right hcond]
  simp only [hcut, disTerm_q, hL]

/-- **[P4.h13.z9]** The cut-line branch [G.37.E32r] of [G.37.E33]. -/
theorem disOneLoop_cutCt {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hD : Γ.IsDIS)
    (hlegs : partonicTreeLegs Γ (.quark f)) (hext : externalInsertion R = false)
    (hon : ∀ t : Term Γ, t.route = R → onShellInsertion t = true) (hG : th.gaugeParam = 1)
    {e a b : Fin Γ.g.nH} (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) (ε : ℂ)
    {L : FullLoop Γ} (hL : PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L)) {t' : Term Γ}
    (hs : struckCt (disTerm th ct R .F2 Q μ 1 hQ one_pos) = some t') {c : ℂ}
    (hv : disEndpoint radialDimReg t' L ε = partonicTreeDelta Γ c) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = partonicTreeDelta Γ (1 / 2 * c) := by
  classical
  have hcond : (externalInsertion R || onShellInsertion (disTerm th ct R .F2 Q μ 1 hQ one_pos)) =
      true := by
    rw [hext, hon _ rfl]; decide
  have hg : ¬ ((externalInsertion R ||
      decide ((disTerm th ct R .F2 Q μ 1 hQ one_pos).kin.gaugeParam ≠ 1)) = true) := by
    have : (disTerm th ct R .F2 Q μ 1 hQ one_pos).kin.gaugeParam = 1 := hG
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

/-- **[P4.h13.z10]** The line after the photon carries `K = p + q`. -/
theorem lineMomentum_K (R : MomentumRouting Γ) {q : LC} {L : FullLoop Γ} {h a : Fin Γ.g.nH}
    (h0 : lineMomentum R q a L = momentum 1) (hl : R.loopCoeff h = R.loopCoeff a)
    (hq : R.qCoeff h = R.qCoeff a + 1) :
    lineMomentum R q h L = lcAdd (momentum 1) (lcZsmul 1 q) := by
  rw [lineMomentum_shift R q L 1 hl hq, h0]

section Current

variable (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
  {ε : ℂ} (h1 : ‖ε‖ < 1)

include hQ h1

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.z11] The left current counterterm:** `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrentLeft :
    disOneLoop th radialDimReg ct (.quark f) (ctCurrentLeft f) .F2 Q μ ε =
      partonicTreeDelta (ctCurrentLeft f) (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2) := by
  have hD : (ctCurrentLeft f).IsDIS := ((Set.Finite.mem_toFinset _).1 (ctCurrentLeft_mem_disGraphs f)).1
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCurrentLeft f) rfl
    (canonicalRouting_isSome _ hD.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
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
  rw [disOneLoop_one ct f hR hD (legs_of hT rfl rfl rfl rfl) hext hon hcut μ hQ ε hL]
  set t := disTerm th ct R .F2 Q μ 1 hQ one_pos with ht
  have hq : t.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R .F2 Q μ 1 hQ one_pos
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
  rw [disEndpoint_line t L hQ h1 rfl hq rfl htree
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]) (C := (th.charge f : ℂ) ^ 2) ?_, hc]
  rw [← hK]
  refine quarkDISNumerator_line t f _ 0 _ (a := 0) (b := 1) (hs := [2, 4]) ?_ ?_ rfl ?_ hLd ?_
  · simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, ht, disTerm, Term.base, disKin]
  · simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [closedFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  · refine quarkContraction_line t f (by decide) (fun h => by fin_cases h <;> simp)
      (fun h => by fin_cases h <;> simp) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · refine (colorFactorD_ctCurrentLeft f t.kin R σ).trans (ite_eq_left ?_)
      simp only [hσ 1, hσ 2, hσ 3, hσ 4, hσ 5, and_self]
    · have h' := colorFactorD_ctCurrentLeft f t.kin R σ
      have hc : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧ colAt σ 2 = colAt σ 5 ∧
          colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
        by_contra hc; exact hσ (h'.trans (ite_eq_right hc))
      obtain ⟨x1, x2, x3, x4, x5⟩ := hc
      intro h; fin_cases h <;> grind

end Current

end DISFact.HardKernelReal
