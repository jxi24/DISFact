import DISFact.Assembly.RouteChange

/-!
# [R.15a.3.p2.v72]–[R.15a.3.p2.v74] Term transport along a signed loop relabelling

Within one shell centre two routings differ by a `LoopFlip` [R.15a.3.p2.v70]. A term [GE.12] on the
first routing is carried to one on the second (`LoopFlip.term`), with the same line and vertex momenta
after the loop change, and the transport commutes with the approximator [RG.11.d8]. So the four terms
`b`, `T₁ b`, `T₀ b`, `T₀ T₁ b` of the vertex skeletons are treated at once, for any graph.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

namespace LoopFlip

variable {R R' : MomentumRouting Γ} (L : LoopFlip R R')

/-- **[R.15a.3.p2.v72] Term transport:** routing `R'`, substitutions [R.15a.3.p2.v71b], loop labels
mapped by `e`; every other field is unchanged. -/
def term (t : Term Γ) : Term Γ :=
  { t with
    route := R'
    vsub := fun v => L.sub (t.vsub v)
    lsub := fun h => L.sub (t.lsub h)
    uvSub := t.uvSub.map fun u => ⟨L.e u.loop, u.kind⟩
    hardPlus := t.hardPlus.map L.e }

/-- **[R.15a.3.p2.v72a] Propagator momenta** [GE.12c] of the transported term. -/
theorem propMom_term {t : Term Γ} (ht : t.route = R) (h : Fin Γ.g.nH) (ℓ : FullLoop Γ) :
    (L.term t).propMom h ℓ = t.propMom h (L.mom ℓ) := by
  subst ht
  exact (L.lineMomentum_eq _ _ _).trans (congrArg _ (L.mom_sub_apply _ _))

/-- **[R.15a.3.p2.v72b] Vertex momenta** [GE.12b] of the transported term. -/
theorem vertexMom_term {t : Term Γ} (ht : t.route = R) (h : Fin Γ.g.nH) (ℓ : FullLoop Γ) :
    (L.term t).vertexMom h ℓ = t.vertexMom h (L.mom ℓ) := by
  subst ht
  exact (L.lineMomentum_eq _ _ _).trans (congrArg _ (L.mom_sub_apply _ _))

/-- **[R.15a.3.p2.v72c]** The signs are not `0`. -/
theorem s_ne_zero (j : Fin Γ.g.loops) : L.s j ≠ 0 := fun h => by
  have := L.sq j
  simp [h] at this

/-- **[R.15a.3.p2.v72d]** The inflow loops [RG.11.d3] correspond. -/
theorem mem_inflowLoops (A : Finset (Fin Γ.g.nV)) (j : Fin Γ.g.loops) :
    L.e j ∈ inflowLoops R' A ↔ j ∈ inflowLoops R A := by
  simp [inflowLoops, L.loop, L.s_ne_zero]

/-- **[R.15a.3.p2.v72e]** The hard-part substitution [RG.11.d4] corresponds: no shear between the
loops, so the collinear projection of the inflow loops commutes with the loop change. -/
theorem sub_hardSub (A : Finset (Fin Γ.g.nV)) : L.sub (hardSub R A) = hardSub R' A := by
  funext j' k'
  obtain ⟨j, rfl⟩ := L.e.surjective j'
  obtain ⟨k, rfl⟩ := L.e.surjective k'
  by_cases h : j = k
  · subst h
    have hs := L.sq_real j
    by_cases hj : j ∈ inflowLoops R A
    · have hj' := (L.mem_inflowLoops A j).2 hj
      simp [sub, hardSub, hj, hj', CompScale.collinear, hs]
    · have hj' := mt (L.mem_inflowLoops A j).1 hj
      simp [sub, hardSub, hj, hj', hs]
  · simp [sub, hardSub, h]

/-- **[R.15a.3.p2.v72f]** The transport of substitutions is compatible with composition. -/
theorem sub_comp (σ τ : MomSub Γ) : L.sub (σ.comp τ) = (L.sub σ).comp (L.sub τ) := by
  funext j k
  simp only [sub, MomSub.comp]
  congr 1
  all_goals
    refine Eq.trans ?_ (Equiv.sum_comp L.e _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm := L.sq_real m
    simp only [Equiv.symm_apply_apply]
    push_cast
  · linear_combination -(L.s (L.e.symm j) * L.s (L.e.symm k) * (σ (L.e.symm j) m).plus *
      (τ m (L.e.symm k)).plus : ℝ) * hm
  · linear_combination -(L.s (L.e.symm j) * L.s (L.e.symm k) * (σ (L.e.symm j) m).minus *
      (τ m (L.e.symm k)).minus : ℝ) * hm
  · linear_combination -(L.s (L.e.symm j) * L.s (L.e.symm k) * (σ (L.e.symm j) m).perp *
      (τ m (L.e.symm k)).perp : ℝ) * hm

/-- **[R.15a.3.p2.v73a]** The momentum projection [RG.11.d5] commutes with the transport. -/
theorem momProj_term {t : Term Γ} (ht : t.route = R) (A : Finset (Fin Γ.g.nV)) :
    momProj A (L.term t) = L.term (momProj A t) := by
  subst ht
  simp only [momProj, term]
  congr 1
  · funext v
    split_ifs
    · rfl
    · rw [L.sub_comp, L.sub_hardSub]
  · funext h
    split_ifs
    · rw [L.sub_comp, L.sub_hardSub]
    · rfl

/-- **[R.15a.3.p2.v73b]** The on-shell hard kinematics [RG.11.d13] commutes with the transport if the
hard-cut coordinate [RG.11.d12] corresponds. -/
theorem onShellHard_term {t : Term Γ} (h : targetLoop (L.term t) = (targetLoop t).map L.e) :
    onShellHard (L.term t) = L.term (onShellHard t) := by
  simp only [onShellHard, h]
  rfl

/-- **[R.15a.3.p2.v73c]** The transport reads no gluon numerator and no pair projection, so
[RG.11.d6] and [RG.11.d7] commute with it. -/
theorem addPair_kGluons_term (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (S : Finset (Fin Γ.g.nH))
    (t : Term Γ) :
    addPair p (kGluonsExcept A S (L.term t)) = L.term (addPair p (kGluonsExcept A S t)) := rfl

/-- **[R.15a.3.p2.v73d]** [RG.11.d8] is `F (onShellHard (momProj A t))` for a map `F` built from
[RG.11.d6], [RG.11.d7]; the transport passes through. -/
theorem approxTerm_term {t : Term Γ} (ht : t.route = R)
    (hT : ∀ u : Term Γ, u.route = R → targetLoop (L.term u) = (targetLoop u).map L.e)
    (A : Finset (Fin Γ.g.nV)) :
    approxTerm A (L.term t) = Finsupp.mapDomain L.term (approxTerm A t) := by
  have h1 : onShellHard (momProj A (L.term t)) = L.term (onShellHard (momProj A t)) := by
    rw [L.momProj_term ht, L.onShellHard_term (t := momProj A t) (hT _ ht)]
  by_cases hQ : ∃ a b, quarkAttach Γ A true = {a} ∧ quarkAttach Γ A false = {b}
  · obtain ⟨a, b, ha, hb⟩ := hQ
    rw [approxTerm_eq_quark A _ ha hb, approxTerm_eq_quark A _ ha hb, Finsupp.mapDomain_single, h1]
    rfl
  by_cases hE : quarkAttach Γ A true = ∅ ∧ quarkAttach Γ A false = ∅
  · rw [approxTerm_eq_empty A _ hE.1 hE.2, approxTerm_eq_empty A _ hE.1 hE.2, h1]
    change (if t.pairProj.isEmpty then _ else _) = _
    split_ifs
    · rw [Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun gl _ => ?_
      rw [Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun gr _ => ?_
      rw [Finsupp.mapDomain_single]
      rfl
    · rw [Finsupp.mapDomain_single]
      rfl
  · rw [approxTerm_eq_else A _ hQ hE, approxTerm_eq_else A _ hQ hE, Finsupp.mapDomain_single, h1]
    rfl

end LoopFlip

/-- **[R.15a.3.p2.v73e]** Every term of [RG.11.d8] keeps the routing. -/
theorem approxTerm_route (A : Finset (Fin Γ.g.nV)) (t : Term Γ) :
    ∀ u ∈ (approxTerm A t).support, u.route = t.route := by
  classical
  intro u hu
  by_cases hQ : ∃ a b, quarkAttach Γ A true = {a} ∧ quarkAttach Γ A false = {b}
  · obtain ⟨a, b, ha, hb⟩ := hQ
    rw [approxTerm_eq_quark A _ ha hb] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rfl
  by_cases hE : quarkAttach Γ A true = ∅ ∧ quarkAttach Γ A false = ∅
  · rw [approxTerm_eq_empty A _ hE.1 hE.2] at hu
    split_ifs at hu
    · obtain ⟨gl, -, hu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
      obtain ⟨gr, -, hu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      rfl
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      rfl
  · rw [approxTerm_eq_else A _ hQ hE] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rfl

/-- **[R.15a.3.p2.v73f]** With one cut line `c` that carries only the loop `o` and no eikonal
coordinate, the hard-cut coordinate [RG.11.d12] is `o`. -/
theorem targetLoop_eq_of_oneCut {t : Term Γ} {c : Fin Γ.g.nH} {o : Fin Γ.g.loops}
    (hc : cutReps (Γ := Γ) = [c]) (ho : t.route.loopCoeff c o ≠ 0)
    (hz : ∀ j, j ≠ o → t.route.loopCoeff c j = 0) (he : ∀ j, eikCoord t.route j = false) :
    targetLoop t = some o := by
  have hf : ∀ (p : Fin Γ.g.loops → Bool), (∀ j, p j = true → t.route.loopCoeff c j ≠ 0) →
      p o = true → (List.finRange Γ.g.loops).find? p = some o := by
    intro p hp hpo
    cases hq : (List.finRange Γ.g.loops).find? p with
    | none => exact absurd hpo (by simpa using List.find?_eq_none.mp hq o (List.mem_finRange o))
    | some k =>
      have hk := hp k (List.find?_some hq)
      rw [not_imp_comm.mp (hz k) hk]
  simp only [targetLoop, hc, List.length_singleton, solveLoops, List.foldl_cons, List.foldl_nil,
    solveStep, ite_true]
  cases hcoord : coordLoop t c with
  | none =>
    rw [hf _ (fun j hj => by simp at hj; exact hj.1.1) (by simp [hcoord, ho, he])]
    rfl
  | some k =>
    have hk := List.find?_some (by simpa only [coordLoop] using hcoord)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
    rw [not_imp_comm.mp (hz k) hk.1.1]
    simp

end GE

open Subtraction in
/-- **[R.15a.3.p2.v74] Routing change of the remainder UV value within one shell centre**, from the
value of one term: the exact form of `hroute` for a signed loop relabelling, on a class `P` of terms
on `R` that contains the base term and is stable under [RG.11.d8], at one `ε`. -/
theorem remainderUVValueDAt_eq_of_loopFlip (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    {R R' : GE.MomentumRouting Γ} (L : GE.LoopFlip R R') (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    (huv : GE.uvSubsOf R' = (GE.uvSubsOf R).map fun u => ⟨L.e u.loop, u.kind⟩)
    (hT : ∀ u : GE.Term Γ, u.route = R → targetLoop (L.term u) = (targetLoop u).map L.e)
    (P : GE.Term Γ → Prop)
    (hbase : P { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R })
    (hstep : ∀ (A : Region Γ) (t : GE.Term Γ), P t → ∀ t' ∈ (approxTerm A.A t).support, P t')
    (hval : ∀ t, P t → t.route = R → termUVValueD D (L.term t) ε = termUVValueD D t ε) :
    remainderUVValueDAt D th ct T Γ i x Q μr R' ε =
      remainderUVValueDAt D th ct T Γ i x Q μr R ε := by
  classical
  -- the transport, extended by the identity to terms on other routings
  let ψ : GE.Term Γ → GE.Term Γ := fun t => if t.route = R then L.term t else t
  have hψ : ∀ t, t.route = R → ψ t = L.term t := fun t h => ite_eq_left h
  have hψ' : ∀ t, t.route ≠ R → ψ t = t := fun t h => ite_eq_right h
  let S : Submodule ℂ (GE.GraphExpr Γ) := Finsupp.supported ℂ ℂ {t | P t ∧ t.route = R}
  let φ : GE.GraphExpr Γ →+ GE.GraphExpr Γ := Finsupp.mapDomain.addMonoidHom ψ
  have hb : (Finsupp.single { GE.Term.base (GE.disKin th ct T i x Q μr) R' with
      uvSub := GE.uvSubsOf R' } 1 : GE.GraphExpr Γ) =
      φ (Finsupp.single { GE.Term.base (GE.disKin th ct T i x Q μr) R with
        uvSub := GE.uvSubsOf R } 1) := by
    refine Eq.trans ?_ (Finsupp.mapDomain_single).symm
    rw [hψ _ rfl, huv]
    simp only [GE.LoopFlip.term, GE.Term.base, L.sub_id, Option.map_none]
  have hstep' : ∀ (A : Region Γ) (t : GE.Term Γ),
      approxTerm A.A (ψ t) = Finsupp.mapDomain ψ (approxTerm A.A t) := by
    intro A t
    by_cases ht : t.route = R
    · rw [hψ t ht, L.approxTerm_term ht hT]
      exact Finsupp.mapDomain_congr fun u hu =>
        (hψ u ((GE.approxTerm_route A.A t u hu).trans ht)).symm
    · rw [hψ' t ht]
      refine Finsupp.mapDomain_id.symm.trans (Finsupp.mapDomain_congr fun u hu => ?_)
      exact (hψ' u fun h => ht ((GE.approxTerm_route A.A t u hu).symm.trans h)).symm
  have hT' : ∀ A m, (approx T Γ (OrderIso.refl (Region Γ) A) x Q).toAddMonoidHom (φ m) =
      φ ((approx T Γ A x Q).toAddMonoidHom m) := by
    intro A m
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single t c =>
      change approx T Γ A x Q (Finsupp.mapDomain _ (Finsupp.single t c)) =
        Finsupp.mapDomain _ (approx T Γ A x Q (Finsupp.single t c))
      rw [Finsupp.mapDomain_single, approx_single, approx_single, Finsupp.mapDomain_smul]
      exact congrArg (c • ·) (hstep' A t)
  have hS : ∀ A, ∀ m ∈ S.toAddSubgroup,
      (approx T Γ A x Q).toAddMonoidHom m ∈ S.toAddSubgroup := by
    intro A m hm
    change approx T Γ A x Q m ∈ S
    rw [approx, Finsupp.linearCombination_apply]
    refine S.sum_mem fun t ht => S.smul_mem _ fun u hu => ?_
    exact ⟨hstep A t (hm ht).1 u hu, (GE.approxTerm_route A.A t u hu).trans (hm ht).2⟩
  have hmem := Subtraction.remainder_mem S.toAddSubgroup
    (fun A => (approx T Γ A x Q).toAddMonoidHom) hS
    (Finsupp.single_mem_supported ℂ (1 : ℂ) (show _ ∈ {t | P t ∧ t.route = R} from ⟨hbase, rfl⟩))
  unfold remainderUVValueDAt
  rw [hb, Subtraction.remainder_map _ _ (OrderIso.refl (Region Γ)) φ hT']
  refine (congrFun (Finsupp.linearCombination_mapDomain ℂ ψ _) ε).trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := hmem ht
  simp only [Pi.smul_apply, Function.comp_apply]
  rw [hψ t h.2, hval t h.1 h.2]

end DISFact
