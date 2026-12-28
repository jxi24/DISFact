import DISFact.Assembly.OrderTwoAntiRealNest

/-!
# [P4.h13.anti.s] The region terms `C_{T} Γ` of the antiquark interference, struck line and vertices

On every labelling of the reversed graphs, for `F₁` and `F₂`: the values of the graph with the conjugate target, then the convolutions of
the one-loop kernels of the antiquark with its bare tree PDF, and the class sums. The vertices are [P4.h13.reg.g5] for the reversed flow.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### From the representative to the labellings -/

section General

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h13.anti.s.a1]** What the comparison with the reversed graph uses of a term of the representative. -/
structure RevOk (T : TargetSubgraph nf) (vT : Fin Γ.g.nV) (r : Fin Γ.g.nH) (u : Term Γ) : Prop where
  res : ∀ h, u.res h = none
  lsub : u.lsub (Γ.g.pair r) = u.lsub r
  gnum : ∀ h, u.gnum h ≠ .transverse
  mark : ¬ (u.gnum r = .kGluon ∧ u.gnum (Γ.g.pair r) = .kGluon)
  pair : u.pairProj ≠ []
  blob : u.blobMap = none
  vsub : u.vsub vT = MomSub.id _
  ons : onShellInsertion u = false
  hard : u.hardPlus ≠ none
  shape : hardShape u.route ≠ .tree
  pre : ∀ H : HardSplit Γ, H.extra = true → ∀ (η : ℝ) (d : ℂ), d ≠ 4 →
    preIntegrandD (revTerm T u) (revSplit H) η d = preIntegrandD u H η d

/-- **[P4.h13.anti.s.a2]** The pre-integrand of a reversed term on a labelling is the one of its pull-back. As [P4.h13.anti.n.a1]. -/
theorem preIntegrandD_rev_unrelabel_gen {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs hs' : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs)
    (hG' : OneGluonChain Γ.rev vT r hs') {T : TargetSubgraph nf} {t : Term (Γ.relabel σV σH)} (K : RevOk T vT r t.unrelabel)
    (hpdf : t.kin.pdf = none) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t.unrelabel H.unrelabel η d ∧
      preIntegrandD (revTerm T t) (revSplit H) η d = preIntegrandD (revTerm T t.unrelabel) (revSplit H.unrelabel) η d := by
  have hf : FlipTerm t r := by
    refine ⟨fun y => ?_, K.lsub, K.gnum, K.mark⟩
    obtain ⟨y, rfl⟩ := σH.surjective y
    exact Option.map_eq_none_iff.mp (K.res y)
  have hp : t.pairProj ≠ [] := by
    intro h
    exact K.pair (by change t.pairProj.map _ = []; rw [h]; rfl)
  have hb : t.blobMap = none := Option.map_eq_none_iff.mp K.blob
  refine ⟨preIntegrandD_unrelabel_oneGluon_list t hG hf hpdf hp hb K.vsub H hx η d, ?_⟩
  have hf' : FlipTerm (Γ := Γ.rev) (σV := σV) (σH := σH) (revTerm T t) r := ⟨fun _ => rfl, hf.lsub, hf.gnum, hf.mark⟩
  have key := preIntegrandD_unrelabel_oneGluon_list (Γ := Γ.rev) (σV := σV) (σH := σH) (revTerm T t) hG' hf' hpdf
    (fun h => hp (List.map_eq_nil_iff.mp h)) hb K.vsub (revSplit H) hx η d
  refine key.trans (congrArg (fun u : Term Γ.rev => preIntegrandD u (revSplit H.unrelabel) η d) ?_)
  have hpr : ((t.pairProj.map revPair).map (PairProj.unrelabel (Γ := Γ.rev) (σV := σV) (σH := σH))) =
      (t.pairProj.map (PairProj.unrelabel (Γ := Γ) (σV := σV) (σH := σH))).map revPair := by
    exact map_map_eq _ _ _ _ _ fun p => by cases p <;> rfl
  have huv : ((revTerm T t).unrelabel (Γ := Γ.rev) (σV := σV) (σH := σH)).uvSub = (revTerm T t.unrelabel).uvSub := by
    change (t.uvSub.map revUV).map _ = (t.uvSub.map _).map revUV
    exact map_map_eq _ _ _ _ _ fun _ => rfl
  have mk : ∀ (B : Term Γ.rev) (q q' : List (PairProj Γ.rev)) (v v' : List (UVSub Γ.rev)) (r r'), q = q' → v = v' →
      r = r' → ({ B with pairProj := q, uvSub := v, res := r } : Term Γ.rev) = { B with pairProj := q', uvSub := v', res := r' } := by
    rintro B _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact mk (revTerm T t.unrelabel) _ _ _ _ _ _ hpr huv rfl

end General

section Labelled

variable {th : QCDTheory} {Γ : CutGraph th.nf}

/-- **[P4.h13.anti.s.a3]** A list of approximators has on the reversed graph the value on the graph with the conjugate target, if the
pre-integrands on the representative agree. As [P4.h13.anti.n.a4], for any graph with one gluon line on one open chain. -/
theorem evalD_rev_chain_gen (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs hs' : List (Fin Γ.g.nH)}
    (hG : OneGluonChain Γ vT r hs) (hG' : OneGluonChain Γ.rev vT r hs') (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (L : List (Finset (Fin Γ.g.nV) × Fin Γ.g.nH × Fin Γ.g.nH))
    (hL : ∀ y ∈ L, quarkAttach Γ y.1 true = {y.2.1} ∧ quarkAttach Γ y.1 false = {y.2.2})
    (hN : ∀ R' : MomentumRouting (Γ.relabel σV σH), routing (Γ.relabel σV σH) = some R' → ∀ l : List (UVSub Γ),
      RevOk T vT r (regionChain L { Term.base (disKin th ct (cjTarget T) i x Q μ) R'.unrelabel with uvSub := l })) :
    evalD radialDimReg (approxChain (Γ := Γ.rev) σV σH (L.map Prod.fst) (disExpr th ct T (Γ.rev.relabel σV σH) i x Q μ)) =
      evalD radialDimReg (approxChain (Γ := Γ) σV σH (L.map Prod.fst) (disExpr th ct (cjTarget T) (Γ.relabel σV σH) i x Q μ)) := by
  obtain ⟨R', hR', hRr⟩ := exists_routing_rev (hD.relabel σV σH) ((CutGraph.gPower_relabel Γ σV σH).trans_le hk)
  obtain ⟨l, hl⟩ := approxChain_rev (Γ := Γ) (σV := σV) (σH := σH) ct T i x Q μ hR' hRr
  obtain ⟨t, h0, h1, h2, h3, h4⟩ := hl L hL
  have K := hN R' hR' l
  rw [← h4] at K
  have hT : t.kin.T = cjTarget T := by rw [h3]; rfl
  have hpdf : t.kin.pdf = none := by rw [h3]; rfl
  have hon : onShellInsertion t = false := (onShellInsertion_unrelabel_term t).trans K.ons
  have hsh' : hardShape t.route ≠ .tree := by
    rw [hardShape_unrelabel t.route]
    exact K.shape
  funext ε
  refine (congrFun (congrArg (evalD radialDimReg) h1) ε).trans ((evalD_single_bare (revTerm T t) rfl ε).trans
    (Eq.trans ?_ ((congrFun (congrArg (evalD radialDimReg) h0) ε).trans (evalD_single_bare t h2 ε)).symm))
  refine termEvalDBare_revTerm hT radialDimReg h2 hon K.hard hpdf hsh' (fun H hx η z hz => ?_) ε
  obtain ⟨e1, e2⟩ := preIntegrandD_rev_unrelabel_gen hG hG' K hpdf H hx η (4 - 2 * z)
  refine e2.trans ((K.pre H.unrelabel hx η _ fun h => ?_).trans e1.symm)
  have hz0 : z = 0 := by linear_combination (-1 / 2 : ℂ) * h
  rw [hz0] at hz
  simp at hz

/-- **[P4.h13.anti.s.a4]** The region term `C_{T} Γ` of a reversed graph with two regions, if its nested term is `0`. As [P4.h13.reg.g4]. -/
theorem targetRegionD_rev_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {R₀ R₁ : Region Γ} (hlt : R₁ < R₀)
    (hall : ∀ R, R = R₀ ∨ R = R₁) {A₀ A₁ : Finset (Fin Γ.g.nV)} (hA₀ : R₀.A = A₀) (hA₁ : R₁.A = A₁) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (hT : (Finset.univ.filter fun v => (Γ.rev.relabel σV σH).g.kind v = .target) = A₀.map (β := Fin Γ.rev.g.nV) σV.toEmbedding)
    (h0 : evalD radialDimReg (approxChain (Γ := Γ.rev) σV σH [A₀, A₁] (disExpr th ct T (Γ.rev.relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0]
      fun _ => 0) :
    targetRegionD ct T i x Q μ (Γ.rev.relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ (Γ.rev.relabel σV σH) := by
  let S₀ : Region Γ.rev := ⟨R₀.1, CutGraph.IsRegion.rev R₀.2⟩
  let S₁ : Region Γ.rev := ⟨R₁.1, CutGraph.IsRegion.rev R₁.2⟩
  have hlt' : S₁ < S₀ := hlt
  have hall' : ∀ R, R = S₀ ∨ R = S₁ := by
    intro R
    rcases hall ⟨R.1, CutGraph.isRegion_rev_iff.1 R.2⟩ with h | h
    · have e : R.1 = R₀.1 := congrArg Subtype.val h
      exact .inl (Subtype.ext e)
    · have e : R.1 = R₁.1 := congrArg Subtype.val h
      exact .inr (Subtype.ext e)
  exact targetRegionD_relabel (Γ := Γ.rev) ct T hlt' hall' hA₀ hA₁ i x Q μ σV σH hT h0

end Labelled

/-! ### The interference and the struck line -/

variable {th : QCDTheory}

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.s.b0]** The labellings of the reversed graphs. -/
theorem card_labellings_real_rev (f : Fin th.nf) :
    (labellings (outerLeftG f).rev).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (outerRightG f).rev).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (struckG f).rev).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (vertexG f).rev).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (vertexRG f).rev).card = Nat.factorial 5 * Nat.factorial 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply card_labellings_of_rigid_incidence <;>
    · intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]
  · apply card_labellings_of_rigid_incidence <;>
    · intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]
  · apply card_labellings_of_rigid_incidence <;>
    · intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]
  · refine card_labellings_of_rigid_legs _ (fun v => ?_) ?_
    · fin_cases v
      · exact ⟨(0 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(2 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(4 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(7 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(10 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]
  · refine card_labellings_of_rigid_legs _ (fun v => ?_) ?_
    · fin_cases v
      · exact ⟨(0 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(3 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(5 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(6 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
      · exact ⟨(9 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp [FieldKind.dual]⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]

/-- **[P4.h13.anti.s.b1]** The target line pair of the struck line. -/
theorem quarkAttach_struck (f : Fin th.nf) : quarkAttach (struckG f) ({(0 : Fin 5)} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
    quarkAttach (struckG f) ({(0 : Fin 5)} : Finset (Fin 5)) false = {(1 : Fin 12)} := by
  refine ⟨?_, ?_⟩ <;>
  · refine Finset.ext fun e => (mem_quarkAttach_real _ _ e).trans (Iff.trans ?_ Finset.mem_singleton.symm)
    change Fin 12 at e
    fin_cases e <;> simp (config := {decide := true}) [CutGraph.isQuarkLike]

section OuterLeft

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH))

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.s.l1]** The term `T_{T} Γ` of the antiquark graph is the one of the graph with the conjugate target: the interference, gluon from the left target leg. -/
theorem targetTermD_outerLeft_anti :
    targetTermD ct T i x Q μ ((outerLeftG f).rev.relabel σV σH) = targetTermD ct (cjTarget T) i x Q μ ((outerLeftG f).relabel σV σH) := by
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).1
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  have h := evalD_rev_chain_gen (isDIS_real f).2.1 (le_of_eq rfl) (outerLeftG_oneGluonChain f) (rev_oneGluonChain_outerLeft f) ct T i x Q μ σV σH
    [({0}, 0, 1)] (by simpa using ⟨t1, t2⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_outerLeft σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := outerLeftG f) _ _ _ (fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_outerLeft f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((twoCutReal_outerLeft h (disKin th ct (cjTarget T) i x Q μ) l).hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d hd => preIntegrandD_outerLeft_rev h rfl rfl l k2 H hx η hd }
  have s1 := targetSet_relabel (Γ := outerLeftG f) σV σH (0 : Fin 5) (outerLeftG_oneGluonChain f).target
  have s2 := targetSet_relabel (Γ := (outerLeftG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain_outerLeft f).target
  unfold targetTermD
  rw [s1, s2]
  exact h

set_option maxHeartbeats 1600000 in
variable {x Q} in
/-- **[P4.h13.anti.s.l2]** The nested term `T_{T} T_{T,x} Γ` of the antiquark graph is `0` near `ε = 0` on every labelling: the interference, gluon from the left target leg. -/
theorem evalD_nestedLeft_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) :
    evalD radialDimReg (approxChain (Γ := (outerLeftG f).rev) σV σH [({0} : Finset (Fin 5)), {0, 3}]
      (disExpr th ct T ((outerLeftG f).rev.relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).1
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  obtain ⟨R₀, R₁, -, -, -, hA₁⟩ := (regions_outer f).1
  have h := evalD_rev_chain_gen (isDIS_real f).2.1 (le_of_eq rfl) (outerLeftG_oneGluonChain f) (rev_oneGluonChain_outerLeft f) ct T i x Q μ σV σH
    [({0}, 0, 1), ({0, 3}, 6, 1)] (by simpa using ⟨⟨t1, t2⟩, t3, t4⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_outerLeft σV σH hR'
      have hq0 := qCoeff_gluon (isDIS_real f).2.1 rfl (.inl rfl) hA₁ σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := outerLeftG f) _ _ _ (lsub_pair_region (Γ := outerLeftG f) _ _ _ fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_outerLeft f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((nestForm_outerLeft h hq0 (disKin th ct (cjTarget T) i x Q μ) rfl l k1 k2).two.hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d _ => preIntegrandD_nestLeft_rev h hq0 rfl rfl l k2 H hx η d }
  exact h ▸ evalD_nestedLeft_relabel_outer i ct (cjTarget T) (collinearScaling_cjTarget hT) μ hx hQ f σV σH

variable {x Q} in
/-- **[P4.h13.anti.s.l3]** The region term `C_{T} Γ` of the antiquark graph has near `ε = 0` the value of `T_{T} Γ` on every labelling:
the interference, gluon from the left target leg. -/
theorem targetRegionD_outerLeft_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) :
    targetRegionD ct T i x Q μ ((outerLeftG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ ((outerLeftG f).rev.relabel σV σH) := by
  obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).1
  exact targetRegionD_rev_relabel ct T hlt hall hA₀ hA₁ i x Q μ σV σH
    (targetSet_relabel (Γ := (outerLeftG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain_outerLeft f).target)
    (evalD_nestedLeft_relabel_anti ct T i μ f σV σH hT hx hQ)

end OuterLeft

/-- **[P4.h13.anti.s.l4]** The term `T_{T} Γ` of the antiquark graph on every labelling, `F₁` and `F₂`, in Feynman gauge: the interference, gluon from the left target leg. -/
theorem targetTermD_outerLeft_anti_value (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetTermD ct T i x Q μ ((outerLeftG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerLeftG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x := by
  rw [targetTermD_outerLeft_anti]
  refine (evalD_outerLeft_relabel_all i ren ct (cjTarget T) (collinearScaling_cjTarget hT) hx hx1 hQ hμ μr f σV σH).trans (.of_forall fun ε => ?_)
  dsimp only
  rw [disOneLoop_rev th radialDimReg ct hG f (outerLeftG f) rfl i Q μ ε, pdfBare_cjTarget ren T f μr ε]

/-- **[P4.h13.anti.s.l5] The region term `C_{T} Γ` of the antiquark graph** on every labelling, `F₁` and `F₂`, in Feynman gauge: the interference, gluon from the left target leg. -/
theorem targetRegionD_outerLeft_value_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetRegionD ct T i x Q μ ((outerLeftG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerLeftG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x :=
  (targetRegionD_outerLeft_relabel_anti ct T i μ f σV σH hT hx hQ).trans
    (targetTermD_outerLeft_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH)

/-- **[P4.h13.anti.s.l6] The class sum** of the region terms `C_{T} Γ` of the antiquark graph, `F₁` and `F₂`, in Feynman gauge: the interference, gluon from the left target leg. -/
theorem sum_targetRegionD_outerLeft_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerLeftG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerLeftG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x) := by
  have hc := (card_labellings_real_rev f).1
  have hv := fun (σV : Equiv.Perm (Fin (outerLeftG f).rev.g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).rev.g.nH)) =>
    targetTermD_outerLeft_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH
  have hr := fun (σV : Equiv.Perm (Fin (outerLeftG f).rev.g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).rev.g.nH)) =>
    targetRegionD_outerLeft_relabel_anti ct T i μ f σV σH hT hx hQ
  generalize (outerLeftG f).rev = Γ₀ at hc hv hr ⊢
  refine (sum_targetRegionD_eq ct T i x Q μ fun Γ hΓ => ?_).trans (sum_targetTermD_of_relabel hc hv)
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact hr σV σH

section OuterRight

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH))

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.s.r1]** The term `T_{T} Γ` of the antiquark graph is the one of the graph with the conjugate target: the interference, gluon from the right target leg. -/
theorem targetTermD_outerRight_anti :
    targetTermD ct T i x Q μ ((outerRightG f).rev.relabel σV σH) = targetTermD ct (cjTarget T) i x Q μ ((outerRightG f).relabel σV σH) := by
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).2
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  have h := evalD_rev_chain_gen (isDIS_real f).2.2.1 (le_of_eq rfl) (outerRightG_oneGluonChain f) (rev_oneGluonChain_outerRight f) ct T i x Q μ σV σH
    [({0}, 0, 1)] (by simpa using ⟨t1, t2⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_outerRight σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := outerRightG f) _ _ _ (fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_outerRight f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((twoCutReal_outerRight h (disKin th ct (cjTarget T) i x Q μ) l).hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d hd => preIntegrandD_outerRight_rev h rfl rfl l k2 H hx η hd }
  have s1 := targetSet_relabel (Γ := outerRightG f) σV σH (0 : Fin 5) (outerRightG_oneGluonChain f).target
  have s2 := targetSet_relabel (Γ := (outerRightG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain_outerRight f).target
  unfold targetTermD
  rw [s1, s2]
  exact h

set_option maxHeartbeats 1600000 in
variable {x Q} in
/-- **[P4.h13.anti.s.r2]** The nested term `T_{T} T_{T,x} Γ` of the antiquark graph is `0` near `ε = 0` on every labelling: the interference, gluon from the right target leg. -/
theorem evalD_nestedRight_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) :
    evalD radialDimReg (approxChain (Γ := (outerRightG f).rev) σV σH [({0} : Finset (Fin 5)), {0, 3}]
      (disExpr th ct T ((outerRightG f).rev.relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).2
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  obtain ⟨R₀, R₁, -, -, -, hA₁⟩ := (regions_outer f).2
  have h := evalD_rev_chain_gen (isDIS_real f).2.2.1 (le_of_eq rfl) (outerRightG_oneGluonChain f) (rev_oneGluonChain_outerRight f) ct T i x Q μ σV σH
    [({0}, 0, 1), ({0, 3}, 0, 7)] (by simpa using ⟨⟨t1, t2⟩, t3, t4⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_outerRight σV σH hR'
      have hq0 := qCoeff_gluon (isDIS_real f).2.2.1 rfl (.inr rfl) hA₁ σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := outerRightG f) _ _ _ (lsub_pair_region (Γ := outerRightG f) _ _ _ fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_outerRight f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((nestForm_outerRight h hq0 (disKin th ct (cjTarget T) i x Q μ) rfl l k1 k2).two.hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d _ => preIntegrandD_nestRight_rev h hq0 rfl rfl l k2 H hx η d }
  exact h ▸ evalD_nestedRight_relabel_outer i ct (cjTarget T) (collinearScaling_cjTarget hT) μ hx hQ f σV σH

variable {x Q} in
/-- **[P4.h13.anti.s.r3]** The region term `C_{T} Γ` of the antiquark graph has near `ε = 0` the value of `T_{T} Γ` on every labelling:
the interference, gluon from the right target leg. -/
theorem targetRegionD_outerRight_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) :
    targetRegionD ct T i x Q μ ((outerRightG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ ((outerRightG f).rev.relabel σV σH) := by
  obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).2
  exact targetRegionD_rev_relabel ct T hlt hall hA₀ hA₁ i x Q μ σV σH
    (targetSet_relabel (Γ := (outerRightG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain_outerRight f).target)
    (evalD_nestedRight_relabel_anti ct T i μ f σV σH hT hx hQ)

end OuterRight

/-- **[P4.h13.anti.s.r4]** The term `T_{T} Γ` of the antiquark graph on every labelling, `F₁` and `F₂`, in Feynman gauge: the interference, gluon from the right target leg. -/
theorem targetTermD_outerRight_anti_value (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetTermD ct T i x Q μ ((outerRightG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerRightG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x := by
  rw [targetTermD_outerRight_anti]
  refine (evalD_outerRight_relabel_all i ren ct (cjTarget T) (collinearScaling_cjTarget hT) hx hx1 hQ hμ μr f σV σH).trans (.of_forall fun ε => ?_)
  dsimp only
  rw [disOneLoop_rev th radialDimReg ct hG f (outerRightG f) rfl i Q μ ε, pdfBare_cjTarget ren T f μr ε]

/-- **[P4.h13.anti.s.r5] The region term `C_{T} Γ` of the antiquark graph** on every labelling, `F₁` and `F₂`, in Feynman gauge: the interference, gluon from the right target leg. -/
theorem targetRegionD_outerRight_value_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetRegionD ct T i x Q μ ((outerRightG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerRightG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x :=
  (targetRegionD_outerRight_relabel_anti ct T i μ f σV σH hT hx hQ).trans
    (targetTermD_outerRight_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH)

/-- **[P4.h13.anti.s.r6] The class sum** of the region terms `C_{T} Γ` of the antiquark graph, `F₁` and `F₂`, in Feynman gauge: the interference, gluon from the right target leg. -/
theorem sum_targetRegionD_outerRight_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerRightG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (outerRightG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x) := by
  have hc := (card_labellings_real_rev f).2.1
  have hv := fun (σV : Equiv.Perm (Fin (outerRightG f).rev.g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).rev.g.nH)) =>
    targetTermD_outerRight_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH
  have hr := fun (σV : Equiv.Perm (Fin (outerRightG f).rev.g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).rev.g.nH)) =>
    targetRegionD_outerRight_relabel_anti ct T i μ f σV σH hT hx hQ
  generalize (outerRightG f).rev = Γ₀ at hc hv hr ⊢
  refine (sum_targetRegionD_eq ct T i x Q μ fun Γ hΓ => ?_).trans (sum_targetTermD_of_relabel hc hv)
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact hr σV σH

section Struck

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH))

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.s.t1]** The term `T_{T} Γ` of the antiquark graph is the one of the graph with the conjugate target: the struck line. -/
theorem targetTermD_struck_anti :
    targetTermD ct T i x Q μ ((struckG f).rev.relabel σV σH) = targetTermD ct (cjTarget T) i x Q μ ((struckG f).relabel σV σH) := by
  obtain ⟨t1, t2⟩ := quarkAttach_struck f
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  have h := evalD_rev_chain_gen (isDIS_real f).2.2.2 (le_of_eq rfl) (struckG_oneGluonChain f) (rev_oneGluonChain_struck f) ct T i x Q μ σV σH
    [({0}, 0, 1)] (by simpa using ⟨t1, t2⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_struck σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := struckG f) _ _ _ (fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_struck f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((twoCutReal_struck h (disKin th ct (cjTarget T) i x Q μ) l).hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d hd => preIntegrandD_struck_rev h rfl rfl l k2 H hx η hd }
  have s1 := targetSet_relabel (Γ := struckG f) σV σH (0 : Fin 5) (struckG_oneGluonChain f).target
  have s2 := targetSet_relabel (Γ := (struckG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain_struck f).target
  unfold targetTermD
  rw [s1, s2]
  exact h

end Struck

/-- **[P4.h13.anti.s.t4]** The term `T_{T} Γ` of the antiquark graph on every labelling, `F₁` and `F₂`, in Feynman gauge: the struck line. -/
theorem targetTermD_struck_anti_value (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) :
    targetTermD ct T i x Q μ ((struckG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (struckG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x := by
  rw [targetTermD_struck_anti]
  refine (evalD_struck_relabel_all i ren ct (cjTarget T) (collinearScaling_cjTarget hT) hx hx1 hQ hμ μr f σV σH).trans (.of_forall fun ε => ?_)
  dsimp only
  rw [disOneLoop_rev th radialDimReg ct hG f (struckG f) rfl i Q μ ε, pdfBare_cjTarget ren T f μr ε]

/-- **[P4.h13.anti.s.t6] The class sum** of the terms `T_{T} Γ` of the antiquark graph, `F₁` and `F₂`, in Feynman gauge: the struck line. -/
theorem sum_targetTermD_struck_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (struckG f).rev, targetTermD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (struckG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x) := by
  have hc := (card_labellings_real_rev f).2.2.1
  have hv := fun (σV : Equiv.Perm (Fin (struckG f).rev.g.nV)) (σH : Equiv.Perm (Fin (struckG f).rev.g.nH)) =>
    targetTermD_struck_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH
  generalize (struckG f).rev = Γ₀ at hc hv ⊢
  exact sum_targetTermD_of_relabel hc hv

/-! ### The vertices -/

/-- **[P4.h13.anti.s.v1]** The classes of the reversed vertex graphs are those of `vertexLeftQ true`, `vertexRightQ true`. -/
theorem labellings_vertexG_rev (f : Fin th.nf) :
    labellings (vertexG f).rev = labellings (vertexLeftQ true f) ∧ labellings (vertexRG f).rev = labellings (vertexRightQ true f) := by
  obtain ⟨-, -, -, c1, c2⟩ := card_labellings_real_rev f
  obtain ⟨d1, d2⟩ := card_labellings_vertexQ true f
  constructor
  · obtain ⟨σV, σH, h⟩ := vertexLeft_eq_vertexG f
    exact labellings_eq_of_relabel ⟨σV, σH, congrArg CutGraph.rev h⟩ c1 d1
  · obtain ⟨σV, σH, h⟩ := vertexRight_eq_vertexRG f
    exact labellings_eq_of_relabel ⟨σV, σH, congrArg CutGraph.rev h⟩ c2 d2

/-- **[P4.h13.anti.s.v2] The region terms `C_{T} Γ` of the antiquark vertices**, both sides of the cut, summed over the labellings, against
the bare PDF of the antiquark. As [P4.h13.reg.g5.c]. -/
theorem sum_targetRegionD_vertex_pdfBare_anti {D : DimReg} (ren : MSbarScheme th D) (hG : th.gaugeParam = 1)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => (∑ Γ ∈ labellings (vertexG f).rev, targetRegionD ct T i x Q μ Γ ε) +
        ∑ Γ ∈ labellings (vertexRG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      (i.weight x : ℂ) * (if i = .F1 then 1 / 2 else 1) *
        (2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) *
          ren.pdfBare T 0 (.antiquark f) μr ε x := by
  obtain ⟨e1, e2⟩ := labellings_vertexG_rev f
  rw [e1, e2]
  obtain ⟨h1, h2⟩ := sum_targetRegionD_vertex hG ct T hT i hx hx1 hQ hμ true f
  filter_upwards [h1, h2] with ε h1 h2
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  rw [(pdfBare_zero_eq_collins ren T f μr x ε).2]
  change bornWeight th f i x * _ * collinsTreePdf T (T.treeAntiquarkDensity f) x +
    bornWeight th f i x * _ * collinsTreePdf T (T.treeAntiquarkDensity f) x = _
  unfold bornWeight
  ring

end DISFact.RegionReal
