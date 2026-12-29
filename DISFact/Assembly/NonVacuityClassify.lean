import DISFact.Assembly.WitnessQuarkTargetLeg
import DISFact.Regions.EdgeWitness

/-!
# Chapter 8: classification of the forward graphs for the witness of [P5.V.1]

`NOTES/plan-nonvacuity.md`, task Z. The target `edgeQuarkTarget` [P5.V.1.W4] is 0 unless its legs are the quark
`f` on the left and the antiquark `f` on the right of the cut. So the exact value and the `d`-extended
remainder of a cut graph with other target legs are 0, for all `x`, `Q`, `μ_r` and `ε`. At order two every
forward graph has cut remainders 0, or it has one of the four orderings ladder, struck line and the two vertex
orderings [P5.V.d2]. In such a graph the cuts with the antiquark flow have value 0.
-/

namespace DISFact

open Filter Topology

namespace NonVacuityZero

variable {th : QCDTheory}

/-- **[P5.V.1.Z.d1]** The leg list of the witness: quark `f` left, antiquark `f` right of the cut. -/
abbrev pairLegs {nf : ℕ} (f : Fin nf) : List (FieldKind nf × Bool) := [(.quark f, true), (.antiquark f, false)]

/-- **[P5.V.1.Z.d2]** The target has only the leg list of the witness. -/
def OnlyPair {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) : Prop :=
  ∀ legs ks s c, T.amp legs ks s c ≠ 0 → legs = pairLegs f

/-- **[P5.V.1.Z.h1]** The witness has only the quark pair. -/
theorem edge_onlyPair (nf : ℕ) (f : Fin nf) : OnlyPair (edgeQuarkTarget nf f) f := fun legs ks s c h =>
  (edgeQuarkTarget_support nf f legs ks s c h).1

/-- **[P5.V.1.Z.h2]** The target legs of a cut graph are not the pair. -/
def NotPair {nf : ℕ} (Γ : CutGraph nf) (f : Fin nf) : Prop :=
  ∀ v, Γ.g.kind v = .target → ∀ l : List (Fin Γ.g.nH), (∀ h, h ∈ l ↔ Γ.g.vtx h = v) →
    l.map (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) ≠ pairLegs f

open _root_.DISFact.GE in
/-- **[P5.V.1.Z.h3]** The target factor is 0 if the ordered legs are not the pair. -/
theorem targetFactor_eq_zero {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} (t : Term Γ) (hT : OnlyPair t.kin.T f)
    (σ : Assign Γ) (L : FullLoop Γ) (v : Fin Γ.g.nV)
    (hl : (targetFactorEdges t v).map (fun e => (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e)))) ≠ pairLegs f) :
    targetFactor t σ L v = 0 := by
  by_contra hn
  replace hn := right_ne_zero_of_mul hn
  unfold targetFactorOn at hn
  exact hl (hT _ _ _ _ hn)

open _root_.DISFact.GE in
/-- **[P5.V.1.Z.h4]** The `d`-dimensional pre-integrand of a DIS term is 0 if its target factor is 0. -/
theorem preIntegrandD_eq_zero {nf : ℕ} {Γ : CutGraph nf} (hD : Γ.IsDIS) (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hzero : ∀ v, Γ.g.kind v = .target → ∀ σ L, targetFactor t σ L v = 0) (H η d) : preIntegrandD t H η d = 0 := by
  obtain ⟨v, ht⟩ := hD.exists_target
  have hvt := (ht v).mpr rfl
  have hv : ((List.finRange Γ.g.nV).find? fun w => Γ.g.kind w == .target) = some v := by
    cases he : (List.finRange Γ.g.nV).find? (fun w => Γ.g.kind w == .target) with
    | none => simpa [hvt] using List.find?_eq_none.mp he v (List.mem_finRange v)
    | some w => exact congrArg some ((ht w).mp (by simpa using List.find?_some he))
  have hz := hzero v hvt
  have hppt (hs) : preIntegrandPPT t H η d hs v = 0 := by
    unfold preIntegrandPPT
    split <;> simp [hz]
  have hppn (hs) : preIntegrandPPN t H η d hs v = 0 := by
    unfold preIntegrandPPN
    split <;> simp [hz]
  have hppd : preIntegrandPPD t H η d = 0 := by
    have hgd : preIntegrandGD t H η d = 0 := by
      cases hg : openChainG t with
      | none => simp [preIntegrandGD, hg]
      | some hs =>
        simp only [preIntegrandGD, hg, hv]
        split <;> simp [hz]
    cases hp : pairChain t <;> simp [preIntegrandPPD, hv, hp, hppt, hppn, hgd]
  have hmcd : preIntegrandMCD t H η d = 0 := by
    cases hcs : openChains t <;> simp [preIntegrandMCD, hcs, hv, hz, hppd]
  cases hc : openChain t with
  | some hs =>
    simp only [preIntegrandD, hpdf, hv, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split <;> simp [hz]
  | none => rw [preIntegrandD_eq_preIntegrandMCD t hpdf hc, hmcd]

/-- **[P5.V.1.Z.h5]** The remainder value is 0 if every term of the remainder has value 0. -/
theorem remainder_eq_zero_of_terms (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    (h : ∀ t ∈ (regionRemainderExpr th ct T Γ i x Q μr).support,
      GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μr ε = 0 := by
  simp only [remainderValueDExt, remainderUVValueD, GE.evalD, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_eq_zero fun t ht => by rw [h t ht, mul_zero]

/-- **[P5.V.1.Z.h6]** The remainder value is 0 if every term with the legs of the pair has value 0. Other terms have
value 0 for the witness, also on-shell insertions. -/
theorem remainder_eq_zero_of_supported (ct : CounterTerms th.nf) {T : TargetSubgraph th.nf} {f : Fin th.nf}
    (hT : OnlyPair T f) {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    (h : ∀ t ∈ spacelikeWitnessSupportedTerms f (regionRemainderExpr th ct T Γ i x Q μr),
      GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μr ε = 0 := by
  classical
  refine remainder_eq_zero_of_terms ct T Γ i x Q μr ε fun t ht => ?_
  by_cases hs : t ∈ spacelikeWitnessSupportedTerms f (regionRemainderExpr th ct T Γ i x Q μr)
  · exact h t hs
  have hpt : t.kin.pdf = none ∧ t.kin.T = T := by
    cases hR : GE.routing Γ with
    | none => simp [regionRemainderExpr_eq_zero_of_routing_none ct _ i x Q μr hR] at ht
    | some R =>
      obtain ⟨_, hkin, _, _⟩ := regionRemainderExpr_support_fields th ct _ Γ i x Q μr hR t ht
      rw [hkin]; exact ⟨rfl, rfl⟩
  have hlegs (hos : GE.onShellInsertion t = false ∨ (GE.struckSE t).isSome) :
      GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0 := by
    refine termEvalD_sub_termUVValueD_eq_zero_of_preIntegrandD t (fun hp r H η d => ?_) ε
    refine preIntegrandD_eq_zero hD (t.withRes r) hp (fun v hv σ L => ?_) H η d
    refine targetFactor_eq_zero (f := f) (t.withRes r) (hpt.2 ▸ hT : OnlyPair t.kin.T f) σ L v fun hl => ?_
    exact hs (Finset.mem_filter.mpr ⟨ht, hos, v, hv, hl⟩)
  cases hos : GE.onShellInsertion t with
  | false => exact hlegs (Or.inl hos)
  | true =>
    cases hse : GE.struckSE t with
    | some t' => exact hlegs (Or.inr (by simp [hse]))
    | none =>
      cases hct : GE.hasCt (Γ := Γ) with
      | true => rw [termUVValueD_of_hasCt radialDimReg hct, sub_self]
      | false =>
        cases hpc : t.pdfCt with
        | some p => simp [termUVValueD, hpc]
        | none =>
          have hd : GE.termEvalD radialDimReg t ε = 0 := by
            simp [GE.termEvalD, GE.termEvalDBare, hpc, hos,
              GE.struckValueD_of_none t (GE.struckCt_of_hasCt_eq_false t hct)]
          simp [termUVValueD, hd, hos, struckUVValueD, hse]

/-- **[P5.V.1.Z.h7]** A cut graph whose target legs are not the pair has remainder 0. -/
theorem remainder_eq_zero_of_notPair (ct : CounterTerms th.nf) {T : TargetSubgraph th.nf} {f : Fin th.nf}
    (hT : OnlyPair T f) {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (hn : NotPair Γ f) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct T Γ i x Q μr ε = 0 := by
  refine remainder_eq_zero_of_supported ct hT hD i x Q μr ε fun t ht => ?_
  obtain ⟨-, -, v, hv, hl⟩ := Finset.mem_filter.mp ht
  exact absurd hl (hn v hv _ fun h => by simpa [GE.hList] using GE.mem_targetFactorEdges t v h)

/-- **[P5.V.1.Z.h8]** A cut graph whose target legs are not the pair has exact value 0. -/
theorem disGraphValue_eq_zero_of_notPair (ct : CounterTerms th.nf) {T : TargetSubgraph th.nf} {f : Fin th.nf}
    (hT : OnlyPair T f) {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (hn : NotPair Γ f) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    disGraphValue th radialDimReg ct T Γ i x Q μr ε = 0 := by
  unfold disGraphValue GE.disExpr
  cases hR : GE.routing Γ with
  | none => simp [GE.evalD]
  | some R =>
    simp only
    rw [GE.evalD_single, GE.termEvalD_of_pdfCt_none _ _ rfl, one_smul]
    refine GE.termEvalDBare_radial_eq_zero _ (fun r H η d => ?_) ε
    refine preIntegrandD_eq_zero hD _ rfl (fun v hv σ L => ?_) H η d
    refine targetFactor_eq_zero (f := f) _ hT σ L v ?_
    exact hn v hv _ fun h => by simpa [GE.hList] using GE.mem_targetFactorEdges _ v h

/-- **[P5.V.1.Z.h9]** A target half-edge of a species different from the two legs excludes the pair. -/
theorem notPair_of_field {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} (hD : Γ.IsDIS) {h : Fin Γ.g.nH}
    (hh : Γ.g.kind (Γ.g.vtx h) = .target)
    (hf : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∉ pairLegs f) : NotPair Γ f := by
  intro v hv l hl he
  obtain ⟨T, hT⟩ := hD.exists_target
  have hvh : Γ.g.vtx h = v := ((hT _).mp hh).trans ((hT _).mp hv).symm
  exact hf (he ▸ List.mem_map.2 ⟨h, (hl h).2 hvh, rfl⟩)

/-- **[P5.V.1.Z4.d1]** The four families of order-two forward graphs [P5.V.d2]: a quark line of flavour `f` from the
target through the ladder, struck-line or one of the two vertex orderings back to the target. -/
def Family {nf : ℕ} (G : FGraph nf) (f : Fin nf) : Prop :=
  ∃ (o : QuarkLineOrder) (T p q y z : Fin G.nV), o.Kept ∧ HasQuarkOrder G f o T p q y z

/-- **[P5.V.1.Z4] Classification at order two for the witness.** A forward graph is in one of the four families of
flavour `f`, or the remainder of each of its cuts is 0, for all `i`, `x`, `Q`, `μ_r` and `ε`. The second case holds for
target gluons, other flavours, two-current graphs, counterterm graphs, tadpoles and closed quark loops. -/
theorem family_or_remainder_zero (ct : CounterTerms th.nf) (f : Fin th.nf) (G : FGraph th.nf) :
    Family G f ∨ ∀ s ∈ cutsOf th.nf 2 G, ∀ (i : StructFn) (x Q μr : ℝ) (ε : ℂ),
      remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε = 0 := by
  classical
  refine or_iff_not_imp_left.2 fun hF s₁ hs₁ i x Q μr ε => ?_
  have hs₁' : (⟨G, s₁⟩ : CutGraph th.nf) ∈ disGraphs th.nf 2 := by
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs₁
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs₁'
  obtain ⟨hD, hpow⟩ := hs₁'
  by_cases hct : ∃ v, (G.kind v).ctOrder.isSome
  · obtain ⟨v, hv⟩ := hct
    exact remainderValueDExt_of_hasCt _ th ct _ _ i x Q μr (List.any_eq_true.mpr ⟨v, List.mem_finRange v, hv⟩) ε
  have hct' : ∀ v, (G.kind v).ctOrder = none := fun v => by
    by_contra h
    exact hct ⟨v, Option.isSome_iff_ne_none.mpr h⟩
  refine remainder_eq_zero_of_supported ct (edge_onlyPair th.nf f) hD i x Q μr ε fun t ht => ?_
  obtain ⟨T, hq, ha, hT, -, hlegs, fq, sq, fa, sa⟩ := spacelikeWitness_target_legs f ht
  change G.kind T = .target at hT
  change ∀ h, G.vtx h = T ↔ h = hq ∨ h = ha at hlegs
  change G.field hq = .quark f at fq
  change G.field ha = .antiquark f at fa
  change s₁ (G.vtx (G.pair hq)) = true at sq
  change s₁ (G.vtx (G.pair ha)) = false at sa
  obtain ⟨T', hT'⟩ := hD.exists_target
  have hTu : ∀ w, G.kind w = .target → w = T := fun w hw => ((hT' w).mp hw).trans ((hT' T).mp hT).symm
  have htq : ∀ h, G.kind (G.vtx h) = .target → ∃ f', G.field h = .quark f' ∨ G.field h = .antiquark f' :=
    fun h hh => by
      rcases (hlegs h).mp (hTu _ hh) with rfl | rfl
      · exact ⟨f, Or.inl fq⟩
      · exact ⟨f, Or.inr fa⟩
  have hfed : ∀ h, G.kind (G.vtx (G.pair h)) = .target → G.field h ≠ .gluon := fun h hT hg => by
    obtain ⟨f'', hq⟩ := htq _ hT
    have hd : G.field (G.pair h) = (G.field h).dual := hD.wf.dual h
    rw [hg] at hd
    rcases hq with hq | hq <;> rw [hq] at hd <;> simp [FieldKind.dual] at hd
  obtain ⟨v, u, f', hvu, hv, hu, hrest⟩ := orderTwo_powerVertices_of_quarkTarget hD hpow hct' htq
  rcases hu with hu | hu
  swap
  · exact termEvalD_sub_termUVValueD_eq_zero_of_gluonic (Γ := ⟨G, s₁⟩) t u hu hfed ε
  obtain ⟨y, z, L⟩ := exists_quarkLineVertices hD hct' hT hlegs fq fa hvu ⟨f', hv⟩ hu hrest
  rcases orderTwo_quarkOrder_or_loop L ((hlegs hq).mpr (Or.inl rfl)) ((hlegs ha).mpr (Or.inr rfl))
    fq fa (fun e => by rw [e, sa] at sq; cases sq) with ⟨o, p, q, y', z', H⟩ | hL
  · exact absurd ⟨o, T, p, q, y', z', H.kept_of_isDIS hD, H⟩ hF
  obtain ⟨N, P, g, a, b, hN, hP, ha, hb, hpa, hpb, hqa, hqb, hNq, hPq⟩ := hL
  have hql : ∀ x, (G.field (G.pair x)).quarkLike = (G.field x).quarkLike := fun x => by
    have hd : G.field (G.pair x) = (G.field x).dual := hD.wf.dual x
    rw [hd, FieldKind.quarkLike_dual]
  let C : Fin G.nV → Prop := fun w => w = N ∨ w = P
  have hCT : ∀ w, C w → G.kind w ≠ .target := by
    rintro w (rfl | rfl) h
    · rw [hN] at h; cases h
    · rcases hP with e | e
      · rw [e, hN] at h; cases h
      · rw [h] at e; simp at e
  have hC1 : ∀ k, (G.field k).quarkLike = true → C (G.vtx k) → C (G.vtx (G.pair k)) := by
    rintro k hq (h | h)
    · rcases hNq k h hq with rfl | rfl
      · exact Or.inr hpa
      · rw [G.pair_invol]; exact Or.inr hb
    · rcases hPq k h hq with rfl | rfl
      · exact Or.inl hpb
      · rw [G.pair_invol]; exact Or.inl ha
  have hC : ∀ k, (G.field k).quarkLike = true → (C (G.vtx (G.pair k)) ↔ C (G.vtx k)) := fun k hq =>
    ⟨fun h => by have := hC1 _ (by rw [hql]; exact hq) h; rwa [G.pair_invol] at this, hC1 k hq⟩
  exact termEvalD_sub_termUVValueD_eq_zero_of_preIntegrandD t (fun hp r H η d =>
    GE.preIntegrandD_eq_zero_of_closed (Γ := ⟨G, s₁⟩) (t.withRes r) hp C hC hCT (Or.inl rfl : C N) hfed H η d) ε

/-- **[P5.V.1.Z4.h1] Cuts of a family graph.** A cut with sides outside the table [P5.V.d2] has remainder 0. These are
the cuts with the antiquark flow (quark leg right, antiquark leg left of the cut). So only the cuts of the quark
flow remain, and the mirror graph is not needed. -/
theorem remainder_eq_zero_of_not_cutSides (ct : CounterTerms th.nf) (f : Fin th.nf) {G : FGraph th.nf}
    {o : QuarkLineOrder} {T p q y z : Fin G.nV} (H : HasQuarkOrder G f o T p q y z) {s : Fin G.nV → Bool}
    (hs : s ∈ cutsOf th.nf 2 G) (hc : ¬ o.CutSides (s p) (s q) (s y) (s z)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε = 0 := by
  classical
  have hs' : (⟨G, s⟩ : CutGraph th.nf) ∈ disGraphs th.nf 2 := by
    simpa only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs'
  have hD := hs'.1
  refine remainder_eq_zero_of_supported ct (edge_onlyPair th.nf f) hD i x Q μr ε fun t ht => absurd ?_ hc
  obtain ⟨T₁, hq, ha, hT, -, hlegs, fq, sq, fa, sa⟩ := spacelikeWitness_target_legs f ht
  obtain ⟨T', hT'⟩ := hD.exists_target
  have e : T₁ = T := ((hT' T₁).mp hT).trans ((hT' T).mp H.verts.kT).symm
  subst e
  exact H.cut_sides hD ((hlegs hq).mpr (Or.inl rfl)) ((hlegs ha).mpr (Or.inr rfl)) fq fa sq sa

/-- **[P5.V.1.Z4.h2] The clause of [P5.S.d2] at order two** needs a proof only for the four families. -/
theorem graphClause_two_of_families (ct : CounterTerms th.nf) (f : Fin th.nf)
    (h : ∀ (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf 2, Family G f →
      ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
        ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
          remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)))
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ) (hμ : 0 < μr) (G : FGraph th.nf) (hG : G ∈ forwardGraphs th.nf 2) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  rcases family_or_remainder_zero ct f G with hF | h0
  · exact h i x μr hμ G hG hF
  · refine ⟨fun _ => 0, ⟨1, one_pos, 0, Asymptotics.isBigO_zero _ _⟩, Eventually.of_forall fun Q => ?_⟩
    exact tendsto_const_nhds.congr fun ε => (Finset.sum_eq_zero fun s hs => h0 s hs i x Q μr ε).symm

/-- **[P5.V.1.Z4.h3] The limits for `dis_finite` at order two** ([P5.V.1.R6], hypothesis `hG`) need a proof only for the
four families, at each `Q`. -/
theorem graphLimit_two_of_families (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    (h : ∀ G ∈ forwardGraphs th.nf 2, Family G f → ∃ L, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
      remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 L))
    (G : FGraph th.nf) (hG : G ∈ forwardGraphs th.nf 2) :
    ∃ L, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
      remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 L) := by
  rcases family_or_remainder_zero ct f G with hF | h0
  · exact h G hG hF
  · exact ⟨0, tendsto_const_nhds.congr fun ε => (Finset.sum_eq_zero fun s hs => h0 s hs i x Q μr ε).symm⟩

end NonVacuityZero

end DISFact
