import DISFact.Assembly.OrderTwoLadder
import DISFact.Assembly.RouteTree
import DISFact.Graphs.QuarkFirst
import DISFact.Graphs.RootOffTarget

/-!
# [P4.h11.c] Values of the ladder: steps towards the open lemmas

* The value of an approximated DIS term and of a PDF graph with one hard loop, as a continued limit
  ([GE.15d], branch `.one`).
* The loop variables of the DIS ladder: for every labelling the quark lines off the target lie on the
  spanning tree, so each loop coordinate is the gluon or a leg of the target (step 1 of [P4.h11.c1]).
-/

namespace DISFact

open Classical Filter Topology

variable {nf : ℕ}

namespace OrderTwo

open CutGraph GE

variable {Γ : CutGraph nf}

/-! ### Values with one hard loop -/

/-- **[P4.h11.c0a]** The value of `T_A Γ` for a routing with one hard direction `c` along the loop `j`
and one quark attachment on each side. Version of [R.15a.3.p2i.r1.h64] for the branch `.one`. -/
theorem evalD_approx_disExpr_of_one {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μ : ℝ)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) {j : Fin Γ.g.loops}
    {c : Fin Γ.g.loops → ℤ} (hS : hardShape R = .one j c)
    (hu : uvSubsOf R = []) (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (hAl : (quarkAttach Γ A true).toList = [hl]) (hAr : (quarkAttach Γ A false).toList = [hr])
    (hO : onShellInsertion (Term.base (disKin th ct T i x Q μ) R) = false) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ i x Q μ)) ε =
      ctCoeff (Term.base (disKin th ct T i x Q μ) R) ε *
        FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        DR.limCont (fun (η : ℝ) (ε' : ℂ) => ∫ b : {k // k ≠ j} → LF.Momentum,
          hardValueOne D (addPair (.quark hl hr) (kGluonsExcept A ∅
            (onShellHard (momProj A (Term.base (disKin th ct T i x Q μ) R))))) j c b η ε'
          ∂pinMeasure fun k : {k // k ≠ j} => pinPlus (addPair (.quark hl hr) (kGluonsExcept A ∅
            (onShellHard (momProj A (Term.base (disKin th ct T i x Q μ) R))))) k.1) ε := by
  rw [disExpr, hR]
  simp only
  rw [hu, CtGraphs.base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul]
  unfold approxTerm
  rw [hAl, hAr]
  simp only
  rw [evalD_single, termEvalD_of_pdfCt_none _ _ rfl, one_smul]
  set t := addPair (.quark hl hr) (kGluonsExcept A ∅
    (onShellHard (momProj A (Term.base (disKin th ct T i x Q μ) R)))) with ht
  have hO' : onShellInsertion t = false := hO
  have hS' : hardShape t.route = .one j c := hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS']
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **[P4.h11.c0b]** The value of a PDF graph for a routing with one hard direction. Version of
[P4.h8.r2.h6] for the branch `.one`. -/
theorem pdfGraphValue_of_one {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) {Γ : CutGraph th.nf} (hP : Γ.IsPDF a)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) {j : Fin Γ.g.loops}
    {c : Fin Γ.g.loops → ℤ} (hS : hardShape R = .one j c)
    (hOn : ∀ k : Kin th.nf, onShellInsertion (Term.base k R) = false) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T a Γ ξ μ ε =
      ctCoeff (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R) ε *
        FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        DR.limCont (fun (η : ℝ) (ε' : ℂ) => ∫ b : {k // k ≠ j} → LF.Momentum,
          hardValueOne D
            (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)
            j c b η ε' ∂pinMeasure fun k : {k // k ≠ j} => pinPlus
            (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)
              k.1) ε := by
  set k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ with hkd
  have hp : (Term.base k R).pdfCt = none := rfl
  have hO := hOn k
  have hS' : hardShape (Term.base k R).route = .one j c := hS
  simp only [pdfGraphValue, pdfExpr, hR, ite_eq_right (pdfExpr_guard_false hP hR (ξ * T.Pplus)),
    evalD_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  unfold termEvalDBare
  rw [hp, hO, hS']
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### Loop variables of the DIS ladder -/

/-- **[P4.h11.c1a]** The quark flow of the ladder, in both orientations: `x` is joined to `c` and `y`
to `c'` off the target, and no vertex has both quark lines to the same vertex. -/
theorem ladder_flow : ∀ anti : Bool,
    (∀ i, OrderTwoShape.ladder.next anti i ≠ skelPrev (OrderTwoShape.ladder.next anti) i) ∧
    (∀ w, (OrderTwoShape.ladder.next anti 2 = w ∨ skelPrev (OrderTwoShape.ladder.next anti) 2 = w) →
      w = 0 ∨ w = 1) ∧
    (∀ w, (OrderTwoShape.ladder.next anti 3 = w ∨ skelPrev (OrderTwoShape.ladder.next anti) 3 = w) →
      w = 0 ∨ w = 2) ∧
    (∀ w, (OrderTwoShape.ladder.next anti 0 = w ∨ skelPrev (OrderTwoShape.ladder.next anti) 0 = w) →
      w = 2 ∨ w = 3) ∧
    (∀ w, (OrderTwoShape.ladder.next anti 1 = w ∨ skelPrev (OrderTwoShape.ladder.next anti) 1 = w) →
      w = 1 ∨ w = 4) ∧
    (OrderTwoShape.ladder.next anti 0 = 2 ∨ skelPrev (OrderTwoShape.ladder.next anti) 0 = 2) ∧
    (OrderTwoShape.ladder.next anti 0 = 3 ∨ skelPrev (OrderTwoShape.ladder.next anti) 0 = 3) ∧
    (OrderTwoShape.ladder.next anti 1 = 4 ∨ skelPrev (OrderTwoShape.ladder.next anti) 1 = 4) := by
  decide +kernel

/-- **[P4.h11.c1b]** Lines of a skeleton: a quark line at `V (i + 1)` ends at the next or the previous
vertex of the quark flow. -/
theorem HasSkel.quark_partner (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf}
    {n : Fin 4 → Fin 5} {J : Bool} {s : Fin 5 → Bool} (H : HasSkel Γ V F n J s) {i : Fin 4}
    {h : Fin Γ.g.nH} (hv : Γ.g.vtx h = V i.succ) (hq : Canon.isQuarkLine Γ h = true) :
    (Γ.g.field h = .quark (F i) ∧ Γ.g.vtx (Γ.g.pair h) = V (n i)) ∨
      (Γ.g.field h = .antiquark (F i) ∧ Γ.g.vtx (Γ.g.pair h) = V (skelPrev n i)) := by
  obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
  rcases hall _ (field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
    (fun a => by rw [H.kind]; exact hp a) hv) with h' | h' | ⟨h', -⟩
  · exact .inl ⟨h', H.quark i h hv h'⟩
  · exact .inr ⟨h', H.anti i h hv h'⟩
  · rw [Canon.isQuarkLine, h'] at hq
    cases hq

/-- **[P4.h11.c1c]** Two quark half-edges at a vertex of a skeleton with the same partner vertex agree, if
the two quark lines of the vertex end at different vertices. -/
theorem HasSkel.quark_unique (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf}
    {n : Fin 4 → Fin 5} {J : Bool} {s : Fin 5 → Bool} (H : HasSkel Γ V F n J s) {i : Fin 4}
    (hn : n i ≠ skelPrev n i) {h h' : Fin Γ.g.nH} (hv : Γ.g.vtx h = V i.succ)
    (hv' : Γ.g.vtx h' = V i.succ) (hq : Canon.isQuarkLine Γ h = true)
    (hq' : Canon.isQuarkLine Γ h' = true)
    (hp : Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx (Γ.g.pair h')) : h = h' := by
  obtain ⟨sig, hs, hnd, hpd, -⟩ := skel_sig F i
  have key : Γ.g.field h = Γ.g.field h' → h = h' := fun he =>
    halfEdge_unique hwf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hpd a) hnd hv hv' he
  rcases H.quark_partner hwf hv hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases H.quark_partner hwf hv' hq' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact key (h1.trans h3.symm)
  · exact absurd (H.bij.injective (h2.symm.trans (hp.trans h4))) hn
  · exact absurd (H.bij.injective (h4.symm.trans (hp.symm.trans h2))) hn
  · exact key (h1.trans h3.symm)

/-- **[P4.h11.c1d]** The other end of a quark line off the target is again such a half-edge. -/
theorem quarkOff_pair (hwf : Γ.g.WellFormed) {h : Fin Γ.g.nH}
    (hq : Canon.isQuarkLine Γ h = true) (ha : Canon.atTarget Γ h = false) :
    Canon.isQuarkLine Γ (Γ.g.pair h) = true ∧ Canon.atTarget Γ (Γ.g.pair h) = false := by
  constructor
  · unfold Canon.isQuarkLine at hq ⊢
    rw [hwf.dual]
    cases hf : Γ.g.field h <;> rw [hf] at hq <;> first | rfl | cases hq
  · unfold Canon.atTarget at ha ⊢
    rw [Γ.g.pair_invol, Bool.or_comm]
    exact ha

/-- **[P4.h11.c1e] The quark lines of the ladder off the target lie on the spanning tree** [GE.7d], for
every labelling. -/
theorem ladder_isTree (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf} {anti : Bool}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f') (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    {h : Fin Γ.g.nH} (hq : Canon.isQuarkLine Γ h = true) (ha : Canon.atTarget Γ h = false) :
    Canon.isTree Γ h = true := by
  have hwf := hD.wf
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  have hVi := H.bij.injective
  have pinv := Γ.g.pair_invol
  obtain ⟨hne, f3, f4, f1, f2, e12, e13, e24⟩ := ladder_flow anti
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  -- partners of the quark lines off the target
  have hoff : ∀ e, Canon.atTarget Γ e = false → Γ.g.vtx e ≠ V 0 ∧ Γ.g.vtx (Γ.g.pair e) ≠ V 0 := by
    intro e he
    unfold Canon.atTarget at he
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] at he
    exact ⟨fun h' => he.1 (by rw [h', hT]), fun h' => he.2 (by rw [h', hT])⟩
  have hpart : ∀ (i : Fin 4) e, Γ.g.vtx e = V i.succ → Canon.isQuarkLine Γ e = true →
      ∃ w, Γ.g.vtx (Γ.g.pair e) = V w ∧ (OrderTwoShape.ladder.next anti i = w ∨
        skelPrev (OrderTwoShape.ladder.next anti) i = w) := by
    intro i e he hqe
    rcases H.quark_partner hwf he hqe with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ⟨_, h2, .inl rfl⟩
    · exact ⟨_, h2, .inr rfl⟩
  have p3 : ∀ e, Γ.g.vtx e = V 3 → Canon.isQuarkLine Γ e = true → Canon.atTarget Γ e = false →
      Γ.g.vtx (Γ.g.pair e) = V 1 := by
    intro e he hqe hae
    obtain ⟨w, hw, hw'⟩ := hpart 2 e he hqe
    rcases f3 w hw' with rfl | rfl
    · exact absurd hw (hoff e hae).2
    · exact hw
  have p4 : ∀ e, Γ.g.vtx e = V 4 → Canon.isQuarkLine Γ e = true → Canon.atTarget Γ e = false →
      Γ.g.vtx (Γ.g.pair e) = V 2 := by
    intro e he hqe hae
    obtain ⟨w, hw, hw'⟩ := hpart 3 e he hqe
    rcases f4 w hw' with rfl | rfl
    · exact absurd hw (hoff e hae).2
    · exact hw
  have p1 : ∀ e, Γ.g.vtx e = V 1 → Canon.isQuarkLine Γ e = true →
      Γ.g.vtx (Γ.g.pair e) = V 2 ∨ Γ.g.vtx (Γ.g.pair e) = V 3 := by
    intro e he hqe
    obtain ⟨w, hw, hw'⟩ := hpart 0 e he hqe
    rcases f1 w hw' with rfl | rfl
    exacts [.inl hw, .inr hw]
  have p2 : ∀ e, Γ.g.vtx e = V 2 → Canon.isQuarkLine Γ e = true →
      Γ.g.vtx (Γ.g.pair e) = V 1 ∨ Γ.g.vtx (Γ.g.pair e) = V 4 := by
    intro e he hqe
    obtain ⟨w, hw, hw'⟩ := hpart 1 e he hqe
    rcases f2 w hw' with rfl | rfl
    exacts [.inl hw, .inr hw]
  -- the lines `c c'`, `c x`, `c' y` exist
  have hex : ∀ (i : Fin 4) w, (OrderTwoShape.ladder.next anti i = w ∨
      skelPrev (OrderTwoShape.ladder.next anti) i = w) → w ≠ 0 →
      ∃ e, Γ.g.vtx e = V i.succ ∧ Γ.g.vtx (Γ.g.pair e) = V w ∧ Canon.isQuarkLine Γ e = true ∧
        Canon.atTarget Γ e = false := by
    intro i w hw hw0
    obtain ⟨sig, hs, -, hp, hsq, hsa, -⟩ := skel_sig (OrderTwoShape.ladder.flav f f') i
    have hk : Γ.g.kind (V i.succ) ≠ .target := by rw [H.kind]; exact skelKind_succ_ne _ i
    have hkw : Γ.g.kind (V w) ≠ .target := by
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hw0
      rw [H.kind]; exact skelKind_succ_ne _ k
    have fin : ∀ e, Γ.g.vtx e = V i.succ → Γ.g.vtx (Γ.g.pair e) = V w →
        Canon.atTarget Γ e = false := fun e h1 h2 => by
      unfold Canon.atTarget
      rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne, h1, h2]
      exact ⟨hk, hkw⟩
    rcases hw with rfl | rfl
    · obtain ⟨e, h1, h2⟩ := exists_halfEdge hwf (v := V i.succ) (by rw [H.kind]; exact hs)
        (fun a => by rw [H.kind]; exact hp a) hsq
      have h3 := H.quark i e h1 h2
      exact ⟨e, h1, h3, by unfold Canon.isQuarkLine; rw [h2], fin e h1 h3⟩
    · obtain ⟨e, h1, h2⟩ := exists_halfEdge hwf (v := V i.succ) (by rw [H.kind]; exact hs)
        (fun a => by rw [H.kind]; exact hp a) hsa
      have h3 := H.anti i e h1 h2
      exact ⟨e, h1, h3, by unfold Canon.isQuarkLine; rw [h2], fin e h1 h3⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := hex 0 2 e12 (by decide)
  obtain ⟨b, b1, b2, b3, b4⟩ := hex 0 3 e13 (by decide)
  obtain ⟨d, d1, d2, d3, d4⟩ := hex 1 4 e24 (by decide)
  obtain ⟨a5, a6⟩ := quarkOff_pair hwf a3 a4
  obtain ⟨b5, b6⟩ := quarkOff_pair hwf b3 b4
  obtain ⟨d5, d6⟩ := quarkOff_pair hwf d3 d4
  -- the root is one of the currents
  have hnV : Γ.g.nV = 5 := by
    have := Fintype.card_of_bijective H.bij
    simpa using this.symm
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ) (by rw [hnV]; decide)
  have hroot : r = V 1 ∨ r = V 2 := by
    have hk1 : (Γ.g.kind (V 1)).photonFlavor.isSome = true := by rw [H.kind]; rfl
    have h1 := (Canon.isRoot_hasOffTargetLine hk1
      ((Canon.hasOffTargetLine_iff _).2 ⟨a, a1, a4⟩) ((hr r).2 rfl)).1
    obtain ⟨i, rfl⟩ := H.bij.surjective r
    rw [H.kind] at h1
    fin_cases i
    · cases h1
    · exact .inl rfl
    · exact .inr rfl
    · cases h1
    · cases h1
  have hTree := Canon.up_isTree hwf r hr
  -- the quark pass sees every vertex off the target
  let P : ℕ → Fin Γ.g.nV → Prop := fun k v => Canon.bfsFrom Γ
    (fun h => Canon.isQuarkLine Γ h && !Canon.atTarget Γ h) (Canon.rootInit Γ) k v ≠ none
  have hP0 : P 0 r := by
    change Canon.rootInit Γ r ≠ none
    simp [Canon.rootInit, (hr r).2 rfl]
  have hstep : ∀ k e, Canon.isQuarkLine Γ e = true → Canon.atTarget Γ e = false →
      P k (Γ.g.vtx (Γ.g.pair e)) → P (k + 1) (Γ.g.vtx e) := fun k e h1 h2 h3 =>
    Canon.bfsFrom_step e (by simp [h1, h2]) h3
  have hsucc : ∀ k v, P k v → P (k + 1) v := fun k v h => Canon.bfsFrom_succ h
  have hseen : P 5 (V 1) ∧ P 5 (V 2) ∧ P 5 (V 3) ∧ P 5 (V 4) := by
    have h12 : P 1 (V 1) ∧ P 1 (V 2) := by
      rcases hroot with rfl | rfl
      · refine ⟨hsucc _ _ hP0, ?_⟩
        have := hstep 0 (Γ.g.pair a) a5 a6 (by rw [pinv, a1]; exact hP0)
        rwa [a2] at this
      · refine ⟨?_, hsucc _ _ hP0⟩
        have := hstep 0 a a3 a4 (by rw [a2]; exact hP0)
        rwa [a1] at this
    have h3 := hstep 1 (Γ.g.pair b) b5 b6 (by rw [pinv, b1]; exact h12.1)
    have h4 := hstep 1 (Γ.g.pair d) d5 d6 (by rw [pinv, d1]; exact h12.2)
    rw [b2] at h3
    rw [d2] at h4
    exact ⟨hsucc _ _ (hsucc _ _ (hsucc _ _ (hsucc _ _ h12.1))),
      hsucc _ _ (hsucc _ _ (hsucc _ _ (hsucc _ _ h12.2))),
      hsucc _ _ (hsucc _ _ (hsucc _ _ h3)), hsucc _ _ (hsucc _ _ (hsucc _ _ h4))⟩
  have hqs : ∀ v, P 5 v → Canon.quarkSeed Γ v ≠ none := fun v hv => by
    apply Canon.quarkSeed_of_reached
    rw [hnV]
    exact hv
  -- the up half-edges
  have hup : ∀ v, P 5 v → v ≠ r → ∃ e, Canon.up Γ v = some e ∧ Γ.g.vtx e = v ∧
      Canon.isQuarkLine Γ e = true ∧ Canon.atTarget Γ e = false := fun v hv hvr => by
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 fun h => hvr ((hTree.none_iff v).1 h)
    obtain ⟨h1, h2⟩ := Canon.up_isQuarkLine hW (hqs v hv) he
    exact ⟨e, he, hTree.vtx_up v e he, h1, h2⟩
  have hr3 : V 3 ≠ r := by
    rcases hroot with rfl | rfl <;> exact fun h => absurd (hVi h) (by decide)
  have hr4 : V 4 ≠ r := by
    rcases hroot with rfl | rfl <;> exact fun h => absurd (hVi h) (by decide)
  have t3 : ∀ e, Γ.g.vtx e = V 3 → Canon.isQuarkLine Γ e = true → Canon.atTarget Γ e = false →
      Canon.up Γ (V 3) = some e := by
    intro e he hqe hae
    obtain ⟨u, u1, u2, u3, u4⟩ := hup (V 3) hseen.2.2.1 hr3
    rw [u1, H.quark_unique hwf (i := 2) (hne 2) u2 he u3 hqe
      ((p3 u u2 u3 u4).trans (p3 e he hqe hae).symm)]
  have t4 : ∀ e, Γ.g.vtx e = V 4 → Canon.isQuarkLine Γ e = true → Canon.atTarget Γ e = false →
      Canon.up Γ (V 4) = some e := by
    intro e he hqe hae
    obtain ⟨u, u1, u2, u3, u4⟩ := hup (V 4) hseen.2.2.2 hr4
    rw [u1, H.quark_unique hwf (i := 3) (hne 3) u2 he u3 hqe
      ((p4 u u2 u3 u4).trans (p4 e he hqe hae).symm)]
  have tree_of : ∀ e, (Canon.up Γ (Γ.g.vtx e) = some e ∨
      Canon.up Γ (Γ.g.vtx (Γ.g.pair e)) = some (Γ.g.pair e)) → Canon.isTree Γ e = true := by
    intro e he
    unfold Canon.isTree
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    exact he
  have t12 : ∀ e, Γ.g.vtx e = V 1 → Γ.g.vtx (Γ.g.pair e) = V 2 → Canon.isQuarkLine Γ e = true →
      Canon.atTarget Γ e = false → Canon.up Γ (V 1) = some e ∨
        Canon.up Γ (V 2) = some (Γ.g.pair e) := by
    intro e he he' hqe hae
    obtain ⟨hq', ha'⟩ := quarkOff_pair hwf hqe hae
    rcases hroot with hr1 | hr2
    · right
      obtain ⟨u, u1, u2, u3, u4⟩ := hup (V 2) hseen.2.1
        (by rw [hr1]; exact fun h => absurd (hVi h) (by decide))
      rcases p2 u u2 u3 with hu | hu
      · rw [u1, H.quark_unique hwf (i := 1) (hne 1) u2 he' u3 hq' (by rw [hu, pinv, he])]
      · obtain ⟨h1, h2⟩ := quarkOff_pair hwf u3 u4
        exact absurd (by rw [hu]; exact t4 _ hu h1 h2) (hTree.nocycle (V 2) u u1)
    · left
      obtain ⟨u, u1, u2, u3, u4⟩ := hup (V 1) hseen.1
        (by rw [hr2]; exact fun h => absurd (hVi h) (by decide))
      rcases p1 u u2 u3 with hu | hu
      · rw [u1, H.quark_unique hwf (i := 0) (hne 0) u2 he u3 hqe (hu.trans he'.symm)]
      · obtain ⟨h1, h2⟩ := quarkOff_pair hwf u3 u4
        exact absurd (by rw [hu]; exact t3 _ hu h1 h2) (hTree.nocycle (V 1) u u1)
  obtain ⟨hq', ha'⟩ := quarkOff_pair hwf hq ha
  obtain ⟨i, hi⟩ := H.bij.surjective (Γ.g.vtx h)
  refine tree_of h ?_
  fin_cases i
  · exact absurd hi.symm (hoff h ha).1
  · have hv : Γ.g.vtx h = V 1 := hi.symm
    rcases p1 h hv hq with hw | hw
    · rw [hv, hw]; exact t12 h hv hw hq ha
    · right; rw [hw]; exact t3 _ hw hq' ha'
  · have hv : Γ.g.vtx h = V 2 := hi.symm
    rcases p2 h hv hq with hw | hw
    · have := t12 (Γ.g.pair h) hw (by rw [pinv, hv]) hq' ha'
      rw [pinv] at this
      rw [hv, hw]
      exact this.symm
    · right; rw [hw]; exact t4 _ hw hq' ha'
  · have hv : Γ.g.vtx h = V 3 := hi.symm
    left; rw [hv]; exact t3 h hv hq ha
  · have hv : Γ.g.vtx h = V 4 := hi.symm
    left; rw [hv]; exact t4 h hv hq ha

/-- **[P4.h11.c1f] Loop coordinates of the ladder:** each coordinate line of the canonical routing [GE.7p']
is the gluon or a leg of the target, for every labelling. The cut quark line is never a coordinate. -/
theorem ladder_coord (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {f f' : Fin nf} {anti : Bool}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f') (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2])
    {S : Finset (Fin Γ.g.nV)} {R : MomentumRouting Γ}
    (hR : canonicalRoutingAvoiding Γ S = some R) (j : Fin Γ.g.loops) :
    Canon.isQuarkLine Γ (R.coord j) = false ∨ Canon.atTarget Γ (R.coord j) = true := by
  have ht : Canon.isTree Γ (R.coord j) = false := by
    unfold canonicalRoutingAvoiding at hR
    split_ifs at hR with hlen hc
    obtain rfl := Option.some.inj hR
    have hm : Canon.coord hlen j ∈ Canon.chords Γ := List.get_mem _ _
    have h2 := (List.mem_filter.1 hm).2
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact h2.2
  by_contra hcon
  rw [not_or, Bool.not_eq_false, Bool.not_eq_true] at hcon
  rw [ladder_isTree hD H hcon.1 hcon.2] at ht
  cases ht

end OrderTwo

end DISFact
