import DISFact.Assembly.OrderTwoAntiLadder

/-!
# [P4.h13.anti.n] The region terms of the antiquark rung

On every labelling of the reversed rung `(ladderG f).rev`, for `F₁` and `F₂`: `C_{T,x} Γ = C_{T,y} Γ = 0`, and `C_{T} Γ` has near `ε = 0`
the value of `T_{T} Γ`, the convolution of the one-loop kernel of the antiquark with its bare tree PDF. Then the class sum.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {th : QCDTheory}

section Labelled

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH))

/-- **[P4.h13.anti.n.a0]** Two maps of a list in the two orders. -/
theorem map_map_eq {α β β' γ : Type*} (g : β → γ) (h : α → β) (g' : β' → γ) (h' : α → β') (l : List α) (e : ∀ a, g (h a) = g' (h' a)) :
    (l.map h).map g = (l.map h').map g' := by
  rw [List.map_map, List.map_map]
  exact congrArg (fun k => l.map k) (funext e)

/-- **[P4.h13.anti.n.a0b]** The coupling power of the rung. -/
theorem gPower_ladder {nf : ℕ} (f : Fin nf) : (ladderG f).g.gPower = 2 := (Fin.sum_univ_five _).trans rfl

/-- **[P4.h13.anti.n.a0c]** The value of one term without PDF counterterm. -/
theorem evalD_single_bare {nf : ℕ} {Δ : CutGraph nf} (u : Term Δ) (h : u.pdfCt = none) (ε : ℂ) :
    evalD radialDimReg (Finsupp.single u (1 : ℂ)) ε = termEvalDBare radialDimReg u ε := by
  rw [evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ h]

/-- **[P4.h13.anti.n.a1]** The pre-integrand of a reversed term on a labelling is the one of its pull-back. -/
theorem preIntegrandD_rev_unrelabel {f : Fin th.nf} {σV : Equiv.Perm (Fin (ladderG f).g.nV)} {σH : Equiv.Perm (Fin (ladderG f).g.nH)}
    {R : MomentumRouting (ladderG f)} (T : TargetSubgraph th.nf) (t : Term ((ladderG f).relabel σV σH)) (core : RungCore R t.unrelabel)
    (hm : ¬ (t.unrelabel.gnum (8 : Fin 12) = .kGluon ∧ t.unrelabel.gnum (11 : Fin 12) = .kGluon)) (hpp : t.unrelabel.pairProj ≠ [])
    (hpdf : t.kin.pdf = none) (H : HardSplit ((ladderG f).relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t.unrelabel H.unrelabel η d ∧
      preIntegrandD (revTerm T t) (revSplit H) η d = preIntegrandD (revTerm T t.unrelabel) (revSplit H.unrelabel) η d := by
  have hf : FlipTerm t (8 : Fin 12) := by
    refine ⟨fun y => ?_, core.lsub, core.gnum, hm⟩
    obtain ⟨y, rfl⟩ := σH.surjective y
    exact Option.map_eq_none_iff.mp (core.res y)
  have hp : t.pairProj ≠ [] := by
    intro h
    exact hpp (by change t.pairProj.map _ = []; rw [h]; rfl)
  have hb : t.blobMap = none := Option.map_eq_none_iff.mp core.blob
  refine ⟨preIntegrandD_unrelabel_oneGluon_list t (ladderG_oneGluonChain f) hf hpdf hp hb core.vsub H hx η d, ?_⟩
  have hf' : FlipTerm (Γ := (ladderG f).rev) (σV := σV) (σH := σH) (revTerm T t) (8 : Fin 12) := ⟨fun _ => rfl, hf.lsub, hf.gnum, hf.mark⟩
  have key := preIntegrandD_unrelabel_oneGluon_list (Γ := (ladderG f).rev) (σV := σV) (σH := σH) (revTerm T t) (rev_oneGluonChain f) hf' hpdf
    (fun h => hp (List.map_eq_nil_iff.mp h)) hb core.vsub (revSplit H) hx η d
  refine key.trans (congrArg (fun u : Term (ladderG f).rev => preIntegrandD u (revSplit H.unrelabel) η d) ?_)
  have hpr : ((t.pairProj.map revPair).map (PairProj.unrelabel (Γ := (ladderG f).rev) (σV := σV) (σH := σH))) =
      (t.pairProj.map (PairProj.unrelabel (Γ := ladderG f) (σV := σV) (σH := σH))).map revPair := by
    exact map_map_eq _ _ _ _ _ fun p => by cases p <;> rfl
  have huv : ((revTerm T t).unrelabel (Γ := (ladderG f).rev) (σV := σV) (σH := σH)).uvSub = (revTerm T t.unrelabel).uvSub := by
    change (t.uvSub.map revUV).map _ = (t.uvSub.map _).map revUV
    exact map_map_eq _ _ _ _ _ fun _ => rfl
  have mk : ∀ (B : Term (ladderG f).rev) (q q' : List (PairProj (ladderG f).rev)) (v v' : List (UVSub (ladderG f).rev)) (r r'), q = q' → v = v' →
      r = r' → ({ B with pairProj := q, uvSub := v, res := r } : Term (ladderG f).rev) = { B with pairProj := q', uvSub := v', res := r' } := by
    rintro B _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact mk (revTerm T t.unrelabel) _ _ _ _ _ _ hpr huv rfl

/-- **[P4.h13.anti.n.a2]** The routings of a labelling of the rung and of its reversal. -/
theorem exists_routing_ladder_rev : ∃ R', routing ((ladderG f).relabel σV σH) = some R' ∧
    routing ((ladderG f).relabel σV σH).rev = some (revRouting R') ∧ R'.unrelabel.qCoeff (8 : Fin 12) = 0 ∧
      ∃ k j, LoopRoute R'.unrelabel (2 : Fin 12) (8 : Fin 12) k j := by
  have hD := (isDIS_real f).1
  obtain ⟨R', hR', hRr⟩ := exists_routing_rev (hD.relabel σV σH)
    ((CutGraph.gPower_relabel (ladderG f) σV σH).trans_le (gPower_ladder f).le)
  exact ⟨R', hR', hRr, qCoeff_gluon hD rfl (.inl rfl) (R₁ := skelRegion hD.wf (ladderG_hasSkel f) ⟨(true, false), by decide⟩)
    skelSet_id.2.1 σV σH hR', exists_loopRoute_ladder σV σH hR'⟩

/-- **[P4.h13.anti.n.a3]** A list of approximators with a marked gluon gives `0` on every labelling of the reversed rung. As
[P4.h13.reg.c.z.e8]. -/
theorem evalD_rev_chain_zero (L : List (Finset (Fin 5) × Fin 12 × Fin 12))
    (hL : ∀ y ∈ L, quarkAttach (ladderG f) y.1 true = {y.2.1} ∧ quarkAttach (ladderG f) y.1 false = {y.2.2})
    (hN : ∀ (R : MomentumRouting (ladderG f)) (k j : Fin (ladderG f).g.loops), LoopRoute R (2 : Fin 12) (8 : Fin 12) k j →
      R.qCoeff (8 : Fin 12) = 0 → ∀ (K : Kin th.nf) (l : List (UVSub (ladderG f))), K.pdf = none →
        let u := regionChain (Γ := ladderG f) L { Term.base K R with uvSub := l }
        (∀ e : Fin 12, u.lsub ((ladderG f).g.pair e) = u.lsub e) ∧
        (RungNull R 11 8 4 u ∧ (u.pairProj = [.quark (6 : Fin 12) (1 : Fin 12)] ∨ u.pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] ∨
          u.pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)]) ∨
        RungNull R 8 11 6 u ∧ (u.pairProj = [.quark (0 : Fin 12) (10 : Fin 12)] ∨ u.pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] ∨
          u.pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)]))) (ε : ℂ) :
    evalD radialDimReg (approxChain (Γ := (ladderG f).rev) σV σH (L.map Prod.fst)
      (disExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ)) ε = 0 := by
  obtain ⟨R', hR', hRr, hq0, k, j, hLR⟩ := exists_routing_ladder_rev f σV σH
  obtain ⟨l, hl⟩ := approxChain_rev (Γ := ladderG f) (σV := σV) (σH := σH) ct T i x Q μ hR' hRr
  obtain ⟨t, -, h1, h2, h3, h4⟩ := hl L hL
  obtain ⟨hs, n⟩ := hN R'.unrelabel k j hLR hq0 (disKin th ct (cjTarget T) i x Q μ) l rfl
  rw [← h4] at hs n
  have core : RungCore R'.unrelabel t.unrelabel := n.elim (·.1.toRungCore) (·.1.toRungCore)
  have hT : t.kin.T = cjTarget T := by rw [h3]; rfl
  have hpdf : t.kin.pdf = none := by rw [h3]; rfl
  have hm : ¬ (t.unrelabel.gnum (8 : Fin 12) = .kGluon ∧ t.unrelabel.gnum (11 : Fin 12) = .kGluon) := by
    rintro ⟨m8, m11⟩
    rcases n with n | n
    · rw [n.1.other] at m8; cases m8
    · rw [n.1.other] at m11; cases m11
  have hpp : t.unrelabel.pairProj ≠ [] := by
    intro h
    rcases n with ⟨-, n | n | n⟩ | ⟨-, n | n | n⟩ <;> rw [h] at n <;> cases n
  have hon : onShellInsertion t = false := (onShellInsertion_unrelabel_term t).trans (insertions_ladder f R'.unrelabel _ core.route).2
  refine (congrFun (congrArg (evalD radialDimReg) h1) ε).trans ((evalD_single_bare (revTerm T t) rfl ε).trans ?_)
  refine termEvalDBare_zero (revTerm T t) rfl ((onShellInsertion_rev (t := t) (t' := revTerm T t) rfl).trans hon) (fun H hx η d => ?_) ε
  let H₀ : HardSplit ((ladderG f).relabel σV σH) := ⟨H.dir, H.loops, H.lsq, H.extra⟩
  refine (preIntegrandD_rev_unrelabel T t core hm hpp hpdf H₀ hx η d).2.trans ?_
  rcases n with ⟨n, hp⟩ | ⟨n, hp⟩
  · exact preIntegrandD_rev_x n hT hs (q_rung hLR.q0 hq0).1 (q_rung hLR.q0 hq0).2.1 hpdf hp H₀.unrelabel hx η d
  · exact preIntegrandD_rev_y n hT hs hq0 (q_rung hLR.q0 hq0).2.2 hpdf hp H₀.unrelabel hx η d

/-- **[P4.h13.anti.n.a4]** A list of approximators has on the reversed rung the value on the rung with the conjugate target, if the
pre-integrands on the representative agree. -/
theorem evalD_rev_chain (L : List (Finset (Fin 5) × Fin 12 × Fin 12))
    (hL : ∀ y ∈ L, quarkAttach (ladderG f) y.1 true = {y.2.1} ∧ quarkAttach (ladderG f) y.1 false = {y.2.2})
    (hN : ∀ (R : MomentumRouting (ladderG f)) (k j : Fin (ladderG f).g.loops), LoopRoute R (2 : Fin 12) (8 : Fin 12) k j →
      R.qCoeff (8 : Fin 12) = 0 → ∀ l : List (UVSub (ladderG f)),
        let u := regionChain (Γ := ladderG f) L { Term.base (disKin th ct (cjTarget T) i x Q μ) R with uvSub := l }
        RungCore R u ∧ u.gnum (8 : Fin 12) = .feynman ∧ u.pairProj ≠ [] ∧ u.hardPlus ≠ none ∧ hardShape R ≠ .tree ∧
          ∀ H : HardSplit (ladderG f), H.extra = true → ∀ (η : ℝ) (d : ℂ), d ≠ 4 →
            preIntegrandD (revTerm T u) (revSplit H) η d = preIntegrandD u H η d) :
    evalD radialDimReg (approxChain (Γ := (ladderG f).rev) σV σH (L.map Prod.fst)
        (disExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ)) =
      evalD radialDimReg (approxChain (Γ := ladderG f) σV σH (L.map Prod.fst)
        (disExpr th ct (cjTarget T) ((ladderG f).relabel σV σH) i x Q μ)) := by
  obtain ⟨R', hR', hRr, hq0, k, j, hLR⟩ := exists_routing_ladder_rev f σV σH
  obtain ⟨l, hl⟩ := approxChain_rev (Γ := ladderG f) (σV := σV) (σH := σH) ct T i x Q μ hR' hRr
  obtain ⟨t, h0, h1, h2, h3, h4⟩ := hl L hL
  obtain ⟨core, g8, hpp, hh, hsh, hpre⟩ := hN R'.unrelabel k j hLR hq0 l
  have hr : t.unrelabel.route = R'.unrelabel := by rw [h4]; exact core.route
  rw [← h4] at core g8 hpp hh hpre
  have hT : t.kin.T = cjTarget T := by rw [h3]; rfl
  have hpdf : t.kin.pdf = none := by rw [h3]; rfl
  have hm : ¬ (t.unrelabel.gnum (8 : Fin 12) = .kGluon ∧ t.unrelabel.gnum (11 : Fin 12) = .kGluon) := by
    rintro ⟨m8, -⟩
    rw [g8] at m8
    cases m8
  have hon : onShellInsertion t = false := (onShellInsertion_unrelabel_term t).trans (insertions_ladder f R'.unrelabel _ core.route).2
  have hsh' : hardShape t.route ≠ .tree := by
    rw [hardShape_unrelabel t.route]
    exact fun e => hsh ((congrArg hardShape hr).symm.trans e)
  funext ε
  refine (congrFun (congrArg (evalD radialDimReg) h1) ε).trans ((evalD_single_bare (revTerm T t) rfl ε).trans
    (Eq.trans ?_ ((congrFun (congrArg (evalD radialDimReg) h0) ε).trans (evalD_single_bare t h2 ε)).symm))
  refine termEvalDBare_revTerm hT radialDimReg h2 hon hh hpdf hsh' (fun H hx η z hz => ?_) ε
  obtain ⟨e1, e2⟩ := preIntegrandD_rev_unrelabel T t core hm hpp hpdf H hx η (4 - 2 * z)
  refine e2.trans ((hpre H.unrelabel hx η _ fun h => ?_).trans e1.symm)
  have hz0 : z = 0 := by linear_combination (-1 / 2 : ℂ) * h
  rw [hz0] at hz
  simp at hz

/-- **[P4.h13.anti.n.b1] The terms of the reversed rung with `T_{T,x}` or `T_{T,y}` are `0`** at every `ε`, on every labelling, for `F₁`
and `F₂`. -/
theorem evalD_rev_xy (ε : ℂ) (L : List (Finset (Fin 5)))
    (hL : L ∈ ([[{0, 3}], [{0, 3}, {0, 3, 4}], [{0}, {0, 3}], [{0}, {0, 3}, {0, 3, 4}],
      [{0, 4}], [{0, 4}, {0, 3, 4}], [{0}, {0, 4}], [{0}, {0, 4}, {0, 3, 4}]] : List (List (Finset (Fin 5))))) :
    evalD radialDimReg (approxChain (Γ := (ladderG f).rev) σV σH L (disExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ)) ε = 0 := by
  obtain ⟨a0, ax, ay, at'⟩ := quarkAttach_ladder f
  have n0 := gluon_not_hard f {0} (by decide)
  have nt := gluon_not_hard f {0, 3, 4} (by decide)
  have s1 := fun (q : PairProj (ladderG f)) (A : Finset (Fin 5)) (u : Term (ladderG f))
    (h : ∀ e : Fin 12, u.lsub ((ladderG f).g.pair e) = u.lsub e) => lsub_pair_region (Γ := ladderG f) q A u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0, 3}, 6, 1)] (by simpa using ax) (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ fun _ => rfl, .inl ⟨(rungNull_xy h (RungCore.base K l) rfl rfl (.quark (6 : Fin 12) (1 : Fin 12))).1, .inl rfl⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0, 3}, 6, 1), ({0, 3, 4}, 6, 10)] (by simpa using ⟨ax, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ (s1 _ _ _ fun _ => rfl), .inl ⟨(rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide)
      (.quark (6 : Fin 12) (10 : Fin 12))) ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2)
      (.quark (6 : Fin 12) (1 : Fin 12))).1, .inr (.inl rfl)⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 3}, 6, 1)] (by simpa using ⟨a0, ax⟩)
      (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ (s1 _ _ _ fun _ => rfl), .inl ⟨((rungNull_xy h (RungCore.base K l) rfl rfl
      (.quark (6 : Fin 12) (1 : Fin 12))).1).step (.quark (0 : Fin 12) (1 : Fin 12)) n0.2 n0.1, .inl rfl⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 3}, 6, 1), ({0, 3, 4}, 6, 10)] (by simpa using ⟨a0, ax, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ (s1 _ _ _ (s1 _ _ _ fun _ => rfl)), .inl ⟨((rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide)
      (.quark (6 : Fin 12) (10 : Fin 12))) ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2)
      (.quark (6 : Fin 12) (1 : Fin 12))).1).step (.quark (0 : Fin 12) (1 : Fin 12)) n0.2 n0.1, .inr (.inr rfl)⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0, 4}, 0, 10)] (by simpa using ay) (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ fun _ => rfl, .inr ⟨(rungNull_xy h (RungCore.base K l) rfl rfl (.quark (0 : Fin 12) (10 : Fin 12))).2, .inl rfl⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0, 4}, 0, 10), ({0, 3, 4}, 6, 10)] (by simpa using ⟨ay, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ (s1 _ _ _ fun _ => rfl), .inr ⟨(rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide)
      (.quark (6 : Fin 12) (10 : Fin 12))) ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2)
      (.quark (0 : Fin 12) (10 : Fin 12))).2, .inr (.inl rfl)⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 4}, 0, 10)] (by simpa using ⟨a0, ay⟩)
      (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ (s1 _ _ _ fun _ => rfl), .inr ⟨((rungNull_xy h (RungCore.base K l) rfl rfl
      (.quark (0 : Fin 12) (10 : Fin 12))).2).step (.quark (0 : Fin 12) (1 : Fin 12)) n0.1 n0.2, .inl rfl⟩⟩
  · refine evalD_rev_chain_zero ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 4}, 0, 10), ({0, 3, 4}, 6, 10)] (by simpa using ⟨a0, ay, at'⟩)
      (fun R k j h q8 K l hK => ?_) ε
    exact ⟨s1 _ _ _ (s1 _ _ _ (s1 _ _ _ fun _ => rfl)), .inr ⟨((rungNull_xy h ((RungCore.base K l).step (A := {0, 3, 4}) (by decide)
      (.quark (6 : Fin 12) (10 : Fin 12))) ((region_gnum _ _ _ _).1 nt.1) ((region_gnum _ _ _ _).1 nt.2)
      (.quark (0 : Fin 12) (10 : Fin 12))).2).step (.quark (0 : Fin 12) (1 : Fin 12)) n0.1 n0.2, .inr (.inr rfl)⟩⟩

/-- **[P4.h13.anti.n.b2] The terms `T_{T} Γ` and `T_{T} T_{T,x,y} Γ`** of the reversed rung have the values of the rung with the conjugate
target. -/
theorem evalD_rev_top :
    evalD radialDimReg (approxChain (Γ := (ladderG f).rev) σV σH [({0} : Finset (Fin 5))]
        (disExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ)) =
      evalD radialDimReg (approxChain (Γ := ladderG f) σV σH [({0} : Finset (Fin 5))]
        (disExpr th ct (cjTarget T) ((ladderG f).relabel σV σH) i x Q μ)) ∧
    evalD radialDimReg (approxChain (Γ := (ladderG f).rev) σV σH [({0} : Finset (Fin 5)), {0, 3, 4}]
        (disExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ)) =
      evalD radialDimReg (approxChain (Γ := ladderG f) σV σH [({0} : Finset (Fin 5)), {0, 3, 4}]
        (disExpr th ct (cjTarget T) ((ladderG f).relabel σV σH) i x Q μ)) := by
  obtain ⟨a0, -, -, at'⟩ := quarkAttach_ladder f
  have n0 := gluon_not_hard f {0} (by decide)
  have nt := gluon_not_hard f {0, 3, 4} (by decide)
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  constructor
  · refine evalD_rev_chain ct T i x Q μ f σV σH [({0}, 0, 1)] (by simpa using a0) fun R k j h q8 l => ?_
    have F := realForm_ladder h (disKin th ct (cjTarget T) i x Q μ) rfl l k1 k2
    refine ⟨(RungCore.base _ l).step (A := {0}) (by decide) (.quark (0 : Fin 12) (1 : Fin 12)), (region_gnum _ _ _ _).1 n0.1,
      addPair_pairProj_ne_nil _ _, ?_, ?_, fun H hx η d hd => preIntegrandD_ladder_rev h rfl rfl l k2 H hx η hd⟩
    · exact fun e => Option.some_ne_none k (F.two.hard.symm.trans e)
    · intro e
      have := F.shape.symm.trans e
      cases this
  · refine evalD_rev_chain ct T i x Q μ f σV σH [({0}, 0, 1), ({0, 3, 4}, 6, 10)] (by simpa using ⟨a0, at'⟩) fun R k j h q8 l => ?_
    have F := rungForm_top h q8 (disKin th ct (cjTarget T) i x Q μ) rfl l k1 k2
    refine ⟨((RungCore.base _ l).step (A := {0, 3, 4}) (show (0 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)) by decide) (.quark (6 : Fin 12) (10 : Fin 12))).step (A := {0})
      (show (0 : Fin 5) ∈ ({0} : Finset (Fin 5)) by decide)
      (.quark (0 : Fin 12) (1 : Fin 12)), ((region_gnum _ _ _ _).1 n0.1).trans ((region_gnum _ _ _ _).1 nt.1),
      addPair_pairProj_ne_nil _ _, ?_, ?_, fun H hx η d hd => preIntegrandD_rungTT_rev h rfl rfl l H hx η hd⟩
    · exact fun e => Option.some_ne_none k (F.two.hard.symm.trans e)
    · intro e
      have := F.shape.symm.trans e
      cases this

/-! ### The region terms -/

/-- **[P4.h13.anti.n.c1] `C_{T,x} Γ = C_{T,y} Γ = 0` for the antiquark rung**, at every `ε`, on every labelling, for `F₁` and `F₂`. As
[P4.h13.reg.c.u.z]. -/
theorem evalD_regionTerm_rung_xy_anti (R : Region ((ladderG f).rev.relabel σV σH))
    (hR : R.A = ({0, 3} : Finset (Fin 5)).map (β := Fin (ladderG f).rev.g.nV) σV.toEmbedding ∨
      R.A = ({0, 4} : Finset (Fin 5)).map (β := Fin (ladderG f).rev.g.nV) σV.toEmbedding) (ε : ℂ) :
    evalD radialDimReg (regionTermExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ R) ε = 0 := by
  have hD := (isDIS_real f).1.rev.relabel σV σH
  have HS := (rev_hasSkel f).map (CutGraph.relabelIso (ladderG f).rev σV σH)
  obtain ⟨-, sx, sy, st⟩ := skelSet_id
  have hS : ∀ c, skelSet (⇑(CutGraph.relabelIso (ladderG f).rev σV σH).eV ∘ (id : Fin 5 → Fin 5)) c =
      (skelSet (id : Fin 5 → Fin 5) c).map (β := Fin (ladderG f).rev.g.nV) σV.toEmbedding := skelSet_relabel f σV σH
  rcases hR with hR | hR
  · have e : R = skelRegion hD.wf HS ⟨(true, false), by decide⟩ :=
      Subtype.ext (hR.trans (by rw [← sx]; exact (hS _).symm))
    rw [e, regionTermExpr_ladder_x HS hD]
    unfold skelApprox
    rw [hS, hS, sx, st, map_sub, Pi.sub_apply]
    have z1 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0, 3}] (by simp)
    have z2 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0, 3}, {0, 3, 4}] (by simp)
    exact (congrArg₂ (· - ·) z1 z2).trans (sub_zero _)
  · have e : R = skelRegion hD.wf HS ⟨(false, true), by decide⟩ :=
      Subtype.ext (hR.trans (by rw [← sy]; exact (hS _).symm))
    rw [e, regionTermExpr_ladder_y HS hD]
    unfold skelApprox
    rw [hS, hS, sy, st, map_sub, Pi.sub_apply]
    have z1 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0, 4}] (by simp)
    have z2 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0, 4}, {0, 3, 4}] (by simp)
    exact (congrArg₂ (· - ·) z1 z2).trans (sub_zero _)

/-- **[P4.h13.anti.n.c2]** The term `T_{T} Γ` of the antiquark rung is the one of the rung with the conjugate target. -/
theorem targetTermD_ladder_anti :
    targetTermD ct T i x Q μ ((ladderG f).rev.relabel σV σH) = targetTermD ct (cjTarget T) i x Q μ ((ladderG f).relabel σV σH) := by
  have h := (evalD_rev_top ct T i x Q μ f σV σH).1
  have s1 := targetSet_relabel (Γ := ladderG f) σV σH (0 : Fin 5) (ladderG_oneGluonChain f).target
  have s2 := targetSet_relabel (Γ := (ladderG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain f).target
  unfold targetTermD
  rw [s1, s2]
  exact h

variable {x Q} in
/-- **[P4.h13.anti.n.c3]** The region term `C_{T} Γ` of the antiquark rung has near `ε = 0` the value of `T_{T} Γ` on every labelling. As
[P4.h13.reg.c.u.l2]. -/
theorem targetRegionD_ladder_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) :
    targetRegionD ct T i x Q μ ((ladderG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ ((ladderG f).rev.relabel σV σH) := by
  classical
  have hD := (isDIS_real f).1.rev.relabel σV σH
  have HS := (rev_hasSkel f).map (CutGraph.relabelIso (ladderG f).rev σV σH)
  obtain ⟨s0, sx, sy, st⟩ := skelSet_id
  have hS : ∀ c, skelSet (⇑(CutGraph.relabelIso (ladderG f).rev σV σH).eV ∘ (id : Fin 5 → Fin 5)) c =
      (skelSet (id : Fin 5 → Fin 5) c).map (β := Fin (ladderG f).rev.g.nV) σV.toEmbedding := skelSet_relabel f σV σH
  have hset := targetSet_relabel (Γ := (ladderG f).rev) σV σH (0 : Fin 5) (rev_oneGluonChain f).target
  set R₀ := skelRegion hD.wf HS ⟨(false, false), by decide⟩ with hR₀
  have hA : R₀.A = ({0} : Finset (Fin 5)).map (β := Fin (ladderG f).rev.g.nV) σV.toEmbedding := by
    rw [← s0]; exact hS _
  have hf : (Finset.univ.filter fun R : Region ((ladderG f).rev.relabel σV σH) =>
      R.A = Finset.univ.filter fun v => ((ladderG f).rev.relabel σV σH).g.kind v = .target) = {R₀} := by
    ext R
    rw [Finset.mem_filter, Finset.mem_singleton, hset]
    exact ⟨fun h => Subtype.ext (h.2.trans hA.symm), fun h => ⟨Finset.mem_univ _, h ▸ hA⟩⟩
  have h0 : evalD radialDimReg (approxChain (Γ := (ladderG f).rev) σV σH [({0} : Finset (Fin 5)), {0, 3, 4}]
      (disExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    rw [(evalD_rev_top ct T i x Q μ f σV σH).2]
    exact evalD_rung_top i ct (cjTarget T) (collinearScaling_cjTarget hT) μ hx hQ f σV σH
  filter_upwards [h0] with ε hε
  unfold targetRegionD targetTermD
  have hs : (∑ R : Region ((ladderG f).rev.relabel σV σH) with
        R.A = Finset.univ.filter fun v => ((ladderG f).rev.relabel σV σH).g.kind v = .target,
      evalD radialDimReg (regionTermExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ R) ε) =
      evalD radialDimReg (regionTermExpr th ct T ((ladderG f).rev.relabel σV σH) i x Q μ R₀) ε := by
    rw [hf, Finset.sum_singleton]
  refine Eq.trans (by convert hs) ?_
  rw [hR₀, regionTermExpr_ladder_target HS hD]
  unfold skelApprox
  simp only [hS, s0, sx, sy, st, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
  have x1 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0}, {0, 3}] (by simp)
  have x2 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0}, {0, 3}, {0, 3, 4}] (by simp)
  have y1 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0}, {0, 4}] (by simp)
  have y2 := evalD_rev_xy ct T i x Q μ f σV σH ε [{0}, {0, 4}, {0, 3, 4}] (by simp)
  refine (congrArg₂ (· - ·) rfl (congrArg₂ (· + ·) (congrArg₂ (· - ·) x1 x2)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) y1 y2) hε))).trans ?_
  rw [hset]
  simp only [sub_zero, add_zero]

end Labelled

/-- **[P4.h13.anti.n.c4]** The term `T_{T} Γ` of the antiquark rung on every labelling, `F₁` and `F₂`, in Feynman gauge (needed for the
one-loop kernel [P4.h13.o] of the reversed graph). -/
theorem targetTermD_ladder_anti_value (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetTermD ct T i x Q μ ((ladderG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (ladderG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x := by
  rw [targetTermD_ladder_anti]
  refine (evalD_ladder_relabel_all i ren ct (cjTarget T) (collinearScaling_cjTarget hT) hx hx1 hQ hμ μr f σV σH).trans (.of_forall fun ε => ?_)
  dsimp only
  rw [disOneLoop_rev th radialDimReg ct hG f (ladderG f) (gPower_ladder f) i Q μ ε, pdfBare_cjTarget ren T f μr ε]

/-- **[P4.h13.anti.n.c5] The region term `C_{T} Γ` of the antiquark rung** on every labelling, `F₁` and `F₂`, in Feynman gauge:
`StructFn.weight x` times the convolution of the one-loop kernel of the antiquark with its bare tree PDF. As [P4.h13.reg.c.u.l3]. -/
theorem targetRegionD_ladder_value_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetRegionD ct T i x Q μ ((ladderG f).rev.relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.antiquark f) (ladderG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x :=
  (targetRegionD_ladder_relabel_anti ct T i μ f σV σH hT hx hQ).trans
    (targetTermD_ladder_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH)

/-- **[P4.h13.anti.n.c6] The class sum** of the region terms `C_{T} Γ` of the antiquark rung over the labellings, `F₁` and `F₂`, in Feynman
gauge. As [P4.h13.reg.c.u.l4]. -/
theorem sum_targetRegionD_ladder_anti (hG : th.gaugeParam = 1) (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (ladderG f).rev, targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.antiquark f) (ladderG f).rev i Q μ ε) (ren.pdfBare T 0 (.antiquark f) μr ε) x) := by
  have hc : (labellings (ladderG f).rev).card = Nat.factorial 5 * Nat.factorial 12 := by
    rw [← ladderRep_true_eq f]
    exact card_labellings_ladder f f true
  have hv := fun (σV : Equiv.Perm (Fin (ladderG f).rev.g.nV)) (σH : Equiv.Perm (Fin (ladderG f).rev.g.nH)) =>
    targetTermD_ladder_anti_value hG i ren ct T hT hx hx1 hQ hμ μr f σV σH
  have hr := fun (σV : Equiv.Perm (Fin (ladderG f).rev.g.nV)) (σH : Equiv.Perm (Fin (ladderG f).rev.g.nH)) =>
    targetRegionD_ladder_relabel_anti ct T i μ f σV σH hT hx hQ
  generalize (ladderG f).rev = Γ₀ at hc hv hr ⊢
  refine (sum_targetRegionD_eq ct T i x Q μ fun Γ hΓ => ?_).trans (sum_targetTermD_of_relabel hc hv)
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact hr σV σH

end DISFact.RegionReal
