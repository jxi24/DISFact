import DISFact.Assembly.UVStruckCtTarget
import DISFact.Assembly.RouteClass

/-!
# [R.15a.3.p3.s109]–[R.15a.3.p3.s122] Values of the cut-line `ctQuark` graphs

At `ξ = 1` the subtracted dim-reg value [R.15a.3.p2] of every labelling of [P4.h10.a.d11] is `−½ δ₂ · 3! 6!/(4! 8!)` times the
subtracted Born value of its flow, for every `ε`; at `ξ ≠ 1` it is `0`. Summed over the labellings of the four graphs of a
flavour this is `−δ₂ · 3! 6!` times the subtracted Born value.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs DISFact.OrderTwo MeasureTheory Filter Topology Set

section
variable {nf : ℕ}

/-- **[R.15a.3.p3.s109]** The facts [R.15a.3.p3.s100] for every labelling of [P4.h10.a.d11] and every routing. -/
theorem ctRoute_relabel (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) (R : MomentumRouting ((ctG f left anti).relabel σV σH)) :
    CtRoute ((ctG f left anti).relabel σV σH) f anti R (σV (0 : Fin 4)) (σH (leg left anti 0)) (σH (leg left anti 1))
      (σH (leg left anti 2)) (σH (leg left anti 3)) (σH (leg left anti 4)) (σH (0 : Fin 8)) (σH (1 : Fin 8)) := by
  obtain ⟨c, q1, q0, q6, q7, q5⟩ := coeff_ctStruck f left anti R.unrelabel
  have hcl : ∀ j, R.loopCoeff (σH (leg left anti 4)) j = R.unrelabel.loopCoeff (2 : Fin 8) j := by
    intro j; cases left; exacts [rfl, (c j).2.2.1]
  have h2 : ∀ j, R.loopCoeff (σH (leg left anti 2)) j = (if anti then -1 else 1) * R.unrelabel.loopCoeff (2 : Fin 8) j := by
    intro j; cases anti; exacts [(c j).2.2.1.trans (one_mul _).symm, (c j).2.2.2.1.trans (neg_one_mul _).symm]
  have h1 : ∀ j, R.loopCoeff (σH (leg left anti 1)) j = (if anti then -1 else 1) * R.unrelabel.loopCoeff (2 : Fin 8) j := by
    intro j; cases anti; exacts [(one_mul _).symm, (c j).2.2.2.2.1.trans (neg_one_mul _).symm]
  have kcl : R.qCoeff (σH (leg left anti 4)) = R.unrelabel.qCoeff (2 : Fin 8) := by
    cases left; exacts [rfl, q6]
  have k2 : R.qCoeff (σH (leg left anti 2)) = (if anti then -1 else 1) * R.unrelabel.qCoeff (2 : Fin 8) := by
    cases anti; exacts [q6.trans (one_mul _).symm, q7.trans (neg_one_mul _).symm]
  have k1 : R.qCoeff (σH (leg left anti 1)) = (if anti then -1 else 1) * R.unrelabel.qCoeff (2 : Fin 8) := by
    cases anti; exacts [(one_mul _).symm, q5.trans (neg_one_mul _).symm]
  have hvt : ∀ (a : Fin (ctG f left anti).g.nH), (ctG f left anti).g.vtx a ≠ (0 : Fin 4) →
      ((ctG f left anti).relabel σV σH).g.vtx (σH a) ≠ σV (0 : Fin 4) := by
    intro a ha
    rw [relabel_vtx]
    exact σV.injective.ne ha
  exact
    { tgt := fun v => by
        obtain ⟨w, rfl⟩ := σV.surjective v
        rw [relabel_kind]
        exact (target_ctStruck f left anti w).trans σV.injective.eq_iff.symm
      v0 := relabel_vtx _ σV σH (0 : Fin 8)
      v1 := relabel_vtx _ σV σH (1 : Fin 8)
      pv0 := by
        rw [relabel_pair]
        exact hvt _ (show (1 : Fin 4) ≠ 0 by decide)
      nc := hvt _ (by cases left; exacts [(show (1 : Fin 4) ≠ 0 by decide), (show (3 : Fin 4) ≠ 0 by decide)])
      npc := by
        rw [relabel_pair]
        exact hvt _ (by cases left; exacts [(show (3 : Fin 4) ≠ 0 by decide), (show (2 : Fin 4) ≠ 0 by decide)])
      n2 := hvt _ (by cases anti <;> exact (show (3 : Fin 4) ≠ 0 by decide))
      l1 := fun j => (c j).1
      q1 := q1
      l0 := fun j => (c j).2.1.trans (hcl j).symm
      q0 := q0.trans (congrArg (· + -1) kcl.symm)
      l2 := fun j => (h2 j).trans (congrArg _ (hcl j).symm)
      q2 := k2.trans (congrArg _ kcl.symm)
      l3 := funext fun j => (h1 j).trans (h2 j).symm
      q3 := k1.trans k2.symm
      pm := fun j => (hcl j).symm ▸ loopCoeff_two_ctStruck f left anti R.unrelabel j
      eik := fun j => by
        have h := eikCoord_ctStruck f left anti R.unrelabel j
        exact (eikCoord_unrelabel R j).trans h
      sum := fun t t' L N hb hs => sum_ctStruck_relabel f left anti σV σH t t' hb hs L N }

/-- **[R.15a.3.p3.s110]** Every labelling of [P4.h10.a.d11] has a routing, with the photon on the cut line. -/
theorem routing_ctStruck (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) :
    ∃ R, routing ((ctG f left anti).relabel σV σH) = some R ∧ R.qCoeff (σH (leg left anti 4)) = 1 := by
  have hD := ctStruck_isDISBase f left anti
  obtain ⟨R, hR⟩ := exists_routing_relabel (Γ := ctG f left anti) (ctStruck_wf f left anti) (show 0 < 4 by decide)
    (by simp [Fin.sum_univ_succ, qSource, VertexKind.photonFlavor]) (Canon.hasCutWilson_eq_false_of_isDIS hD) σV σH
  refine ⟨R, hR, ?_⟩
  have M := ctRoute_relabel f left anti σV σH R
  have hav := routing_qAvoids_regionUnion_base (hD.relabel σV σH) (ctLine_relabel f left anti σV σH).gPower.le R hR
    (σH (0 : Fin 8)) (by
      rw [M.v0]
      exact (GE.mem_regionUnion_relabel (Γ := ctG f left anti) (σV := σV) (σH := σH) (0 : Fin 4)).mpr
        ((CutGraph.mem_regionUnion (Γ := ctG f left anti) (0 : Fin 4)).mpr
          ⟨⟨_, isRegion_ctStruck f left anti⟩, Finset.mem_singleton_self _⟩))
  have h0 := M.q0
  rw [hav] at h0
  omega

/-- **[R.15a.3.p3.s111]** `T_{0}` of a term on a labelling of [P4.h10.a.d11] is one term, with the pair projection on the
target legs. -/
theorem approxTerm_ctStruck (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) (t : Term ((ctG f left anti).relabel σV σH)) :
    approxTerm (Γ := (ctG f left anti).relabel σV σH) (({(0 : Fin 4)} : Finset (Fin (ctG f left anti).g.nV)).map σV.toEmbedding) t =
      Finsupp.single (addPair (Γ := (ctG f left anti).relabel σV σH) (.quark (σH (0 : Fin 8)) (σH (1 : Fin 8)))
        (kGluonsExcept (Γ := (ctG f left anti).relabel σV σH) {σV (0 : Fin 4)} ∅
        (onShellHard (momProj (Γ := (ctG f left anti).relabel σV σH) {σV (0 : Fin 4)} t)))) 1 := by
  have h1 : quarkAttach (ctG f left anti) ({(0 : Fin 4)} : Finset (Fin 4)) true = {(0 : Fin 8)} := by
    ext h
    cases anti <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  have h2 : quarkAttach (ctG f left anti) ({(0 : Fin 4)} : Finset (Fin 4)) false = {(1 : Fin 8)} := by
    ext h
    cases anti <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  have h := approxTerm_map_of_quark (Γ := ctG f left anti) (σV := σV) (σH := σH) ({(0 : Fin 4)} : Finset (Fin 4)) h1 h2 t
  exact h.trans (congrArg (fun B : Finset (Fin ((ctG f left anti).relabel σV σH).g.nV) =>
    Finsupp.single (addPair (Γ := (ctG f left anti).relabel σV σH) (.quark (σH (0 : Fin 8)) (σH (1 : Fin 8)))
      (kGluonsExcept (Γ := (ctG f left anti).relabel σV σH) B ∅
        (onShellHard (momProj (Γ := (ctG f left anti).relabel σV σH) B t)))) (1 : ℂ))
    (Finset.map_singleton σV.toEmbedding (0 : Fin 4)))

/-- **[R.15a.3.p3.s112]** The pair projection [GE.E26d] sits on the ends of the open chain, along the flow. -/
theorem pairFlow_ctStruck (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) :
    pairFlow (Γ := (ctG f left anti).relabel σV σH) (.quark (σH (0 : Fin 8)) (σH (1 : Fin 8))) =
        .quark (σH (leg left anti 0)) (((ctG f left anti).relabel σV σH).g.pair (σH (leg left anti 3))) ∧
      pairOnTargets (Γ := (ctG f left anti).relabel σV σH) [σH (leg left anti 0), σH (leg left anti 1),
        σH (leg left anti 2), σH (leg left anti 3)] [.quark (σH (0 : Fin 8)) (σH (1 : Fin 8))] = true := by
  have hp : ((ctG f left anti).relabel σV σH).g.pair (σH (leg left anti 3)) = σH (if anti then (0 : Fin 8) else (1 : Fin 8)) :=
    (relabel_pair _ σV σH (leg left anti 3)).trans (by cases anti <;> rfl)
  have hf0 : ((ctG f left anti).relabel σV σH).g.field (σH (0 : Fin 8)) = (ctG f left anti).g.field (0 : Fin 8) :=
    relabel_field _ σV σH (0 : Fin 8)
  rw [hp]
  constructor
  · cases anti <;> simp only [pairFlow, hf0] <;> rfl
  · cases anti
    · change ((((σH (0 : Fin 8) == σH (leg left false 0)) || _) && (_ || (σH (1 : Fin 8) ==
        ((ctG f left false).relabel σV σH).g.pair (σH (leg left false 3))))) || _) = true
      rw [hp]
      simp [leg]
    · change (_ || ((_ || (σH (0 : Fin 8) == ((ctG f left true).relabel σV σH).g.pair (σH (leg left true 3)))) &&
        ((σH (1 : Fin 8) == σH (leg left true 0)) || _))) = true
      rw [hp]
      simp [leg]

/-- **[R.15a.3.p3.s113]** Coupling factor and counterterm coefficient on every labelling. -/
theorem coeff_factor_ctStruck (f : Fin nf) (left anti : Bool) (σV : Equiv.Perm (Fin (ctG f left anti).g.nV))
    (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) (t : Term ((ctG f left anti).relabel σV σH)) (μ : ℝ) (ε : ℂ) :
    ctCoeff t ε * FR.couplingFactor μ ε (((ctG f left anti).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (ctG f left anti).relabel σV σH)) = t.kin.ct (.ctQuark f 1) ε := by
  have h1 : ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε :=
    (ctCoeff_relabel _ σV σH t (Term.base t.kin t.route.unrelabel) rfl ε).trans
      (ctCoeff_single (Γ := ctG f left anti) (Term.base t.kin t.route.unrelabel) (3 : Fin 4) rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  have h2 : FR.couplingFactor μ ε ((ctG f left anti).g.gPower - 2 * ctOrderSum (Γ := ctG f left anti)) = 1 := by
    simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  rw [couplingFactor_relabel, h1, h2, mul_one]

end

section
variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {left anti : Bool} {h0 x1 x2 h3 cl : Fin Γ.g.nH}

/-- **[R.15a.3.p3.s114] Value [GE.15r] of a term of a cut-line `ctQuark` graph at `ξ = 1`**: half the integral of its residue
term, which is a constant in `η`. -/
theorem termEvalDBare_ctLine (D : DimReg) (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ)
    (hl : t.route.loopCoeff x1 = t.route.loopCoeff x2) (hq : t.route.qCoeff x1 = t.route.qCoeff x2)
    (hc : t.pdfCt = none) (hk : t.kin.pdf = none) (hξ : t.kin.gaugeParam = 1) (hS : hardShape t.route = .tree) (ε V : ℂ)
    (hV : ∀ η, ∫ ℓ, termEvalDAt (t.withRes (ctRes left anti x1 x2)) false 0 0 ℓ η ε = V) :
    termEvalDBare D t ε =
      (1 / 2 : ℂ) * (ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * V) := by
  unfold termEvalDBare
  rw [ite_eq_left (by simp [onShellInsertion_ctLine S t hl hq])]
  unfold struckValueD
  rw [ite_eq_right (by simp [hc, hk, hξ]), struckCt_ctLine S t hl hq]
  dsimp only
  have hS' : hardShape (t.withRes (ctRes left anti x1 x2)).route = .tree := hS
  rw [hS', pinMeasure_of_none _ (pinPlus_dis (t.withRes (ctRes left anti x1 x2)) hk)]
  dsimp only
  simp only [hV]
  rw [tendsto_const_nhds.limUnder_eq]
  rfl

/-- **[R.15a.3.p3.s114a]** [R.15a.3.p3.s114] for the base term. -/
theorem termEvalDBare_ctRes (D : DimReg) (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ}
    {vT : Fin Γ.g.nV} {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (k : Kin nf)
    (hk : k.pdf = none) (hξ : k.gaugeParam = 1) (hS : hardShape R = .tree) (ε : ℂ) :
    termEvalDBare D (Term.base k R) ε = (1 / 2 : ℂ) * (ctCoeff (Term.base k R) ε *
      FR.couplingFactor k.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        (-ctRatio * (handbagConst * ∫ p, flowVal anti k f (4 - 2 * ε) p))) :=
  termEvalDBare_ctLine D S (Term.base k R) M.l3 M.q3 rfl hk hξ hS ε _ fun η => integral_ctRes S M k hk η ε

/-- **[R.15a.3.p3.s114b]** [R.15a.3.p3.s114] for the approximated term. -/
theorem termEvalDBare_ctApp (D : DimReg) (S : CtLine Γ f left anti h0 x1 x2 h3 cl) {R : MomentumRouting Γ}
    {vT : Fin Γ.g.nV} {a0 a1 : Fin Γ.g.nH} (M : CtRoute Γ f anti R vT h0 x1 x2 h3 cl a0 a1) (hqc : R.qCoeff cl = 1)
    (k : Kin nf) (hk : k.pdf = none) (hξ : k.gaugeParam = 1) (hS : hardShape R = .tree) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) {P : PairProj Γ} (hfl : pairFlow P = .quark h0 (Γ.g.pair h3))
    (hon : pairOnTargets [h0, x1, x2, h3] [P] = true) (ε : ℂ) :
    termEvalDBare D (addPair P (kGluonsExcept {vT} ∅ (onShellHard (momProj {vT} (Term.base k R))))) ε =
      (1 / 2 : ℂ) * (ctCoeff (Term.base k R) ε *
        FR.couplingFactor k.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        (-ctRatio * (((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (flowDens k.T anti f) (4 - 2 * ε) p))) :=
  termEvalDBare_ctLine D S (addPair P (kGluonsExcept {vT} ∅ (onShellHard (momProj {vT} (Term.base k R)))))
    M.l3 M.q3 rfl hk hξ hS ε _ fun η => integral_ctApp S M hqc k hk hq hq' hfl hon η ε

/-- **[R.15a.3.p3.s115]** At `ξ ≠ 1` the value [GE.15r] is `0` (B94). -/
theorem termEvalDBare_ctLine_zero (D : DimReg) (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ)
    (hl : t.route.loopCoeff x1 = t.route.loopCoeff x2) (hq : t.route.qCoeff x1 = t.route.qCoeff x2)
    (hξ : t.kin.gaugeParam ≠ 1) (ε : ℂ) : termEvalDBare D t ε = 0 := by
  unfold termEvalDBare
  rw [ite_eq_left (by simp [onShellInsertion_ctLine S t hl hq])]
  unfold struckValueD
  rw [ite_eq_left (by simp [hξ])]

end

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s116a]** The two flows are the contractions [R.15a.3.p2j.h110] and [R.15a.3.p2m.h96]. -/
theorem flowVal_eq {nf : ℕ} (k : Kin nf) (f : Fin nf) (d : ℂ) (p : LF.Momentum) :
    flowVal false k f d p = ctCurrentVal k f d p ∧ flowVal true k f d p = antiCtCurrentVal k f d p :=
  ⟨rfl, rfl⟩

/-- **[R.15a.3.p3.s116]** The subtracted Born value of a flow by the integrals of [R.15a.3.p2.v122]. -/
theorem bornSub1_eq_flow (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (anti : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    bornSub1 ct T (!anti) f i x Q μr ε =
      (handbagConst * ∫ p, flowVal anti (disKin th ct T i x Q μr) f (4 - 2 * ε) p) -
        ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (flowDens T anti f) (4 - 2 * ε) p := by
  cases anti
  · obtain ⟨h1, h2⟩ := evalD_handbag_eq radialDimReg ct T f i x Q μr ε
    simp only [(flowVal_eq _ _ _ _).1, show flowDens T false f = T.treeQuarkDensity f from rfl]
    rw [← h1, ← h2]
    rfl
  · obtain ⟨h1, h2⟩ := evalD_antiHandbagB_eq radialDimReg ct T f i x Q μr ε
    simp only [(flowVal_eq _ _ _ _).2, show flowDens T true f = T.treeAntiquarkDensity f from rfl]
    rw [← h1, ← h2]
    rfl

/-- **[R.15a.3.p3.s117a]** Rewriting the prefactor of [R.15a.3.p3.s114]. -/
theorem half_mul_congr {v a c V : ℂ} (h1 : v = (1 / 2 : ℂ) * (a * V)) (h2 : a = c) : v = (1 / 2 : ℂ) * (c * V) := by
  rw [h1, h2]

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p3.s117] Both dim-reg values of every labelling**, for every `ε` at `ξ = 1`, and `0` at `ξ ≠ 1`. -/
theorem evalD_ctStruck (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (ctG f left anti).g.nV)) (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) (i : StructFn)
    (x Q μr : ℝ) (ε : ℂ) :
    (th.gaugeParam = 1 →
      evalD radialDimReg (disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr) ε =
        (1 / 2 : ℂ) * (ct (.ctQuark f 1) ε * (-ctRatio *
          (handbagConst * ∫ p, flowVal anti (disKin th ct T i x Q μr) f (4 - 2 * ε) p))) ∧
      evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Γ := (ctG f left anti).relabel σV σH) (({(0 : Fin 4)} : Finset (Fin (ctG f left anti).g.nV)).map σV.toEmbedding))
          (disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr)) ε =
        (1 / 2 : ℂ) * (ct (.ctQuark f 1) ε * (-ctRatio * (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (flowDens T anti f) (4 - 2 * ε) p)))) ∧
    (th.gaugeParam ≠ 1 →
      evalD radialDimReg (disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr) ε = 0 ∧
      evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Γ := (ctG f left anti).relabel σV σH) (({(0 : Fin 4)} : Finset (Fin (ctG f left anti).g.nV)).map σV.toEmbedding))
          (disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr)) ε = 0) := by
  obtain ⟨R, hR, hqc⟩ := routing_ctStruck f left anti σV σH
  have S := ctLine_relabel f left anti σV σH
  have M := ctRoute_relabel f left anti σV σH R
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hC : ∀ j, R.loopCoeff (σH (0 : Fin 8)) j ≠ 0 := fun j => by
    rw [M.l0 j]; rcases M.pm j with h | h <;> simp [h]
  have hT : ((ctG f left anti).relabel σV σH).g.kind (((ctG f left anti).relabel σV σH).g.vtx (σH (0 : Fin 8))) = .target :=
    (M.tgt _).2 M.v0
  have hfix : ((ctG f left anti).relabel σV σH).g.pair (σH (0 : Fin 8)) ≠ σH (0 : Fin 8) := fun e =>
    M.pv0 ((congrArg ((ctG f left anti).relabel σV σH).g.vtx e).trans M.v0)
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target' R _ hT hfix hC
  have hS : hardShape R = .tree := hardShape_eq_tree_of R S.loops _ hT hC
  have e1 : disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr = Finsupp.single (Term.base k R) 1 := by
    rw [disExpr, hR]
    simp only
    rw [hu, base_with_uvSub_nil]
  obtain ⟨hfl, hon⟩ := pairFlow_ctStruck f left anti σV σH
  rw [e1, Finsupp.linearCombination_single, one_smul, approxTerm_ctStruck, evalD_single, evalD_single,
    termEvalD_of_pdfCt_none _ _ rfl, termEvalD_of_pdfCt_none _ _ rfl, one_smul, one_smul]
  refine ⟨fun hξ => ⟨?_, ?_⟩, fun hξ => ⟨?_, ?_⟩⟩
  · exact half_mul_congr (termEvalDBare_ctRes radialDimReg S M k hk hξ hS ε)
      (coeff_factor_ctStruck f left anti σV σH (Term.base k R) k.μ ε)
  · have hq : k.q.perp = 0 := by simp [hkdef, disKin, Kin.q, photonMom]
    have hq' : (factorKin k).q.perp = 0 := rfl
    exact half_mul_congr (termEvalDBare_ctApp radialDimReg S M hqc k hk hξ hS hq hq' hfl hon ε)
      (coeff_factor_ctStruck f left anti σV σH (Term.base k R) k.μ ε)
  · exact termEvalDBare_ctLine_zero radialDimReg S (Term.base k R) M.l3 M.q3 hξ ε
  · exact termEvalDBare_ctLine_zero radialDimReg S _ M.l3 M.q3 hξ ε

/-- **[R.15a.3.p3.s118a] Subtracted value of a relabelled cut-line `ctQuark` graph**, for every `ε`: `−½ δ₂` times
the subtracted Born value of the flow (times the ratio of the labelling factors) at `ξ = 1`, and `0` at `ξ ≠ 1`. -/
theorem remainderUVValueD_ctG (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (ctG f left anti).g.nV)) (σH : Equiv.Perm (Fin (ctG f left anti).g.nH)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    (th.gaugeParam = 1 → remainderUVValueD radialDimReg th ct T ((ctG f left anti).relabel σV σH) i x Q μr ε =
      -(1 / 2 : ℂ) * ctRatio * (ct (.ctQuark f 1) ε * bornSub1 ct T (!anti) f i x Q μr ε)) ∧
    (th.gaugeParam ≠ 1 → remainderUVValueD radialDimReg th ct T ((ctG f left anti).relabel σV σH) i x Q μr ε = 0) := by
  have hct : hasCt (Γ := (ctG f left anti).relabel σV σH) = true := by
    rw [hasCt_relabel]
    unfold hasCt
    exact List.any_eq_true.mpr ⟨(3 : Fin 4), List.mem_finRange _, rfl⟩
  have h0 : remainderUVValueD radialDimReg th ct T ((ctG f left anti).relabel σV σH) i x Q μr ε =
      evalD radialDimReg (disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr) ε -
        evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Γ := (ctG f left anti).relabel σV σH) (({(0 : Fin 4)} : Finset (Fin (ctG f left anti).g.nV)).map σV.toEmbedding))
          (disExpr th ct T ((ctG f left anti).relabel σV σH) i x Q μr)) ε :=
    (remainderUVValueD_ct_eq ct T hct i x Q μr ε).trans (congrArg _
      (sum_regionTerm_relabel_of_unique radialDimReg ct T (ctG f left anti) σV σH (isRegion_ctStruck f left anti)
        (region_ctStruck f left anti) i x Q μr ε))
  obtain ⟨g1, g2⟩ := evalD_ctStruck ct T f left anti σV σH i x Q μr ε
  refine ⟨fun hξ => ?_, fun hξ => ?_⟩
  · obtain ⟨a, b⟩ := g1 hξ
    refine (h0.trans (congrArg₂ (fun u v : ℂ => u - v) a b)).trans ?_
    rw [bornSub1_eq_flow]
    ring
  · obtain ⟨a, b⟩ := g2 hξ
    exact (h0.trans (congrArg₂ (fun u v : ℂ => u - v) a b)).trans (sub_zero 0)

/-- **[R.15a.3.p3.s118] Subtracted value of every labelling of the cut-line `ctQuark` graphs**, for every `ε`: `−½ δ₂` times
the subtracted Born value of the flow (times the ratio of the labelling factors) at `ξ = 1`, and `0` at `ξ ≠ 1`. -/
theorem remainderUVValueD_ctStruck (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ labellings (ctStruck f left anti)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    (th.gaugeParam = 1 → remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
      -(1 / 2 : ℂ) * ctRatio * (ct (.ctQuark f 1) ε * bornSub1 ct T (!anti) f i x Q μr ε)) ∧
    (th.gaugeParam ≠ 1 → remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = 0) := by
  simp only [labellings, Finset.mem_image] at hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := hΓ
  exact remainderUVValueD_ctG ct T f left anti σV σH i x Q μr ε

/-- **[R.15a.3.p3.s119]** [P4.h10.a.d11] has `4! 8!` labellings. -/
theorem card_labellings_ctStruck {nf : ℕ} (f : Fin nf) (left anti : Bool) :
    (labellings (ctStruck f left anti)).card = Nat.factorial 4 * Nat.factorial 8 := by
  refine card_labellings_of_rigid_incidence (ctG f left anti) ?_ ?_
  · intro v w
    cases left <;> fin_cases v <;> fin_cases w <;> simp
  · intro a b h1 h2 _
    exact (by decide : ∀ a b : Fin 8, (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4) a = (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4) b →
      (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4) ((![3, 4, 7, 0, 1, 6, 5, 2] : Fin 8 → Fin 8) a) =
        (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4) ((![3, 4, 7, 0, 1, 6, 5, 2] : Fin 8 → Fin 8) b) → a = b) a b h1 h2

/-- **[R.15a.3.p3.s120] The four cut-line `ctQuark` classes of one flavour at `ξ = 1`**, for every `ε`: `−δ₂ · 3! 6!` times
the subtracted Born value [R.15a.3.p2.v133a]. -/
theorem sum_ctStruck_flavour (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (ctStruck f left anti),
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
      ren.ct (.ctQuark f 1) ε * (-((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr ε) := by
  have h : ∀ left anti : Bool, ∑ Γ ∈ labellings (ctStruck f left anti),
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
      -(1 / 2 : ℂ) * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) *
        (ren.ct (.ctQuark f 1) ε * bornSub1 ren.ct T (!anti) f i x Q μr ε) := by
    intro left anti
    refine (sum_labellings_const (card_labellings_ctStruck f left anti) fun Γ hΓ =>
      (remainderUVValueD_ctStruck ren.ct T f left anti hΓ i x Q μr ε).1 hξ).trans ?_
    have hr : ((Nat.factorial 4 * Nat.factorial 8 : ℕ) : ℂ) * ctRatio = ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) := by
      norm_num [ctRatio, Nat.factorial]
    rw [← hr]
    ring
  simp only [h, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  rw [← bornSub1_add]
  ring

/-- **[R.15a.3.p3.s121]** At `ξ ≠ 1` the cut-line `ctQuark` classes vanish. -/
theorem sum_ctStruck_eq_zero (hξ : th.gaugeParam ≠ 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (left anti : Bool) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ labellings (ctStruck f left anti), remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = 0 :=
  Finset.sum_eq_zero fun _ hΓ => (remainderUVValueD_ctStruck ct T f left anti hΓ i x Q μr ε).2 hξ

/-- **[R.15a.3.p3.s122] The counterterm side of [R.15a.3.p3] near `ε = 0`**: `δ₂(ε)` times `−3! 6! Σ_f` of the subtracted Born
values. -/
theorem eventually_sum_ctStruck_eq (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hfin : ren.FiniteFor T 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ f, ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (ctStruck f left anti),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        SE.msbarDelta2 th.gaugeParam ε *
          ∑ f, -((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr ε := by
  have hct : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf,
      ren.ct (.ctQuark f 1) ε = SE.msbarDelta2 th.gaugeParam ε :=
    Filter.eventually_all.2 fun f => (ct_oneLoop_eq_msbarDelta2 ren hren hfin f).mono fun ε h => h.2
  filter_upwards [hct] with ε hε
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_ctStruck_flavour hξ, hε f]

end DISFact.CtStruck
