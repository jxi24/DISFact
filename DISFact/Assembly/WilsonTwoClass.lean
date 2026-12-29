import DISFact.Assembly.WilsonTwoIntegral
import DISFact.Assembly.OrderTwoFiniteEpsSum
import DISFact.Assembly.OrderTwoRegionList

/-!
# [P4.h12.b] Values and class sums of the graphs with two target K gluons

The region term of every labelling of `wilD` and the value of every labelling of `wilG` are constants times the pole limit of
[P4.h12.b.i.d1], given that the pre-integrands transport along relabellings ([P4.h12.b.k.d1], [P4.h12.b.k.d2]). The class sums give
`RegionWClass` [P4.h15.c.d4].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.HardKernelReal (targetTermD targetSet_relabel)
open _root_.DISFact.GE CtGraphs OrderOne MeasureTheory Filter Topology CutGraph

variable {nf : ℕ}

/-- **[P4.h12.b.k.d1]** The pre-integrand of the projected DIS graph transports along every relabelling. -/
def TransportsD (f : Fin nf) (anti : Bool) (c : Option Bool) : Prop :=
  ∀ (σV : Equiv.Perm (Fin (wilD f anti (c.getD true) (c.getD false)).g.nV))
    (σH : Equiv.Perm (Fin (wilD f anti (c.getD true) (c.getD false)).g.nH)) (k : Kin nf), k.pdf = none →
    ∀ (R : MomentumRouting ((wilD f anti (c.getD true) (c.getD false)).relabel σV σH))
      (L : FullLoop (wilD f anti (c.getD true) (c.getD false))) (η : ℝ) (d : ℂ),
      preIntegrandD (projTerm (Γ := (wilD f anti (c.getD true) (c.getD false)).relabel σV σH)
        (.quark (σH (0 : Fin 14)) (σH (1 : Fin 14)))
        ((({0} : Finset (Fin 5)) : Finset (Fin (wilD f anti (c.getD true) (c.getD false)).g.nV)).map σV.toEmbedding) k R)
          ⟨0, L, 0, true⟩ η d = preIntegrandD (wilTerm f anti c k R.unrelabel) ⟨0, L, 0, true⟩ η d

/-- **[P4.h12.b.k.d2]** The pre-integrand of the PDF graph transports along every relabelling. -/
def TransportsG (f : Fin nf) (anti : Bool) (c : Option Bool) : Prop :=
  ∀ (σV : Equiv.Perm (Fin (wilG f anti c).g.nV)) (σH : Equiv.Perm (Fin (wilG f anti c).g.nH)) (k : Kin nf) (ξ : ℝ),
    k.pdf = some (ladderParton f anti, ξ) → ∀ (R : MomentumRouting ((wilG f anti c).relabel σV σH)) (L : FullLoop (wilG f anti c))
      (η : ℝ) (d : ℂ), preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d

/-! ### The DIS graph -/

/-- **[P4.h12.b.k1]** The target alone is a region of `wilD`. -/
theorem isRegion_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) :
    (wilD f anti (c.getD true) (c.getD false)).IsRegion ({0} : Finset (Fin 5)) :=
  isRegion_repGraphW f anti (c.getD true) (c.getD false) ![true, false, false, false, false]
    (by rcases c with _ | _ | _ <;> decide +kernel) ({0} : Finset (Fin 5)) (by intro v; fin_cases v <;> simp)

/-- **[P4.h12.b.k2]** Quark lines at the target. -/
theorem quarkAttach_wilD (f : Fin nf) (anti sx sy : Bool) :
    quarkAttach (wilD f anti sx sy) ({0} : Finset (Fin 5)) true = {(0 : Fin 14)} ∧
      quarkAttach (wilD f anti sx sy) ({0} : Finset (Fin 5)) false = {(1 : Fin 14)} := by
  constructor <;> ext h <;> cases anti <;> fin_cases h <;>
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] <;>
    simp [CutGraph.isQuarkLike, FieldKind.dual]

/-- **[P4.h12.b.k3]** No on-shell insertion: no uncut line carries the momentum of the cut line. -/
theorem onShellInsertion_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) : onShellInsertion (Term.base k R) = false := by
  have H := rowData_wilD f anti c R
  have hL := (loops_two f anti c).1
  have hne : ∀ (a b : Fin 14), (∃ i, tabD c a i ≠ tabD c b i) → (∃ i, tabD c a i ≠ -tabD c b i) →
      ¬ ((∀ x, R.loopCoeff a x = R.loopCoeff b x) ∨ ∀ x, R.loopCoeff a x = -R.loopCoeff b x) := by
    have ev : ∀ (a : Fin 14) (i : Fin 3), ∑ x, R.loopCoeff a x * tabD c (R.coord x) i = tabD c a i := by
      intro a i
      have h1 : ∀ x, R.loopCoeff a x * tabD c (R.coord x) i = ∑ m, tabD c a m * (R.loopCoeff (rowsD c m) x * tabD c (R.coord x) i) := by
        intro x
        rw [H a x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      simp only [h1]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, H.inv hL]
      simp
    rintro a b ⟨i, hi⟩ ⟨i', hi'⟩ (h | h)
    · exact hi (by rw [← ev a i, ← ev b i]; exact Finset.sum_congr rfl fun x _ => by rw [h x])
    · refine hi' ?_
      rw [← ev a i', ← ev b i', ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [h x]; ring
  rw [Bool.eq_false_iff]
  intro HH
  unfold onShellInsertion at HH
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, true_implies] at HH
  obtain ⟨h, ⟨⟨⟨c1, c2⟩, c3⟩, -⟩, h', ⟨c5, -⟩, hs⟩ := HH
  have hcase : (∃ i, tabD c h i ≠ tabD c h' i) ∧ ∃ i, tabD c h i ≠ -tabD c h' i := by
    revert c1 c2 c3 c5
    clear hs hne H
    change Fin 14 at h h'
    rcases c with _ | _ | _ <;> fin_cases h <;> fin_cases h' <;>
      simp (config := {decide := true}) [Canon.isCut]
  refine hne h h' hcase.1 hcase.2 ?_
  rcases hs with hs | hs
  · exact Or.inl fun x => beq_iff_eq.1 (hs.1 x)
  · exact Or.inr fun x => (beq_iff_eq.1 (hs.1 x)).trans (congrFun (R.pair_loop h') x)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.k4] Region term with two target K gluons, every labelling:** `weight(x)` times Born times the pole limit. -/
theorem targetTermD_wilD {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : TwoGluonPoleRegular T)
    (f : Fin th.nf) (anti : Bool) (c : Option Bool) (hD : TransportsD f anti c)
    (σV : Equiv.Perm (Fin (wilD f anti (c.getD true) (c.getD false)).g.nV))
    (σH : Equiv.Perm (Fin (wilD f anti (c.getD true) (c.getD false)).g.nH)) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (μ : ℝ) (hQ : Q ≠ 0) {ε : ℂ} (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    targetTermD ct T i x Q μ ((wilD f anti (c.getD true) (c.getD false)).relabel σV σH) ε =
      FR.couplingFactor μ ε 2 * (((2 * Real.pi : ℂ) ^ 12)⁻¹ * twoConst *
        ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
          limUnder (𝓝[>] (0 : ℝ)) (poleInt T f anti c (x * T.Pplus))) := by
  let Γ := wilD f anti (c.getD true) (c.getD false)
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 5))
  have hP := T.Pplus_pos
  have hmem := (Set.Finite.mem_toFinset _).mp ((OrderTwoShape.wilson c).graph_mem_disGraphs f f anti)
  have hDis : Γ.IsDIS := hmem.1
  have hgP : Γ.g.gPower = 2 := hmem.2
  have hg : Γ.g.gPower ≤ 2 := hgP.le
  have hA : Γ.IsRegion A := isRegion_wilD f anti c
  have hV : 0 < Γ.g.nV := by simp [Γ]
  have hq : ∑ v, qSource Γ v = 0 := by
    simp [Γ, qSource, Fin.sum_univ_succ, VertexKind.photonFlavor]
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hDis.toIsDISBase
  have hfix : ∀ h, Γ.g.pair h ≠ h := by intro h; fin_cases h <;> simp (config := {decide := true}) [Γ]
  have hfixR : ∀ h, (Γ.relabel σV σH).g.pair h ≠ h := by
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [relabel_pair]
    exact fun e => hfix a (σH.injective e)
  obtain ⟨R, hR⟩ := exists_routing_relabel hDis.wf hV hq hW σV σH
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  obtain ⟨hfq, hfP⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have hqm : 0 < (factorKin k).q.minus := by rw [hfq]; positivity
  have hsp : TargetSpans R := targetSpans_of_unrelabel R (targetSpans_wilD f anti c _)
  obtain ⟨hAl, hAr⟩ := quarkAttach_wilD f anti (c.getD true) (c.getD false)
  have h1 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A true
  have h2 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A false
  erw [hAl] at h1
  erw [hAr] at h2
  have h1' : (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) true).toList = [σH (0 : Fin 14)] := by
    erw [h1, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have h2' : (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) false).toList = [σH (1 : Fin 14)] := by
    erw [h2, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have hplus : -(factorKin k).q.plus = x * T.Pplus := (congrArg (fun q : LC => -q.plus) hfq).trans (neg_neg _)
  have hA0 : 0 < -(factorKin k).q.plus := by rw [hplus]; positivity
  have hAP : -(factorKin k).q.plus < k.T.Pplus := by
    rw [hplus]; change x * T.Pplus < T.Pplus; nlinarith
  have hset : (Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target) = A.map σV.toEmbedding :=
    targetSet_relabel σV σH (0 : Fin 5) (by intro v; fin_cases v <;> simp [Γ])
  unfold targetTermD
  erw [hset]
  refine (evalD_approx_disExpr_of_tree radialDimReg ct T i x Q μ hR (hardShape_eq_tree_of_spans hsp)
    (uvSubsOf_eq_nil_of_spans hfixR hsp) _ (σH (0 : Fin 14)) (σH (1 : Fin 14)) h1' h2'
    (by rw [onShellInsertion_unrelabel]; exact onShellInsertion_wilD f anti c _ _) ε).trans ?_
  have hct : ctCoeff (Term.base (disKin th ct T i x Q μ) R) ε = 1 := by
    rw [ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R.unrelabel) rfl]
    have h : ∀ v : Fin 5, (Γ.g.kind v).ctOrder = none := by intro v; fin_cases v <;> rfl
    exact Finset.prod_eq_one fun v _ => by rw [show (Γ.g.kind v).ctOrder = none from h v]
  have hord : ctOrderSum (Γ := Γ) = 0 := by
    refine (Fin.sum_univ_five _).trans ?_
    simp [VertexKind.ctOrder, Γ]
  rw [hct, one_mul, couplingFactor_relabel, hord, hgP]
  refine congrArg (FR.couplingFactor μ ε 2 * ·) ?_
  -- relabelled term and the term of the pulled-back routing
  have hcr := (cutReps_two f anti c).1
  have hcR := cutReps_relabel_singleton (σV := σV) (σH := σH) hcr
  have hone : (cutReps (Γ := Γ)).length = 1 := by rw [hcr]; rfl
  have honeR : (cutReps (Γ := Γ.relabel σV σH)).length = 1 := by rw [hcR]; rfl
  have hTl := targetLoop_base_unrelabel k R
  have hs : solveLoops (Term.base k R) = solveLoops (Term.base k R.unrelabel) := by
    have hlen : ∀ {G : CutGraph th.nf} (t : Term G), (cutReps (Γ := G)).length = 1 → (solveLoops t).length ≤ 1 := by
      intro G t h
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h
      rw [solveLoops_of_oneCut t hc]
      rcases solveStep_cases t ([c].filterMap (coordLoop t)) [] c with h | ⟨j, -, h⟩ <;> simp [h]
    have hlist : ∀ {α : Type} (a b : List α), a.head? = b.head? → a.length ≤ 1 → b.length ≤ 1 → a = b := by
      intro α a b h l1 l2
      rcases a with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> rcases b with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp_all
    simp only [targetLoop, hone, honeR, ite_true] at hTl
    exact hlist _ _ hTl (hlen (Term.base k R) honeR) (hlen (Term.base k R.unrelabel) hone)
  have ht : ∀ (ℓ : LoopMomenta Γ) (η : ℝ),
      termEvalDAt (projTerm (Γ := Γ.relabel σV σH) (.quark (σH (0 : Fin 14)) (σH (1 : Fin 14))) (A.map σV.toEmbedding) k R)
        false 0 0 ℓ η ε = termEvalDAt (wilTerm f anti c k R.unrelabel) false 0 0 ℓ η ε := fun ℓ η =>
    termEvalDAt_unrelabel_of (wilTerm f anti c k R.unrelabel)
      (projTerm (Γ := Γ.relabel σV σH) (.quark (σH (0 : Fin 14)) (σH (1 : Fin 14))) (A.map σV.toEmbedding) k R) rfl rfl
      (by rw [hcR, hcr]; rfl) hs (hardPlus_approx_relabel k R A (0 : Fin 14) (1 : Fin 14))
      (cutTerm_of_length_le_one _ hone.le) (cutTerm_of_length_le_one _ honeR.le)
      (fun h L => propMom_approx_relabel k R A (0 : Fin 14) (1 : Fin 14) h L)
      (fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R A (0 : Fin 14) (1 : Fin 14) h L) ℓ η ε
      fun L => hD σV σH k hk R L η _
  have hq0 : ∀ h, Γ.g.vtx h = (0 : Fin 5) → R.unrelabel.qCoeff h = 0 := fun h hh => by
    refine routing_qAvoids_regionUnion (hDis.relabel σV σH) (by rw [CutGraph.gPower_relabel]; exact hg) R hR (σH h)
      ((CutGraph.mem_regionUnion _).mpr ⟨⟨A.map σV.toEmbedding, (CutGraph.relabelIso Γ σV σH).isRegion_map hA⟩, ?_⟩)
    erw [relabel_vtx]
    exact Finset.mem_map_of_mem _ (Finset.mem_singleton.2 hh)
  have hborn : (Real.pi : ℂ) / (factorKin k).q.minus * (1 / (4 * Real.pi : ℂ) *
      Matrix.trace (wardBorn (factorKin k) f (4 - 2 * ε) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) := by
    have hb := bornHardMatrix_cut_weight T.Pplus x Q i (4 - 2 * ε) (th.charge f) hP.ne' hx.ne' hQ hε
    dsimp only at hb
    rw [← hb, ← mul_assoc]
    unfold wardBorn
    dsimp only
    rw [hfq, hfP]
    change (Real.pi : ℂ) / _ * _ * Matrix.trace (((-(photonSplit _ _ _ Q i).1) •
      ((th.charge f : ℂ) ^ 2 • _) + (photonSplit _ _ _ Q i).2 • ((th.charge f : ℂ) ^ 2 • _)) * _) = _
    rw [smul_add, smul_comm ((th.charge f : ℂ) ^ 2) (-_), smul_comm ((th.charge f : ℂ) ^ 2) _]
  refine limUnder_twoSlice hT f anti c (A := x * T.Pplus) (by positivity) (by nlinarith) _
    (r := 2 * (factorKin k).q.minus) (by positivity) fun η hη => ?_
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => ht ℓ η)).trans
    ((integral_wilTerm f anti c k hk hT (by simp [k, disKin, Kin.q, photonMom]) hqm (by rw [hfq]) hA0 hAP R.unrelabel hq0 hη ε).trans ?_)
  rw [hborn, hplus]
  change _ * (_ * (twoConst * poleInt T f anti c (x * T.Pplus) _)) = _
  unfold poleInt
  ring

/-! ### The PDF graph -/

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.k5] PDF graph with two gluons on the Wilson line, every labelling:** the pole limit. -/
theorem pdfGraphValue_wilG {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : TwoGluonPoleRegular T)
    (f : Fin th.nf) (anti : Bool) (c : Option Bool) (hG : TransportsG f anti c)
    (σV : Equiv.Perm (Fin (wilG f anti c).g.nV)) (σH : Equiv.Perm (Fin (wilG f anti c).g.nH)) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (μ : ℝ) (ε : ℂ) :
    pdfGraphValue th radialDimReg ct T (ladderParton f anti) ((wilG f anti c).relabel σV σH) x μ ε =
      FR.couplingFactor μ ε 2 * (((2 * Real.pi : ℂ) ^ 12)⁻¹ * twoConst *
        limUnder (𝓝[>] (0 : ℝ)) (poleInt T f anti c (x * T.Pplus))) := by
  let Γ := wilG f anti c
  have hTP := T.Pplus_pos
  have hmem := (Set.Finite.mem_toFinset _).mp (PdfTwo.PdfTwoShape.graph_mem_pdfGraphs f anti (.wilson c))
  have hP : Γ.IsPDF (ladderParton f anti) := hmem.1
  have hgP : Γ.g.gPower = 2 := hmem.2
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  have hw : Canon.cutWilson Γ (cutG c) = true ∧ Γ.side (Γ.g.vtx (cutG c)) = true := by
    rcases c with _ | _ | _ <;> cases anti <;> exact ⟨rfl, rfl⟩
  obtain ⟨R, hR, ⟨j, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (cutG c))
    ((Canon.cutWilson_relabel ..).trans hw.1) ((side_vtx_relabel ..).trans hw.2)
  have hOn (k : Kin th.nf) (R : MomentumRouting Γ) : onShellInsertion (Term.base k R) = false := by
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
    obtain ⟨h, H⟩ := H
    revert H
    rcases c with _ | _ | _ <;> cases anti <;> fin_cases h <;> simp [Γ, Canon.isCut, FieldKind.dual]
  let k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, x, μ, μ, some (ladderParton f anti, x), false⟩
  have hk : k.pdf = some (ladderParton f anti, x) := rfl
  have hc := (cutReps_two f anti c).2
  have hcR := cutReps_relabel_nil _ σV σH hc
  rw [pdfGraphValue_of_spans radialDimReg ct T (ladderParton f anti) hPR hR
      (targetSpans_of_unrelabel R (targetSpans_wilG f anti c _))
      (fun k => (onShellInsertion_unrelabel ..).trans (hOn k _)) x μ ε,
    ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R.unrelabel) rfl, couplingFactor_relabel]
  have hct : ctCoeff (Term.base k R.unrelabel) ε = 1 := by
    have h : ∀ v : Fin 5, (Γ.g.kind v).ctOrder = none := by intro v; fin_cases v <;> rfl
    exact Finset.prod_eq_one fun v _ => by rw [show (Γ.g.kind v).ctOrder = none from h v]
  have hord : ctOrderSum (Γ := Γ) = 0 := by
    refine (Fin.sum_univ_five _).trans ?_
    simp [VertexKind.ctOrder, Γ]
  rw [hct, one_mul, hord, hgP]
  refine congrArg (FR.couplingFactor μ ε 2 * ·) ?_
  have ht : ∀ (ℓ : LoopMomenta Γ) (η : ℝ), termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R.unrelabel) false 0 0 ℓ η ε := fun ℓ η =>
    termEvalDAt_unrelabel_of (Term.base k R.unrelabel) (Term.base k R) rfl rfl
      (by rw [hcR, hc]; rfl)
      ((show solveLoops (Term.base k R) = [] from solveLoops_of_noCut _ hcR).trans
        (show solveLoops (Term.base k R.unrelabel) = [] from solveLoops_of_noCut _ hc).symm) rfl
      (cutTerm_of_hardPlus_none _ rfl) (cutTerm_of_hardPlus_none _ rfl)
      (fun h L => propMom_base_unrelabel k R h L)
      (fun h L => propMom_base_unrelabel { k with leadingPower := false } R h L) ℓ η ε
      fun L => hG σV σH k x hk R L η _
  refine limUnder_twoSlice hT f anti c (A := x * T.Pplus) (by positivity) (by nlinarith) _ (r := 1) one_pos fun η hη => ?_
  rw [div_one]
  change ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) = _
  rw [pinPlus_unrelabel k R]
  refine (integral_congr_ae (ae_of_all _ fun ℓ => ht ℓ η)).trans
    ((integral_wilG f anti c k hk hT hx hx1 R.unrelabel (fun h => hq (σH h))
      ⟨j, (congrArg σH.symm hj).trans (σH.symm_apply_apply _)⟩ hη ε).trans ?_)
  change _ * (twoConst * poleInt T f anti c (x * T.Pplus) _) = _
  unfold poleInt
  ring

/-! ### Class sums -/

/-- **[P4.h12.b.k6]** The class of `wilD` has `5! 14!` labellings. -/
theorem card_labellings_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) :
    (labellings (wilD f anti (c.getD true) (c.getD false))).card = Nat.factorial 5 * Nat.factorial 14 := by
  refine card_labellings_of_rigid_nbr (wilD f anti (c.getD true) (c.getD false)) ?_ ?_
  · have key : ¬ ∃ b : Fin 14, (wilD f anti (c.getD true) (c.getD false)).g.vtx b = (4 : Fin 5) ∧
        (wilD f anti (c.getD true) (c.getD false)).g.field b = (wilD f anti (c.getD true) (c.getD false)).g.field (7 : Fin 14) ∧
        (wilD f anti (c.getD true) (c.getD false)).g.kind ((wilD f anti (c.getD true) (c.getD false)).g.vtx
          ((wilD f anti (c.getD true) (c.getD false)).g.pair b)) =
        (wilD f anti (c.getD true) (c.getD false)).g.kind ((wilD f anti (c.getD true) (c.getD false)).g.vtx
          ((wilD f anti (c.getD true) (c.getD false)).g.pair (7 : Fin 14))) := by
      rintro ⟨b, h1, h2, h3⟩
      cases anti <;> fin_cases b <;> simp [FieldKind.dual] at h1 h2 h3
    have key' : ¬ ∃ b : Fin 14, (wilD f anti (c.getD true) (c.getD false)).g.vtx b = (3 : Fin 5) ∧
        (wilD f anti (c.getD true) (c.getD false)).g.field b = (wilD f anti (c.getD true) (c.getD false)).g.field (10 : Fin 14) ∧
        (wilD f anti (c.getD true) (c.getD false)).g.kind ((wilD f anti (c.getD true) (c.getD false)).g.vtx
          ((wilD f anti (c.getD true) (c.getD false)).g.pair b)) =
        (wilD f anti (c.getD true) (c.getD false)).g.kind ((wilD f anti (c.getD true) (c.getD false)).g.vtx
          ((wilD f anti (c.getD true) (c.getD false)).g.pair (10 : Fin 14))) := by
      rintro ⟨b, h1, h2, h3⟩
      cases anti <;> fin_cases b <;> simp [FieldKind.dual] at h1 h2 h3
    intro v w hk hs hn
    change Fin 5 at v w
    fin_cases v <;> fin_cases w <;> first
      | rfl
      | (exfalso; exact key (hn (7 : Fin 14) rfl))
      | (exfalso; exact key' (hn (10 : Fin 14) rfl))
      | (exfalso; simp at hk; done)
      | (exfalso; simp at hs; done)
  · intro a b h1 h2 _
    exact (by decide +kernel : ∀ a b : Fin 14, (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0] : Fin 14 → Fin 5) a =
        (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0] : Fin 14 → Fin 5) b →
      (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0] : Fin 14 → Fin 5)
          ((![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11] : Fin 14 → Fin 14) a) =
        (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0] : Fin 14 → Fin 5)
          ((![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11] : Fin 14 → Fin 14) b) → a = b) a b h1 h2

/-- **[P4.h12.b.k7] The class sums with two target K gluons agree**, given the two transports: `RegionWClass` [P4.h15.c.d4]. -/
theorem regionWClass_of_transports {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : TwoGluonPoleRegular T) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (μ : ℝ) (f : Fin th.nf) (anti : Bool)
    (c : Option Bool) (hD : TransportsD f anti c) (hG : TransportsG f anti c) :
    FiniteEps.RegionWClass ct T i x Q μ f anti c := by
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (4 - 2 * ε : ℂ) ≠ 2 := by
    have : ∀ᶠ ε in 𝓝 (0 : ℂ), (4 - 2 * ε : ℂ) ≠ 2 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.filter_mono nhdsWithin_le_nhds
  refine h1.mono fun ε hε => ?_
  have hcard : (labellings (wilD f anti (c.getD true) (c.getD false))).card = (labellings (wilG f anti c)).card :=
    (card_labellings_wilD f anti c).trans (PdfTwo.PdfTwoShape.card_labellings f anti (.wilson c)).symm
  refine _root_.DISFact.RegionReal.sum_labellings_eq_mul hcard fun σV σH τV τH => ?_
  rw [targetTermD_wilD ct T hT f anti c hD σV σH i hx hx1 μ hQ hε, pdfGraphValue_wilG ct T hT f anti c hG τV τH hx hx1 μ ε]
  ring

end OrderTwo

end DISFact
