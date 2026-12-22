import DISFact.Assembly.OrderOneRelabelPre
import DISFact.Assembly.OrderOneWard
import DISFact.Assembly.WilsonPole

/-! # Order-one Ward matching of the representatives

Relabelling invariance of the projected cut-adjacent DIS term [P4.h8.d1], the class sums of both
families, and the matching of the representatives at a fixed emission side. Used by the proof of
[P4.h8.s3] in `Factorize.lean`. -/

namespace DISFact

namespace OrderOne

open Filter Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.m1]** The target alone is a region of the cut-adjacent graph. -/
theorem isRegion_adjacent (f : Fin nf) (left anti : Bool) :
    (orderOneAdjacentGraph f left anti).IsRegion ({0} : Finset (Fin 4)) := by
  have hT : (orderOneAdjacentGraph f left anti).attachments ({0} : Finset (Fin 4)) true =
      if left then {0, 2} else {0} := by
    cases left <;> ext h <;> fin_cases h <;> simp [CutGraph.attachments]
  have hF : (orderOneAdjacentGraph f left anti).attachments ({0} : Finset (Fin 4)) false =
      if left then {1} else {1, 2} := by
    cases left <;> ext h <;> fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (orderOneAdjacentGraph f left anti).targetLegs true =
      if left then {0, 2} else {0} := by
    cases left <;> ext h <;> fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (orderOneAdjacentGraph f left anti).targetLegs false =
      if left then {1} else {1, 2} := by
    cases left <;> ext h <;> fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 3 fun v hv => by
      fin_cases v <;> simp at hv
      · exact .single ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 8, rfl, rfl⟩
      · rfl
    attach_nonempty := by intro s; cases s <;> cases left <;> simp [hT, hF]
    attach_parton := by
      intro s h hh
      cases s <;> cases left <;> cases anti <;>
        simp only [hT, hF, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert,
          Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> cases left <;> cases anti <;>
        simp only [hT, hF, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert,
          Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        simp_all [CutGraph.isQuarkLike, FieldKind.dual]
    attach_not_cut := by
      intro s h hh
      cases s <;> cases left <;>
        simp only [hT, hF, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert,
          Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> cases left <;> cases anti <;>
        simp only [hLT, hLF, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert,
          Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        simp_all [CutGraph.isQuarkLike, FieldKind.dual]
    target_no_ghost := by
      intro s h hh
      cases s <;> cases left <;> cases anti <;>
        simp only [hLT, hLF, ite_true, ite_false, Bool.false_eq_true, Finset.mem_insert,
          Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> simp [CutGraph.isGhostLike, FieldKind.dual]
    no_target_selfEnergy := by
      cases left <;> cases anti <;> exact of_decide_eq_true rfl }

/-- **[P4.h8.m2]** Quark attachments of the target region: leg `0` on the left, leg `1` on the
right. -/
theorem quarkAttach_adjacent (f : Fin nf) (left anti : Bool) :
    quarkAttach (orderOneAdjacentGraph f left anti) ({0} : Finset (Fin 4)) true = {0} ∧
      quarkAttach (orderOneAdjacentGraph f left anti) ({0} : Finset (Fin 4)) false = {1} := by
  constructor <;> ext h <;> cases left <;> cases anti <;> fin_cases h <;>
    simp [quarkAttach, CutGraph.attachments, CutGraph.isQuarkLike, FieldKind.dual]

/-- **[P4.h8.m3]** The only gluon line of the cut-adjacent graph joins the target to the emission. -/
theorem oneTargetGluon_adjacent (f : Fin nf) (left anti : Bool) :
    OneTargetGluon (orderOneAdjacentGraph f left anti) (2 : Fin 10) (9 : Fin 10) where
  pair_T := rfl
  pair_H := rfl
  ne := by decide
  gluon h := by cases anti <;> fin_cases h <;> simp [FieldKind.dual]
  target := rfl
  off_target := by simp

/-- **[P4.h8.m.d1]** The projected term of a routing of a labelled cut-adjacent graph at the image
of the target region. -/
noncomputable def adjTerm (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((orderOneAdjacentGraph f left anti).relabel σV σH)) :
    Term ((orderOneAdjacentGraph f left anti).relabel σV σH) :=
  addPair (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH)
    (.quark (σH (0 : Fin 10)) (σH (1 : Fin 10)))
    (kGluonsExcept (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH)
      ((({0} : Finset (Fin 4)) : Finset (Fin (orderOneAdjacentGraph f left anti).g.nV)).map
        σV.toEmbedding) ∅
      (onShellHard (momProj (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH)
        ((({0} : Finset (Fin 4)) : Finset (Fin (orderOneAdjacentGraph f left anti).g.nV)).map
          σV.toEmbedding) (Term.base k R))))

/-- **[P4.h8.m.d2]** The projected term of the cut-adjacent representative at the target region. -/
noncomputable def adjTerm₀ (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti)) :
    Term (orderOneAdjacentGraph f left anti) :=
  addPair (Γ := orderOneAdjacentGraph f left anti) (.quark (0 : Fin 10) (1 : Fin 10))
    (kGluonsExcept ({0} : Finset (Fin 4)) ∅
      (onShellHard (momProj ({0} : Finset (Fin 4)) (Term.base k R))))

/-- **[P4.h8.m4]** Species are distinct at each vertex of the cut-adjacent graph. -/
theorem nodup_fields_adjacent (f : Fin nf) (left anti : Bool)
    (v : Fin (orderOneAdjacentGraph f left anti).g.nV) :
    ((hList (orderOneAdjacentGraph f left anti) v).map
      (orderOneAdjacentGraph f left anti).g.field).Nodup := by
  cases anti <;> fin_cases v <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]

/-- **[P4.h8.m5]** Each species occurs at most once at a vertex of the cut-adjacent graph. -/
theorem slots_adjacent (f : Fin nf) (left anti : Bool)
    (v : Fin (orderOneAdjacentGraph f left anti).g.nV) (b : FieldKind nf) :
    ((hList (orderOneAdjacentGraph f left anti) v).filter
      fun h => (orderOneAdjacentGraph f left anti).g.field h = b).length ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp (nodup_fields_adjacent f left anti v) b
  rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
  exact (congrArg List.length (List.filter_congr fun a _ => by
    by_cases hab : (orderOneAdjacentGraph f left anti).g.field a = b <;> simp [hab])).le.trans h

/-- **[P4.h8.m6]** The open chain of a labelled cut-adjacent graph is the image of the chain of the
representative. -/
theorem openChain_adjacent_relabel (f : Fin nf) (left anti : Bool)
    {σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV)}
    {σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)}
    (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((orderOneAdjacentGraph f left anti).relabel σV σH)) :
    openChain (Term.base k R.unrelabel) =
        some (if anti then [(1 : Fin 10), 5, 7, 3].map id else [(0 : Fin 10), 4, 8, 6]) ∧
      openChain (Term.base k R) =
        some ((if anti then [(1 : Fin 10), 5, 7, 3].map id else [(0 : Fin 10), 4, 8, 6]).map σH) := by
  have ht : ∀ v, (orderOneAdjacentGraph f left anti).g.kind v = .target ↔ v = (0 : Fin 4) := by
    intro v; fin_cases v <;> simp
  have ho : openChain (Term.base k R.unrelabel) =
      some (if anti then [(1 : Fin 10), 5, 7, 3].map id else [(0 : Fin 10), 4, 8, 6]) := by
    cases anti <;>
      simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
        findField, List.finRange_succ, List.find?, List.filter, FieldKind.dual, hk]
  refine ⟨ho, openChain_unrelabel k R ht (a := if anti then (1 : Fin 10) else (0 : Fin 10)) ?_
    (fun v f' => slots_adjacent f left anti v (.quark f')) ho⟩
  cases anti <;>
    simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, FieldKind.dual]

/-- **[P4.h8.m7]** No labelling of the cut-adjacent graph has a closed fermion loop. -/
theorem closedFermionLoops_adjacent_relabel (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) :
    closedFermionLoops (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH) =
      closedFermionLoops (Γ := orderOneAdjacentGraph f left anti) := by
  have hacyclic : ∀ h : Fin (orderOneAdjacentGraph f left anti).g.nH,
      h ∉ walkQuark (orderOneAdjacentGraph f left anti).g.nH h := by
    cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hslots := fun v f' => slots_adjacent f left anti v (.quark f')
  have hzero (G : CutGraph nf) (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h) :
      closedFermionLoops (Γ := G) = 0 := by
    unfold closedFermionLoops
    rw [filter_eq_nil_of_none]
    · rfl
    · intro h _
      simp [ha h]
  rw [hzero _ hacyclic, hzero]
  intro h
  obtain ⟨a, rfl⟩ := σH.surjective h
  erw [walkQuark_unrelabel hslots]
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact hacyclic a (σH.injective he ▸ hb)

/-- **[P4.h8.m8]** The colour factor of the cut-adjacent graph transports along a relabelling. -/
theorem colorFactorD_adjacent_relabel (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH))
    (t : Term (orderOneAdjacentGraph f left anti))
    (t' : Term ((orderOneAdjacentGraph f left anti).relabel σV σH)) (hkin : t'.kin = t.kin)
    (σ : Assign (orderOneAdjacentGraph f left anti)) :
    colorFactorD t' (fun e => σ (σH.symm e) :
      Assign ((orderOneAdjacentGraph f left anti).relabel σV σH)) = colorFactorD t σ := by
  have hfix : ∀ h, (orderOneAdjacentGraph f left anti).g.pair h ≠ h := by
    intro h; fin_cases h <;> simp (config := {decide := true})
  have hpair : ∀ h, pairColorFactor σ ((orderOneAdjacentGraph f left anti).g.pair h) =
      pairColorFactor σ h := by
    intro h
    unfold pairColorFactor
    cases anti <;> fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix hpair]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  exact (vertexColorFactor_unrelabel t t' hkin σ v (by fin_cases v <;> simp [isPdfOp])
    (by fin_cases v <;> simp) (slots_adjacent f left anti v)).symm

/-- **[P4.h8.m9]** The K-gluon marks of the projected term transport along a relabelling. -/
theorem gnum_adjTerm (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((orderOneAdjacentGraph f left anti).relabel σV σH)) :
    (adjTerm f left anti σV σH k R).gnum (σH (9 : Fin 10)) =
      (adjTerm₀ f left anti k R.unrelabel).gnum (9 : Fin 10) := by
  have hA := (CutGraph.relabelIso (orderOneAdjacentGraph f left anti) σV σH).hardAttach_map
    ({0} : Finset (Fin 4))
  have hm : (σH (9 : Fin 10) ∈ hardAttach ((orderOneAdjacentGraph f left anti).relabel σV σH)
      ((({0} : Finset (Fin 4)) : Finset (Fin (orderOneAdjacentGraph f left anti).g.nV)).map
        σV.toEmbedding)) ↔
      (9 : Fin 10) ∈ hardAttach (orderOneAdjacentGraph f left anti) ({0} : Finset (Fin 4)) := by
    erw [hA]
    exact Finset.mem_map' σH.toEmbedding
  have hf := relabel_field (Γ := orderOneAdjacentGraph f left anti) (σV := σV) (σH := σH)
    (9 : Fin 10)
  simp only [adjTerm, adjTerm₀, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  exact if_congr (and_congr hm (and_congr (by rw [hf]) (by simp))) rfl rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.m10] Pre-integrand of the projected cut-adjacent term along a relabelling**, at equal
loop momenta and the pulled-back routing. -/
theorem preIntegrandD_adjTerm (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) (k : Kin nf)
    (hk : k.pdf = none)
    (R : MomentumRouting ((orderOneAdjacentGraph f left anti).relabel σV σH))
    (H : HardSplit ((orderOneAdjacentGraph f left anti).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (adjTerm f left anti σV σH k R) H η d =
      preIntegrandD (adjTerm₀ f left anti k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  set Γ := orderOneAdjacentGraph f left anti with hΓ
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 4))
  set t₀ : Term Γ := adjTerm₀ f left anti k R.unrelabel with ht₀
  set tR : Term (Γ.relabel σV σH) := adjTerm f left anti σV σH k R with htR
  obtain ⟨h1, h2⟩ := openChain_adjacent_relabel f left anti k hk R
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = (0 : Fin 4) := by
    intro v; fin_cases v <;> simp [hΓ]
  have hkin : tR.kin = t₀.kin := rfl
  have hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L :=
    fun h L => propMom_approx_relabel k R A (0 : Fin 10) (1 : Fin 10) h L
  have hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel k R A h L
  have hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L :=
    fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R A
      (0 : Fin 10) (1 : Fin 10) h L
  have hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel
      { k with leadingPower := k.leadingPower || true } R A h L
  have hins : ∀ h, tR.ins (σH h) = t₀.ins h := fun _ => rfl
  have hpR : tR.pairProj = [.quark (σH (0 : Fin 10)) (σH (1 : Fin 10))] := rfl
  have hp₀ : t₀.pairProj = [.quark (0 : Fin 10) (1 : Fin 10)] := rfl
  have hl : (hList Γ (0 : Fin 4)).length = 3 := by
    simp (config := {decide := true}) [hΓ, hList, List.finRange_succ]
  have hkey : ∀ a ∈ hList Γ (0 : Fin 4), ∀ b ∈ hList Γ (0 : Fin 4),
      targetLegOrderKey (Γ := Γ) a = targetLegOrderKey (Γ := Γ) b → a = b := by
    intro a ha b hb hab
    have hva : Γ.g.vtx a = (0 : Fin 4) := by simpa [hList] using ha
    have hvb : Γ.g.vtx b = (0 : Fin 4) := by simpa [hList] using hb
    have hf2 := f.isLt
    revert ha hb hab hva hvb
    simp only [hΓ]
    cases left <;> cases anti <;> fin_cases a <;> fin_cases b <;>
      simp [targetLegOrderKey, FieldKind.dual] <;> omega
  have hc : pairChain tR = (pairChain t₀).map (List.map σH) := by
    refine (pairChain_approx_relabel k R A (0 : Fin 10) (1 : Fin 10) _ h2 h1).trans ?_
    rfl
  have hc₀ : pairChain t₀ =
      some (if anti then [(1 : Fin 10), 5, 7, 3].map id else [(0 : Fin 10), 4, 8, 6]) := by
    refine (pairChain_of_single hp₀ ((openChain_congr _ _ rfl rfl).trans h1)).trans ?_
    cases anti <;> rfl
  have ho₀ : pairOnTargets
      (if anti then [(1 : Fin 10), 5, 7, 3].map id else [(0 : Fin 10), 4, 8, 6] :
        List (Fin Γ.g.nH)) t₀.pairProj = true := by
    rw [hp₀]; cases anti <;> rfl
  have hoR : pairOnTargets
      ((if anti then [(1 : Fin 10), 5, 7, 3].map id else [(0 : Fin 10), 4, 8, 6] :
        List (Fin Γ.g.nH)).map σH) tR.pairProj = true := by
    rw [hpR]
    erw [pairOnTargets_relabel]
    rw [hp₀] at ho₀
    exact ho₀
  have ht₀' : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some (0 : Fin 4) :=
    rfl
  rw [preIntegrandD_of_pairProj tR hk (by simp [hpR]),
    preIntegrandD_of_pairProj t₀ hk (by simp [hp₀])]
  unfold preIntegrandPPD
  rw [hc, hc₀, findTarget_relabel ht, ht₀']
  simp only [Option.map_some]
  rw [ite_eq_left hoR, ite_eq_left ho₀]
  refine preIntegrandPPT_relabel_of t₀ tR hkin rfl hp hins (fun _ => rfl) (fun _ => rfl) hpR hp₀
    (closedFermionLoops_adjacent_relabel f left anti σV σH)
    (fun σ => colorFactorD_adjacent_relabel f left anti σV σH t₀ tR hkin σ) (0 : Fin 4)
    (fun σ L => targetFactor_relabel_three t₀ tR hkin hv rfl rfl σ L _ hl hkey) H η d _
    fun pm μT' μT hμ => ?_
  exact pairHardMatD_relabel_of_one t₀.factorTerm tR.factorTerm (oneTargetGluon_adjacent f left anti)
    (fun v => slots_adjacent f left anti v .gluon) rfl hpF hvF hins (fun _ => rfl) (fun _ => rfl)
    (gnum_adjTerm f left anti σV σH k R) H η d pm _ μT' μT (hμ _)

/-- **[P4.h8.m11]** [GE.E29] of the projected cut-adjacent term along a relabelling. -/
theorem termEvalDAt_adjTerm (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) (k : Kin nf)
    (hk : k.pdf = none)
    (R : MomentumRouting ((orderOneAdjacentGraph f left anti).relabel σV σH))
    (ℓ : LoopMomenta (orderOneAdjacentGraph f left anti)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (adjTerm f left anti σV σH k R) false 0 0 ℓ η ε =
      termEvalDAt (adjTerm₀ f left anti k R.unrelabel) false 0 0 ℓ η ε := by
  have hc := (orderOneWard_cutReps f left anti).1
  have hcR := cutReps_relabel_singleton (σV := σV) (σH := σH) hc
  have hone : (cutReps (Γ := orderOneAdjacentGraph f left anti)).length = 1 := by rw [hc]; rfl
  have honeR : (cutReps (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH)).length = 1 := by
    rw [hcR]; rfl
  have hT := targetLoop_base_unrelabel k R
  have hs : solveLoops (Term.base k R) = solveLoops (Term.base k R.unrelabel) := by
    have hlen : ∀ {G : CutGraph nf} (t : Term G), (cutReps (Γ := G)).length = 1 →
        (solveLoops t).length ≤ 1 := by
      intro G t h
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h
      simp only [solveLoops, hc, List.foldl_cons, List.foldl_nil]
      rcases solveStep_cases t ([c].filterMap (coordLoop t)) [] c with h | ⟨j, -, h⟩ <;> simp [h]
    simp only [targetLoop, hone, honeR, ite_true] at hT
    have l1 := hlen (Term.base k R) honeR
    have l2 := hlen (Term.base k R.unrelabel) hone
    revert hT l1 l2
    generalize solveLoops (Term.base k R) = a
    generalize solveLoops (Term.base k R.unrelabel) = b
    intro hT l1 l2
    rcases a with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> rcases b with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp_all
  exact termEvalDAt_unrelabel_of (adjTerm₀ f left anti k R.unrelabel)
    (adjTerm f left anti σV σH k R) rfl rfl (by rw [hcR, hc]; rfl) hs
    (hardPlus_approx_relabel k R ({0} : Finset (Fin 4)) (0 : Fin 10) (1 : Fin 10))
    (fun h L => propMom_approx_relabel k R ({0} : Finset (Fin 4)) (0 : Fin 10) (1 : Fin 10) h L)
    (fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R
      ({0} : Finset (Fin 4)) (0 : Fin 10) (1 : Fin 10) h L) ℓ η ε
    fun L => preIntegrandD_adjTerm f left anti σV σH k hk R ⟨0, L, 0, true⟩ η _

/-- **[P4.h8.m12] (TODO) Routing independence of the projected cut-adjacent term.** At fixed `η` the
integral over the loop variables does not depend on the routing, for routings without `q` on the
target legs. True because the integrand depends on the loops only through the two free target-leg
momenta, and two choices of coordinates differ by an integer unimodular change (with a shift of the
kept plus component from the on-shell map [GE.E14m]), which preserves the measure of
`(ℓ⁺, ℓ_T)` and of the free minus component. One-loop model: [P4.h7.h71]. -/
theorem integral_termEvalDAt_adjTerm₀_routing (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (hk : k.pdf = none) (R R' : MomentumRouting (orderOneAdjacentGraph f left anti))
    (hq : ∀ h, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) → R.qCoeff h = 0)
    (hq' : ∀ h, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) → R'.qCoeff h = 0)
    (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (adjTerm₀ f left anti k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (adjTerm₀ f left anti k R') false 0 0 ℓ η ε := by
  sorry

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.r1] Relabelling invariance of the projected cut-adjacent term**: the target projection
has the dim-reg value of the representative on every labelling (uses [P4.h8.m12]). -/
theorem evalD_adjacent_relabel {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) (i : StructFn) (x Q μ : ℝ)
    (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH)
          ((({0} : Finset (Fin 4)) : Finset (Fin (orderOneAdjacentGraph f left anti).g.nV)).map
            σV.toEmbedding))
        (disExpr th ct T ((orderOneAdjacentGraph f left anti).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε := by
  set Γ := orderOneAdjacentGraph f left anti with hΓ
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 4))
  have hD : Γ.IsDIS := orderOneAdjacentGraph_isDIS f left anti
  have hg : Γ.g.gPower ≤ 2 := by rw [hΓ, orderOneAdjacentGraph_gPower]; norm_num
  have hA : Γ.IsRegion A := isRegion_adjacent f left anti
  have hV : 0 < Γ.g.nV := by simp [hΓ]
  have hq : ∑ v, qSource Γ v = 0 := by
    cases left <;> simp [hΓ, qSource, Fin.sum_univ_succ, VertexKind.photonFlavor]
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD
  have hfix : ∀ h, Γ.g.pair h ≠ h := by
    intro h; fin_cases h <;> simp (config := {decide := true}) [hΓ]
  have hfixR : ∀ h, (Γ.relabel σV σH).g.pair h ≠ h := by
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [relabel_pair]
    exact fun e => hfix a (σH.injective e)
  have hOn (k : Kin th.nf) (R : MomentumRouting Γ) : onShellInsertion (Term.base k R) = false := by
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at H
    obtain ⟨h, H⟩ := H
    revert H
    cases left <;> cases anti <;> fin_cases h <;> simp [hΓ, Canon.isCut, FieldKind.dual]
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hD.wf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hD.wf hV hq hW σV σH
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  have hsp0 : TargetSpans R0 := targetSpans_adjacent f left anti R0
  have hsp : TargetSpans R := targetSpans_of_unrelabel R (targetSpans_adjacent f left anti _)
  obtain ⟨hAl, hAr⟩ := quarkAttach_adjacent f left anti
  have h1 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A true
  have h2 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A false
  erw [hAl] at h1
  erw [hAr] at h2
  have h1' : (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) true).toList =
      [σH (0 : Fin 10)] := by
    erw [h1, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have h2' : (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) false).toList =
      [σH (1 : Fin 10)] := by
    erw [h2, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have h10 : (quarkAttach Γ A true).toList = [(0 : Fin 10)] := by
    erw [hAl, Finset.toList_singleton]
  have h20 : (quarkAttach Γ A false).toList = [(1 : Fin 10)] := by
    erw [hAr, Finset.toList_singleton]
  refine (evalD_approx_disExpr_of_tree D ct T i x Q μ hR (hardShape_eq_tree_of_spans hsp)
    (uvSubsOf_eq_nil_of_spans hfixR hsp) _ (σH (0 : Fin 10)) (σH (1 : Fin 10)) h1' h2'
    (by rw [onShellInsertion_unrelabel]; exact hOn _ _) ε).trans
    (Eq.trans ?_ (evalD_approx_disExpr_of_tree D ct T i x Q μ hR0 (hardShape_eq_tree_of_spans hsp0)
      (uvSubsOf_eq_nil_of_spans hfix hsp0) A (0 : Fin 10) (1 : Fin 10) h10 h20 (hOn _ _) ε).symm)
  rw [ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R0) rfl, couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (integral_congr_ae (ae_of_all _ fun ℓ =>
    termEvalDAt_adjTerm f left anti σV σH k hk R ℓ η ε)).trans ?_
  refine integral_termEvalDAt_adjTerm₀_routing f left anti k hk R.unrelabel R0
    (fun h hh => ?_) (fun h hh => ?_) η ε
  · refine routing_qAvoids_regionUnion (hD.relabel σV σH)
      (by rw [CutGraph.gPower_relabel]; exact hg) R hR (σH h)
      ((CutGraph.mem_regionUnion _).mpr ⟨⟨A.map σV.toEmbedding,
        (CutGraph.relabelIso Γ σV σH).isRegion_map hA⟩, ?_⟩)
    erw [relabel_vtx]
    exact Finset.mem_map_of_mem _ (Finset.mem_singleton.2 hh)
  · exact routing_qAvoids_regionUnion hD hg R0 hR0 h
      ((CutGraph.mem_regionUnion _).mpr ⟨⟨A, hA⟩, Finset.mem_singleton.2 hh⟩)

/-! ### The one-emission Wilson values -/

/-- **[P4.h8.r2.h2]** Left half-edge of the cut Wilson line of [P4.h8.d2]. -/
def wilsonCutEnd (left : Bool) : Fin 10 := if left then 8 else 4

/-- **[P4.h8.r2.h3]** It is on the cut Wilson line, left of the cut. -/
theorem wilsonCutEnd_cut (f : Fin nf) (left anti : Bool) :
    Canon.cutWilson (orderOneWilsonGraph f left anti) (wilsonCutEnd left) = true ∧
      (orderOneWilsonGraph f left anti).side
        ((orderOneWilsonGraph f left anti).g.vtx (wilsonCutEnd left)) = true := by
  cases left <;> cases anti <;> exact ⟨rfl, rfl⟩

/-- **[P4.h8.r2.h4] (TODO) Pre-integrand of the Wilson graph along a relabelling**, at equal loop
momenta and the pulled-back routing. True because each factor of [GE.E26a] reads the labels through
unique slots: one quark flow through the operators [GE.E32], one uncut Wilson line whose propagator
momentum [GE.E32d] is fixed by the emission's gluon, two Wilson slots at the emission told apart by
`eikNear` ([P4.h8.h8]), one target gluon ([P4.h8.r1.h13]) and three target legs with distinct keys
([P4.h8.r1.h24]). -/
theorem preIntegrandD_wilson_relabel (f : Fin nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneWilsonGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneWilsonGraph f left anti).g.nH)) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (R : MomentumRouting ((orderOneWilsonGraph f left anti).relabel σV σH))
    (L : FullLoop (orderOneWilsonGraph f left anti)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  sorry

/-- **[P4.h8.r2.h5] (TODO) Routing independence of the Wilson graph at the pinned loop.** For two
routings with the cut Wilson half-edge as a coordinate and no `q`, the pinned integrals agree at
fixed `η`. True because the other coordinate is, up to sign, one of the two emission-side momenta;
two choices differ by a sign and a shift by the pinned loop, at the same pinned `ℓ⁺ = ξP⁺`, which
preserves `δ(ℓ₁⁺ − ξP⁺) dℓ₁⁺ d²ℓ₁ d³ℓ₂` and the measure of the two free minus components. -/
theorem integral_termEvalDAt_wilson_routing (f : Fin nf) (left anti : Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (if anti then Parton.antiquark f else Parton.quark f, ξ))
    (R R' : MomentumRouting (orderOneWilsonGraph f left anti))
    (hc : ∃ j, R.coord j = wilsonCutEnd left) (hc' : ∃ j, R'.coord j = wilsonCutEnd left)
    (hq : ∀ h, R.qCoeff h = 0) (hq' : ∀ h, R'.qCoeff h = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R')) := by
  sorry

/-- **[P4.h8.r2.h6]** The value of a PDF graph whose routing spans the target legs as a tree
integral ([GE.17], [GE.15d]). -/
theorem pdfGraphValue_of_spans {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) {Γ : CutGraph th.nf} (hP : Γ.IsPDF a)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hsp : TargetSpans R)
    (hOn : ∀ k : Kin th.nf, onShellInsertion (Term.base k R) = false) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T a Γ ξ μ ε =
      ctCoeff (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R) ε *
        FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => ∫ ℓ, termEvalDAt
          (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)
            false 0 0 ℓ η ε ∂pinMeasure (pinPlus
          (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)) := by
  set k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ with hkd
  have hp : (Term.base k R).pdfCt = none := rfl
  have hO := hOn k
  have hS : hardShape (Term.base k R).route = .tree := hardShape_eq_tree_of_spans hsp
  simp only [pdfGraphValue, pdfExpr, hR, ite_eq_right (pdfExpr_guard_false hP hR (ξ * T.Pplus)),
    evalD_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  unfold termEvalDBare
  rw [hp, hO, hS]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.r2] Relabelling invariance of the one-emission Wilson values** [P4.h8.d2] (uses
[P4.h8.r2.h4] and [P4.h8.r2.h5]). -/
theorem pdfGraphValue_wilson_relabel {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneWilsonGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneWilsonGraph f left anti).g.nH))
    (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
        ((orderOneWilsonGraph f left anti).relabel σV σH) x μ ε =
      pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
        (orderOneWilsonGraph f left anti) x μ ε := by
  set Γ := orderOneWilsonGraph f left anti with hΓ
  set a : Parton th.nf := if anti then Parton.antiquark f else Parton.quark f with ha
  have hP : Γ.IsPDF a := by
    have h := orderOneWilsonGraph_isPDF f left anti
    cases anti <;> exact h
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  obtain ⟨hw, hl⟩ := wilsonCutEnd_cut f left anti
  obtain ⟨R0, hR0, hc0, hq0⟩ := routing_pdf_cutWilson hP (wilsonCutEnd left) hw hl
  obtain ⟨R, hR, ⟨j, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (wilsonCutEnd left))
    ((Canon.cutWilson_relabel ..).trans hw) ((side_vtx_relabel ..).trans hl)
  have hOn (k : Kin th.nf) (R : MomentumRouting Γ) : onShellInsertion (Term.base k R) = false := by
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at H
    obtain ⟨h, H⟩ := H
    revert H
    cases left <;> cases anti <;> fin_cases h <;> simp [hΓ, Canon.isCut, FieldKind.dual]
  let k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, x, μ, μ, some (a, (x : ℝ)), false⟩
  have hk : k.pdf = some (a, (x : ℝ)) := rfl
  have hc := (orderOneWard_cutReps f left anti).2
  have hcR := cutReps_relabel_nil (σV := σV) (σH := σH) hc
  rw [pdfGraphValue_of_spans D ct T a hPR hR
      (targetSpans_of_unrelabel R (targetSpans_wilson f left anti _))
      (fun k => (onShellInsertion_unrelabel ..).trans (hOn k _)) x μ ε,
    pdfGraphValue_of_spans D ct T a hP hR0 (targetSpans_wilson f left anti R0)
      (fun k => hOn k R0) x μ ε,
    ctCoeff_relabel Γ σV σH (Term.base k R) (Term.base k R0) rfl, couplingFactor_relabel]
  refine congrArg₂ (· * ·) rfl (congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_))
  have ht : ∀ ℓ : LoopMomenta Γ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R.unrelabel) false 0 0 ℓ η ε := fun ℓ =>
    termEvalDAt_unrelabel_of (Term.base k R.unrelabel) (Term.base k R) rfl rfl
      (by rw [hcR, hc]; rfl)
      ((show solveLoops (Term.base k R) = [] by simp [solveLoops, hcR]).trans
        (show solveLoops (Term.base k R.unrelabel) = [] by simp [solveLoops, hc]).symm) rfl
      (fun h L => propMom_base_unrelabel k R h L)
      (fun h L => propMom_base_unrelabel { k with leadingPower := false } R h L) ℓ η ε
      fun L => preIntegrandD_wilson_relabel f left anti σV σH k hk R L η _
  refine Eq.trans ?_ (integral_termEvalDAt_wilson_routing f left anti k hk R.unrelabel R0
    ⟨j, (congrArg σH.symm hj).trans (σH.symm_apply_apply _)⟩ hc0 (fun h => hq (σH h)) hq0 η ε)
  rw [pinPlus_unrelabel k R]
  exact integral_congr_ae (ae_of_all _ ht)

/-- **[P4.h8.m13]** The Wilson class sum is the number of labellings times the representative. -/
theorem sum_pdfGraphValue_wilson {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) (ε : ℂ) :
    ∑ Γ ∈ labellings (orderOneWilsonGraph f left anti),
        pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f) Γ x μ ε =
      ((Nat.factorial 4 * Nat.factorial 10 : ℕ) : ℂ) *
        pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
          (orderOneWilsonGraph f left anti) x μ ε := by
  rw [Finset.sum_congr rfl fun Γ hΓ => ?_, Finset.sum_const, card_orderOneWilsonLabellings,
    nsmul_eq_mul]
  simp only [labellings, Finset.mem_image] at hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := hΓ
  exact pdfGraphValue_wilson_relabel D ct T f left anti σV σH x μ ε

/-- **[P4.h8.m14]** The region sum of a labelled cut-adjacent graph is the target projection of the
representative. -/
theorem sum_regionTerm_adjacent {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (orderOneAdjacentGraph f left anti)) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T Γ i x Q μ R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε := by
  simp only [labellings, Finset.mem_image] at hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := hΓ
  exact (sum_regionTerm_relabel_of_unique D ct T _ σV σH (isRegion_adjacent f left anti)
    (orderOneAdjacent_region_eq_target f left anti) i x Q μ ε).trans
    (evalD_adjacent_relabel D ct T f left anti σV σH i x Q μ ε)

/-- **[P4.h8.m15] (TODO) Ward matching of the representatives at a fixed emission side.** The target
projection of the cut-adjacent representative is `i.weight x` times the Born coefficient times the
one-emission Wilson value. True factor by factor (NOTES/blockers/P4.md, paper check): on shell
`p̂ = (0, q⁻, 0_T)`, the K entry [GE.E24m] is `(n·A) n̸̄`, and `p̸̂ n̸̄ p̸̂ = 2q⁻ p̸̂` ([P4.h8.h13])
turns the adjacent propagator into the Wilson propagator at `η/(2q⁻)` ([P4.h8.h14]), with the colour
of [P4.h8.h9], [P4.h8.h10] and the cut weight `π/q⁻` of the Born term ([P4.h8.h11]). The integrals
agree at each `η > 0`; [P4.h8.h15] removes the rescaling. The Born factor leaves the limit because
the limit exists ([P4.h8.w17] with [P4.h8.w12]). -/
theorem evalD_adjacent_eq_wilson {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε =
      (i.weight x : ℂ) * (((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
          (orderOneWilsonGraph f left anti) x μ ε) := by
  sorry

end OrderOne

end DISFact
