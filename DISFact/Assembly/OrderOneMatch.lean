import DISFact.Assembly.AssemblyBornExplicit
import DISFact.Assembly.OrderOneRelabelPre
import DISFact.Assembly.OrderOneRelabelWilson
import DISFact.Assembly.OrderOneRouting
import DISFact.Assembly.OrderOneCutRouting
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
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;>
    simp [CutGraph.isQuarkLike, FieldKind.dual]

/-- **[P4.h8.m3]** The only gluon line of the cut-adjacent graph joins the target to the emission. -/
theorem oneTargetGluon_adjacent (f : Fin nf) (left anti : Bool) :
    OneTargetGluon (orderOneAdjacentGraph f left anti) (2 : Fin 10) (9 : Fin 10) where
  pair_T := rfl
  pair_H := rfl
  ne := by
    intro h
    have := congrArg Fin.val h
    simp at this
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
    first | exact (beq_eq_decide _ _).symm | exact beq_eq_decide _ _ | rfl)).le.trans h

/-- **[P4.h8.m.d3]** The quark flow of the cut-adjacent graph, as outgoing quark half-edges. -/
def adjChain (anti : Bool) : List (Fin 10) := if anti then [1, 5, 7, 3] else [0, 4, 8, 6]

/-- **[P4.h8.m6]** The open chain of a labelled cut-adjacent graph is the image of the chain of the
representative. -/
theorem openChain_adjacent_relabel (f : Fin nf) (left anti : Bool)
    {σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV)}
    {σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)}
    (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((orderOneAdjacentGraph f left anti).relabel σV σH)) :
    openChain (Term.base k R.unrelabel) =
        some (adjChain anti) ∧
      openChain (Term.base k R) =
        some ((adjChain anti).map σH) := by
  have ht : ∀ v, (orderOneAdjacentGraph f left anti).g.kind v = .target ↔ v = (0 : Fin 4) := by
    intro v; fin_cases v <;> simp
  have ho : openChain (Term.base k R.unrelabel) =
      some (adjChain anti) := by
    cases anti <;>
      simp (config := {decide := true}) [adjChain, openChain, Term.base, hList, walkQuark, nextQuark,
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
  have h9 : (orderOneAdjacentGraph f left anti).g.field (9 : Fin 10) = .gluon := by
    cases anti <;> rfl
  simp only [adjTerm, adjTerm₀, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  by_cases hm9 : (9 : Fin 10) ∈ hardAttach (orderOneAdjacentGraph f left anti)
      ({0} : Finset (Fin 4))
  · exact (ite_eq_left ⟨hm.2 hm9, hf.trans h9, Finset.notMem_empty _⟩).trans
      (ite_eq_left ⟨hm9, h9, Finset.notMem_empty _⟩).symm
  · exact (ite_eq_right fun h => hm9 (hm.1 h.1)).trans (ite_eq_right fun h => hm9 h.1).symm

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
  let Γ := orderOneAdjacentGraph f left anti
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 4))
  let t₀ : Term Γ := adjTerm₀ f left anti k R.unrelabel
  let tR : Term (Γ.relabel σV σH) := adjTerm f left anti σV σH k R
  obtain ⟨h1, h2⟩ := openChain_adjacent_relabel f left anti k hk R
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = (0 : Fin 4) := by
    intro v; fin_cases v <;> simp [Γ]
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
    simp (config := {decide := true}) [Γ, hList, List.finRange_succ]
  have hkey : ∀ a ∈ hList Γ (0 : Fin 4), ∀ b ∈ hList Γ (0 : Fin 4),
      targetLegOrderKey (Γ := Γ) a = targetLegOrderKey (Γ := Γ) b → a = b := by
    have hmem : ∀ a ∈ hList (orderOneAdjacentGraph f left anti) (0 : Fin 4),
        a = (0 : Fin 10) ∨ a = (1 : Fin 10) ∨ a = (2 : Fin 10) := by
      intro a ha
      have hva : (orderOneAdjacentGraph f left anti).g.vtx a = (0 : Fin 4) := by simpa [hList] using ha
      revert hva
      clear ha
      fin_cases a <;> simp
    have k0 : targetLegOrderKey (Γ := orderOneAdjacentGraph f left anti) (0 : Fin 10) =
        if anti then 0 + (nf + f.val) else 0 + f.val := by cases left <;> cases anti <;> rfl
    have k1 : targetLegOrderKey (Γ := orderOneAdjacentGraph f left anti) (1 : Fin 10) =
        2 * nf + 4 + if anti then f.val else nf + f.val := by cases left <;> cases anti <;> rfl
    have k2 : targetLegOrderKey (Γ := orderOneAdjacentGraph f left anti) (2 : Fin 10) =
        (if left then 0 else 2 * nf + 4) + 2 * nf := by cases left <;> cases anti <;> rfl
    have hf2 := f.isLt
    intro a ha b hb hab
    rcases hmem a ha with rfl | rfl | rfl <;> rcases hmem b hb with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso
         simp only [k0, k1, k2] at hab
         cases left <;> cases anti <;>
           simp only [ite_true, ite_false, Bool.false_eq_true] at hab <;> omega)
  have hc : pairChain tR = (pairChain t₀).map (List.map σH) := by
    refine (pairChain_approx_relabel k R A (0 : Fin 10) (1 : Fin 10) _ h2 h1).trans ?_
    rfl
  have hc₀ : pairChain t₀ =
      some (adjChain anti) := by
    refine (pairChain_of_single hp₀ ((openChain_congr _ _ rfl rfl).trans h1)).trans ?_
    cases anti <;> rfl
  have ho₀ : pairOnTargets
      (adjChain anti : List (Fin Γ.g.nH)) t₀.pairProj = true := by
    rw [hp₀]; cases anti <;> rfl
  have hoR : pairOnTargets (Γ := Γ.relabel σV σH)
      ((adjChain anti : List (Fin Γ.g.nH)).map σH) tR.pairProj = true := by
    rw [hpR]
    erw [pairOnTargets_relabel]
    rw [hp₀] at ho₀
    exact ho₀
  have ht₀' : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some (0 : Fin 4) :=
    rfl
  refine (preIntegrandD_of_pairProj tR hk (by simp [hpR]) H η d).trans
    (Eq.trans ?_ (preIntegrandD_of_pairProj t₀ hk (by simp [hp₀]) _ η d).symm)
  unfold preIntegrandPPD
  rw [hc, hc₀, findTarget_relabel ht, ht₀']
  simp only [Option.map_some]
  refine (ite_eq_left hoR).trans (Eq.trans ?_ (ite_eq_left ho₀).symm)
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
    have hlist : ∀ {α : Type} (a b : List α), a.head? = b.head? → a.length ≤ 1 → b.length ≤ 1 →
        a = b := by
      intro α a b h l1 l2
      rcases a with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> rcases b with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp_all
    simp only [targetLoop, hone, honeR, ite_true] at hT
    exact hlist _ _ hT (hlen (Term.base k R) honeR) (hlen (Term.base k R.unrelabel) hone)
  exact termEvalDAt_unrelabel_of (adjTerm₀ f left anti k R.unrelabel)
    (adjTerm f left anti σV σH k R) rfl rfl (by rw [hcR, hc]; rfl) hs
    (hardPlus_approx_relabel k R ({0} : Finset (Fin 4)) (0 : Fin 10) (1 : Fin 10))
    (fun h L => propMom_approx_relabel k R ({0} : Finset (Fin 4)) (0 : Fin 10) (1 : Fin 10) h L)
    (fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R
      ({0} : Finset (Fin 4)) (0 : Fin 10) (1 : Fin 10) h L) ℓ η ε
    fun L => preIntegrandD_adjTerm f left anti σV σH k hk R ⟨0, L, 0, true⟩ η _

/-- **[P4.h8.m16]** The target legs of a two-loop routing that they span are not all proportional to
one coefficient vector. -/
theorem not_proportional_of_spans {Γ : CutGraph nf} (hL : Γ.g.loops = 2) {R : MomentumRouting Γ}
    (hsp : TargetSpans R) (a : Fin Γ.g.loops → ℤ)
    (h : ∀ e, Γ.g.kind (Γ.g.vtx e) = .target → ∃ κ : ℤ, ∀ j, R.loopCoeff e j = κ * a j) :
    False := by
  classical
  have hj : ∃ j i : Fin Γ.g.loops, i ≠ j := by
    rw [hL]; exact ⟨0, 1, by decide⟩
  obtain ⟨j, i, hij⟩ := hj
  have hu : (Finset.univ : Finset (Fin Γ.g.loops)) = {j, i} := by
    symm
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hij.symm, Fintype.card_fin, hL]
  have h0 := hsp (fun k => if k = j then (a i : ℚ) else -(a j : ℚ)) (fun e he => by
    obtain ⟨κ, hκ⟩ := h e he
    rw [hu, Finset.sum_pair hij.symm]
    simp only [hκ, ite_true, hij, ite_false]
    push_cast
    ring)
  have hi : a i = 0 := by
    have := congrFun h0 j
    simpa using this
  have hj' : a j = 0 := by
    have := congrFun h0 i
    simpa [hij] using this
  have ha : ∀ k, a k = 0 := by
    intro k
    have : k ∈ ({j, i} : Finset (Fin Γ.g.loops)) := hu ▸ Finset.mem_univ k
    rcases Finset.mem_insert.1 this with rfl | hk
    · exact hj'
    · rw [Finset.mem_singleton.1 hk]; exact hi
  have h1 := hsp (fun _ => 1) (fun e he => by
    obtain ⟨κ, hκ⟩ := h e he
    simp [hκ, ha])
  simpa using congrFun h1 j

/-- **[P4.h8.m19]** Loop coefficients of the target legs of the cut-adjacent graph in terms of the two
struck-quark lines. -/
theorem legs_adjacent (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti))
    (j : Fin (orderOneAdjacentGraph f left anti).g.loops) :
    R.loopCoeff (0 : Fin 10) j = R.loopCoeff (4 : Fin 10) j ∧
      R.loopCoeff (1 : Fin 10) j = R.loopCoeff (5 : Fin 10) j ∧
      R.loopCoeff (2 : Fin 10) j =
        -R.loopCoeff (4 : Fin 10) j - R.loopCoeff (5 : Fin 10) j := by
  obtain ⟨hp, hv⟩ := isFlow_loop R j
  have p0 : R.loopCoeff (3 : Fin 10) j = -R.loopCoeff (0 : Fin 10) j := hp (0 : Fin 10)
  have p1 : R.loopCoeff (6 : Fin 10) j = -R.loopCoeff (1 : Fin 10) j := hp (1 : Fin 10)
  have s0 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (0 : Fin 4) =
      ({0, 1, 2} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s1 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (1 : Fin 4) =
      ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (2 : Fin 4) =
      ({5, 6} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v0 := hv (0 : Fin 4)
  have v1 := hv (1 : Fin 4)
  have v2 := hv (2 : Fin 4)
  rw [s0, Finset.sum_insert (show (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10)) by decide),
    Finset.sum_pair (show (1 : Fin 10) ≠ 2 by decide)] at v0
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s2, Finset.sum_pair (show (5 : Fin 10) ≠ 6 by decide)] at v2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **[P4.h8.m17]** The uncut and the cut quark line of the cut-adjacent graph do not carry the same
loop momentum, up to orientation: the gluon momentum separates them. -/
theorem lines_ne_adjacent (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti))
    (h : (∀ j, R.loopCoeff (4 : Fin 10) j = R.loopCoeff (5 : Fin 10) j) ∨
      ∀ j, R.loopCoeff (4 : Fin 10) j = -R.loopCoeff (5 : Fin 10) j) : False := by
  have hL : (orderOneAdjacentGraph f left anti).g.loops = 2 := by simp [FGraph.loops]
  have legs := legs_adjacent f left anti R
  have htgt : ∀ e : Fin 10, (orderOneAdjacentGraph f left anti).g.kind
      ((orderOneAdjacentGraph f left anti).g.vtx e) = .target → e = 0 ∨ e = 1 ∨ e = 2 := by
    intro e; fin_cases e <;> simp
  refine not_proportional_of_spans hL (targetSpans_adjacent f left anti R)
    (fun j => R.loopCoeff (5 : Fin 10) j) fun e he => ?_
  rcases h with h | h <;> rcases htgt e he with rfl | rfl | rfl
  · exact ⟨1, fun j => by rw [(legs j).1, h j]; ring⟩
  · exact ⟨1, fun j => by rw [(legs j).2.1]; ring⟩
  · exact ⟨-2, fun j => by rw [(legs j).2.2, h j]; ring⟩
  · exact ⟨-1, fun j => by rw [(legs j).1, h j]; ring⟩
  · exact ⟨1, fun j => by rw [(legs j).2.1]; ring⟩
  · exact ⟨0, fun j => by rw [(legs j).2.2, h j]; ring⟩

/-- **[P4.h8.m18]** The cut-adjacent graph has no on-shell self-energy insertion [GE.E27b]. -/
theorem onShellInsertion_adjacent (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  unfold onShellInsertion at H
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, true_implies] at H
  obtain ⟨h, ⟨⟨⟨c1, c2⟩, c3⟩, -⟩, h', ⟨c5, -⟩, hs⟩ := H
  have p4 : ∀ j, R.loopCoeff (7 : Fin 10) j = -R.loopCoeff (4 : Fin 10) j := fun j =>
    congrFun (R.pair_loop (4 : Fin 10)) j
  have p5 : ∀ j, R.loopCoeff (8 : Fin 10) j = -R.loopCoeff (5 : Fin 10) j := fun j =>
    congrFun (R.pair_loop (5 : Fin 10)) j
  have hh : ∀ e : Fin 10, (!Canon.isCut (orderOneAdjacentGraph f left anti) e) = true →
      ((orderOneAdjacentGraph f left anti).g.kind
        ((orderOneAdjacentGraph f left anti).g.vtx e) != .target) = true →
      ((orderOneAdjacentGraph f left anti).g.kind ((orderOneAdjacentGraph f left anti).g.vtx
        ((orderOneAdjacentGraph f left anti).g.pair e)) != .target) = true →
      (left = true ∧ (e = 4 ∨ e = 7)) ∨ (left = false ∧ (e = 5 ∨ e = 8)) := by
    intro e
    cases left <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut]
  have hh' : ∀ e : Fin 10, Canon.isCut (orderOneAdjacentGraph f left anti) e = true →
      (left = true ∧ (e = 5 ∨ e = 8)) ∨ (left = false ∧ (e = 4 ∨ e = 7)) := by
    intro e
    cases left <;> fin_cases e <;> simp (config := {decide := true}) [Canon.isCut]
  have hpr : ∀ e : Fin 10, ∀ j, R.loopCoeff ((orderOneAdjacentGraph f left anti).g.pair e) j =
      -R.loopCoeff e j := fun e j => congrFun (R.pair_loop e) j
  have hs' : (∀ j, R.loopCoeff h j = R.loopCoeff h' j) ∨
      ∀ j, R.loopCoeff h j = -R.loopCoeff h' j := by
    rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact Or.inl fun j => beq_iff_eq.1 (hs j)
    · exact Or.inr fun j => (beq_iff_eq.1 (hs j)).trans (hpr h' j)
  refine lines_ne_adjacent f left anti R ?_
  rcases hh h c1 c2 c3 with ⟨l1, rfl | rfl⟩ | ⟨l1, rfl | rfl⟩ <;>
    rcases hh' h' c5 with ⟨l2, rfl | rfl⟩ | ⟨l2, rfl | rfl⟩ <;>
    first
    | (exfalso; rw [l1] at l2; exact Bool.noConfusion l2)
    | (rcases hs' with hs' | hs'
       · first
         | exact Or.inl fun j => by linarith [hs' j, p4 j, p5 j]
         | exact Or.inr fun j => by linarith [hs' j, p4 j, p5 j]
       · first
         | exact Or.inl fun j => by linarith [hs' j, p4 j, p5 j]
         | exact Or.inr fun j => by linarith [hs' j, p4 j, p5 j])

/-- **[P4.h8.m20]** Every half-edge of the cut-adjacent graph carries, up to sign, the loop momentum
of one of the two struck-quark lines or their sum. -/
theorem forms_adjacent (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti)) (e : Fin 10) :
    (∀ x, R.loopCoeff e x = R.loopCoeff (4 : Fin 10) x) ∨
      (∀ x, R.loopCoeff e x = -R.loopCoeff (4 : Fin 10) x) ∨
      (∀ x, R.loopCoeff e x = R.loopCoeff (5 : Fin 10) x) ∨
      (∀ x, R.loopCoeff e x = -R.loopCoeff (5 : Fin 10) x) ∨
      (∀ x, R.loopCoeff e x = R.loopCoeff (4 : Fin 10) x + R.loopCoeff (5 : Fin 10) x) ∨
      ∀ x, R.loopCoeff e x = -(R.loopCoeff (4 : Fin 10) x + R.loopCoeff (5 : Fin 10) x) := by
  have l := legs_adjacent f left anti R
  have p : ∀ (e e' : Fin 10), (orderOneAdjacentGraph f left anti).g.pair e = e' →
      ∀ x, R.loopCoeff e' x = -R.loopCoeff e x := by
    rintro e _ rfl x
    exact congrFun (R.pair_loop e) x
  have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by
    fin_cases e <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl fun x => (l x).1
  · exact Or.inr (Or.inr (Or.inl fun x => (l x).2.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun x => by rw [(l x).2.2]; ring))))
  · exact Or.inr (Or.inl fun x => by rw [p 0 3 rfl x, (l x).1])
  · exact Or.inl fun x => rfl
  · exact Or.inr (Or.inr (Or.inl fun x => rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun x => by rw [p 1 6 rfl x, (l x).2.1])))
  · exact Or.inr (Or.inl fun x => p 4 7 rfl x)
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun x => p 5 8 rfl x)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x => by
      rw [p 2 9 rfl x, (l x).2.2]; ring))))

/-- **[P4.h8.m.d13]** Left half-edge of the cut quark line of the cut-adjacent graph. -/
def adjCutEnd (left : Bool) : Fin 10 := if left then 8 else 4

/-- **[P4.h8.m21]** Solve loop of the cut-adjacent graph: the cut line has coefficient `±1` on it. -/
theorem solveLoops_adjacent (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti)) :
    ∃ j i, i ≠ j ∧ solveLoops (Term.base k R) = [j] ∧
      (R.loopCoeff (adjCutEnd left) j = 1 ∨ R.loopCoeff (adjCutEnd left) j = -1) := by
  have hL : (orderOneAdjacentGraph f left anti).g.loops = 2 := by simp [FGraph.loops]
  have hcr : cutReps (Γ := orderOneAdjacentGraph f left anti) = [adjCutEnd left] :=
    (orderOneWard_cutReps f left anti).1
  have heik : ∀ x, eikCoord R x = false := by
    intro x
    unfold eikCoord
    generalize R.coord x = e
    have : ((orderOneAdjacentGraph f left anti).g.field e == .eikonal) = false := by
      cases anti <;> fin_cases e <;> rfl
    rw [this, Bool.and_false]
  have hex : ∀ j : Fin (orderOneAdjacentGraph f left anti).g.loops, ∃ i, i ≠ j := by
    rw [hL]; intro j; exact exists_ne j
  have cc : ∀ x y, R.loopCoeff (R.coord x) y = if y = x then 1 else 0 := by
    intro x y; rw [R.coord_loop, Pi.single_apply]
  have p5 : ∀ x, R.loopCoeff (8 : Fin 10) x = -R.loopCoeff (5 : Fin 10) x := fun x =>
    congrFun (R.pair_loop (5 : Fin 10)) x
  have unit : ∀ j i, i ≠ j → (R.loopCoeff (adjCutEnd left) j = 0 ∨
      R.loopCoeff (adjCutEnd left) j = 1 ∨ R.loopCoeff (adjCutEnd left) j = -1) ∧
      ¬(R.loopCoeff (adjCutEnd left) j = 0 ∧ R.loopCoeff (adjCutEnd left) i = 0) := by
    intro j i hij
    have h1 := cc j j
    have h2 := cc j i
    have h3 := cc i i
    have h4 := cc i j
    rw [ite_eq_left rfl] at h1 h3
    rw [ite_eq_right hij] at h2
    rw [ite_eq_right hij.symm] at h4
    have c5j := p5 j
    have c5i := p5 i
    have goal : ∀ x y : ℤ, (x = R.loopCoeff (4 : Fin 10) j ∧ y = R.loopCoeff (4 : Fin 10) i ∨
        x = -R.loopCoeff (5 : Fin 10) j ∧ y = -R.loopCoeff (5 : Fin 10) i) →
        (x = 0 ∨ x = 1 ∨ x = -1) ∧ ¬(x = 0 ∧ y = 0) := by
      intro x y hxy
      rcases forms_adjacent f left anti R (R.coord j) with g | g | g | g | g | g <;>
        rcases forms_adjacent f left anti R (R.coord i) with g' | g' | g' | g' | g' | g' <;>
        (have a1 := g j; have a2 := g i; have a3 := g' j; have a4 := g' i
         rw [h1] at a1; rw [h2] at a2; rw [h4] at a3; rw [h3] at a4
         clear g g' h1 h2 h3 h4 c5j c5i
         generalize R.loopCoeff (4 : Fin 10) j = A at *
         generalize R.loopCoeff (4 : Fin 10) i = B at *
         generalize R.loopCoeff (5 : Fin 10) j = C at *
         generalize R.loopCoeff (5 : Fin 10) i = D at *
         omega)
    cases left
    · exact goal _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact goal _ _ (Or.inr ⟨c5j, c5i⟩)
  obtain ⟨x, -⟩ : ∃ x : Fin (orderOneAdjacentGraph f left anti).g.loops, True := by
    rw [hL]; exact ⟨0, trivial⟩
  obtain ⟨y, hy⟩ := hex x
  have hne : ∃ x, R.loopCoeff (adjCutEnd left) x ≠ 0 := by
    by_contra hn
    push Not at hn
    exact (unit x y hy).2 ⟨hn x, hn y⟩
  obtain ⟨j, hj, hj0⟩ := exists_solveLoops_single (Term.base k R) hcr heik hne
  obtain ⟨i, hi⟩ := hex j
  exact ⟨j, i, hi, hj, (unit j i hi).1.resolve_left hj0⟩

/-- **[P4.h8.m22]** Photon coefficients of the cut-adjacent graph when `q` avoids the target legs. -/
theorem qCoeff_adjacent (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti))
    (hq : ∀ h, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) → R.qCoeff h = 0)
    (e : Fin 10) : R.qCoeff e = ![0, 0, 0, 0, 1, -1, 0, -1, 1, 0] e := by
  have q0 : R.qCoeff (0 : Fin 10) = 0 := hq (0 : Fin 10) rfl
  have q1 : R.qCoeff (1 : Fin 10) = 0 := hq (1 : Fin 10) rfl
  have q2 : R.qCoeff (2 : Fin 10) = 0 := hq (2 : Fin 10) rfl
  have p0 : R.qCoeff (3 : Fin 10) = -R.qCoeff (0 : Fin 10) := R.pair_q (0 : Fin 10)
  have p1 : R.qCoeff (6 : Fin 10) = -R.qCoeff (1 : Fin 10) := R.pair_q (1 : Fin 10)
  have p2 : R.qCoeff (9 : Fin 10) = -R.qCoeff (2 : Fin 10) := R.pair_q (2 : Fin 10)
  have p4 : R.qCoeff (7 : Fin 10) = -R.qCoeff (4 : Fin 10) := R.pair_q (4 : Fin 10)
  have p5 : R.qCoeff (8 : Fin 10) = -R.qCoeff (5 : Fin 10) := R.pair_q (5 : Fin 10)
  have s1 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (1 : Fin 4) =
      ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (2 : Fin 4) =
      ({5, 6} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v1 := R.cons_q (1 : Fin 4)
  have v2 := R.cons_q (2 : Fin 4)
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide),
    show qSource (orderOneAdjacentGraph f left anti) (1 : Fin 4) = 1 from rfl] at v1
  rw [s2, Finset.sum_pair (show (5 : Fin 10) ≠ 6 by decide),
    show qSource (orderOneAdjacentGraph f left anti) (2 : Fin 4) = -1 from rfl] at v2
  have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by
    fin_cases e <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q0
  · exact q1
  · exact q2
  · show _ = (0 : ℤ); linarith
  · show _ = (1 : ℤ); linarith
  · show _ = (-1 : ℤ); linarith
  · show _ = (0 : ℤ); linarith
  · show _ = (-1 : ℤ); linarith
  · show _ = (1 : ℤ); linarith
  · show _ = (0 : ℤ); linarith

/-- **[P4.h8.m23]** Flows of the cut-adjacent graph are fixed by the legs `0` and `2`. -/
theorem flow_det_adjacent (f : Fin nf) (left anti : Bool) (S : Fin 10 → ℤ)
    (hS : IsFlow (orderOneAdjacentGraph f left anti) S) (h0 : S 0 = 0) (h2 : S 2 = 0)
    (e : Fin 10) : S e = 0 := by
  obtain ⟨hp, hv⟩ := hS
  have p0 : S 3 = -S 0 := hp (0 : Fin 10)
  have p1 : S 6 = -S 1 := hp (1 : Fin 10)
  have p2 : S 9 = -S 2 := hp (2 : Fin 10)
  have p4 : S 7 = -S 4 := hp (4 : Fin 10)
  have p5 : S 8 = -S 5 := hp (5 : Fin 10)
  have s0 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (0 : Fin 4) =
      ({0, 1, 2} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s1 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (1 : Fin 4) =
      ({3, 4} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have s2 : (orderOneAdjacentGraph f left anti).g.halfEdgesAt (2 : Fin 4) =
      ({5, 6} : Finset (Fin 10)) := by
    ext e; fin_cases e <;> simp [FGraph.halfEdgesAt]
  have v0 := hv (0 : Fin 4)
  have v1 := hv (1 : Fin 4)
  have v2 := hv (2 : Fin 4)
  rw [s0, Finset.sum_insert (show (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10)) by decide),
    Finset.sum_pair (show (1 : Fin 10) ≠ 2 by decide)] at v0
  rw [s1, Finset.sum_pair (show (3 : Fin 10) ≠ 4 by decide)] at v1
  rw [s2, Finset.sum_pair (show (5 : Fin 10) ≠ 6 by decide)] at v2
  have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by
    fin_cases e <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- **[P4.h8.m24]** The projected cut-adjacent term is [P4.h8.m.d11], and all loops flow into its hard
part. -/
theorem inflow_adjacent (f : Fin nf) (left anti : Bool)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti)) :
    ∀ x, x ∈ inflowLoops R ({0} : Finset (Fin 4)) :=
  mem_inflowLoops_of_spans (targetSpans_adjacent f left anti R) (A := ({0} : Finset (Fin 4)))
    (by
      intro e
      cases anti <;> fin_cases e <;> simp)

/-- **[P4.h8.m25]** The two-loop cut formula [P4.h8.m.h13] for the projected cut-adjacent term. -/
theorem termEvalDAt_adjTerm₀_cut (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (R : MomentumRouting (orderOneAdjacentGraph f left anti))
    (hq : ∀ h, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) → R.qCoeff h = 0)
    (hqm : 0 < (factorKin k).q.minus) :
    ∃ j i, i ≠ j ∧
      (R.loopCoeff (adjCutEnd left) j = 1 ∨ R.loopCoeff (adjCutEnd left) j = -1) ∧
      ∀ (ℓ : LoopMomenta (orderOneAdjacentGraph f left anti)) (η : ℝ) (ε : ℂ),
      termEvalDAt (adjTerm₀ f left anti k R) false 0 0 ℓ η ε =
        ((2 * Real.pi : ℂ) ^ (4 * (orderOneAdjacentGraph f left anti).g.loops))⁻¹ *
        ∫ y : ℝ, (cutWeight k.q (factorKin k).q (zcomb R (adjCutEnd left) ℓ) : ℂ) *
          preIntegrandD (adjTerm₀ f left anti k R)
          ⟨0, cutLoops j (R.loopCoeff (adjCutEnd left) j) (R.loopCoeff (adjCutEnd left) i)
            (cutHat k.q (factorKin k).q (zcomb R (adjCutEnd left) ℓ)) ⟨(ℓ i).1, y, (ℓ i).2⟩,
            0, true⟩ η (4 - 2 * ε) := by
  obtain ⟨j, i, hij, hsl, hs⟩ := solveLoops_adjacent f left anti k R
  have hL : (orderOneAdjacentGraph f left anti).g.loops = 2 := by simp [FGraph.loops]
  have hcr : cutReps (Γ := orderOneAdjacentGraph f left anti) = [adjCutEnd left] :=
    (orderOneWard_cutReps f left anti).1
  have hin := inflow_adjacent f left anti R
  have hoff : (orderOneAdjacentGraph f left anti).g.vtx (adjCutEnd left) ∉ ({0} : Finset (Fin 4)) ∧
      (orderOneAdjacentGraph f left anti).g.vtx
        ((orderOneAdjacentGraph f left anti).g.pair (adjCutEnd left)) ∉ ({0} : Finset (Fin 4)) := by
    cases left <;> constructor <;> simp [adjCutEnd]
  have hmom := fun (k' : Kin nf) L => (projTerm_momenta (Γ := orderOneAdjacentGraph f left anti)
    (.quark (0 : Fin 10) (1 : Fin 10)) ({0} : Finset (Fin 4)) k' R hin (adjCutEnd left) L).1
  have hF : ∀ L, (adjTerm₀ f left anti k R).factorTerm.propMom (adjCutEnd left) L =
      lineMomentum R (factorKin k).q (adjCutEnd left) (fun x => ⟨(L x).plus, 0, 0⟩) := by
    intro L
    refine (hmom { k with leadingPower := k.leadingPower || true } L).trans ?_
    rw [ite_eq_left hoff]
    have : ({ k with leadingPower := k.leadingPower || true } : Kin nf).q = (factorKin k).q := by
      cases h : k.leadingPower <;> simp [factorKin, Kin.q, h]
    rw [this]
    rfl
  have hα : plusCoeff (adjTerm₀ f left anti k R) j (adjCutEnd left) =
      R.loopCoeff (adjCutEnd left) j := by
    have hP : ∀ L, (adjTerm₀ f left anti k R).propMom (adjCutEnd left) L =
        lineMomentum R k.q (adjCutEnd left) (projLoops L) := by
      intro L
      refine (hmom k L).trans ?_
      rw [ite_eq_left hoff]
    unfold plusCoeff
    simp only [hP, lineMomentum, lcAdd, zlin, projLoops, apply_ite LC.plus, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add]
    ring
  refine ⟨j, i, hij, hs, fun ℓ η ε => ?_⟩
  exact termEvalDAt_two_loop_cut hL (adjTerm₀ f left anti k R) hij hcr hsl
    (by
      show targetLoop (Term.base k R) = some j
      unfold targetLoop
      rw [ite_eq_left (by rw [hcr]; rfl), hsl]
      rfl)
    (fun x => tgtLoop_of_spans _ (targetSpans_adjacent f left anti R) x) hs
    ((qCoeff_adjacent f left anti R hq (adjCutEnd left)).trans (by cases left <;> rfl)) hqm
    (by simp [Kin.q, photonMom]) hF hα ℓ η ε

/-- **[P4.h8.m26]** The projected cut-adjacent pre-integrand depends on the routing through the loop
parts of the line momenta. -/
theorem preIntegrandD_adjTerm₀_congr (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (hk : k.pdf = none) (R R' : MomentumRouting (orderOneAdjacentGraph f left anti))
    (hqq : ∀ e, R.qCoeff e = R'.qCoeff e)
    (L L' : FullLoop (orderOneAdjacentGraph f left anti))
    (h : ∀ e, zcomb R e (fun x => (L x).plus) = zcomb R' e (fun x => (L' x).plus) ∧
      zcomb R e (fun x => (L x).minus) = zcomb R' e (fun x => (L' x).minus) ∧
      zcomb R e (fun x => (L x).perp) = zcomb R' e (fun x => (L' x).perp)) (η : ℝ) (d : ℂ) :
    preIntegrandD (adjTerm₀ f left anti k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (adjTerm₀ f left anti k R') ⟨0, L', 0, true⟩ η d := by
  have hz : ∀ (Q : MomentumRouting (orderOneAdjacentGraph f left anti)) e (M : Type)
      [AddCommGroup M] [Module ℝ M], zcomb Q e (fun _ => (0 : M)) = 0 := by
    intro Q e M _ _; simp [zcomb]
  have full : ∀ q e, lineMomentum R q e L = lineMomentum R' q e L' := fun q e =>
    lineMomentum_of_zcomb R R' q e L L' (hqq e) (h e).1 (h e).2.1 (h e).2.2
  have proj : ∀ q e, lineMomentum R q e (projLoops L) = lineMomentum R' q e (projLoops L') :=
    fun q e => lineMomentum_of_zcomb R R' q e _ _ (hqq e) (h e).1
      ((hz R e ℝ).trans (hz R' e ℝ).symm) ((hz R e _).trans (hz R' e _).symm)
  have mom : ∀ (k' : Kin nf) e,
      (projTerm (Γ := orderOneAdjacentGraph f left anti) (.quark (0 : Fin 10) (1 : Fin 10))
        ({0} : Finset (Fin 4)) k' R).propMom e L =
      (projTerm (Γ := orderOneAdjacentGraph f left anti) (.quark (0 : Fin 10) (1 : Fin 10))
        ({0} : Finset (Fin 4)) k' R').propMom e L' ∧
      (projTerm (Γ := orderOneAdjacentGraph f left anti) (.quark (0 : Fin 10) (1 : Fin 10))
        ({0} : Finset (Fin 4)) k' R).vertexMom e L =
      (projTerm (Γ := orderOneAdjacentGraph f left anti) (.quark (0 : Fin 10) (1 : Fin 10))
        ({0} : Finset (Fin 4)) k' R').vertexMom e L' := by
    intro k' e
    obtain ⟨a1, a2⟩ := projTerm_momenta (Γ := orderOneAdjacentGraph f left anti)
      (.quark (0 : Fin 10) (1 : Fin 10)) ({0} : Finset (Fin 4)) k' R
      (inflow_adjacent f left anti R) e L
    obtain ⟨b1, b2⟩ := projTerm_momenta (Γ := orderOneAdjacentGraph f left anti)
      (.quark (0 : Fin 10) (1 : Fin 10)) ({0} : Finset (Fin 4)) k' R'
      (inflow_adjacent f left anti R') e L'
    refine ⟨a1.trans (Eq.trans ?_ b1.symm), a2.trans (Eq.trans ?_ b2.symm)⟩
    · split_ifs
      · exact proj _ e
      · exact full _ e
    · split_ifs
      · exact full _ e
      · exact proj _ e
  have hch : ∀ Q : MomentumRouting (orderOneAdjacentGraph f left anti),
      pairChain (adjTerm₀ f left anti k Q) = some (adjChain anti) := by
    intro Q
    have h1 := (openChain_adjacent_relabel (σV := Equiv.refl _) (σH := Equiv.refl _)
      f left anti k hk Q).1
    exact (pairChain_of_single rfl ((openChain_congr _ (Term.base k Q) rfl rfl).trans h1))
      |>.trans (by cases anti <;> rfl)
  exact preIntegrandD_congr_momenta (oneTargetGluon_adjacent f left anti) (adjTerm₀ f left anti k R)
    (adjTerm₀ f left anti k R') L L' hk rfl rfl (p := .quark (0 : Fin 10) (1 : Fin 10)) rfl rfl
    (hch R) (hch R') (by cases anti <;> rfl) rfl rfl (fun _ => rfl) (fun _ => rfl) rfl
    (fun e => (mom k e).1) (fun e => (mom k e).2)
    (fun e => (mom { k with leadingPower := k.leadingPower || true } e).1)
    (fun e => (mom { k with leadingPower := k.leadingPower || true } e).2) η d

/-- **[P4.h8.m12] Routing independence of the projected cut-adjacent term.** At fixed `η` the
integral over the loop variables does not depend on the routing, for routings without `q` on the
target legs and a projected photon with positive minus component. -/
theorem integral_termEvalDAt_adjTerm₀_routing (f : Fin nf) (left anti : Bool) (k : Kin nf)
    (hk : k.pdf = none) (hqm : 0 < (factorKin k).q.minus)
    (R R' : MomentumRouting (orderOneAdjacentGraph f left anti))
    (hq : ∀ h, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) → R.qCoeff h = 0)
    (hq' : ∀ h, (orderOneAdjacentGraph f left anti).g.vtx h = (0 : Fin 4) → R'.qCoeff h = 0)
    (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (adjTerm₀ f left anti k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (adjTerm₀ f left anti k R') false 0 0 ℓ η ε := by
  have hL : (orderOneAdjacentGraph f left anti).g.loops = 2 := by simp [FGraph.loops]
  obtain ⟨j, i, hij, hs, hV⟩ := termEvalDAt_adjTerm₀_cut f left anti k R hq hqm
  obtain ⟨j', i', hij', hs', hV'⟩ := termEvalDAt_adjTerm₀_cut f left anti k R' hq' hqm
  exact integral_two_loop_cut_routing hL (a := (0 : Fin 10)) (b := (2 : Fin 10))
    (fun S hS h0 h2 e => flow_det_adjacent f left anti S hS h0 h2 e) R R' hij hij' hs hs' k.q
    (factorKin k).q _ _ _
    (fun L => preIntegrandD (adjTerm₀ f left anti k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (fun L => preIntegrandD (adjTerm₀ f left anti k R') ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (fun ℓ => hV ℓ η ε) (fun ℓ => hV' ℓ η ε)
    fun L L' h => preIntegrandD_adjTerm₀_congr f left anti k hk R R'
      (fun e => (qCoeff_adjacent f left anti R hq e).trans
        (qCoeff_adjacent f left anti R' hq' e).symm) L L' h η _

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.r1] Relabelling invariance of the projected cut-adjacent term**: the target projection
has the dim-reg value of the representative on every labelling (uses [P4.h8.m12]). -/
theorem evalD_adjacent_relabel {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (left anti : Bool)
    (σV : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nV))
    (σH : Equiv.Perm (Fin (orderOneAdjacentGraph f left anti).g.nH)) (i : StructFn) {x Q : ℝ}
    (hx : 0 < x) (hQ : Q ≠ 0) (μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (orderOneAdjacentGraph f left anti).relabel σV σH)
          ((({0} : Finset (Fin 4)) : Finset (Fin (orderOneAdjacentGraph f left anti).g.nV)).map
            σV.toEmbedding))
        (disExpr th ct T ((orderOneAdjacentGraph f left anti).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε := by
  let Γ := orderOneAdjacentGraph f left anti
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 4))
  have hD : Γ.IsDIS := orderOneAdjacentGraph_isDIS f left anti
  have hg : Γ.g.gPower ≤ 2 := (orderOneAdjacentGraph_gPower f left anti).le.trans (by norm_num)
  have hA : Γ.IsRegion A := isRegion_adjacent f left anti
  have hV : 0 < Γ.g.nV := by simp [Γ]
  have hq : ∑ v, qSource Γ v = 0 := by
    cases left <;> simp [Γ, qSource, Fin.sum_univ_succ, VertexKind.photonFlavor]
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  have hfix : ∀ h, Γ.g.pair h ≠ h := by
    intro h; fin_cases h <;> simp (config := {decide := true}) [Γ]
  have hfixR : ∀ h, (Γ.relabel σV σH).g.pair h ≠ h := by
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [relabel_pair]
    exact fun e => hfix a (σH.injective e)
  have hOn (k : Kin th.nf) (R : MomentumRouting Γ) : onShellInsertion (Term.base k R) = false :=
    onShellInsertion_adjacent f left anti k R
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hD.wf hV hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hD.wf hV hq hW σV σH
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  have hqm : 0 < (factorKin k).q.minus := by
    rw [(factorKin_disKin_q_projectorP ct T i x Q μ).1]
    have := T.Pplus_pos
    positivity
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
  refine integral_termEvalDAt_adjTerm₀_routing f left anti k hk hqm R.unrelabel R0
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
  let Γ := orderOneWilsonGraph f left anti
  let a : Parton th.nf := if anti then Parton.antiquark f else Parton.quark f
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
    cases left <;> cases anti <;> fin_cases h <;> simp [Γ, Canon.isCut, FieldKind.dual]
  let k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, x, μ, μ, some (a, (x : ℝ)), false⟩
  have hk : k.pdf = some (a, (x : ℝ)) := rfl
  have hc := (orderOneWard_cutReps f left anti).2
  have hcR := cutReps_relabel_nil _ σV σH hc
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
      fun L => preIntegrandD_wilson_relabel f left anti k hk R L η _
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
    (hΓ : Γ ∈ labellings (orderOneAdjacentGraph f left anti)) (i : StructFn) {x Q : ℝ}
    (hx : 0 < x) (hQ : Q ≠ 0) (μ : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T Γ i x Q μ R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε := by
  simp only [labellings, Finset.mem_image] at hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := hΓ
  exact (sum_regionTerm_relabel_of_unique D ct T _ σV σH (isRegion_adjacent f left anti)
    (orderOneAdjacent_region_eq_target f left anti) i x Q μ ε).trans
    (evalD_adjacent_relabel D ct T f left anti σV σH i hx hQ μ ε)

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
