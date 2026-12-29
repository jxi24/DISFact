import DISFact.Assembly.WilsonTwoClass
import DISFact.Assembly.WilsonTwoGluons
import DISFact.Assembly.FermionOrderWellFormed

/-!
# [P4.h12.b] Relabelling of the DIS graph with two target K gluons

[P4.h12.b.t1]: the pre-integrand of the target-projected graph `wilD` transports along every relabelling. The target slots of
two gluons on one side may be exchanged ([G.29], [GE.E11u1]). Model: [P4.h8.m10].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne CutGraph

variable {nf : ℕ}

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.t1] The pre-integrand of the projected DIS graph transports along every relabelling.** -/
theorem transportsD (f : Fin nf) (anti : Bool) (c : Option Bool) : TransportsD f anti c := by
  intro σV σH k hk R L η d
  let Γ := wilD f anti (c.getD true) (c.getD false)
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 5))
  let H : HardSplit (Γ.relabel σV σH) := ⟨0, L, 0, true⟩
  let t₀ : Term Γ := wilTerm f anti c k R.unrelabel
  let tR : Term (Γ.relabel σV σH) := projTerm (Γ := Γ.relabel σV σH) (.quark (σH (0 : Fin 14)) (σH (1 : Fin 14)))
    (A.map σV.toEmbedding) k R
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = (0 : Fin 5) := by intro v; fin_cases v <;> simp [Γ]
  have hqs : ∀ (v : Fin Γ.g.nV) (f' : Fin nf), ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1 := fun v f' =>
    slots_wilD f anti _ _ v (.quark f') (Or.inr ⟨f', rfl⟩)
  have h1 : openChain (Term.base k R.unrelabel) = some (wilChain anti) := openChain_wilD f anti c k hk R.unrelabel
  have h2 : openChain (Term.base k R) = some ((wilChain anti).map σH) := by
    refine openChain_unrelabel k R ht (a := if anti then (1 : Fin 14) else (0 : Fin 14)) ?_ hqs h1
    cases anti <;> simp (config := {decide := true}) [Γ, hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hkin : tR.kin = t₀.kin := rfl
  have hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L :=
    fun h L => propMom_approx_relabel k R A (0 : Fin 14) (1 : Fin 14) h L
  have hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L :=
    fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R A (0 : Fin 14) (1 : Fin 14) h L
  have hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel { k with leadingPower := k.leadingPower || true } R A h L
  have hins : ∀ h, tR.ins (σH h) = t₀.ins h := fun _ => rfl
  have hpR : tR.pairProj = [.quark (σH (0 : Fin 14)) (σH (1 : Fin 14))] := rfl
  have hp₀ : t₀.pairProj = [.quark (0 : Fin 14) (1 : Fin 14)] := rfl
  have hc : pairChain tR = (pairChain t₀).map (List.map σH) := by
    refine (pairChain_approx_relabel k R A (0 : Fin 14) (1 : Fin 14) _ h2 h1).trans ?_
    rfl
  have hc₀ : pairChain t₀ = some (wilChain anti) := by
    refine (pairChain_of_single hp₀ ((openChain_congr _ _ rfl rfl).trans h1)).trans ?_
    cases anti <;> rfl
  have ho₀ : pairOnTargets (wilChain anti : List (Fin Γ.g.nH)) t₀.pairProj = true := by rw [hp₀]; cases anti <;> rfl
  have hoR : pairOnTargets (Γ := Γ.relabel σV σH) ((wilChain anti : List (Fin Γ.g.nH)).map σH) tR.pairProj = true := by
    rw [hpR]
    erw [pairOnTargets_relabel]
    rw [hp₀] at ho₀
    exact ho₀
  have ht₀' : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some (0 : Fin 5) := rfl
  have hloop : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) := by
    have hacyclic : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h := by
      change ∀ h : Fin 14, _
      cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
        [Γ, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
    refine closedFermionLoops_relabel_of_acyclic σV σH (fun h => ?_) hacyclic
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [walkQuark_unrelabel hqs]
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hacyclic a (σH.injective he ▸ hb)
  -- the target factor
  have hDis : Γ.IsDIS := ((Set.Finite.mem_toFinset _).mp ((OrderTwoShape.wilson c).graph_mem_disGraphs f f anti)).1
  have hmT : (0 : Fin 5) ∈ A := Finset.mem_singleton_self _
  have hvs₀ : t₀.vsub (0 : Fin 5) = MomSub.id _ := by
    simp only [t₀, wilTerm, projTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
    exact ite_eq_left hmT
  have hvsR : tR.vsub (σV (0 : Fin 5)) = MomSub.id _ := by
    simp only [tR, projTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
    exact ite_eq_left (Finset.mem_map_of_mem _ hmT)
  have htf : ∀ (σ : Assign Γ) (L : FullLoop Γ), targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV (0 : Fin 5)) =
      targetFactor t₀ σ L (0 : Fin 5) := fun σ L =>
    (targetFactor_eq_base tR _ L _ rfl hvsR).trans
      ((targetFactor_unrelabel_of_isDISBase σV σH k R σ L hDis.toIsDISBase (vT := (0 : Fin 5)) rfl
        (by simp (config := {decide := true}) [Γ, hList, List.finRange_succ])).trans
        (targetFactor_eq_base t₀ σ L _ rfl hvs₀).symm)
  -- the K-gluon marks
  have hA := (CutGraph.relabelIso Γ σV σH).hardAttach_map A
  have hgn : ∀ b : Fin 14, Γ.g.field b = .gluon → b ∈ hardAttach Γ A → tR.gnum (σH b) = t₀.gnum b := by
    intro b hb hm
    have hm' : σH b ∈ hardAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) := by
      erw [hA]
      exact (Finset.mem_map' σH.toEmbedding).2 hm
    exact (ite_eq_left ⟨hm', (relabel_field (Γ := Γ) (σV := σV) (σH := σH) b).trans hb, Finset.notMem_empty _⟩).trans
      (ite_eq_left ⟨hm, hb, Finset.notMem_empty _⟩).symm
  have hg₁ : tR.gnum (σH (8 : Fin 14)) = t₀.gnum (8 : Fin 14) := hgn 8 (by cases anti <;> rfl) (by simp [hardAttach, Γ, A])
  have hg₂ : tR.gnum (σH (11 : Fin 14)) = t₀.gnum (11 : Fin 14) := hgn 11 (by cases anti <;> rfl) (by simp [hardAttach, Γ, A])
  change preIntegrandD tR H η d = preIntegrandD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d
  refine (preIntegrandD_of_pairProj tR hk (by simp [hpR]) H η d).trans
    (Eq.trans ?_ (preIntegrandD_of_pairProj t₀ hk (by simp [hp₀]) _ η d).symm)
  unfold preIntegrandPPD
  rw [hc, hc₀, findTarget_relabel ht, ht₀']
  simp only [Option.map_some]
  refine (ite_eq_left hoR).trans (Eq.trans ?_ (ite_eq_left ho₀).symm)
  refine preIntegrandPPT_relabel_of t₀ tR hkin rfl hp hins (fun _ => rfl) (fun _ => rfl) hpR hp₀ hloop
    (fun σ => colorFactorD_wilD_relabel f anti _ _ σV σH t₀ tR hkin σ) (0 : Fin 5) htf H η d _ fun pm μT' μT hμ => ?_
  have hgl : ∀ h ∈ (wilChain anti).tail, ((hList Γ (Γ.g.vtx h)).filter fun h => Γ.g.field h = .gluon).length ≤ 1 := by
    intro h hh
    refine slots_wilD f anti _ _ _ .gluon (Or.inl ?_)
    cases anti <;> simp only [wilChain, ite_true, ite_false, Bool.false_eq_true, List.tail_cons, List.mem_cons, List.not_mem_nil,
      or_false] at hh <;> rcases hh with rfl | rfl | rfl | rfl <;>
      first
        | exact (show (1 : Fin 5) ≠ 0 by decide) | exact (show (2 : Fin 5) ≠ 0 by decide)
        | exact (show (3 : Fin 5) ≠ 0 by decide) | exact (show (4 : Fin 5) ≠ 0 by decide)
  have hcons : wilChain anti = (wilChain anti).head! :: (wilChain anti).tail := by cases anti <;> rfl
  rw [hcons]
  exact pairHardMatD_relabel_of_two t₀.factorTerm tR.factorTerm (twoTargetGluons_wilD f anti _ _) rfl hpF hvF hins (fun _ => rfl)
    (fun _ => rfl) hg₁ hg₂ H η d pm _ _ hgl μT' μT hμ

end OrderTwo

end DISFact
