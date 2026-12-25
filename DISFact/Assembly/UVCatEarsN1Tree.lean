import DISFact.Graphs.QuarkReturns
import DISFact.Assembly.UVCatEarsN1TreeAssign

/-!
# [R.15a.3.E.h2n13] N1f: the Born value of the N1 graphs is the tree cut value

On every labelling and routing, `π · iπ · ∫_b shellBorn = C_F · 3!8!/(5!14!) ·` tree cut 1: the routing without the
vertex loop is a routing of the tree cut, the inner labels sum to `C_F` ([R.15a.3.E.h2n12f]).
-/

namespace DISFact.GE

open Chain MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n13a] Routing of a contracted graph:** the loops without `u`, half-edges read through `E`. -/
noncomputable def contractRouting {Γ Γt : CutGraph nf} (R : MomentumRouting Γ) (E : Fin Γt.g.nH → Fin Γ.g.nH)
    {u : Fin Γ.g.loops} (ι : Fin Γt.g.loops ≃ {j // j ≠ u})
    (hp : ∀ h, R.loopCoeff (E (Γt.g.pair h)) = -R.loopCoeff (E h))
    (hq : ∀ h, R.qCoeff (E (Γt.g.pair h)) = -R.qCoeff (E h))
    (hc : ∀ v, ∑ h ∈ Γt.g.halfEdgesAt v, R.loopCoeff (E h) = 0)
    (hcq : ∀ v, ∑ h ∈ Γt.g.halfEdgesAt v, R.qCoeff (E h) = qSource Γt v)
    (hco : ∀ j, j ≠ u → ∃ h, R.loopCoeff (E h) = Pi.single j 1) : MomentumRouting Γt where
  loopCoeff h i := R.loopCoeff (E h) (ι i).1
  qCoeff h := R.qCoeff (E h)
  pair_loop h := funext fun i => congrFun (hp h) _
  pair_q := hq
  cons_loop v := funext fun i => by
    have h := congrFun (hc v) (ι i).1
    simpa [Finset.sum_apply] using h
  cons_q := hcq
  coord i := (hco _ (ι i).2).choose
  coord_loop i := funext fun i' => by
    refine (congrFun (hco _ (ι i).2).choose_spec (ι i').1).trans ?_
    by_cases h : i' = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (ι.injective (Subtype.ext e))]

/-- **[R.15a.3.E.h2n13a]** A sum over the loops without a zero at `u`. -/
theorem sum_contract {n m : ℕ} {M : Type*} [AddCommMonoid M] {u : Fin n} (ι : Fin m ≃ {j // j ≠ u}) (F : Fin n → M)
    (h : F u = 0) : ∑ i, F (ι i).1 = ∑ j, F j := by
  rw [Equiv.sum_comp ι fun j => F j.1, ← Finset.sum_subtype (Finset.univ.erase u) (by simp) F]
  exact Finset.sum_erase _ h

/-- **[R.15a.3.E.h2n13a]** The momentum of a line without the loop `u` is that of the contracted routing. -/
theorem propMom_contract {Γ Γt : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) (R' : MomentumRouting Γt)
    (e : Fin Γ.g.nH) (e' : Fin Γt.g.nH) {u : Fin Γ.g.loops} (ι : Fin Γt.g.loops ≃ {j // j ≠ u})
    (hl : ∀ i, R'.loopCoeff e' i = R.loopCoeff e (ι i).1) (hq : R'.qCoeff e' = R.qCoeff e)
    (hu : R.loopCoeff e u = 0) (L : FullLoop Γ) :
    (Term.base k R).propMom e L = (Term.base k R').propMom e' fun i => L (ι i).1 := by
  have h : zlin (R'.loopCoeff e') (fun i => L (ι i).1) = zlin (R.loopCoeff e) L := by
    simp only [zlin, hl]
    rw [sum_contract ι (fun j => (R.loopCoeff e j : ℝ) * (L j).plus) (by simp [hu]),
      sum_contract ι (fun j => (R.loopCoeff e j : ℝ) * (L j).minus) (by simp [hu]),
      sum_contract ι (fun j => (R.loopCoeff e j : ℝ) • (L j).perp) (by simp [hu])]
  simp only [Term.propMom, Term.base, MomSub.id_apply, lineMomentum]
  rw [h, hq]

/-- **[R.15a.3.E.h2n13b]** No closed fermion loop without a closed quark walk.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hc`, the quark lines cross the cut in
one direction only; a returning line gives the exponent [GE.E12b] a `1`. -/
theorem closedFermionLoops_eq_zero_of_acyclic {G : CutGraph nf} (ha : ∀ h : Fin G.g.nH, h ∉ walkQuark G.g.nH h)
    {a : Bool} (hc : noSideStep G a = true) : closedFermionLoops (Γ := G) = 0 :=
  closedFermionLoops_eq_zero_of_oneWay ha hc

/-- **[R.15a.3.E.h2n13b]** Without closed quark walks the exponent [GE.E12b] is the same on every
labelling. -/
theorem closedFermionLoops_relabel_acyclic {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) := by
  refine closedFermionLoops_relabel_of_acyclic σV σH (fun h => ?_) ha
  obtain ⟨a, rfl⟩ := σH.surjective h
  erw [walkQuark_unrelabel_of_nt fun v hv f => hu v hv _]
  intro hm
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact ha a (σH.injective he ▸ hb)

/-- **[R.15a.3.E.h2n13b]** The exponent is `0` on every labelling.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hc`, the quark lines cross the cut in
one direction only; a returning line gives the exponent [GE.E12b] a `1`. -/
theorem closedFermionLoops_relabel_eq_zero {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) {a : Bool} (hc : noSideStep Γ a = true) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = 0 :=
  (closedFermionLoops_relabel_acyclic σV σH hu ha).trans (closedFermionLoops_eq_zero_of_oneWay ha hc)

/-- **[R.15a.3.E.h2n13c]** The colour factor on a labelling, at the transported assignment. -/
theorem colorFactorD_unrelabel_of_slots {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f', ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (hop : ∀ v, isPdfOp (Γ := Γ) v = false) (heik : ∀ v, Γ.g.kind v ≠ .eikonalG) (hfix : ∀ h, Γ.g.pair h ≠ h)
    (hsym : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h) (σ : Assign Γ) :
    colorFactorD (Term.base k R) (fun h => σ (σH.symm h) : Assign (Γ.relabel σV σH)) =
      colorFactorD (Term.base k R.unrelabel) σ := by
  refine (colorFactorD_eq_prod _ _).trans (Eq.trans ?_ (colorFactorD_eq_prod _ σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix (hsym σ)]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  by_cases hv : Γ.g.kind v = .target
  · have hv' : (Γ.relabel σV σH).g.kind (σV v) = .target := by
      erw [relabel_kind]; exact hv
    simp only [vertexColorFactor, hv, hv', if_true]
  · exact (vertexColorFactor_unrelabel _ _ rfl σ v (hop v) (heik v) (hu v hv)).symm

/-- **[R.15a.3.E.h2n13c]** Chain ends at the transported assignment. -/
theorem entryAt_unrelabel {Γ : CutGraph nf} (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (σ : Assign Γ) (a b : Fin Γ.g.nH) :
    entryAt (Γ := Γ.relabel σV σH) (fun h => σ (σH.symm h)) (σH a) (σH b) = entryAt σ a b := by
  unfold entryAt
  refine Prod.ext ?_ (spin4_unrelabel (σV := σV) σ a)
  have hp : (Γ.relabel σV σH).g.pair (σH b) = σH (Γ.g.pair b) := by erw [relabel_pair]
  dsimp only
  rw [hp]
  exact spin4_unrelabel (σV := σV) σ _

/-- **[R.15a.3.E.h2n13d]** [R.15a.3.E.h2y26b] on a graph without gluons. -/
theorem chainMatMD_photon_of_noGluon {Γ : CutGraph nf} {h0 b : Fin Γ.g.nH} (k : Kin nf)
    (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) {f : Fin nf} (hg : ∀ h, Γ.g.field h ≠ .gluon)
    {μT : Fin Γ.g.nH → Fin 4} {pm : PhotonMode} {ρ : Option (Fin 4)}
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) (t0 : Γ.g.kind (Γ.g.vtx h0) = .target)
    (kb : Γ.g.kind (Γ.g.vtx b) = .current f) (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target) :
    chainMatMD (Term.base k R) H η d pm [h0, b] μT ρ = photonConst k b f • DiracModel4.γ (chainPhotonVec k ρ) := by
  have r1 : tgtGluonReps (Γ := Γ) = [] := by
    simp [tgtGluonReps, gluonReps, hg]
  have q0 := quarkLineD_tgt k R H η h0 (.inl t0)
  have qb := quarkLineD_tgt k R H η b (.inr tb)
  have vb := vertexLineD_current_eq (Term.base k R) pm [] kb
  have nb := ctVertexLineD_eq_nil (Term.base k R) H pm b (by simp [kb]) (by simp [kb])
  have hkin : (Term.base k R).kin = k := rfl
  have e : chainMatMD (Term.base k R) H η d pm [h0, b] μT ρ =
      flatMatD H d [(photonConst k b f, [Atom.vec (chainPhotonVec k ρ)])] := by
    rw [chainMatMD_eq_of_noGluon _ H η d pm _ μT ρ hg]
    rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, hs⟩
    · simp [chainLineD, chainElemsD, r1, q0, qb, vb, nb, fmul, fone, fsmul,
        chainPhotonVec, phWord, photonConst, hkin]
    · obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 hs
      simp [chainLineD, chainElemsD, r1, q0, qb, vb, nb, fmul, fone, fsmul,
        chainPhotonVec, phWord, photonConst, hkin, photonSubst]
  rw [e, flatMatD_vec]

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n13d]** A photon chain of tree cut 1 is a constant matrix. -/
theorem chainMatMD_tree (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsFGCut1 f g))
    (H : HardSplit (catEarsFGCut1 f g)) (hd : H.dir = 0) (η : ℝ) (d : ℂ) (μT : Fin (catEarsFGCut1 f g).g.nH → Fin 4)
    (pm : PhotonMode) (ρ : Option (Fin 4)) (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    chainMatMD (Term.base k R) H η d pm [0, 4] μT ρ =
        photonConst (Γ := catEarsFGCut1 f g) k 4 f • DiracModel4.γ (chainPhotonVec k ρ) ∧
      chainMatMD (Term.base k R) H η d pm [2, 6] μT ρ =
        photonConst (Γ := catEarsFGCut1 f g) k 6 g • DiracModel4.γ (chainPhotonVec k ρ) := by
  have hg : ∀ h, (catEarsFGCut1 f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have key := fun (h0 b : Fin (catEarsFGCut1 f g).g.nH) (f' : Fin nf) =>
    chainMatMD_photon_of_noGluon (h0 := h0) (b := b) (f := f') k R H η d hg (μT := μT) (pm := pm) (ρ := ρ) hρ
  exact ⟨key 0 4 f rfl rfl rfl, key 2 6 g rfl rfl rfl⟩

/-- **[R.15a.3.E.h2n13d]** The tree cut has no closed fermion loop. -/
theorem closedFermionLoops_tree (f g : Fin nf) : closedFermionLoops (Γ := catEarsFGCut1 f g) = 0 :=
  closedFermionLoops_eq_zero_of_oneWay (a := false) (fun h => by
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]) rfl

/-- **[R.15a.3.E.h2n13d] The pre-integrand of tree cut 1** as a sum over assignments and photon index. -/
theorem preIntegrandD_tree_eq_sum (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsFGCut1 f g)) (L : FullLoop (catEarsFGCut1 f g)) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 4 =
      mcdPref (catEarsFGCut1 f g) * (photonConst (Γ := catEarsFGCut1 f g) k 4 f *
        photonConst (Γ := catEarsFGCut1 f g) k 6 g) * ∑ ρ : Option (Fin 4), phWt k ρ *
        ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 f g) => tgtSpinOnly τ),
          colorFactorD (Term.base k R) τ * (targetFactor (Term.base k R) τ L 0 *
            (DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 0 4).1 (entryAt τ 0 4).2 *
              DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 2 6).1 (entryAt τ 2 6).2)) := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false := fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false := fun _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false := fun _ => rfl
  have ht : ∀ v, (catEarsFGCut1 f g).g.kind v = .target ↔ v = 0 := fun v => by fin_cases v <;> simp
  have hv : (List.finRange (catEarsFGCut1 f g).g.nV).find? (fun v => (catEarsFGCut1 f g).g.kind v == .target) =
      some 0 := find?_eq_some_of_unique (List.mem_finRange _) (by simp)
        (fun v _ hv => (ht v).1 (by simpa using hv))
  have hoc : openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e4]
  have ho : openChain (Term.base k R) = none := openChain_eq_none_of_legs _ hv
    (by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter])
  rw [preIntegrandD_eq_preIntegrandMCD _ hk ho, preIntegrandMCD_eq_sum_two k R _ 0 hoc (List.Perm.refl _) hv
    (Nat.lt_of_not_le (of_decide_eq_false rfl)) (Nat.lt_of_not_le (of_decide_eq_false rfl)), mcdIdx, Finset.sum_product_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have c1 := fun μT => (chainMatMD_tree f g k R ⟨0, L, 0, true⟩ rfl 0 4 μT (phMode ρ) ρ (phMode_spec ρ)).1
  have c2 := fun μT => (chainMatMD_tree f g k R ⟨0, L, 0, true⟩ rfl 0 4 μT (phMode ρ) ρ (phMode_spec ρ)).2
  have n1 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, chainEntryD (Γ := catEarsFGCut1 f g) M τ [0, 4] =
      M (entryAt τ 0 4).1 (entryAt τ 0 4).2 := fun M => rfl
  have n2 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, chainEntryD (Γ := catEarsFGCut1 f g) M τ [2, 6] =
      M (entryAt τ 2 6).1 (entryAt τ 2 6).2 := fun M => rfl
  dsimp only
  rw [c1, c2, n1, n2, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **[R.15a.3.E.h2n13e] The double integral of the tree pre-integrand** over `(ℓ⁻, ℓ_T)` and `ℓ⁺` is `(2π)⁸` times tree
cut 1 [G.35], for every routing ([R.15a.3.E.h2x18b], [R.15a.3.E.h2x17g]). -/
theorem integral_preIntegrandD_tree (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) (R : MomentumRouting (catEarsFGCut1 f g)) :
    ∫ ℓ : LoopMomenta (catEarsFGCut1 f g), ∫ m : Fin (catEarsFGCut1 f g).g.loops → ℝ,
        preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, freeAllMinus ℓ m, 0, true⟩ 0 4 =
      (2 * Real.pi : ℂ) ^ (4 * (catEarsFGCut1 f g).g.loops) *
        ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) i x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g := by
  have h2 : ∀ ℓ : LoopMomenta (catEarsFGCut1 f g),
      termEvalDAt (Term.base (disKin th ct T i x Q μr) R) false 0 0 ℓ 0 0 =
      ((2 * Real.pi : ℂ) ^ (4 * (catEarsFGCut1 f g).g.loops))⁻¹ * ∫ m : Fin (catEarsFGCut1 f g).g.loops → ℝ,
        preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, freeAll ℓ m, 0, true⟩ 0 4 := fun ℓ => by
    have h := termEvalDAt_base_of_noCut (disKin th ct T i x Q μr) R (cutReps_catEarsFG f g)
      (virtFree_base_of_tgtCover (tgtCover_catEarsFGCut1 f g) _ R) ℓ 0 0
    rwa [mul_zero, sub_zero] at h
  have hp : (2 * Real.pi : ℂ) ^ (4 * (catEarsFGCut1 f g).g.loops) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  rw [← integral_termEvalDAt_catEarsFGCut1 th ct T hT f g i hx0 hx1 Q μr R]
  simp_rw [h2]
  rw [integral_const_mul, mul_inv_cancel_left₀ hp]
  exact (integral_swapLoops (F := fun L : FullLoop (catEarsFGCut1 f g) =>
    preIntegrandD (Term.base (disKin th ct T i x Q μr) R) ⟨0, L, 0, true⟩ 0 4)
    (integrable_preIntegrandD_catEarsFGCut1 f g _ rfl hT hx0 hx1 R)).2

/-- **[R.15a.3.E.h2n13f]** Tree half-edges in N1, vertex `L`. -/
abbrev n1LE : Fin 8 → Fin 14 := ![0, 1, 2, 3, 11, 9, 6, 7]

/-- **[R.15a.3.E.h2n13f] N1, vertex `L`, without the vertex loop:** a routing of the tree cut with the same
target-leg momenta. -/
theorem n1L_exists_treeRouting (f g : Fin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (u : Fin (catEarsVertexLeftFG f g).g.loops) (z0 : R.loopCoeff 0 u = 0) (z2 : R.loopCoeff 2 u = 0)
    (ι : Fin (catEarsFGCut1 f g).g.loops ≃ {j // j ≠ u}) :
    ∃ R' : MomentumRouting (catEarsFGCut1 f g), ∀ h, (∀ i, R'.loopCoeff h i = R.loopCoeff (n1LE h) (ι i).1) ∧
      R'.qCoeff h = R.qCoeff (n1LE h) := by
  obtain ⟨e1, e3, q1, -⟩ := n1L_legRouting f g R
  obtain ⟨q3, hall⟩ := n1L_lines f g R
  have pp : ∀ h, R.loopCoeff ((catEarsVertexLeftFG f g).g.pair h) = -R.loopCoeff h := R.pair_loop
  have qq : ∀ h, R.qCoeff ((catEarsVertexLeftFG f g).g.pair h) = -R.qCoeff h := R.pair_q
  have l4 : R.loopCoeff 11 = -R.loopCoeff 1 := pp 1
  have l5 : R.loopCoeff 9 = -R.loopCoeff 0 := pp 0
  have l6 : R.loopCoeff 6 = -R.loopCoeff 3 := pp 3
  have l7 : R.loopCoeff 7 = -R.loopCoeff 2 := pp 2
  have m4 : R.qCoeff 11 = -R.qCoeff 1 := qq 1
  have m5 : R.qCoeff 9 = -R.qCoeff 0 := qq 0
  have m6 : R.qCoeff 6 = -R.qCoeff 3 := qq 3
  have m7 : R.qCoeff 7 = -R.qCoeff 2 := qq 2
  refine ⟨contractRouting R n1LE ι ?_ ?_ ?_ ?_ ?_, fun h => ⟨fun _ => rfl, rfl⟩⟩
  · intro h
    fin_cases h <;> simp [l4, l5, l6, l7]
  · intro h
    fin_cases h <;> simp [m4, m5, m6, m7]
  · intro v
    fin_cases v <;> simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, l4, l5, l6, l7, e1, e3]
  · intro v
    fin_cases v <;> simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, m4, m5, m6, m7, q1, q3,
      qSource, VertexKind.photonFlavor] <;> omega
  · intro j hj
    have hz : R.loopCoeff (R.coord j) u = 0 := by
      rw [R.coord_loop]; exact Pi.single_eq_of_ne (Ne.symm hj) _
    rcases hall u z0 z2 _ hz with h | h | h | h <;> rw [R.coord_loop] at h
    · exact ⟨(0 : Fin 8), h.symm⟩
    · exact ⟨(1 : Fin 8), e1.trans h.symm⟩
    · exact ⟨(2 : Fin 8), h.symm⟩
    · exact ⟨(3 : Fin 8), e3.trans h.symm⟩

/-- **[R.15a.3.E.h2n13g]** Slot facts of N1, vertex `L`. -/
theorem n1L_slots (f g : Fin nf) :
    (∀ v, isPdfOp (Γ := catEarsVertexLeftFG f g) v = false) ∧ (∀ v, (catEarsVertexLeftFG f g).g.kind v ≠ .eikonalG) ∧
      (∀ h, (catEarsVertexLeftFG f g).g.pair h ≠ h) ∧
      (∀ (σ : Assign (catEarsVertexLeftFG f g)) h, pairColorFactor σ ((catEarsVertexLeftFG f g).g.pair h) =
        pairColorFactor σ h) ∧
      ∀ h : Fin (catEarsVertexLeftFG f g).g.nH, h ∉ walkQuark (catEarsVertexLeftFG f g).g.nH h := by
  refine ⟨fun v => by fin_cases v <;> rfl, fun v => by fin_cases v <;> simp, fun h => by fin_cases h <;> simp,
    fun σ h => ?_, fun h => ?_⟩
  · fin_cases h <;> exact if_congr eq_comm rfl rfl
  · fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]

/-- **[R.15a.3.E.h2n13h] N1f, pointwise:** on every labelling and routing of N1, vertex `L`, the summed Born integrand is
`C_F · 3!8!/(5!14!)` times the pre-integrand of the tree cut at `η = 0`, `d = 4`, for any projector. -/
theorem n1L_born_eq_tree (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)) (R' : MomentumRouting (catEarsFGCut1 f g))
    (L : FullLoop ((catEarsVertexLeftFG f g).relabel σV σH)) (L' : FullLoop (catEarsFGCut1 f g))
    (h0 : (Term.base k R).propMom (σH 0) L = (Term.base k R').propMom 0 L')
    (h1 : (Term.base k R).propMom (σH 1) L = (Term.base k R').propMom 1 L')
    (h2 : (Term.base k R).propMom (σH 2) L = (Term.base k R').propMom 2 L')
    (h3 : (Term.base k R).propMom (σH 3) L = (Term.base k R').propMom 3 L') (K : ℂ) :
    (photonConst (Γ := catEarsFGCut1 f g) k 4 f * photonConst (Γ := catEarsFGCut1 f g) k 6 g) *
      ∑ i ∈ mcdIdx ((catEarsVertexLeftFG f g).relabel σV σH),
        DiracModel4.γ (chainPhotonVec k i.2) (entryAt i.1 (σH 0) (σH 11)).1 (entryAt i.1 (σH 0) (σH 11)).2 *
          (loopK k R K (σH 2) (σH 6) i * targetFactor (Term.base k R) i.1 L (σV 0)) =
      K * (FR.CF * ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) / ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ)) *
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ 0 4 := by
  obtain ⟨-, huq, -⟩ := n1L_facts f g
  obtain ⟨hop, heik, hfix, hsym, hac⟩ := n1L_slots f g
  have pN : mcdPref ((catEarsVertexLeftFG f g).relabel σV σH) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 14 : ℂ)) * (1 / (4 * Real.pi : ℂ)) := by
    rw [mcdPref, closedFermionLoops_relabel_acyclic σV σH huq hac,
      closedFermionLoops_eq_zero_of_oneWay (a := false) hac rfl, pow_zero, mul_one]; rfl
  have pT : mcdPref (catEarsFGCut1 f g) =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) := by
    rw [mcdPref, closedFermionLoops_tree, pow_zero, mul_one]
  have hf := f.2
  have hg := g.2
  have hh : hList (catEarsVertexLeftFG f g) 0 = [0, 1, 2, 3] := rfl
  have hkey : ∀ a ∈ hList (catEarsVertexLeftFG f g) 0, ∀ b ∈ hList (catEarsVertexLeftFG f g) 0,
      targetLegOrderKey a = targetLegOrderKey b → a = b := by
    rw [hh]
    intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp [targetLegOrderKey] at hab; first | omega | linarith)
  have hsum : ∀ ρ : Option (Fin 4),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((catEarsVertexLeftFG f g).relabel σV σH) => tgtSpinOnly σ),
        colorFactorD (Term.base k R) σ * (targetFactor (Term.base k R) σ L (σV 0) *
          (DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ (σH 0) (σH 11)).1 (entryAt σ (σH 0) (σH 11)).2 *
            DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ (σH 2) (σH 6)).1 (entryAt σ (σH 2) (σH 6)).2)) =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 f g) => tgtSpinOnly τ),
          colorFactorD (Term.base k R') τ * (targetFactor (Term.base k R') τ L' 0 *
            (DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 0 4).1 (entryAt τ 0 4).2 *
              DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 2 6).1 (entryAt τ 2 6).2)) := by
    intro ρ
    rw [sum_assign_unrelabel, ← n1L_sum_assign f g k R.unrelabel R'
      (fun σ => targetFactor (Term.base k R.unrelabel) σ L 0 *
        (DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ 0 11).1 (entryAt σ 0 11).2 *
          DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ 2 6).1 (entryAt σ 2 6).2)) _ ?_]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [colorFactorD_unrelabel_of_slots σV σH k R huq hop heik hfix hsym σ,
        targetFactor_unrelabel_of_keys k R σ L 0 (by rw [hh]; simp) hkey,
        entryAt_unrelabel σV σH σ, entryAt_unrelabel σV σH σ]
    · intro τ a4 a5 a8 a10 a12 a13
      rw [targetFactor_n1LExt f g k R.unrelabel R' L L' h0 h1 h2 h3]
      have n1 : entryAt (n1LExt f g τ a4 a5 a8 a10 a12 a13) 0 11 = entryAt τ 0 4 := rfl
      have n2 : entryAt (n1LExt f g τ a4 a5 a8 a10 a12 a13) 2 6 = entryAt τ 2 6 := rfl
      rw [n1, n2]
  rw [preIntegrandD_tree_eq_sum f g k hk R' L', mcdIdx, Finset.sum_product_right]
  have hl : ∀ ρ : Option (Fin 4),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((catEarsVertexLeftFG f g).relabel σV σH) => tgtSpinOnly σ),
        DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ (σH 0) (σH 11)).1 (entryAt σ (σH 0) (σH 11)).2 *
          (loopK k R K (σH 2) (σH 6) (σ, ρ) * targetFactor (Term.base k R) σ L (σV 0)) =
      mcdPref ((catEarsVertexLeftFG f g).relabel σV σH) * K * phWt k ρ * (FR.CF *
        ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 f g) => tgtSpinOnly τ),
          colorFactorD (Term.base k R') τ * (targetFactor (Term.base k R') τ L' 0 *
            (DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 0 4).1 (entryAt τ 0 4).2 *
              DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 2 6).1 (entryAt τ 2 6).2))) := by
    intro ρ
    rw [← hsum ρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [loopK]
    ring
  dsimp only
  simp_rw [hl]
  rw [pN, pT]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
  have n3 : (Nat.factorial 3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n8 : (Nat.factorial 8 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n5 : (Nat.factorial 5 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n14 : (Nat.factorial 14 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have npi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Nat.cast_mul, Nat.cast_mul]
  generalize (Nat.factorial 3 : ℂ) = a3 at *
  generalize (Nat.factorial 8 : ℂ) = a8 at *
  generalize (Nat.factorial 5 : ℂ) = a5 at *
  generalize (Nat.factorial 14 : ℂ) = a14 at *
  field_simp

/-- **[R.15a.3.E.h2n13i]** The constant of N1, vertex `L`: `−16π² i` times the two photon constants of the tree cut. -/
theorem n1LConst_eq (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) :
    n1LConst f g σV σH k = -(16 * (Real.pi : ℂ) ^ 2 * Complex.I) *
      (photonConst (Γ := catEarsFGCut1 f g) k 4 f * photonConst (Γ := catEarsFGCut1 f g) k 6 g) := by
  have hs : ∀ h, ((catEarsVertexLeftFG f g).relabel σV σH).side (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx (σH h)) =
      (catEarsVertexLeftFG f g).side ((catEarsVertexLeftFG f g).g.vtx h) := fun h => by simp [CutGraph.relabel]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [n1LConst, vertexConst, photonConst, hs]
  simp [Chain.sideConj, Chain.i0Sign]
  ring_nf
  simp [Complex.I_sq, Complex.I_pow_four, pow_succ, Complex.I_mul_I, mul_assoc]

/-- **[R.15a.3.E.h2n13f]** Tree half-edges in N1, vertex `R`. -/
abbrev n1RE : Fin 8 → Fin 14 := ![0, 1, 2, 3, 4, 5, 11, 9]

/-- **[R.15a.3.E.h2n13f] N1, vertex `R`, without the vertex loop:** a routing of the tree cut with the same
target-leg momenta. -/
theorem n1R_exists_treeRouting (f g : Fin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (u : Fin (catEarsVertexRightFG f g).g.loops) (z0 : R.loopCoeff 0 u = 0) (z2 : R.loopCoeff 2 u = 0)
    (ι : Fin (catEarsFGCut1 g f).g.loops ≃ {j // j ≠ u}) :
    ∃ R' : MomentumRouting (catEarsFGCut1 g f), ∀ h, (∀ i, R'.loopCoeff h i = R.loopCoeff (n1RE h) (ι i).1) ∧
      R'.qCoeff h = R.qCoeff (n1RE h) := by
  obtain ⟨e1, e3, q1, -⟩ := n1R_legRouting f g R
  obtain ⟨q3, hall⟩ := n1R_lines f g R
  have pp : ∀ h, R.loopCoeff ((catEarsVertexRightFG f g).g.pair h) = -R.loopCoeff h := R.pair_loop
  have qq : ∀ h, R.qCoeff ((catEarsVertexRightFG f g).g.pair h) = -R.qCoeff h := R.pair_q
  have l4 : R.loopCoeff 4 = -R.loopCoeff 1 := pp 1
  have l5 : R.loopCoeff 5 = -R.loopCoeff 0 := pp 0
  have l6 : R.loopCoeff 11 = -R.loopCoeff 3 := pp 3
  have l7 : R.loopCoeff 9 = -R.loopCoeff 2 := pp 2
  have m4 : R.qCoeff 4 = -R.qCoeff 1 := qq 1
  have m5 : R.qCoeff 5 = -R.qCoeff 0 := qq 0
  have m6 : R.qCoeff 11 = -R.qCoeff 3 := qq 3
  have m7 : R.qCoeff 9 = -R.qCoeff 2 := qq 2
  refine ⟨contractRouting R n1RE ι ?_ ?_ ?_ ?_ ?_, fun h => ⟨fun _ => rfl, rfl⟩⟩
  · intro h
    fin_cases h <;> simp [l4, l5, l6, l7]
  · intro h
    fin_cases h <;> simp [m4, m5, m6, m7]
  · intro v
    fin_cases v <;> simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, l4, l5, l6, l7, e1, e3]
  · intro v
    fin_cases v <;> simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, m4, m5, m6, m7, q1, q3,
      qSource, VertexKind.photonFlavor] <;> omega
  · intro j hj
    have hz : R.loopCoeff (R.coord j) u = 0 := by
      rw [R.coord_loop]; exact Pi.single_eq_of_ne (Ne.symm hj) _
    rcases hall u z0 z2 _ hz with h | h | h | h <;> rw [R.coord_loop] at h
    · exact ⟨(0 : Fin 8), h.symm⟩
    · exact ⟨(1 : Fin 8), e1.trans h.symm⟩
    · exact ⟨(2 : Fin 8), h.symm⟩
    · exact ⟨(3 : Fin 8), e3.trans h.symm⟩

/-- **[R.15a.3.E.h2n13g]** Slot facts of N1, vertex `R`. -/
theorem n1R_slots (f g : Fin nf) :
    (∀ v, isPdfOp (Γ := catEarsVertexRightFG f g) v = false) ∧ (∀ v, (catEarsVertexRightFG f g).g.kind v ≠ .eikonalG) ∧
      (∀ h, (catEarsVertexRightFG f g).g.pair h ≠ h) ∧
      (∀ (σ : Assign (catEarsVertexRightFG f g)) h, pairColorFactor σ ((catEarsVertexRightFG f g).g.pair h) =
        pairColorFactor σ h) ∧
      ∀ h : Fin (catEarsVertexRightFG f g).g.nH, h ∉ walkQuark (catEarsVertexRightFG f g).g.nH h := by
  refine ⟨fun v => by fin_cases v <;> rfl, fun v => by fin_cases v <;> simp, fun h => by fin_cases h <;> simp,
    fun σ h => ?_, fun h => ?_⟩
  · fin_cases h <;> exact if_congr eq_comm rfl rfl
  · fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]

/-- **[R.15a.3.E.h2n13h] N1f, pointwise:** on every labelling and routing of N1, vertex `R`, the summed Born integrand is
`C_F · 3!8!/(5!14!)` times the pre-integrand of the tree cut at `η = 0`, `d = 4`, for any projector. -/
theorem n1R_born_eq_tree (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)) (R' : MomentumRouting (catEarsFGCut1 g f))
    (L : FullLoop ((catEarsVertexRightFG f g).relabel σV σH)) (L' : FullLoop (catEarsFGCut1 g f))
    (h0 : (Term.base k R).propMom (σH 0) L = (Term.base k R').propMom 0 L')
    (h1 : (Term.base k R).propMom (σH 1) L = (Term.base k R').propMom 1 L')
    (h2 : (Term.base k R).propMom (σH 2) L = (Term.base k R').propMom 2 L')
    (h3 : (Term.base k R).propMom (σH 3) L = (Term.base k R').propMom 3 L') (K : ℂ) :
    (photonConst (Γ := catEarsFGCut1 g f) k 4 g * photonConst (Γ := catEarsFGCut1 g f) k 6 f) *
      ∑ i ∈ mcdIdx ((catEarsVertexRightFG f g).relabel σV σH),
        DiracModel4.γ (chainPhotonVec k i.2) (entryAt i.1 (σH 2) (σH 11)).1 (entryAt i.1 (σH 2) (σH 11)).2 *
          (loopK k R K (σH 0) (σH 4) i * targetFactor (Term.base k R) i.1 L (σV 0)) =
      K * (FR.CF * ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) / ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ)) *
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ 0 4 := by
  obtain ⟨-, huq, -⟩ := n1R_facts f g
  obtain ⟨hop, heik, hfix, hsym, hac⟩ := n1R_slots f g
  have pN : mcdPref ((catEarsVertexRightFG f g).relabel σV σH) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 14 : ℂ)) * (1 / (4 * Real.pi : ℂ)) := by
    rw [mcdPref, closedFermionLoops_relabel_acyclic σV σH huq hac,
      closedFermionLoops_eq_zero_of_oneWay (a := false) hac rfl, pow_zero, mul_one]; rfl
  have pT : mcdPref (catEarsFGCut1 g f) =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) := by
    rw [mcdPref, closedFermionLoops_tree, pow_zero, mul_one]
  have hf := f.2
  have hg := g.2
  have hh : hList (catEarsVertexRightFG f g) 0 = [0, 1, 2, 3] := rfl
  have hkey : ∀ a ∈ hList (catEarsVertexRightFG f g) 0, ∀ b ∈ hList (catEarsVertexRightFG f g) 0,
      targetLegOrderKey a = targetLegOrderKey b → a = b := by
    rw [hh]
    intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp [targetLegOrderKey] at hab; first | omega | linarith)
  have hsum : ∀ ρ : Option (Fin 4),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((catEarsVertexRightFG f g).relabel σV σH) => tgtSpinOnly σ),
        colorFactorD (Term.base k R) σ * (targetFactor (Term.base k R) σ L (σV 0) *
          (DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ (σH 2) (σH 11)).1 (entryAt σ (σH 2) (σH 11)).2 *
            DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ (σH 0) (σH 4)).1 (entryAt σ (σH 0) (σH 4)).2)) =
      FR.CF * ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 g f) => tgtSpinOnly τ),
          colorFactorD (Term.base k R') τ * (targetFactor (Term.base k R') τ L' 0 *
            (DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 0 4).1 (entryAt τ 0 4).2 *
              DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 2 6).1 (entryAt τ 2 6).2)) := by
    intro ρ
    rw [sum_assign_unrelabel, ← n1R_sum_assign f g k R.unrelabel R'
      (fun σ => targetFactor (Term.base k R.unrelabel) σ L 0 *
        (DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ 2 11).1 (entryAt σ 2 11).2 *
          DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ 0 4).1 (entryAt σ 0 4).2)) _ ?_]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [colorFactorD_unrelabel_of_slots σV σH k R huq hop heik hfix hsym σ,
        targetFactor_unrelabel_of_keys k R σ L 0 (by rw [hh]; simp) hkey,
        entryAt_unrelabel σV σH σ, entryAt_unrelabel σV σH σ]
    · intro τ a4 a5 a8 a10 a12 a13
      rw [targetFactor_n1RExt f g k R.unrelabel R' L L' h0 h1 h2 h3]
      have n1 : entryAt (n1RExt f g τ a4 a5 a8 a10 a12 a13) 2 11 = entryAt τ 2 6 := rfl
      have n2 : entryAt (n1RExt f g τ a4 a5 a8 a10 a12 a13) 0 4 = entryAt τ 0 4 := rfl
      rw [n1, n2]
      ring
  rw [preIntegrandD_tree_eq_sum g f k hk R' L', mcdIdx, Finset.sum_product_right]
  have hl : ∀ ρ : Option (Fin 4),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((catEarsVertexRightFG f g).relabel σV σH) => tgtSpinOnly σ),
        DiracModel4.γ (chainPhotonVec k ρ) (entryAt σ (σH 2) (σH 11)).1 (entryAt σ (σH 2) (σH 11)).2 *
          (loopK k R K (σH 0) (σH 4) (σ, ρ) * targetFactor (Term.base k R) σ L (σV 0)) =
      mcdPref ((catEarsVertexRightFG f g).relabel σV σH) * K * phWt k ρ * (FR.CF *
        ∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 g f) => tgtSpinOnly τ),
          colorFactorD (Term.base k R') τ * (targetFactor (Term.base k R') τ L' 0 *
            (DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 0 4).1 (entryAt τ 0 4).2 *
              DiracModel4.γ (chainPhotonVec k ρ) (entryAt τ 2 6).1 (entryAt τ 2 6).2))) := by
    intro ρ
    rw [← hsum ρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [loopK]
    ring
  dsimp only
  simp_rw [hl]
  rw [pN, pT]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
  have n3 : (Nat.factorial 3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n8 : (Nat.factorial 8 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n5 : (Nat.factorial 5 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have n14 : (Nat.factorial 14 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have npi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Nat.cast_mul, Nat.cast_mul]
  generalize (Nat.factorial 3 : ℂ) = a3 at *
  generalize (Nat.factorial 8 : ℂ) = a8 at *
  generalize (Nat.factorial 5 : ℂ) = a5 at *
  generalize (Nat.factorial 14 : ℂ) = a14 at *
  field_simp

/-- **[R.15a.3.E.h2n13i]** The constant of N1, vertex `R`: `−16π² i` times the two photon constants of the tree cut. -/
theorem n1RConst_eq (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) :
    n1RConst f g σV σH k = -(16 * (Real.pi : ℂ) ^ 2 * Complex.I) *
      (photonConst (Γ := catEarsFGCut1 g f) k 4 g * photonConst (Γ := catEarsFGCut1 g f) k 6 f) := by
  have hs : ∀ h, ((catEarsVertexRightFG f g).relabel σV σH).side (((catEarsVertexRightFG f g).relabel σV σH).g.vtx (σH h)) =
      (catEarsVertexRightFG f g).side ((catEarsVertexRightFG f g).g.vtx h) := fun h => by simp [CutGraph.relabel]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [n1RConst, vertexConst, photonConst, hs]
  simp [Chain.sideConj, Chain.i0Sign]
  ring_nf
  simp [Complex.I_sq, Complex.I_pow_four, pow_succ, Complex.I_mul_I, mul_assoc]

end DISFact.CtGraphs
