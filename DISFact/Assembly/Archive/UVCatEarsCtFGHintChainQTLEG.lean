-- superseded by Q-TLEG (#211), not built
-- Lemmas moved verbatim out of `DISFact.Assembly.UVCatEarsCtFGHintChain`: vertex momenta and propagator-free forms of the
-- `ctQuark` FG skeletons, which violate `no_target_leg`.
import DISFact.Assembly.UVCatEarsCtFGHintChain

namespace DISFact.CtGraphs

open DISFact.GE DISFact.Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2w65] Conservation at the `ctQuark` vertex of `catEarsCtQuarkLeft'FG`**: in every routing the
line `8` out of vertex `3` carries the momentum of the uncut line `4` into it. -/
theorem vertexMom_eight_catEarsCtQuarkLeft'FG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) (L : FullLoop (catEarsCtQuarkLeft'FG f g)) :
    (Term.base k R).vertexMom 8 L = (Term.base k R).propMom 4 L := by
  have P : ∀ i, R.loopCoeff (((catEarsCtQuarkLeft'FG f g)).g.pair 4) i = -R.loopCoeff 4 i :=
    fun i => by rw [R.pair_loop 4]; rfl
  have C : ∀ i, ∑ h ∈ (catEarsCtQuarkLeft'FG f g).g.halfEdgesAt 3, R.loopCoeff h i = 0 :=
    fun i => by rw [← Finset.sum_apply, R.cons_loop 3]; rfl
  have Pq := R.pair_q 4
  have Cq := R.cons_q 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at P C Pq Cq
  have hl : R.loopCoeff 8 = R.loopCoeff 4 := funext fun i => by
    have := P i; have := C i; omega
  have hq : R.qCoeff 8 = R.qCoeff 4 := by omega
  simp only [Term.vertexMom, Term.propMom, Term.base, lineMomentum, hl, hq]

/-- **[R.15a.3.E.h2w65] Conservation at the `ctQuark` vertex of `catEarsCtQuarkRight'FG`**: in every routing the
line `8` out of vertex `3` carries the momentum of the uncut line `6` into it. -/
theorem vertexMom_eight_catEarsCtQuarkRight'FG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) (L : FullLoop (catEarsCtQuarkRight'FG f g)) :
    (Term.base k R).vertexMom 8 L = (Term.base k R).propMom 6 L := by
  have P : ∀ i, R.loopCoeff (((catEarsCtQuarkRight'FG f g)).g.pair 6) i = -R.loopCoeff 6 i :=
    fun i => by rw [R.pair_loop 6]; rfl
  have C : ∀ i, ∑ h ∈ (catEarsCtQuarkRight'FG f g).g.halfEdgesAt 3, R.loopCoeff h i = 0 :=
    fun i => by rw [← Finset.sum_apply, R.cons_loop 3]; rfl
  have Pq := R.pair_q 6
  have Cq := R.cons_q 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at P C Pq Cq
  have hl : R.loopCoeff 8 = R.loopCoeff 6 := funext fun i => by
    have := P i; have := C i; omega
  have hq : R.qCoeff 8 = R.qCoeff 6 := by omega
  simp only [Term.vertexMom, Term.propMom, Term.base, lineMomentum, hl, hq]

/-- **[R.15a.3.E.h2w63] Propagator-free form for `catEarsCtQuarkLeftFG`** (skeleton routing): off
`p²(8) = 0` the `η = 0` pre-integrand is `Σ_σ K σ · targetFactor σ L` with `K` independent of the
hard loop momenta `L` (the uncut line `8` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem preIntegrandD_catEarsCtQuarkLeftFG_propFree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtQuarkLeftFG f g)) (d : ℂ) :
    ∃ K : Assign (catEarsCtQuarkLeftFG f g) → ℂ, ∀ L : FullLoop (catEarsCtQuarkLeftFG f g),
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 ≠ 0 →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkLeftFG f g) => tgtSpinOnly σ),
          K σ * targetFactor (Term.base k R) σ L 0 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeftFG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 8, 4], [2, 6]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hp : ([[0, 8, 4], [2, 6]] : List (List (Fin (catEarsCtQuarkLeftFG f g).g.nH))).any
      (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtQuarkLeftFG f g) hs)) = false := by
    simpa [hch] using (hR R).2
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor (Term.base k R) 0 0 true d _ 0
    (by simpa [Term.base] using hk) (hR R).1 hch hT (Term.factorTerm_base k R) hp
    {L | sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 = 0} (fun L hL L' hL' hs hh pm μT ρ hc => by
      simp only [Set.mem_ofPred_eq] at hL hL'
      rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc,
        chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [fval_optSubst_pair_mul k R _ rfl pm ρ 8 (by simp) (by simp [Canon.isCut]) rfl rfl hL,
      fval_optSubst_pair_mul k R _ rfl pm ρ 8 (by simp) (by simp [Canon.isCut]) rfl rfl hL',
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 4 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 0 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 4 (by simp)]
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 6 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 2 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 6 (by simp)])
  exact ⟨K, fun L hL => hK L hL⟩

/-- **[R.15a.3.E.h2w63] Propagator-free form for `catEarsCtQuarkLeft'FG`** (skeleton routing): off
`p²(4) = 0` the `η = 0` pre-integrand is `Σ_σ K σ · targetFactor σ L` with `K` independent of the
hard loop momenta `L` (the uncut line `4` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem preIntegrandD_catEarsCtQuarkLeft'FG_propFree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) (d : ℂ) :
    ∃ K : Assign (catEarsCtQuarkLeft'FG f g) → ℂ, ∀ L : FullLoop (catEarsCtQuarkLeft'FG f g),
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 4 ≠ 0 →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkLeft'FG f g) => tgtSpinOnly σ),
          K σ * targetFactor (Term.base k R) σ L 0 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeft'FG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4, 8], [2, 6]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hp : ([[0, 4, 8], [2, 6]] : List (List (Fin (catEarsCtQuarkLeft'FG f g).g.nH))).any
      (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtQuarkLeft'FG f g) hs)) = false := by
    simpa [hch] using (hR R).2
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor (Term.base k R) 0 0 true d _ 0
    (by simpa [Term.base] using hk) (hR R).1 hch hT (Term.factorTerm_base k R) hp
    {L | sqD (Term.base k R) ⟨0, L, 0, true⟩ 4 = 0} (fun L hL L' hL' hs hh pm μT ρ hc => by
      simp only [Set.mem_ofPred_eq] at hL hL'
      rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc,
        chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [fval_optSubst_pair_mul' k R ⟨0, L, 0, true⟩ rfl pm ρ 8 4 (by simp) (by simp)
        (by simp [Canon.isCut]) rfl rfl (vertexMom_eight_catEarsCtQuarkLeft'FG f g k R L) hL,
      fval_optSubst_pair_mul' k R ⟨0, L', 0, true⟩ rfl pm ρ 8 4 (by simp) (by simp)
        (by simp [Canon.isCut]) rfl rfl (vertexMom_eight_catEarsCtQuarkLeft'FG f g k R L') hL',
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 8 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 0 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 4 (by simp)]
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 6 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 2 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 6 (by simp)])
  exact ⟨K, fun L hL => hK L hL⟩

/-- **[R.15a.3.E.h2w63] Propagator-free form for `catEarsCtQuarkRightFG`** (skeleton routing): off
`p²(8) = 0` the `η = 0` pre-integrand is `Σ_σ K σ · targetFactor σ L` with `K` independent of the
hard loop momenta `L` (the uncut line `8` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem preIntegrandD_catEarsCtQuarkRightFG_propFree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtQuarkRightFG f g)) (d : ℂ) :
    ∃ K : Assign (catEarsCtQuarkRightFG f g) → ℂ, ∀ L : FullLoop (catEarsCtQuarkRightFG f g),
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 ≠ 0 →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkRightFG f g) => tgtSpinOnly σ),
          K σ * targetFactor (Term.base k R) σ L 0 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRightFG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 8, 6]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hp : ([[0, 4], [2, 8, 6]] : List (List (Fin (catEarsCtQuarkRightFG f g).g.nH))).any
      (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtQuarkRightFG f g) hs)) = false := by
    simpa [hch] using (hR R).2
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor (Term.base k R) 0 0 true d _ 0
    (by simpa [Term.base] using hk) (hR R).1 hch hT (Term.factorTerm_base k R) hp
    {L | sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 = 0} (fun L hL L' hL' hs hh pm μT ρ hc => by
      simp only [Set.mem_ofPred_eq] at hL hL'
      rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc,
        chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 4 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 0 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 4 (by simp)]
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [fval_optSubst_pair_mul k R _ rfl pm ρ 8 (by simp) (by simp [Canon.isCut]) rfl rfl hL,
      fval_optSubst_pair_mul k R _ rfl pm ρ 8 (by simp) (by simp [Canon.isCut]) rfl rfl hL',
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 6 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 2 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 6 (by simp)])
  exact ⟨K, fun L hL => hK L hL⟩

/-- **[R.15a.3.E.h2w63] Propagator-free form for `catEarsCtQuarkRight'FG`** (skeleton routing): off
`p²(6) = 0` the `η = 0` pre-integrand is `Σ_σ K σ · targetFactor σ L` with `K` independent of the
hard loop momenta `L` (the uncut line `6` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_propFree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) (d : ℂ) :
    ∃ K : Assign (catEarsCtQuarkRight'FG f g) → ℂ, ∀ L : FullLoop (catEarsCtQuarkRight'FG f g),
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 ≠ 0 →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkRight'FG f g) => tgtSpinOnly σ),
          K σ * targetFactor (Term.base k R) σ L 0 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRight'FG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 6, 8]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hp : ([[0, 4], [2, 6, 8]] : List (List (Fin (catEarsCtQuarkRight'FG f g).g.nH))).any
      (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtQuarkRight'FG f g) hs)) = false := by
    simpa [hch] using (hR R).2
  obtain ⟨K, hK⟩ := preIntegrandD_eq_sum_targetFactor (Term.base k R) 0 0 true d _ 0
    (by simpa [Term.base] using hk) (hR R).1 hch hT (Term.factorTerm_base k R) hp
    {L | sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 = 0} (fun L hL L' hL' hs hh pm μT ρ hc => by
      simp only [Set.mem_ofPred_eq] at hL hL'
      rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc,
        chainMatMD_eq_prod_fval _ rfl _ _ hg pm hs μT ρ hc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 4 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 0 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 4 (by simp)]
      · simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        rw [fval_optSubst_pair_mul' k R ⟨0, L, 0, true⟩ rfl pm ρ 8 6 (by simp) (by simp)
        (by simp [Canon.isCut]) rfl rfl (vertexMom_eight_catEarsCtQuarkRight'FG f g k R L) hL,
      fval_optSubst_pair_mul' k R ⟨0, L', 0, true⟩ rfl pm ρ 8 6 (by simp) (by simp)
        (by simp [Canon.isCut]) rfl rfl (vertexMom_eight_catEarsCtQuarkRight'FG f g k R L') hL',
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 8 (by simp),
      quarkLineD_congr_of_tgt _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ 0 2 (by simp),
      ctVertexLineD_congr _ ⟨0, L, 0, true⟩ ⟨0, L', 0, true⟩ pm 6 (by simp)])
  exact ⟨K, fun L hL => hK L hL⟩

end DISFact.CtGraphs
