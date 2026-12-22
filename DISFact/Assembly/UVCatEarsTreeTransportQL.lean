import DISFact.Assembly.UVCatEarsTreeTransport

/-!
# [R.15a.3.E.h2x10] S9 T3 for `catEarsCtQuarkLeftFG` (pieces, B67)

The quark-counterterm skeleton has the extra half-edges `8, 9` (vertex `3` = `ctQuark f 1`) on the
tree line `0–5`. Routing, assignment split, target-spin filter, chain matrices and colour factor
are compared with tree cut 1; the target factor and the final sum are open (B67).
-/

namespace DISFact.CtGraphs
open DISFact.GE
variable {nf : ℕ}

/-- **[R.15a.3.E.h2x10a]** Conservation at the two-valent `ctQuark` vertex `3` of `catEarsCtQuarkLeftFG`: half-edge `8` carries the momentum of `0`, half-edge `9` that of `5`. -/
theorem ql_coeff (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g)) :
    R.loopCoeff 8 = R.loopCoeff 0 ∧ R.loopCoeff 9 = R.loopCoeff 5 ∧
    R.qCoeff 8 = R.qCoeff 0 ∧ R.qCoeff 9 = R.qCoeff 5 := by
  have P : ∀ h, R.loopCoeff ((catEarsCtQuarkLeftFG f g).g.pair h) = -R.loopCoeff h := R.pair_loop
  have Q : ∀ h, R.qCoeff ((catEarsCtQuarkLeftFG f g).g.pair h) = -R.qCoeff h := R.pair_q
  have c3 := R.cons_loop 3
  have d3 := R.cons_q 3
  have p0 := P 0; have p8 := P 8; have q0 := Q 0; have q8 := Q 8
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at c3 d3 p0 p8 q0 q8
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; have := congrFun c3 i; have := congrFun p0 i; simp at *; omega
  · funext i; have := congrFun c3 i; have := congrFun p0 i; have := congrFun p8 i; simp at *; omega
  · omega
  · omega

/-- **[R.15a.3.E.h2x10b]** Tree half-edge `h < 8` as a half-edge of `catEarsCtQuarkLeftFG`. -/
abbrev qlE (h : Fin 8) : Fin 10 := (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 10) h

/-- **[R.15a.3.E.h2x10b]** Both graphs have two loops. -/
theorem qlLoops (f g : Fin nf) :
    (catEarsFGCut1 f g).g.loops = (catEarsCtQuarkLeftFG f g).g.loops := by simp [FGraph.loops]

/-- **[R.15a.3.E.h2x10c]** The routing of `catEarsCtQuarkLeftFG f g` restricted to tree cut 1 (the line `0–9 | 8–5` becomes the tree line `0–5`). -/
def routingQLtoTree (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g)) :
    MomentumRouting (catEarsFGCut1 f g) where
  loopCoeff h i := R.loopCoeff (qlE h) (Fin.cast (qlLoops f g) i)
  qCoeff h := R.qCoeff (qlE h)
  pair_loop := by
    obtain ⟨a, b, -, -⟩ := ql_coeff f g R
    intro h; funext i
    have P : ∀ k, R.loopCoeff ((catEarsCtQuarkLeftFG f g).g.pair k) (Fin.cast (qlLoops f g) i) =
      -R.loopCoeff k (Fin.cast (qlLoops f g) i) := fun k => congrFun (R.pair_loop k) _
    have a' := congrFun a (Fin.cast (qlLoops f g) i)
    have b' := congrFun b (Fin.cast (qlLoops f g) i)
    have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p8 := P 8
    simp at p0 p1 p2 p3 p8
    fin_cases h <;> simp <;> omega
  pair_q := by
    obtain ⟨-, -, a, b⟩ := ql_coeff f g R
    intro h
    have P := R.pair_q
    have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p8 := P 8
    simp at p0 p1 p2 p3 p8
    fin_cases h <;> simp <;> omega
  cons_loop := by
    intro v; funext i
    have := congrFun (R.cons_loop (Fin.castLE (by norm_num) v)) (Fin.cast (qlLoops f g) i)
    rw [Finset.sum_apply] at this ⊢
    fin_cases v <;> simpa [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] using this
  cons_q := by
    intro v; have := R.cons_q (Fin.castLE (by norm_num) v)
    fin_cases v <;> simpa [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] using this
  coord j := (![0, 1, 2, 3, 4, 5, 6, 7, 0, 5] : Fin 10 → Fin 8) (R.coord (Fin.cast (qlLoops f g) j))
  coord_loop j := by
    obtain ⟨a, b, -, -⟩ := ql_coeff f g R
    have := R.coord_loop (Fin.cast (qlLoops f g) j)
    generalize R.coord (Fin.cast (qlLoops f g) j) = h at this
    funext i
    have hi := congrFun this (Fin.cast (qlLoops f g) i)
    have a' := congrFun a (Fin.cast (qlLoops f g) i)
    have b' := congrFun b (Fin.cast (qlLoops f g) i)
    simp only [Pi.single_apply, Fin.cast_inj] at hi ⊢
    fin_cases h <;> simp at hi a' b' ⊢ <;> first | exact hi | (rw [← a']; exact hi) | (rw [← b']; exact hi)


/-- **[R.15a.3.E.h2x10d]** `zlin` is invariant under recasting the loop index. -/
theorem zlin_cast {n m : ℕ} (e : n = m) (c : Fin m → ℤ) (v : Fin m → LC) :
    zlin (fun i => c (Fin.cast e i)) (fun i => v (Fin.cast e i)) = zlin c v := by
  subst e; rfl

/-- **[R.15a.3.E.h2x10d]** A loop point of `catEarsCtQuarkLeftFG` read on tree cut 1. -/
abbrev qlLoop (f g : Fin nf) (L : FullLoop (catEarsCtQuarkLeftFG f g)) : FullLoop (catEarsFGCut1 f g) :=
  fun i => L (Fin.cast (qlLoops f g) i)

/-- **[R.15a.3.E.h2x10d]** Vertex momenta of the restricted routing agree with those of the skeleton. -/
theorem vertexMom_ql (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (h : Fin 8) :
    (Term.base k (routingQLtoTree f g R)).vertexMom h (qlLoop f g L) =
      (Term.base k R).vertexMom (qlE h) L := by
  unfold Term.vertexMom lineMomentum
  simp only [Term.base, MomSub.id_apply]
  rw [← zlin_cast (qlLoops f g)]
  rfl

/-- **[R.15a.3.E.h2x10d]** Propagator momenta of the restricted routing agree with those of the skeleton. -/
theorem propMom_ql (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (h : Fin 8) :
    (Term.base k (routingQLtoTree f g R)).propMom h (qlLoop f g L) =
      (Term.base k R).propMom (qlE h) L :=
  vertexMom_ql f g k R L h

/-- **[R.15a.3.E.h2x10e]** Extension of a tree assignment by labels on the inserted half-edges `8, 9`. -/
def qlExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 f g)) (a : HIdx (catEarsCtQuarkLeftFG f g) 8)
    (b : HIdx (catEarsCtQuarkLeftFG f g) 9) : Assign (catEarsCtQuarkLeftFG f g) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0 | ⟨1, _⟩ => τ 1 | ⟨2, _⟩ => τ 2 | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => τ 4 | ⟨5, _⟩ => τ 5 | ⟨6, _⟩ => τ 6 | ⟨7, _⟩ => τ 7
  | ⟨8, _⟩ => a | ⟨9, _⟩ => b
  | ⟨n + 10, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2x10e]** Restriction of a `catEarsCtQuarkLeftFG` assignment to the tree half-edges. -/
def qlRes (f g : Fin nf) (σ : Assign (catEarsCtQuarkLeftFG f g)) : Assign (catEarsFGCut1 f g) :=
  fun h => match h with
  | ⟨0, _⟩ => σ 0 | ⟨1, _⟩ => σ 1 | ⟨2, _⟩ => σ 2 | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 4 | ⟨5, _⟩ => σ 5 | ⟨6, _⟩ => σ 6 | ⟨7, _⟩ => σ 7
  | ⟨n + 8, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2x10e]** Assignments of `catEarsCtQuarkLeftFG` = tree assignments × labels on `8, 9`. -/
def qlEquiv (f g : Fin nf) : Assign (catEarsFGCut1 f g) × (HIdx (catEarsCtQuarkLeftFG f g) 8 ×
    HIdx (catEarsCtQuarkLeftFG f g) 9) ≃ Assign (catEarsCtQuarkLeftFG f g) where
  toFun p := qlExt f g p.1 p.2.1 p.2.2
  invFun σ := (qlRes f g σ, σ 8, σ 9)
  left_inv := by
    rintro ⟨τ, a, b⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.E.h2x10f]** The target-spin filter on an extension: tree filter and zero spin on `8, 9`. -/
theorem tgtSpinOnly_qlExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 f g))
    (a : HIdx (catEarsCtQuarkLeftFG f g) 8) (b : HIdx (catEarsCtQuarkLeftFG f g) 9) :
    tgtSpinOnly (qlExt f g τ a b) ↔ tgtSpinOnly τ ∧ spin4 ((catEarsCtQuarkLeftFG f g).g.field 8) a.1 = 0 ∧
      spin4 ((catEarsCtQuarkLeftFG f g).g.field 9) b.1 = 0 := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 8 (by simp), H 9 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 4 hh | exact H 5 hh | exact H 6 hh | exact H 7 hh
  · rintro ⟨H, h8, h9⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h8 | exact h9 | exact H 4 hh | exact H 5 hh | exact H 6 hh | exact H 7 hh


/-- **[R.15a.3.E.h2x10g]** At `η = 0` off `p²(8) = 0` the chain matrix of `[0, 8, 4]` is minus the tree chain matrix of `[0, 4]` (the uncut line `8` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem chainMatMD_ql_084 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (d : ℂ) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hcase : pm = .momenta ∨ ρ ≠ none) (μT : Fin 10 → Fin 4) (μT' : Fin 8 → Fin 4)
    (hs8 : sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 ≠ 0) :
    chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ 0 d pm [0, 8, 4] μT ρ =
      -chainMatMD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ 0 d pm [0, 4] μT' ρ := by
  have hg' : ∀ h, (catEarsFGCut1 f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have hg : ∀ h, (catEarsCtQuarkLeftFG f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm _ μT ρ hcase,
    chainMatMD_eq_prod_fval _ rfl _ _ hg' pm _ μT' ρ hcase]
  simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [fval_optSubst_pair_mul k R _ rfl pm ρ 8 (by simp) (by simp [Canon.isCut]) rfl rfl hs8]
  have q0 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 0 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have q4 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 4 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t0 : quarkLineD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ 0 0 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t4 : quarkLineD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ 0 4 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  simp only [q0, q4, t0, t4]
  have hA : ∀ n, fval (optSubst n ρ (fmul (matLine 1) (fmul fone (matLine 1)))) =
      fval (fmul (matLine 1) (fmul fone (matLine 1))) := fun n =>
    fval_optSubst_of_labelFree _ _ _ (by simp [fmul, matLine, fone, Chain.labelFree])
  have hV : fval (optSubst 10 ρ (vertexLineD (Term.base k R) pm [] 1 ++
      ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm 4)) =
      fval (optSubst 8 ρ (vertexLineD (Term.base k (routingQLtoTree f g R)) pm [] 1 ++
      ctVertexLineD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ pm 4)) := by
    simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, findField, hList, List.finRange_succ,
      fsmul, Term.base, optSubst]
    rcases ρ with _ | r <;> cases pm <;> simp_all [photonSubst]
  simp only [hA, Matrix.cons_val, Chain.sideConj]
  rw [hV]
  simp [Complex.I_mul_I, Matrix.mul_smul, Matrix.mul_neg]

/-- **[R.15a.3.E.h2x10h]** The chain matrix of `[2, 6]` equals the tree one (all `η, d`). -/
theorem chainMatMD_ql_26 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (η : ℝ) (d : ℂ) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hcase : pm = .momenta ∨ ρ ≠ none) (μT : Fin 10 → Fin 4) (μT' : Fin 8 → Fin 4) :
    chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm [2, 6] μT ρ =
      chainMatMD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ η d pm [2, 6] μT' ρ := by
  have hg' : ∀ h, (catEarsFGCut1 f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have hg : ∀ h, (catEarsCtQuarkLeftFG f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm _ μT ρ hcase,
    chainMatMD_eq_prod_fval _ rfl _ _ hg' pm _ μT' ρ hcase]
  simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  have q2 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η 2 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have q6 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η 6 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t2 : quarkLineD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ η 2 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t6 : quarkLineD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ η 6 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  simp only [q2, q6, t2, t6]
  have hA : ∀ n, fval (optSubst n ρ (fmul (matLine 1) (fmul fone (matLine 1)))) =
      fval (fmul (matLine 1) (fmul fone (matLine 1))) := fun n =>
    fval_optSubst_of_labelFree _ _ _ (by simp [fmul, matLine, fone, Chain.labelFree])
  have hV : fval (optSubst 10 ρ (vertexLineD (Term.base k R) pm [] 2 ++
      ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm 6)) =
      fval (optSubst 8 ρ (vertexLineD (Term.base k (routingQLtoTree f g R)) pm [] 2 ++
      ctVertexLineD (Term.base k (routingQLtoTree f g R)) ⟨0, qlLoop f g L, 0, true⟩ pm 6)) := by
    simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, findField, hList, List.finRange_succ,
      fsmul, Term.base, optSubst]
    rcases ρ with _ | r <;> cases pm <;> simp_all [photonSubst]
  simp only [hA, Matrix.cons_val]
  rw [hV]

/-- **[R.15a.3.E.h2x10i]** Colour factor of an extension: the tree factor without the pair `0–5`, times the deltas `δ(0, 9) δ(5, 8)` and the unit `ctQuark` colour matrix. -/
theorem colorFactorD_ql (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (τ : Assign (catEarsFGCut1 f g)) (a : HIdx (catEarsCtQuarkLeftFG f g) 8)
    (b : HIdx (catEarsCtQuarkLeftFG f g) 9) :
    colorFactorD (Term.base k R) (qlExt f g τ a b) =
      (vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 0 *
        vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 1 *
        vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 2 *
        (pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3)) *
      ((if col3 (.quark f) (τ 0).2 = col3 (.antiquark f) b.2 then 1 else 0) *
        (if col3 (.antiquark f) (τ 5).2 = col3 (.quark f) a.2 then 1 else 0) *
        (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a.2) (col3 (.antiquark f) b.2)) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_four]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsCtQuarkLeftFG f g).g.nH =>
      h < (catEarsCtQuarkLeftFG f g).g.pair h), pairColorFactor (qlExt f g τ a b) h) =
      pairColorFactor (qlExt f g τ a b) 0 * pairColorFactor (qlExt f g τ a b) 1 *
      pairColorFactor (qlExt f g τ a b) 2 * pairColorFactor (qlExt f g τ a b) 3 *
        pairColorFactor (qlExt f g τ a b) 5 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) (qlExt f g τ a b) 0 =
      vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 0 := rfl
  have v1a : vertexColorFactor (Term.base k R) (qlExt f g τ a b) 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v1b : vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 4).2) (col3 (.antiquark f) (τ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v2a : vertexColorFactor (Term.base k R) (qlExt f g τ a b) 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2) (col3 (.antiquark g) (τ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v2b : vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 6).2) (col3 (.antiquark g) (τ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v3 : vertexColorFactor (Term.base k R) (qlExt f g τ a b) 3 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a.2) (col3 (.antiquark f) b.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.ctQuark] <;> rfl
  have p0 : pairColorFactor (qlExt f g τ a b) 0 =
      if col3 (.quark f) (τ 0).2 = col3 (.antiquark f) b.2 then 1 else 0 := rfl
  have p5 : pairColorFactor (qlExt f g τ a b) 5 =
      if col3 (.antiquark f) (τ 5).2 = col3 (.quark f) a.2 then 1 else 0 := rfl
  have p1 : pairColorFactor (qlExt f g τ a b) 1 = pairColorFactor τ 1 := rfl
  have p2 : pairColorFactor (qlExt f g τ a b) 2 = pairColorFactor τ 2 := rfl
  have p3 : pairColorFactor (qlExt f g τ a b) 3 = pairColorFactor τ 3 := rfl
  rw [hp, v0, v1a, v1b, v2a, v2b, v3, p0, p1, p2, p3, p5]
  ring

/-- **[R.15a.3.E.h2x10i]** Colour factor of tree cut 1 in the same split form (pair `0–5` separate). -/
theorem colorFactorD_tree_ql (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (τ : Assign (catEarsFGCut1 f g)) :
    colorFactorD (Term.base k (routingQLtoTree f g R)) τ =
      (vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 0 *
        vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 1 *
        vertexColorFactor (Term.base k (routingQLtoTree f g R)) τ 2 *
        (pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3)) *
      (if col3 (.quark f) (τ 0).2 = col3 (.antiquark f) (τ 5).2 then 1 else 0) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsFGCut1 f g).g.nH =>
      h < (catEarsFGCut1 f g).g.pair h), pairColorFactor τ h) =
      pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have p0 : pairColorFactor τ 0 =
      if col3 (.quark f) (τ 0).2 = col3 (.antiquark f) (τ 5).2 then 1 else 0 := rfl
  rw [hp, p0]
  ring

end DISFact.CtGraphs
