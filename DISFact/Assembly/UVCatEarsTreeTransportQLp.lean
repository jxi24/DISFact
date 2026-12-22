import DISFact.Assembly.UVCatEarsTreeTransportQL

/-!
# [R.15a.3.E.h2x11] S9 T3 for `catEarsCtQuarkLeft'FG` (pieces, B67)

The mirror of [R.15a.3.E.h2x10]: the quark counterterm (vertex `3` = `ctQuark f 1`, half-edges
`8, 9`) sits on the tree line `1–4` (`1–8 | 9–4`). Routing, assignment split, target-spin filter and
the chain `[2, 6]` are compared with tree cut 1.
-/

namespace DISFact.CtGraphs
open DISFact.GE
variable {nf : ℕ}


/-- **[R.15a.3.E.h2x11a]** Conservation at the two-valent `ctQuark` vertex `3` of `catEarsCtQuarkLeft'FG`: half-edge `8` carries the momentum of `4`, half-edge `9` that of `1`. -/
theorem qlp_coeff (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) :
    R.loopCoeff 8 = R.loopCoeff 4 ∧ R.loopCoeff 9 = R.loopCoeff 1 ∧
    R.qCoeff 8 = R.qCoeff 4 ∧ R.qCoeff 9 = R.qCoeff 1 := by
  have P : ∀ h, R.loopCoeff ((catEarsCtQuarkLeft'FG f g).g.pair h) = -R.loopCoeff h := R.pair_loop
  have Q : ∀ h, R.qCoeff ((catEarsCtQuarkLeft'FG f g).g.pair h) = -R.qCoeff h := R.pair_q
  have c3 := R.cons_loop 3
  have d3 := R.cons_q 3
  have p4 := P 4; have p8 := P 8; have q4 := Q 4; have q8 := Q 8
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at c3 d3 p4 p8 q4 q8
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; have := congrFun c3 i; have := congrFun p4 i; simp at *; omega
  · funext i; have := congrFun c3 i; have := congrFun p4 i; have := congrFun p8 i; simp at *; omega
  · omega
  · omega

/-- **[R.15a.3.E.h2x11b]** Tree half-edge `h < 8` as a half-edge of `catEarsCtQuarkLeft'FG`. -/
abbrev qlpE (h : Fin 8) : Fin 10 := (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 10) h

/-- **[R.15a.3.E.h2x11b]** Both graphs have two loops. -/
theorem qlpLoops (f g : Fin nf) :
    (catEarsFGCut1 f g).g.loops = (catEarsCtQuarkLeft'FG f g).g.loops := by simp [FGraph.loops]

/-- **[R.15a.3.E.h2x11c]** The routing of `catEarsCtQuarkLeft'FG f g` restricted to tree cut 1 (the line `1–8 | 9–4` becomes the tree line `1–4`). -/
def routingQLptoTree (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) :
    MomentumRouting (catEarsFGCut1 f g) where
  loopCoeff h i := R.loopCoeff (qlpE h) (Fin.cast (qlpLoops f g) i)
  qCoeff h := R.qCoeff (qlpE h)
  pair_loop := by
    obtain ⟨a, b, -, -⟩ := qlp_coeff f g R
    intro h; funext i
    have P : ∀ k, R.loopCoeff ((catEarsCtQuarkLeft'FG f g).g.pair k) (Fin.cast (qlpLoops f g) i) =
      -R.loopCoeff k (Fin.cast (qlpLoops f g) i) := fun k => congrFun (R.pair_loop k) _
    have a' := congrFun a (Fin.cast (qlpLoops f g) i)
    have b' := congrFun b (Fin.cast (qlpLoops f g) i)
    have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4; have p8 := P 8
    simp at p0 p1 p2 p3 p4 p8
    fin_cases h <;> simp <;> omega
  pair_q := by
    obtain ⟨-, -, a, b⟩ := qlp_coeff f g R
    intro h
    have P := R.pair_q
    have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4; have p8 := P 8
    simp at p0 p1 p2 p3 p4 p8
    fin_cases h <;> simp <;> omega
  cons_loop := by
    intro v; funext i
    have := congrFun (R.cons_loop (Fin.castLE (by norm_num) v)) (Fin.cast (qlpLoops f g) i)
    rw [Finset.sum_apply] at this ⊢
    fin_cases v <;> simpa [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] using this
  cons_q := by
    intro v; have := R.cons_q (Fin.castLE (by norm_num) v)
    fin_cases v <;> simpa [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] using this
  coord j := (![0, 1, 2, 3, 4, 5, 6, 7, 4, 1] : Fin 10 → Fin 8) (R.coord (Fin.cast (qlpLoops f g) j))
  coord_loop j := by
    obtain ⟨a, b, -, -⟩ := qlp_coeff f g R
    have := R.coord_loop (Fin.cast (qlpLoops f g) j)
    generalize R.coord (Fin.cast (qlpLoops f g) j) = h at this
    funext i
    have hi := congrFun this (Fin.cast (qlpLoops f g) i)
    have a' := congrFun a (Fin.cast (qlpLoops f g) i)
    have b' := congrFun b (Fin.cast (qlpLoops f g) i)
    simp only [Pi.single_apply, Fin.cast_inj] at hi ⊢
    fin_cases h <;> simp at hi a' b' ⊢ <;> first | exact hi | (rw [← a']; exact hi) | (rw [← b']; exact hi)


/-- **[R.15a.3.E.h2x11d]** A loop point of `catEarsCtQuarkLeft'FG` read on tree cut 1. -/
abbrev qlpLoop (f g : Fin nf) (L : FullLoop (catEarsCtQuarkLeft'FG f g)) : FullLoop (catEarsFGCut1 f g) :=
  fun i => L (Fin.cast (qlpLoops f g) i)

/-- **[R.15a.3.E.h2x11d]** Vertex momenta of the restricted routing agree with those of the skeleton. -/
theorem vertexMom_qlp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (h : Fin 8) :
    (Term.base k (routingQLptoTree f g R)).vertexMom h (qlpLoop f g L) =
      (Term.base k R).vertexMom (qlpE h) L := by
  unfold Term.vertexMom lineMomentum
  simp only [Term.base, MomSub.id_apply]
  rw [← zlin_cast (qlpLoops f g)]
  rfl

/-- **[R.15a.3.E.h2x11d]** Propagator momenta of the restricted routing agree with those of the skeleton. -/
theorem propMom_qlp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (h : Fin 8) :
    (Term.base k (routingQLptoTree f g R)).propMom h (qlpLoop f g L) =
      (Term.base k R).propMom (qlpE h) L :=
  vertexMom_qlp f g k R L h

/-- **[R.15a.3.E.h2x11e]** Extension of a tree assignment by labels on the inserted half-edges `8, 9`. -/
def qlpExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 f g)) (a : HIdx (catEarsCtQuarkLeft'FG f g) 8)
    (b : HIdx (catEarsCtQuarkLeft'FG f g) 9) : Assign (catEarsCtQuarkLeft'FG f g) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0 | ⟨1, _⟩ => τ 1 | ⟨2, _⟩ => τ 2 | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => τ 4 | ⟨5, _⟩ => τ 5 | ⟨6, _⟩ => τ 6 | ⟨7, _⟩ => τ 7
  | ⟨8, _⟩ => a | ⟨9, _⟩ => b
  | ⟨n + 10, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2x11e]** Restriction of a `catEarsCtQuarkLeft'FG` assignment to the tree half-edges. -/
def qlpRes (f g : Fin nf) (σ : Assign (catEarsCtQuarkLeft'FG f g)) : Assign (catEarsFGCut1 f g) :=
  fun h => match h with
  | ⟨0, _⟩ => σ 0 | ⟨1, _⟩ => σ 1 | ⟨2, _⟩ => σ 2 | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 4 | ⟨5, _⟩ => σ 5 | ⟨6, _⟩ => σ 6 | ⟨7, _⟩ => σ 7
  | ⟨n + 8, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2x11e]** Assignments of `catEarsCtQuarkLeft'FG` = tree assignments × labels on `8, 9`. -/
def qlpEquiv (f g : Fin nf) : Assign (catEarsFGCut1 f g) × (HIdx (catEarsCtQuarkLeft'FG f g) 8 ×
    HIdx (catEarsCtQuarkLeft'FG f g) 9) ≃ Assign (catEarsCtQuarkLeft'FG f g) where
  toFun p := qlpExt f g p.1 p.2.1 p.2.2
  invFun σ := (qlpRes f g σ, σ 8, σ 9)
  left_inv := by
    rintro ⟨τ, a, b⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.E.h2x11f]** The target-spin filter on an extension: tree filter and zero spin on `8, 9`. -/
theorem tgtSpinOnly_qlpExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 f g))
    (a : HIdx (catEarsCtQuarkLeft'FG f g) 8) (b : HIdx (catEarsCtQuarkLeft'FG f g) 9) :
    tgtSpinOnly (qlpExt f g τ a b) ↔ tgtSpinOnly τ ∧ spin4 ((catEarsCtQuarkLeft'FG f g).g.field 8) a.1 = 0 ∧
      spin4 ((catEarsCtQuarkLeft'FG f g).g.field 9) b.1 = 0 := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 8 (by simp), H 9 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 4 hh | exact H 5 hh | exact H 6 hh | exact H 7 hh
  · rintro ⟨H, h8, h9⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h8 | exact h9 | exact H 4 hh | exact H 5 hh | exact H 6 hh | exact H 7 hh

/-- **[R.15a.3.E.h2x11g]** At `η = 0` off `p²(8) = 0` the chain matrix of `[0, 4, 8]` is minus the tree chain matrix of `[0, 4]` (the uncut line `4` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem chainMatMD_qlp_048 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (d : ℂ) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hcase : pm = .momenta ∨ ρ ≠ none) (μT : Fin 10 → Fin 4) (μT' : Fin 8 → Fin 4)
    (hs4 : sqD (Term.base k R) ⟨0, L, 0, true⟩ 4 ≠ 0) :
    chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ 0 d pm [0, 4, 8] μT ρ =
      -chainMatMD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ 0 d pm [0, 4] μT' ρ := by
  have hg' : ∀ h, (catEarsFGCut1 f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have hg : ∀ h, (catEarsCtQuarkLeft'FG f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm _ μT ρ hcase,
    chainMatMD_eq_prod_fval _ rfl _ _ hg' pm _ μT' ρ hcase]
  simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [fval_optSubst_pair_mul' k R ⟨0, L, 0, true⟩ rfl pm ρ 8 4 (by simp) (by simp) (by simp [Canon.isCut]) rfl rfl
    (vertexMom_eight_catEarsCtQuarkLeft'FG f g k R L) hs4]
  have q0 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 0 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have q8 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 8 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t0 : quarkLineD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ 0 0 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t4 : quarkLineD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ 0 4 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  simp only [q0, q8, t0, t4]
  have hA : ∀ n, fval (optSubst n ρ (fmul (matLine 1) (fmul fone (matLine 1)))) =
      fval (fmul (matLine 1) (fmul fone (matLine 1))) := fun n =>
    fval_optSubst_of_labelFree _ _ _ (by simp [fmul, matLine, fone, Chain.labelFree])
  have hV : fval (optSubst 10 ρ (vertexLineD (Term.base k R) pm [] 1 ++
      ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm 4)) =
      fval (optSubst 8 ρ (vertexLineD (Term.base k (routingQLptoTree f g R)) pm [] 1 ++
      ctVertexLineD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ pm 4)) := by
    simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, findField, hList, List.finRange_succ,
      fsmul, Term.base, optSubst]
    rcases ρ with _ | r <;> cases pm <;> simp_all [photonSubst]
  simp only [hA, Matrix.cons_val, Chain.sideConj]
  rw [hV]
  simp [Complex.I_mul_I, Matrix.mul_smul, Matrix.mul_neg]

/-- **[R.15a.3.E.h2x11h]** The chain matrix of `[2, 6]` equals the tree one (all `η, d`). -/
theorem chainMatMD_qlp_26 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (η : ℝ) (d : ℂ) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hcase : pm = .momenta ∨ ρ ≠ none) (μT : Fin 10 → Fin 4) (μT' : Fin 8 → Fin 4) :
    chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm [2, 6] μT ρ =
      chainMatMD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ η d pm [2, 6] μT' ρ := by
  have hg' : ∀ h, (catEarsFGCut1 f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have hg : ∀ h, (catEarsCtQuarkLeft'FG f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm _ μT ρ hcase,
    chainMatMD_eq_prod_fval _ rfl _ _ hg' pm _ μT' ρ hcase]
  simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  have q2 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η 2 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have q6 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η 6 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t2 : quarkLineD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ η 2 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t6 : quarkLineD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ η 6 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  simp only [q2, q6, t2, t6]
  have hA : ∀ n, fval (optSubst n ρ (fmul (matLine 1) (fmul fone (matLine 1)))) =
      fval (fmul (matLine 1) (fmul fone (matLine 1))) := fun n =>
    fval_optSubst_of_labelFree _ _ _ (by simp [fmul, matLine, fone, Chain.labelFree])
  have hV : fval (optSubst 10 ρ (vertexLineD (Term.base k R) pm [] 2 ++
      ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm 6)) =
      fval (optSubst 8 ρ (vertexLineD (Term.base k (routingQLptoTree f g R)) pm [] 2 ++
      ctVertexLineD (Term.base k (routingQLptoTree f g R)) ⟨0, qlpLoop f g L, 0, true⟩ pm 6)) := by
    simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, findField, hList, List.finRange_succ,
      fsmul, Term.base, optSubst]
    rcases ρ with _ | r <;> cases pm <;> simp_all [photonSubst]
  simp only [hA, Matrix.cons_val]
  rw [hV]

end DISFact.CtGraphs
