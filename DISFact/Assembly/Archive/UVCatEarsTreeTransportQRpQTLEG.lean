-- superseded by Q-TLEG (#211), not built
-- Moved verbatim (imports adjusted): S9 T3 transport of one `ctQuark` FG skeleton to the tree cut: the graph violates `no_target_leg`.
import DISFact.Assembly.Archive.UVCatEarsTreeTransportQRQTLEG

/-!
# [R.15a.3.E.h2x13] S9 T3 for `catEarsCtQuarkRight'FG` (B67)

The mirror of [R.15a.3.E.h2x11] on the right of the cut: the quark counterterm (vertex `3` =
`ctQuark f 1`, half-edges `8, 9`) sits on the tree line `3–6` (`3–8 | 9–6`) of tree cut 1 of
`catEarsFG g f`. Half-edge map `π = (0 2)(1 3)(4 6)(5 7)` relative to [R.15a.3.E.h2x11].
-/

namespace DISFact.CtGraphs
open DISFact.GE
variable {nf : ℕ}


/-- **[R.15a.3.E.h2x13a]** Conservation at the two-valent `ctQuark` vertex `3` of `catEarsCtQuarkRight'FG`: half-edge `8` carries the momentum of `6`, half-edge `9` that of `3`. -/
theorem qrp_coeff (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) :
    R.loopCoeff 8 = R.loopCoeff 6 ∧ R.loopCoeff 9 = R.loopCoeff 3 ∧
    R.qCoeff 8 = R.qCoeff 6 ∧ R.qCoeff 9 = R.qCoeff 3 := by
  have P : ∀ h, R.loopCoeff ((catEarsCtQuarkRight'FG f g).g.pair h) = -R.loopCoeff h := R.pair_loop
  have Q : ∀ h, R.qCoeff ((catEarsCtQuarkRight'FG f g).g.pair h) = -R.qCoeff h := R.pair_q
  have c3 := R.cons_loop 3
  have d3 := R.cons_q 3
  have p6 := P 6; have p8 := P 8; have q6 := Q 6; have q8 := Q 8
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at c3 d3 p6 p8 q6 q8
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; have := congrFun c3 i; have := congrFun p6 i; simp at *; omega
  · funext i; have := congrFun c3 i; have := congrFun p6 i; have := congrFun p8 i; simp at *; omega
  · omega
  · omega

/-- **[R.15a.3.E.h2x13b]** Tree half-edge `h < 8` as a half-edge of `catEarsCtQuarkRight'FG`. -/
abbrev qrpE (h : Fin 8) : Fin 10 := (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 10) h

/-- **[R.15a.3.E.h2x13b]** Both graphs have two loops. -/
theorem qrpLoops (f g : Fin nf) :
    (catEarsFGCut1 g f).g.loops = (catEarsCtQuarkRight'FG f g).g.loops := by simp [FGraph.loops]

/-- **[R.15a.3.E.h2x13c]** The routing of `catEarsCtQuarkRight'FG f g` restricted to tree cut 1 (the line `3–8 | 9–6` becomes the tree line `3–6`). -/
def routingQRptoTree (f g : Fin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) :
    MomentumRouting (catEarsFGCut1 g f) where
  loopCoeff h i := R.loopCoeff (qrpE h) (Fin.cast (qrpLoops f g) i)
  qCoeff h := R.qCoeff (qrpE h)
  pair_loop := by
    obtain ⟨a, b, -, -⟩ := qrp_coeff f g R
    intro h; funext i
    have P : ∀ k, R.loopCoeff ((catEarsCtQuarkRight'FG f g).g.pair k) (Fin.cast (qrpLoops f g) i) =
      -R.loopCoeff k (Fin.cast (qrpLoops f g) i) := fun k => congrFun (R.pair_loop k) _
    have a' := congrFun a (Fin.cast (qrpLoops f g) i)
    have b' := congrFun b (Fin.cast (qrpLoops f g) i)
    have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4; have p6 := P 6; have p8 := P 8
    simp at p0 p1 p2 p3 p4 p6 p8
    fin_cases h <;> simp <;> omega
  pair_q := by
    obtain ⟨-, -, a, b⟩ := qrp_coeff f g R
    intro h
    have P := R.pair_q
    have p0 := P 0; have p1 := P 1; have p2 := P 2; have p3 := P 3; have p4 := P 4; have p6 := P 6; have p8 := P 8
    simp at p0 p1 p2 p3 p4 p6 p8
    fin_cases h <;> simp <;> omega
  cons_loop := by
    intro v; funext i
    have := congrFun (R.cons_loop (Fin.castLE (by norm_num) v)) (Fin.cast (qrpLoops f g) i)
    rw [Finset.sum_apply] at this ⊢
    fin_cases v <;> simpa [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] using this
  cons_q := by
    intro v; have := R.cons_q (Fin.castLE (by norm_num) v)
    fin_cases v <;> simpa [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] using this
  coord j := (![0, 1, 2, 3, 4, 5, 6, 7, 6, 3] : Fin 10 → Fin 8) (R.coord (Fin.cast (qrpLoops f g) j))
  coord_loop j := by
    obtain ⟨a, b, -, -⟩ := qrp_coeff f g R
    have := R.coord_loop (Fin.cast (qrpLoops f g) j)
    generalize R.coord (Fin.cast (qrpLoops f g) j) = h at this
    funext i
    have hi := congrFun this (Fin.cast (qrpLoops f g) i)
    have a' := congrFun a (Fin.cast (qrpLoops f g) i)
    have b' := congrFun b (Fin.cast (qrpLoops f g) i)
    simp only [Pi.single_apply, Fin.cast_inj] at hi ⊢
    fin_cases h <;> simp at hi a' b' ⊢ <;> first | exact hi | (rw [← a']; exact hi) | (rw [← b']; exact hi)


/-- **[R.15a.3.E.h2x13d]** A loop point of `catEarsCtQuarkRight'FG` read on tree cut 1. -/
abbrev qrpLoop (f g : Fin nf) (L : FullLoop (catEarsCtQuarkRight'FG f g)) : FullLoop (catEarsFGCut1 g f) :=
  fun i => L (Fin.cast (qrpLoops f g) i)

/-- **[R.15a.3.E.h2x13d]** Vertex momenta of the restricted routing agree with those of the skeleton. -/
theorem vertexMom_qrp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (h : Fin 8) :
    (Term.base k (routingQRptoTree f g R)).vertexMom h (qrpLoop f g L) =
      (Term.base k R).vertexMom (qrpE h) L := by
  unfold Term.vertexMom lineMomentum
  simp only [Term.base, MomSub.id_apply]
  rw [← zlin_cast (qrpLoops f g)]
  rfl

/-- **[R.15a.3.E.h2x13d]** Propagator momenta of the restricted routing agree with those of the skeleton. -/
theorem propMom_qrp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (h : Fin 8) :
    (Term.base k (routingQRptoTree f g R)).propMom h (qrpLoop f g L) =
      (Term.base k R).propMom (qrpE h) L :=
  vertexMom_qrp f g k R L h

/-- **[R.15a.3.E.h2x13e]** Extension of a tree assignment by labels on the inserted half-edges `8, 9`. -/
def qrpExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 g f)) (a : HIdx (catEarsCtQuarkRight'FG f g) 8)
    (b : HIdx (catEarsCtQuarkRight'FG f g) 9) : Assign (catEarsCtQuarkRight'FG f g) := fun h =>
  match h with
  | ⟨0, _⟩ => τ 0 | ⟨1, _⟩ => τ 1 | ⟨2, _⟩ => τ 2 | ⟨3, _⟩ => τ 3
  | ⟨4, _⟩ => τ 4 | ⟨5, _⟩ => τ 5 | ⟨6, _⟩ => τ 6 | ⟨7, _⟩ => τ 7
  | ⟨8, _⟩ => a | ⟨9, _⟩ => b
  | ⟨n + 10, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2x13e]** Restriction of a `catEarsCtQuarkRight'FG` assignment to the tree half-edges. -/
def qrpRes (f g : Fin nf) (σ : Assign (catEarsCtQuarkRight'FG f g)) : Assign (catEarsFGCut1 g f) :=
  fun h => match h with
  | ⟨0, _⟩ => σ 0 | ⟨1, _⟩ => σ 1 | ⟨2, _⟩ => σ 2 | ⟨3, _⟩ => σ 3
  | ⟨4, _⟩ => σ 4 | ⟨5, _⟩ => σ 5 | ⟨6, _⟩ => σ 6 | ⟨7, _⟩ => σ 7
  | ⟨n + 8, hn⟩ => absurd hn (by simp)

/-- **[R.15a.3.E.h2x13e]** Assignments of `catEarsCtQuarkRight'FG` = tree assignments × labels on `8, 9`. -/
def qrpEquiv (f g : Fin nf) : Assign (catEarsFGCut1 g f) × (HIdx (catEarsCtQuarkRight'FG f g) 8 ×
    HIdx (catEarsCtQuarkRight'FG f g) 9) ≃ Assign (catEarsCtQuarkRight'FG f g) where
  toFun p := qrpExt f g p.1 p.2.1 p.2.2
  invFun σ := (qrpRes f g σ, σ 8, σ 9)
  left_inv := by
    rintro ⟨τ, a, b⟩
    refine Prod.ext (funext fun h => ?_) rfl
    fin_cases h <;> rfl
  right_inv σ := by
    funext h
    fin_cases h <;> rfl

/-- **[R.15a.3.E.h2x13f]** The target-spin filter on an extension: tree filter and zero spin on `8, 9`. -/
theorem tgtSpinOnly_qrpExt (f g : Fin nf) (τ : Assign (catEarsFGCut1 g f))
    (a : HIdx (catEarsCtQuarkRight'FG f g) 8) (b : HIdx (catEarsCtQuarkRight'FG f g) 9) :
    tgtSpinOnly (qrpExt f g τ a b) ↔ tgtSpinOnly τ ∧ spin4 ((catEarsCtQuarkRight'FG f g).g.field 8) a.1 = 0 ∧
      spin4 ((catEarsCtQuarkRight'FG f g).g.field 9) b.1 = 0 := by
  constructor
  · intro H
    refine ⟨fun h hh => ?_, H 8 (by simp), H 9 (by simp)⟩
    fin_cases h <;> first | exact absurd rfl hh | exact H 4 hh | exact H 5 hh | exact H 6 hh | exact H 7 hh
  · rintro ⟨H, h8, h9⟩ h hh
    fin_cases h <;> first | exact absurd rfl hh | exact h8 | exact h9 | exact H 4 hh | exact H 5 hh | exact H 6 hh | exact H 7 hh

/-- **[R.15a.3.E.h2x13g]** At `η = 0` off `p²(6) = 0` the chain matrix of `[2, 6, 8]` is minus the tree chain matrix of `[2, 6]` (the uncut line `6` cancels against the `ctQuark` vertex, [R.15a.3.E.h2w60]). -/
theorem chainMatMD_qrp_268 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (d : ℂ) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hcase : pm = .momenta ∨ ρ ≠ none) (μT : Fin 10 → Fin 4) (μT' : Fin 8 → Fin 4)
    (hs6 : sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 ≠ 0) :
    chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ 0 d pm [2, 6, 8] μT ρ =
      -chainMatMD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ 0 d pm [2, 6] μT' ρ := by
  have hg' : ∀ h, (catEarsFGCut1 g f).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have hg : ∀ h, (catEarsCtQuarkRight'FG f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm _ μT ρ hcase,
    chainMatMD_eq_prod_fval _ rfl _ _ hg' pm _ μT' ρ hcase]
  simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [fval_optSubst_pair_mul' k R ⟨0, L, 0, true⟩ rfl pm ρ 8 6 (by simp) (by simp) (by simp [Canon.isCut]) rfl rfl
    (vertexMom_eight_catEarsCtQuarkRight'FG f g k R L) hs6]
  have q2 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 2 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have q8 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ 0 8 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t2 : quarkLineD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ 0 2 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t6 : quarkLineD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ 0 6 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  simp only [q2, q8, t2, t6]
  have hA : ∀ n, fval (optSubst n ρ (fmul (matLine 1) (fmul fone (matLine 1)))) =
      fval (fmul (matLine 1) (fmul fone (matLine 1))) := fun n =>
    fval_optSubst_of_labelFree _ _ _ (by simp [fmul, matLine, fone, Chain.labelFree])
  have hV : fval (optSubst 10 ρ (vertexLineD (Term.base k R) pm [] 2 ++
      ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm 6)) =
      fval (optSubst 8 ρ (vertexLineD (Term.base k (routingQRptoTree f g R)) pm [] 2 ++
      ctVertexLineD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ pm 6)) := by
    simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, findField, hList, List.finRange_succ,
      fsmul, Term.base, optSubst]
    rcases ρ with _ | r <;> cases pm <;> simp_all [photonSubst]
  simp only [hA, Matrix.cons_val, Chain.sideConj]
  rw [hV]
  simp [Complex.I_mul_I, Matrix.mul_smul, Matrix.mul_neg]

/-- **[R.15a.3.E.h2x13h]** The chain matrix of `[0, 4]` equals the tree one (all `η, d`). -/
theorem chainMatMD_qrp_04 (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (η : ℝ) (d : ℂ) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hcase : pm = .momenta ∨ ρ ≠ none) (μT : Fin 10 → Fin 4) (μT' : Fin 8 → Fin 4) :
    chainMatMD (Term.base k R) ⟨0, L, 0, true⟩ η d pm [0, 4] μT ρ =
      chainMatMD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ η d pm [0, 4] μT' ρ := by
  have hg' : ∀ h, (catEarsFGCut1 g f).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  have hg : ∀ h, (catEarsCtQuarkRight'FG f g).g.field h ≠ .gluon := fun h => by fin_cases h <;> simp
  rw [chainMatMD_eq_prod_fval _ rfl _ _ hg pm _ μT ρ hcase,
    chainMatMD_eq_prod_fval _ rfl _ _ hg' pm _ μT' ρ hcase]
  simp only [chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  have q0 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η 0 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have q4 : quarkLineD (Term.base k R) ⟨0, L, 0, true⟩ η 4 = fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t0 : quarkLineD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ η 0 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  have t4 : quarkLineD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ η 4 =
      fmul (matLine 1) (fmul fone (matLine 1)) := by
    simp [quarkLineD, Term.base]
  simp only [q0, q4, t0, t4]
  have hA : ∀ n, fval (optSubst n ρ (fmul (matLine 1) (fmul fone (matLine 1)))) =
      fval (fmul (matLine 1) (fmul fone (matLine 1))) := fun n =>
    fval_optSubst_of_labelFree _ _ _ (by simp [fmul, matLine, fone, Chain.labelFree])
  have hV : fval (optSubst 10 ρ (vertexLineD (Term.base k R) pm [] 1 ++
      ctVertexLineD (Term.base k R) ⟨0, L, 0, true⟩ pm 4)) =
      fval (optSubst 8 ρ (vertexLineD (Term.base k (routingQRptoTree f g R)) pm [] 1 ++
      ctVertexLineD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ pm 4)) := by
    simp [vertexLineD, ctVertexLineD, Model.SM.lineRule, findField, hList, List.finRange_succ,
      fsmul, Term.base, optSubst]
    rcases ρ with _ | r <;> cases pm <;> simp_all [photonSubst]
  simp only [hA, Matrix.cons_val]
  rw [hV]

/-- **[R.15a.3.E.h2x13i]** Colour factor of an extension: the tree factor without the pair `3–6`, times the deltas `δ(3, 8) δ(6, 9)` and the unit `ctQuark` colour matrix. -/
theorem colorFactorD_qrp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (τ : Assign (catEarsFGCut1 g f)) (a : HIdx (catEarsCtQuarkRight'FG f g) 8)
    (b : HIdx (catEarsCtQuarkRight'FG f g) 9) :
    colorFactorD (Term.base k R) (qrpExt f g τ a b) =
      (vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 0 *
        vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 1 *
        vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 2 *
        (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2)) *
      ((if col3 (.antiquark f) (τ 3).2 = col3 (.quark f) a.2 then 1 else 0) *
        (if col3 (.quark f) (τ 6).2 = col3 (.antiquark f) b.2 then 1 else 0) *
        (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a.2) (col3 (.antiquark f) b.2)) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_four]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsCtQuarkRight'FG f g).g.nH =>
      h < (catEarsCtQuarkRight'FG f g).g.pair h), pairColorFactor (qrpExt f g τ a b) h) =
      pairColorFactor (qrpExt f g τ a b) 0 * pairColorFactor (qrpExt f g τ a b) 1 *
      pairColorFactor (qrpExt f g τ a b) 2 * pairColorFactor (qrpExt f g τ a b) 3 *
        pairColorFactor (qrpExt f g τ a b) 6 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have v0 : vertexColorFactor (Term.base k R) (qrpExt f g τ a b) 0 =
      vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 0 := rfl
  have v1a : vertexColorFactor (Term.base k R) (qrpExt f g τ a b) 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 4).2) (col3 (.antiquark g) (τ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v1b : vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark g) (τ 4).2) (col3 (.antiquark g) (τ 5).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v2a : vertexColorFactor (Term.base k R) (qrpExt f g τ a b) 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 6).2) (col3 (.antiquark f) (τ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v2b : vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) (τ 6).2) (col3 (.antiquark f) (τ 7).2) := by
    simp [vertexColorFactor, Term.base, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField] <;> rfl
  have v3 : vertexColorFactor (Term.base k R) (qrpExt f g τ a b) 3 =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) (col3 (.quark f) a.2) (col3 (.antiquark f) b.2) := by
    simp [vertexColorFactor, slotHE, hList, findField, List.finRange_succ,
      Model.SM.lineRule, Model.SM.slotKinds, isPdfOp, Matrix.cons_val, slotField, Model.SM.ctQuark] <;> rfl
  have p3 : pairColorFactor (qrpExt f g τ a b) 3 =
      if col3 (.antiquark f) (τ 3).2 = col3 (.quark f) a.2 then 1 else 0 := rfl
  have p6 : pairColorFactor (qrpExt f g τ a b) 6 =
      if col3 (.quark f) (τ 6).2 = col3 (.antiquark f) b.2 then 1 else 0 := rfl
  have p0 : pairColorFactor (qrpExt f g τ a b) 0 = pairColorFactor τ 0 := rfl
  have p2 : pairColorFactor (qrpExt f g τ a b) 2 = pairColorFactor τ 2 := rfl
  have p1 : pairColorFactor (qrpExt f g τ a b) 1 = pairColorFactor τ 1 := rfl
  rw [hp, v0, v1a, v1b, v2a, v2b, v3, p0, p1, p2, p3, p6]
  ring

/-- **[R.15a.3.E.h2x13i]** Colour factor of tree cut 1 in the same split form (pair `3–6` separate). -/
theorem colorFactorD_tree_qrp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (τ : Assign (catEarsFGCut1 g f)) :
    colorFactorD (Term.base k (routingQRptoTree f g R)) τ =
      (vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 0 *
        vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 1 *
        vertexColorFactor (Term.base k (routingQRptoTree f g R)) τ 2 *
        (pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2)) *
      (if col3 (.antiquark f) (τ 3).2 = col3 (.quark f) (τ 6).2 then 1 else 0) := by
  rw [colorFactorD_eq_prod, Fin.prod_univ_three]
  have hp : (∏ h ∈ Finset.univ.filter (fun h : Fin (catEarsFGCut1 g f).g.nH =>
      h < (catEarsFGCut1 g f).g.pair h), pairColorFactor τ h) =
      pairColorFactor τ 0 * pairColorFactor τ 1 * pairColorFactor τ 2 * pairColorFactor τ 3 := by
    simp [Finset.prod_filter, Fin.prod_univ_succ, mul_assoc]
  have p3 : pairColorFactor τ 3 =
      if col3 (.antiquark f) (τ 3).2 = col3 (.quark f) (τ 6).2 then 1 else 0 := rfl
  rw [hp, p3]
  ring

/-- **[R.15a.3.E.h2x13j]** The target factor of an extension equals the tree target factor (target legs `0..3` in both). -/
theorem targetFactor_qrp (f g : Fin nf) (k : Kin nf) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (τ : Assign (catEarsFGCut1 g f))
    (a : HIdx (catEarsCtQuarkRight'FG f g) 8) (b : HIdx (catEarsCtQuarkRight'FG f g) 9) :
    targetFactor (Term.base k R) (qrpExt f g τ a b) L 0 =
      targetFactor (Term.base k (routingQRptoTree f g R)) τ (qrpLoop f g L) 0 := by
  have hf := f.isLt
  have hg := g.isLt
  have e1 : targetFactorEdges (Term.base k R) 0 = [0, 1, 2, 3] := by
    have hl : hList (catEarsCtQuarkRight'FG f g) 0 = [0, 1, 2, 3] := by
      simp [hList, List.finRange_succ]
    simp only [targetFactorEdges, hl, List.length_cons, List.length_nil]
    rw [ite_eq_left_of_eq_true _ _ (by simp)]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, targetLegOrderKey]; simp; refine ⟨⟨by omega, by omega⟩, le_trans (Nat.add_le_add_left (le_of_lt hg) nf) (by omega), le_trans (Nat.add_le_add_left (le_of_lt hg) nf) (by omega)⟩)
  have e2 : targetFactorEdges (Term.base k (routingQRptoTree f g R)) 0 = [0, 1, 2, 3] := by
    have hl : hList (catEarsFGCut1 g f) 0 = [0, 1, 2, 3] := by
      simp [hList, List.finRange_succ]
    simp only [targetFactorEdges, hl, List.length_cons, List.length_nil]
    rw [ite_eq_left_of_eq_true _ _ (by simp)]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, targetLegOrderKey]; simp; refine ⟨⟨by omega, by omega⟩, le_trans (Nat.add_le_add_left (le_of_lt hg) nf) (by omega), le_trans (Nat.add_le_add_left (le_of_lt hg) nf) (by omega)⟩)
  unfold targetFactor
  rw [e1, e2]
  unfold targetFactorOn
  have k1 : (Term.base k R).kin = k := rfl
  have k2 : (Term.base k (routingQRptoTree f g R)).kin = k := rfl
  have b1 : (Term.base k R).blobMap = none := rfl
  have b2 : (Term.base k (routingQRptoTree f g R)).blobMap = none := rfl
  simp only [k1, k2, b1, b2, reduceCtorEq, ite_false]
  congr 1
  · funext j; fin_cases j <;> simp [propMom_qrp]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- **[R.15a.3.E.h2x13l]** The several-chain amplitude of an extension at `η = 0`, off `p²(6) = 0`,
is minus the tree amplitude (chain `[2, 6, 8]` ↦ `−[2, 6]` by [R.15a.3.E.h2x13g], `[0, 4]` equal). -/
theorem multiChainAmpD_qrp (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (d : ℂ)
    (hs6 : sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 ≠ 0) (τ : Assign (catEarsFGCut1 g f))
    (a : HIdx (catEarsCtQuarkRight'FG f g) 8) (b : HIdx (catEarsCtQuarkRight'FG f g) 9) :
    multiChainAmpD (Term.base k R) ⟨0, L, 0, true⟩ 0 d [[0, 4], [2, 6, 8]] (qrpExt f g τ a b) =
      -multiChainAmpD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ 0 d
        [[0, 4], [2, 6]] τ := by
  obtain ⟨-, -, hR⟩ := catEarsCtQuarkRight'FG_ctInputs f g k hk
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
  have hany1 : ([[0, 4], [2, 6, 8]] : List (List (Fin (catEarsCtQuarkRight'FG f g).g.nH))).any
      (fun hs => decide (2 ≤ photonCount (Γ := catEarsCtQuarkRight'FG f g) hs)) = false := by
    simpa [hch] using (hR R).2
  have hany2 : ([[0, 4], [2, 6]] : List (List (Fin (catEarsFGCut1 g f).g.nH))).any
      (fun hs => decide (2 ≤ photonCount (Γ := catEarsFGCut1 g f) hs)) = false := by
    rfl
  have ce1 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, chainEntryD (Γ := catEarsCtQuarkRight'FG f g) (-M)
      (qrpExt f g τ a b) [2, 6, 8] = -chainEntryD (Γ := catEarsFGCut1 g f) M τ [2, 6] := fun _ => rfl
  have ce2 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, chainEntryD (Γ := catEarsCtQuarkRight'FG f g) M
      (qrpExt f g τ a b) [0, 4] = chainEntryD (Γ := catEarsFGCut1 g f) M τ [0, 4] := fun _ => rfl
  have m1 := chainMatMD_qrp_268 f g k R L d .momenta none (Or.inl rfl)
    (fun h => spin4 ((catEarsCtQuarkRight'FG f g).g.field h) (qrpExt f g τ a b h).1)
    (fun h => spin4 ((catEarsFGCut1 g f).g.field h) (τ h).1) hs6
  have m2 := chainMatMD_qrp_04 f g k R L 0 d .momenta none (Or.inl rfl)
    (fun h => spin4 ((catEarsCtQuarkRight'FG f g).g.field h) (qrpExt f g τ a b h).1)
    (fun h => spin4 ((catEarsFGCut1 g f).g.field h) (τ h).1)
  have m3 : ∀ ρ : Fin 4, _ := fun ρ => chainMatMD_qrp_268 f g k R L d .metric (some ρ)
    (Or.inr (by simp)) (fun h => spin4 ((catEarsCtQuarkRight'FG f g).g.field h) (qrpExt f g τ a b h).1)
    (fun h => spin4 ((catEarsFGCut1 g f).g.field h) (τ h).1) hs6
  have m4 : ∀ ρ : Fin 4, _ := fun ρ => chainMatMD_qrp_04 f g k R L 0 d .metric (some ρ)
    (Or.inr (by simp)) (fun h => spin4 ((catEarsCtQuarkRight'FG f g).g.field h) (qrpExt f g τ a b h).1)
    (fun h => spin4 ((catEarsFGCut1 g f).g.field h) (τ h).1)
  have k1 : (Term.base k R).kin = k := rfl
  have k2 : (Term.base k (routingQRptoTree f g R)).kin = k := rfl
  unfold multiChainAmpD
  simp only [hany1, hany2, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, m1, m2, m3, m4, ce1, ce2, k1, k2]
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **[R.15a.3.E.h2x13] S9 T3 for QR'** (B67): at `η = 0`, off `p²(6) = 0`, the `d`-dimensional
pre-integrand [GE.E26] of a base term of `catEarsCtQuarkRight'FG f g` times its label count `4! 10!`
is minus that of tree cut 1 at the restricted loop point times `3! 8!`. -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_eq_tree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (d : ℂ)
    (hs6 : sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 ≠ 0) :
    ((Nat.factorial 4 * Nat.factorial 10 : ℕ) : ℂ) *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d =
      -(((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
        preIntegrandD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ 0 d) := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  obtain ⟨-, hT, hR⟩ := catEarsCtQuarkRight'FG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 6, 8]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  have hch' : openChains (Term.base k (routingQRptoTree f g R)) = some [[0, 4], [2, 6]] := by
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e4]
  have hoc' : openChain (Term.base k (routingQRptoTree f g R)) = none := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  have hT' : (List.finRange (catEarsFGCut1 g f).g.nV).find?
      (fun v => (catEarsFGCut1 g f).g.kind v == .target) = some 0 := by
    simp [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := catEarsCtQuarkRight'FG f g) =
      closedFermionLoops (Γ := catEarsFGCut1 g f) := by
    simp (config := {decide := true}) [closedFermionLoops, List.finRange_succ, walkQuark, nextQuark,
      findField, hList, List.filter]
  have hS : ∑ σ ∈ Finset.univ.filter (fun σ : Assign (catEarsCtQuarkRight'FG f g) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        multiChainAmpD (Term.base k R) ⟨0, L, 0, true⟩ 0 d [[0, 4], [2, 6, 8]] σ =
      -∑ τ ∈ Finset.univ.filter (fun τ : Assign (catEarsFGCut1 g f) => tgtSpinOnly τ),
        colorFactorD (Term.base k (routingQRptoTree f g R)) τ *
          targetFactor (Term.base k (routingQRptoTree f g R)) τ (qrpLoop f g L) 0 *
          multiChainAmpD (Term.base k (routingQRptoTree f g R)) ⟨0, qrpLoop f g L, 0, true⟩ 0 d
            [[0, 4], [2, 6]] τ := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (qrpEquiv f g) _ _ (fun _ => rfl)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [qrpEquiv, Equiv.coe_fn_mk, tgtSpinOnly_qrpExt, colorFactorD_qrp, targetFactor_qrp,
      multiChainAmpD_qrp f g k hk R L d hs6, colorFactorD_tree_qrp]
    by_cases hP : tgtSpinOnly τ
    · simp only [hP, true_and, ite_true]
      exact qlp_label_sum _ _ _ _ _
    · simp [hP]
  rw [preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) (hR R).1,
    preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) hoc']
  unfold preIntegrandMCD
  rw [hch, hT, hch', hT']
  simp only [Term.factorTerm_base, hcl]
  rw [hS]
  norm_num [Nat.factorial]
  ring

end DISFact.CtGraphs
