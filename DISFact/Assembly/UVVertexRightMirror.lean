import DISFact.Assembly.UVVertexRightRoute

/-!
# [R.15a.3.p2] The mirror of a term on a Right vertex graph and the assignment sum (B62 V9.5, steps r1, r2)

The mirror of a term on `vertexRightQ a f` is a term on `vertexLeftQ a f` with target `γ⁰ T† γ⁰` [R.15a.3.p2.v162b] and the routing
[R.15a.3.p2.v169c], read at the opposite loop momenta. Lines are carried by `χ` [R.15a.3.p2.v169], attachments by
`ψ = pair ∘ χ`.
-/

namespace DISFact

open Chain DISFact.GE CtGraphs
open scoped ComplexConjugate

variable {nf : ℕ}

/-- **[R.15a.3.p2.v210]** The map of attachments `ψ = pair ∘ χ`: the vertex goes to its image, the field to its dual. -/
def rightPsi : Fin 12 → Fin 12 := ![1, 0, 3, 2, 4, 11, 10, 8, 7, 9, 6, 5]

/-- **[R.15a.3.p2.v210]** `ψ = pair ∘ χ`, an involution over the vertex map. -/
theorem rightPsi_facts : (∀ h, rightPsi h = chiPairR (rightChi h)) ∧ (∀ h, rightPsi (rightPsi h) = h) ∧
    ∀ h, chiVtx (rightPsi h) = rightNu (chiVtx h) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **[R.15a.3.p2.v210]** `ψ` as a permutation. -/
def rightPsiEquiv : Fin 12 ≃ Fin 12 := ⟨rightPsi, rightPsi, rightPsi_facts.2.1, rightPsi_facts.2.1⟩

/-- **[R.15a.3.p2.v210a]** The opposite loop momenta. -/
noncomputable def negLoops {n : ℕ} (ℓ : Fin n → LC) : Fin n → LC := fun j => lcNeg (ℓ j)

/-- **[R.15a.3.p2.v210a]** `negLoops` with the plain index type of the two graphs. -/
noncomputable def negL (ℓ : Fin (12 / 2 + 1 - 5) → LC) : Fin (12 / 2 + 1 - 5) → LC := negLoops ℓ

/-- **[R.15a.3.p2.v210b]** The loop momenta of a hard split on `vertexRightQ a f`, plain index type. -/
def loopsR {a : Bool} {f : Fin nf} (H : HardSplit (vertexRightQ a f)) : Fin (12 / 2 + 1 - 5) → LC := H.loops

/-- **[R.15a.3.p2.v210b]** The regulated direction of a hard split on `vertexRightQ a f`, plain index type. -/
def dirR {a : Bool} {f : Fin nf} (H : HardSplit (vertexRightQ a f)) : Fin (12 / 2 + 1 - 5) → ℤ := H.dir

/-- **[R.15a.3.p2.v210b]** The regulated square of a hard split on `vertexRightQ a f`. -/
def lsqR {a : Bool} {f : Fin nf} (H : HardSplit (vertexRightQ a f)) : ℝ := H.lsq

/-- **[R.15a.3.p2.v210b]** The scheme of a hard split on `vertexRightQ a f`. -/
def extraR {a : Bool} {f : Fin nf} (H : HardSplit (vertexRightQ a f)) : Bool := H.extra

/-- **[R.15a.3.p2.v210b]** The mirror of a hard split: opposite loop momenta, same regulated direction. -/
noncomputable def rightSplit {a : Bool} {f : Fin nf} (H : HardSplit (vertexRightQ a f)) : HardSplit (vertexLeftQ a f) :=
  ⟨dirR H, negL (loopsR H), lsqR H, extraR H⟩

/-- **[R.15a.3.p2.v210c]** The mirror of a pair projection: the two attachments are exchanged. -/
def mirrorPair (a : Bool) (f : Fin nf) : PairProj (vertexRightQ a f) → PairProj (vertexLeftQ a f)
  | .quark x y => let x' : Fin 12 := x; let y' : Fin 12 := y; .quark (rightPsi y') (rightPsi x')
  | .gluon x y => let x' : Fin 12 := x; let y' : Fin 12 := y; .gluon (rightPsi y') (rightPsi x')

/-- **[R.15a.3.p2.v210c] The mirror** on `vertexLeftQ a f` of a term on `vertexRightQ a f`. The PDF counterterm, the UV
subtractions and the residue rules are dropped, as in [R.15a.3.p2.v142c]. -/
noncomputable def rightMirror (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) : Term (vertexLeftQ a f) :=
  let vs : Fin 5 → Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale := t.vsub
  let ls : Fin 12 → Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale := t.lsub
  let is : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ := t.ins
  let gs : Fin 12 → GluonNum := t.gnum
  let bs : Option (Fin 12) := t.blobMap
  let hs : Option (Fin (12 / 2 + 1 - 5)) := t.hardPlus
  { kin := { t.kin with T := barTarget t.kin.T }
    route := rightMirrorRoute a f t.route
    vsub := fun v => vs (rightNu v)
    lsub := fun h => ls (rightChi h)
    ins := fun h => barM (is (rightPsi h))
    gnum := fun h => gs (rightPsi h)
    pdfCt := none
    pairProj := t.pairProj.map (mirrorPair a f)
    uvSub := []
    blobMap := bs.map rightPsi
    hardPlus := hs
    leadingPower := t.leadingPower }

/-! ### Momenta -/

/-- **[R.15a.3.p2.v211]** The momentum [GE.12c] as a plain function of the coefficients. -/
noncomputable def momFun {n : ℕ} (c : Fin n → ℤ) (s : Fin n → Fin n → CompScale) (m : ℤ) (q : LC) (ℓ : Fin n → LC) : LC :=
  lcAdd (zlin c (fun j => ⟨∑ k, ((s j k).apply (ℓ k)).plus, ∑ k, ((s j k).apply (ℓ k)).minus,
    ∑ k, ((s j k).apply (ℓ k)).perp⟩)) (lcZsmul m q)

/-- **[R.15a.3.p2.v211]** Opposite coefficients at the opposite loop momenta; the opposite momentum; the difference to
zero loop momenta. -/
theorem momFun_neg {n : ℕ} (c : Fin n → ℤ) (s : Fin n → Fin n → CompScale) (m : ℤ) (q : LC) (ℓ : Fin n → LC) :
    momFun (-c) s m q (negLoops ℓ) = momFun c s m q ℓ ∧ momFun (-c) s (-m) q ℓ = lcNeg (momFun c s m q ℓ) ∧
      (momFun (-c) s m q ℓ).perp 0 - (momFun (-c) s m q fun _ => ⟨0, 0, 0⟩).perp 0 =
        -((momFun c s m q ℓ).perp 0 - (momFun c s m q fun _ => ⟨0, 0, 0⟩).perp 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [momFun, zlin, negLoops, lcNeg, CompScale.apply, Finset.sum_neg_distrib]
  · simp only [momFun, zlin, lcAdd, lcZsmul, lcNeg, Pi.neg_apply, Int.cast_neg, neg_mul, neg_smul, Finset.sum_neg_distrib,
      LC.mk.injEq]
    exact ⟨(neg_add _ _).symm, (neg_add _ _).symm, (neg_add _ _).symm⟩
  · simp [momFun, zlin, lcAdd, CompScale.apply, Finset.sum_neg_distrib]

/-- **[R.15a.3.p2.v211]** The coefficient [GE.E21a] as a plain function. -/
noncomputable def ltFun {n : ℕ} (c : Fin n → ℤ) (s : Fin n → Fin n → CompScale) (m : ℤ) (q : LC) (dir : Fin n → ℤ) : ℂ :=
  (((momFun c s m q fun k => ⟨0, 0, ((dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩).perp 0 -
    (momFun c s m q fun _ => ⟨0, 0, 0⟩).perp 0 : ℝ) : ℂ)

/-- **[R.15a.3.p2.v211]** Loop coefficients of a term on `vertexLeftQ a f`, plain index types. -/
def coefL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ := t.route.loopCoeff

/-- **[R.15a.3.p2.v211]** Line substitutions of a term on `vertexLeftQ a f`, plain index types. -/
def lsubL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) : Fin 12 → Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale := t.lsub

/-- **[R.15a.3.p2.v211]** Vertex substitutions of a term on `vertexLeftQ a f`, plain index types. -/
def vsubL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) : Fin 5 → Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale := t.vsub

/-- **[R.15a.3.p2.v211]** Propagator momenta on `vertexLeftQ a f` through `momFun`. -/
theorem propMomL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) (h : Fin 12) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    t.propMom h ℓ = momFun (coefL t h) (lsubL t h) (t.route.qCoeff h) t.kin.q ℓ := rfl

/-- **[R.15a.3.p2.v211]** Vertex momenta at the target on `vertexLeftQ a f` through `momFun`. -/
theorem vertexMomL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    t.vertexMom (0 : Fin 12) ℓ = momFun (coefL t 0) (vsubL t 0) (t.route.qCoeff (0 : Fin 12)) t.kin.q ℓ ∧
      t.vertexMom (1 : Fin 12) ℓ = momFun (coefL t 1) (vsubL t 0) (t.route.qCoeff (1 : Fin 12)) t.kin.q ℓ := ⟨rfl, rfl⟩

/-- **[R.15a.3.p2.v211]** Regulated coefficients on `vertexLeftQ a f` through `momFun`. -/
theorem ltCoeffL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) (h : Fin 12) (dir : Fin (12 / 2 + 1 - 5) → ℤ) :
    ltCoeff t dir h = ltFun (coefL t h) (lsubL t h) (t.route.qCoeff h) t.kin.q dir := by
  unfold ltCoeff ltFun
  exact congrArg (fun x : ℝ => (x : ℂ)) (congrArg₂ (fun x y : LC => x.perp 0 - y.perp 0) (propMomL t h _) (propMomL t h _))

/-- **[R.15a.3.p2.v211]** Loop coefficients of a term on `vertexRightQ a f`, plain index types. -/
def coefR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ := t.route.loopCoeff

/-- **[R.15a.3.p2.v211]** Line substitutions of a term on `vertexRightQ a f`, plain index types. -/
def lsubR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) : Fin 12 → Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale := t.lsub

/-- **[R.15a.3.p2.v211]** Vertex substitutions of a term on `vertexRightQ a f`, plain index types. -/
def vsubR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) : Fin 5 → Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale := t.vsub

/-- **[R.15a.3.p2.v211]** Propagator momenta on `vertexRightQ a f` through `momFun`. -/
theorem propMomR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) (h : Fin 12) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    t.propMom h ℓ = momFun (coefR t h) (lsubR t h) (t.route.qCoeff h) t.kin.q ℓ := rfl

/-- **[R.15a.3.p2.v211]** Vertex momenta at the target on `vertexRightQ a f` through `momFun`. -/
theorem vertexMomR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    t.vertexMom (0 : Fin 12) ℓ = momFun (coefR t 0) (vsubR t 0) (t.route.qCoeff (0 : Fin 12)) t.kin.q ℓ ∧
      t.vertexMom (1 : Fin 12) ℓ = momFun (coefR t 1) (vsubR t 0) (t.route.qCoeff (1 : Fin 12)) t.kin.q ℓ := ⟨rfl, rfl⟩

/-- **[R.15a.3.p2.v211]** Regulated coefficients on `vertexRightQ a f` through `momFun`. -/
theorem ltCoeffR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) (h : Fin 12) (dir : Fin (12 / 2 + 1 - 5) → ℤ) :
    ltCoeff t dir h = ltFun (coefR t h) (lsubR t h) (t.route.qCoeff h) t.kin.q dir := by
  unfold ltCoeff ltFun
  exact congrArg (fun x : ℝ => (x : ℂ)) (congrArg₂ (fun x y : LC => x.perp 0 - y.perp 0) (propMomR t h _) (propMomR t h _))

/-- **[R.15a.3.p2.v211]** `q` does not see the target amplitude. -/
theorem kin_q_bar (k : Kin nf) : Kin.q { k with T := barTarget k.T } = k.q := rfl

/-- **[R.15a.3.p2.v211]** The coefficients of the mirror. -/
theorem rightMirror_coeffs (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (h : Fin 12) :
    coefL (rightMirror a f t) h = -coefR t (rightChi h) ∧ lsubL (rightMirror a f t) h = lsubR t (rightChi h) ∧
      vsubL (rightMirror a f t) 0 = vsubR t 0 ∧
      (rightMirror a f t).route.qCoeff h = t.route.qCoeff (rightChi h) ∧ (rightMirror a f t).kin.q = t.kin.q :=
  ⟨rfl, rfl, rfl, rfl, kin_q_bar _⟩

/-- **[R.15a.3.p2.v211a]** The propagator momenta: `p'_h(−ℓ) = p_{χ h}(ℓ)`. -/
theorem rightMirror_propMom (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (h : Fin 12)
    (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    (rightMirror a f t).propMom h (negL ℓ) = t.propMom (rightChi h) ℓ := by
  obtain ⟨c1, c2, -, c4, c5⟩ := rightMirror_coeffs a f t h
  refine (propMomL (rightMirror a f t) h (negL ℓ)).trans (Eq.trans ?_ (propMomR t (rightChi h) ℓ).symm)
  rw [c1, c2, c4, c5]
  exact (momFun_neg _ _ _ _ _).1

/-- **[R.15a.3.p2.v211b]** The regulated coefficient changes sign: the direction is not reversed. -/
theorem rightMirror_ltCoeff (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (dir : Fin (12 / 2 + 1 - 5) → ℤ)
    (h : Fin 12) : ltCoeff (rightMirror a f t) dir h = -ltCoeff t dir (rightChi h) := by
  obtain ⟨c1, c2, -, c4, c5⟩ := rightMirror_coeffs a f t h
  rw [ltCoeffL, ltCoeffR, c1, c2, c4, c5]
  unfold ltFun
  rw [← Complex.ofReal_neg]
  exact congrArg _ (momFun_neg _ _ _ _ _).2.2

/-- **[R.15a.3.p2.v211c]** The line momenta read by the mirror at the mirrored split. -/
theorem rightMirror_split_mom (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (H : HardSplit (vertexRightQ a f)) (h : Fin 12) :
    (rightMirror a f t).propMom h (rightSplit H).loops = t.propMom (rightChi h) (loopsR H) :=
  (congrArg ((rightMirror a f t).propMom h) (show (rightSplit H).loops = negL (loopsR H) from rfl)).trans
    (rightMirror_propMom a f t h (loopsR H))

/-- **[R.15a.3.p2.v211c]** The regulated coefficients read by the mirror at the mirrored split. -/
theorem rightMirror_split_lt (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (H : HardSplit (vertexRightQ a f)) (h : Fin 12) :
    ltCoeff (rightMirror a f t) (rightSplit H).dir h = -ltCoeff t (dirR H) (rightChi h) :=
  (congrArg (fun d => ltCoeff (rightMirror a f t) d h) (show (rightSplit H).dir = dirR H from rfl)).trans
    (rightMirror_ltCoeff a f t (dirR H) h)

/-- **[R.15a.3.p2.v211c]** The squared momenta of the lines. -/
theorem sqD_eq {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (p : LC) (c : ℂ) (r : ℝ)
    (hp : t.propMom h H.loops = p) (hc : ltCoeff t H.dir h = c) (hr : H.lsq = r) :
    sqD t H h = (LC.dot p p : ℂ) + c ^ 2 * (r : ℂ) := by
  subst hp hc hr
  rfl

/-- **[R.15a.3.p2.v211c]** Squared momenta on `vertexRightQ a f`, plain index types. -/
theorem sqDR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) (H : HardSplit (vertexRightQ a f)) (h : Fin 12) :
    sqD t H h = (LC.dot (t.propMom h (loopsR H)) (t.propMom h (loopsR H)) : ℂ) + ltCoeff t (dirR H) h ^ 2 * (lsqR H : ℂ) := by
  have e1 : t.propMom h H.loops = t.propMom h (loopsR H) := rfl
  have e2 : ltCoeff t H.dir h = ltCoeff t (dirR H) h := rfl
  have e3 : H.lsq = lsqR H := rfl
  exact sqD_eq t H h _ _ _ e1 e2 e3

/-- **[R.15a.3.p2.v211c]** The square of the split is kept. -/
theorem rightSplit_lsq {a : Bool} {f : Fin nf} (H : HardSplit (vertexRightQ a f)) : (rightSplit H).lsq = lsqR H := rfl

/-- **[R.15a.3.p2.v211c]** The squared momenta read by the mirror at the mirrored split. -/
theorem rightMirror_split_sq (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (H : HardSplit (vertexRightQ a f)) (h : Fin 12) :
    sqD (rightMirror a f t) (rightSplit H) h = sqD t H (rightChi h) := by
  have e := sqD_eq (rightMirror a f t) (rightSplit H) h _ _ _ (rightMirror_split_mom a f t H h)
    (rightMirror_split_lt a f t H h) (rightSplit_lsq H)
  rw [neg_sq] at e
  exact e.trans (sqDR t H (rightChi h)).symm

/-- **[R.15a.3.p2.v211d]** The target leg momenta are exchanged. -/
theorem rightMirror_legMom (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    DISFact.legMom (rightMirror a f t) (negL ℓ) true (0 : Fin 12) = DISFact.legMom t ℓ false (1 : Fin 12) ∧
      DISFact.legMom (rightMirror a f t) (negL ℓ) false (1 : Fin 12) = DISFact.legMom t ℓ true (0 : Fin 12) := by
  have nn : ∀ k : LC, lcNeg (lcNeg k) = k := fun k => by simp [lcNeg]
  have pL : ∀ h, coefR t (chiPairR h) = -coefR t h := t.route.pair_loop
  have pQ : ∀ h : Fin 12, t.route.qCoeff (chiPairR h) = -t.route.qCoeff h := t.route.pair_q
  have m0 : (rightMirror a f t).vertexMom (0 : Fin 12) (negL ℓ) = lcNeg (t.vertexMom (1 : Fin 12) ℓ) := by
    obtain ⟨c1, -, c3, c4, c5⟩ := rightMirror_coeffs a f t 0
    refine (vertexMomL (rightMirror a f t) (negL ℓ)).1.trans (Eq.trans ?_ (congrArg lcNeg (vertexMomR t ℓ).2.symm))
    rw [c1, c3, c4, c5, ← (momFun_neg _ _ _ _ _).2.1, ← pL 1, ← pQ 1]
    exact (momFun_neg _ _ _ _ _).1
  have m1 : (rightMirror a f t).vertexMom (1 : Fin 12) (negL ℓ) = lcNeg (t.vertexMom (0 : Fin 12) ℓ) := by
    obtain ⟨c1, -, c3, c4, c5⟩ := rightMirror_coeffs a f t 1
    refine (vertexMomL (rightMirror a f t) (negL ℓ)).2.trans (Eq.trans ?_ (congrArg lcNeg (vertexMomR t ℓ).1.symm))
    rw [c1, c3, c4, c5, ← (momFun_neg _ _ _ _ _).2.1, ← pL 0, ← pQ 0]
    exact (momFun_neg _ _ _ _ _).1
  let bs : Option (Fin 12) := t.blobMap
  have b : ∀ (b : Option (Fin 12)), (b.map rightPsi = some 0 ↔ b = some 1) ∧ (b.map rightPsi = some 1 ↔ b = some 0) := by
    decide +kernel
  constructor
  · unfold DISFact.legMom
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [m0, (rightMirror_coeffs a f t 0).2.2.2.2]
    exact if_congr (b bs).1 rfl rfl
  · unfold DISFact.legMom
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [m1, nn, (rightMirror_coeffs a f t 0).2.2.2.2]
    exact if_congr (b bs).2 rfl rfl

/-! ### Assignments -/

/-- **[R.15a.3.p2.v212]** The fields: `ψ` dualises. -/
theorem rightPsi_field (a : Bool) (f : Fin nf) (h : Fin 12) :
    (vertexRightQ a f).g.field (rightPsi h) = ((vertexLeftQ a f).g.field h).dual := by
  cases a <;> fin_cases h <;> rfl

/-- **[R.15a.3.p2.v212]** Labels of a species as labels of a species equal to its dual. -/
def castIdx {k k' : FieldKind nf} (h : k' = k.dual) : (k.spinIdx × evColor k) ≃ (k'.spinIdx × evColor k') :=
  (dualIdx k).trans (Equiv.cast (by rw [h]))

/-- **[R.15a.3.p2.v212]** Labels are kept. -/
theorem castIdx_labels {k k' : FieldKind nf} (h : k' = k.dual) (x : k.spinIdx × evColor k) :
    spin4 k' (castIdx h x).1 = spin4 k x.1 ∧ col3 k' (castIdx h x).2 = col3 k x.2 ∧ adjOf k' (castIdx h x).2 = adjOf k x.2 := by
  subst h
  exact dualIdx_labels k x

/-- **[R.15a.3.p2.v212a]** Assignments of `vertexLeftQ a f` as assignments of `vertexRightQ a f`. -/
def rightAssign (a : Bool) (f : Fin nf) : Assign (vertexLeftQ a f) ≃ Assign (vertexRightQ a f) :=
  Equiv.piCongr rightPsiEquiv fun h => castIdx (rightPsi_field a f h)

/-- **[R.15a.3.p2.v212a]** The value at an image. -/
theorem rightAssign_apply (a : Bool) (f : Fin nf) (σ : Assign (vertexLeftQ a f)) (h : Fin 12) :
    rightAssign a f σ (rightPsi h) = castIdx (rightPsi_field a f h) (σ h) :=
  Equiv.piCongr_apply_apply (W := fun h : Fin 12 => HIdx (vertexLeftQ a f) h) (Z := fun h : Fin 12 => HIdx (vertexRightQ a f) h)
    rightPsiEquiv (fun h => castIdx (rightPsi_field a f h)) σ h

/-- **[R.15a.3.p2.v212b]** The labels at an image. -/
theorem rightAssign_labels (a : Bool) (f : Fin nf) (σ : Assign (vertexLeftQ a f)) (h : Fin 12) :
    spin4 ((vertexRightQ a f).g.field (rightPsi h)) (rightAssign a f σ (rightPsi h)).1 = spin4 ((vertexLeftQ a f).g.field h) (σ h).1 ∧
      col3 ((vertexRightQ a f).g.field (rightPsi h)) (rightAssign a f σ (rightPsi h)).2 = col3 ((vertexLeftQ a f).g.field h) (σ h).2 ∧
      adjOf ((vertexRightQ a f).g.field (rightPsi h)) (rightAssign a f σ (rightPsi h)).2 = adjOf ((vertexLeftQ a f).g.field h) (σ h).2 := by
  rw [rightAssign_apply]
  exact castIdx_labels _ _

/-- **[R.15a.3.p2.v212c]** The spin restriction [GE.E25a] is kept. -/
theorem tgtSpinOnly_rightAssign (a : Bool) (f : Fin nf) (σ : Assign (vertexLeftQ a f)) :
    tgtSpinOnly (rightAssign a f σ) ↔ tgtSpinOnly σ := by
  have k : ∀ h : Fin 12, (vertexRightQ a f).g.kind ((vertexRightQ a f).g.vtx (rightPsi h)) ≠ .target ↔
      (vertexLeftQ a f).g.kind ((vertexLeftQ a f).g.vtx h) ≠ .target := by
    intro h; fin_cases h <;> simp [rightPsi]
  constructor
  · intro H h hh
    exact (rightAssign_labels a f σ h).1.symm.trans (H (rightPsi h) ((k h).mpr hh))
  · intro H h hh
    obtain ⟨g, rfl⟩ := rightPsiEquiv.surjective h
    exact (rightAssign_labels a f σ g).1.trans (H g ((k g).mp hh))

/-- **[R.15a.3.p2.v213]** The generators are Hermitian. -/
theorem su3_conj (a : Model.SM.Adj) (i j : Fin 3) : conj (SU3.su3.t a i j) = SU3.su3.t a j i := by
  have h : ∀ (a : Fin 8) (i j : Fin 3), conj (SU3.T a i j) = SU3.T a j i := by
    intro a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [SU3.T, SU3.gellMann, Complex.conj_ofNat]
  exact h _ _ _

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v213a]** The colour factors [GE.E25] are conjugate assignment by assignment. -/
theorem colorFactorD_rightAssign (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (t' : Term (vertexLeftQ a f))
    (σ : Assign (vertexLeftQ a f)) : colorFactorD t (rightAssign a f σ) = conj (colorFactorD t' σ) := by
  generalize hτ : rightAssign a f σ = τ
  let c : Fin 12 → Fin 3 := fun h => col3 ((vertexLeftQ a f).g.field h) (σ h).2
  let b : Fin 12 → Model.SM.Adj := fun h => adjOf ((vertexLeftQ a f).g.field h) (σ h).2
  let c' : Fin 12 → Fin 3 := fun h => col3 ((vertexRightQ a f).g.field h) (τ h).2
  let b' : Fin 12 → Model.SM.Adj := fun h => adjOf ((vertexRightQ a f).g.field h) (τ h).2
  have hc : ∀ h, c' (rightPsi h) = c h := fun h => by subst hτ; exact (rightAssign_labels a f σ h).2.1
  have hb : ∀ h, b' (rightPsi h) = b h := fun h => by subst hτ; exact (rightAssign_labels a f σ h).2.2
  have L : ∀ v, vertexColor t' σ v = (![1, if c (cond a 6 5) = c (cond a 5 6) then 1 else 0, if c (cond a 11 10) = c (cond a 10 11) then 1 else 0,
      SU3.su3.t (b 4) (c (cond a 3 2)) (c (cond a 2 3)), SU3.su3.t (b 9) (c (cond a 8 7)) (c (cond a 7 8))] : Fin 5 → ℂ) v := by
    intro v
    cases a <;> fin_cases v <;> simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, Model.SM.qqg_color, Model.SM.V_74_color, c, b, FieldKind.dual, Matrix.one_apply] <;> rfl
  have R : ∀ v, vertexColor t τ v = (![1, if c' (cond a 6 5) = c' (cond a 5 6) then 1 else 0, if c' (cond a 11 10) = c' (cond a 10 11) then 1 else 0,
      SU3.su3.t (b' 4) (c' (cond a 3 2)) (c' (cond a 2 3)), SU3.su3.t (b' 9) (c' (cond a 8 7)) (c' (cond a 7 8))] : Fin 5 → ℂ) v := by
    intro v
    cases a <;> fin_cases v <;> simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, Model.SM.qqg_color, Model.SM.V_74_color, c', b', FieldKind.dual, Matrix.one_apply] <;> rfl
  have lL : ∏ h ∈ Finset.univ.filter (fun h : Fin (vertexLeftQ a f).g.nH => h < (vertexLeftQ a f).g.pair h), lineColor σ h =
      (if c 0 = c 3 then 1 else 0) * ((if c 1 = c 10 then 1 else 0) * ((if c 2 = c 6 then 1 else 0) *
        ((if b 4 = b 9 then 1 else 0) * ((if c 5 = c 8 then 1 else 0) * (if c 7 = c 11 then 1 else 0))))) := by
    have e : (Finset.univ.filter fun h : Fin 12 => h < chiPairL h) = {0, 1, 2, 4, 5, 7} := by decide +kernel
    refine (Finset.prod_congr e fun _ _ => rfl).trans ?_
    cases a <;> (repeat rw [Finset.prod_insert (by decide)]) <;> rw [Finset.prod_singleton] <;> rfl
  have lR : ∏ h ∈ Finset.univ.filter (fun h : Fin (vertexRightQ a f).g.nH => h < (vertexRightQ a f).g.pair h), lineColor τ h =
      (if c' 0 = c' 6 then 1 else 0) * ((if c' 1 = c' 2 then 1 else 0) * ((if c' 3 = c' 10 then 1 else 0) *
        ((if b' 4 = b' 9 then 1 else 0) * ((if c' 5 = c' 8 then 1 else 0) * (if c' 7 = c' 11 then 1 else 0))))) := by
    have e : (Finset.univ.filter fun h : Fin 12 => h < chiPairR h) = {0, 1, 3, 4, 5, 7} := by decide +kernel
    refine (Finset.prod_congr e fun _ _ => rfl).trans ?_
    cases a <;> (repeat rw [Finset.prod_insert (by decide)]) <;> rw [Finset.prod_singleton] <;> rfl
  rw [colorFactorD_eq_vertexLine, colorFactorD_eq_vertexLine, lL, lR, Finset.prod_congr rfl fun v _ => L v,
    Finset.prod_congr rfl fun v _ => R v]
  refine (congrArg (· * _) (Fin.prod_univ_five _)).trans (Eq.trans ?_ (congrArg (fun x => conj (x * _)) (Fin.prod_univ_five _)).symm)
  have q0 : c' 0 = c 1 := hc 1
  have q1 : c' 1 = c 0 := hc 0
  have q2 : c' 2 = c 3 := hc 3
  have q3 : c' 3 = c 2 := hc 2
  have q5 : c' 5 = c 11 := hc 11
  have q6 : c' 6 = c 10 := hc 10
  have q7 : c' 7 = c 8 := hc 8
  have q8 : c' 8 = c 7 := hc 7
  have q10 : c' 10 = c 6 := hc 6
  have q11 : c' 11 = c 5 := hc 5
  have q4 : b' 4 = b 4 := hb 4
  have q9 : b' 9 = b 9 := hb 9
  clear_value c b c' b'
  have ci : ∀ (P : Prop) [Decidable P], conj (if P then (1 : ℂ) else 0) = if P then 1 else 0 := fun P _ => by split <;> simp
  have sw : ∀ x y : Fin 3, (if x = y then (1 : ℂ) else 0) = if y = x then 1 else 0 := fun x y => by simp only [eq_comm]
  cases a
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.cond_false, map_mul, map_one, ci, su3_conj,
      q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
    rw [sw (c 11) (c 10), sw (c 6) (c 5), sw (c 11) (c 7), sw (c 8) (c 5)]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.cond_true, map_mul, map_one, ci, su3_conj,
      q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
    rw [sw (c 10) (c 11), sw (c 5) (c 6), sw (c 11) (c 7), sw (c 8) (c 5)]
    ring

/-! ### The target factor and the sum -/

/-- **[R.15a.3.p2.v214]** The target factors [GE.E11] of a term and of its mirror. -/
theorem targetFactor_rightMirror (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (ℓ : Fin (12 / 2 + 1 - 5) → LC)
    (σ : Assign (vertexLeftQ a f)) :
    targetFactor (rightMirror a f t) σ (negL ℓ) (0 : Fin 5) =
      γ0sign (spin4 ((vertexLeftQ a f).g.field (0 : Fin 12)) (σ (0 : Fin 12)).1) *
        conj (targetFactor t (rightAssign a f σ) ℓ (0 : Fin 5)) *
        γ0sign (spin4 ((vertexLeftQ a f).g.field (1 : Fin 12)) (σ (1 : Fin 12)).1) := by
  have ht : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ]; rfl
  have hu : targetFactorEdges (rightMirror a f t) (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ]; rfl
  have a0 : rightAssign a f σ (0 : Fin 12) = _ := rightAssign_apply a f σ 1
  have a1 : rightAssign a f σ (1 : Fin 12) = _ := rightAssign_apply a f σ 0
  obtain ⟨k0, k1⟩ := rightMirror_legMom a f t ℓ
  rw [show targetFactor t (rightAssign a f σ) ℓ (0 : Fin 5) =
      targetFactorOn t (rightAssign a f σ) ℓ [(0 : Fin 12), (1 : Fin 12)] from
      targetFactor_eq_on_of_edges ht (Nat.le_succ 2) _ ℓ,
    show targetFactor (rightMirror a f t) σ (negL ℓ) (0 : Fin 5) =
      targetFactorOn (rightMirror a f t) σ (negL ℓ) [(0 : Fin 12), (1 : Fin 12)] from
      targetFactor_eq_on_of_edges hu (Nat.le_succ 2) σ (negL ℓ)]
  have e1 := targetFactorOn_two (rightMirror a f t) σ (negL ℓ) (0 : Fin 12) (1 : Fin 12)
  have e2 := targetFactorOn_two t (rightAssign a f σ) ℓ (0 : Fin 12) (1 : Fin 12)
  rw [a0, a1] at e2
  rw [e1, e2]
  cases a
  · refine Eq.trans ?_ (barBlob_apply (fun i j => t.kin.T.amp [(.quark f, true), (.antiquark f, false)]
      ![DISFact.legMom t ℓ true (0 : Fin 12), DISFact.legMom t ℓ false (1 : Fin 12)] (Fin.cons i (Fin.cons j finZeroElim))
      (Fin.cons (toColorIdx (.antiquark f) (σ (1 : Fin 12)).2) (Fin.cons (toColorIdx (.quark f) (σ (0 : Fin 12)).2) finZeroElim)))
      (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1)
    rw [← k0, ← k1]
    rfl
  · refine Eq.trans ?_ (barBlob_apply (fun i j => t.kin.T.amp [(.antiquark f, true), (.quark f, false)]
      ![DISFact.legMom t ℓ true (0 : Fin 12), DISFact.legMom t ℓ false (1 : Fin 12)] (Fin.cons i (Fin.cons j finZeroElim))
      (Fin.cons (toColorIdx (.quark f) (σ (1 : Fin 12)).2) (Fin.cons (toColorIdx (.antiquark f) (σ (0 : Fin 12)).2) finZeroElim)))
      (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1)
    rw [← k0, ← k1]
    rfl

/-- **[R.15a.3.p2.v215] The assignment sum** [GE.E26] of `vertexRightQ a f` with the matrix `γ⁰ M† γ⁰` is the conjugate of the sum
of the mirror on `vertexLeftQ a f` with `M`; both contractions (first: quark flow, second: antiquark flow). -/
theorem rightMirror_sum_assign (a : Bool) (f : Fin nf) (t s : Term (vertexRightQ a f)) (s' : Term (vertexLeftQ a f))
    (ℓ : Fin (12 / 2 + 1 - 5) → LC) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexRightQ a f) => tgtSpinOnly σ),
        colorFactorD s σ * targetFactor t σ ℓ (0 : Fin 5) *
          barM M (spin4 ((vertexRightQ a f).g.field (1 : Fin 12)) (σ (1 : Fin 12)).1)
            (spin4 ((vertexRightQ a f).g.field (0 : Fin 12)) (σ (0 : Fin 12)).1) =
      conj (∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeftQ a f) => tgtSpinOnly σ),
        colorFactorD s' σ * targetFactor (rightMirror a f t) σ (negL ℓ) (0 : Fin 5) *
          M (spin4 ((vertexLeftQ a f).g.field (1 : Fin 12)) (σ (1 : Fin 12)).1)
            (spin4 ((vertexLeftQ a f).g.field (0 : Fin 12)) (σ (0 : Fin 12)).1))) ∧
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexRightQ a f) => tgtSpinOnly σ),
        colorFactorD s σ * targetFactor t σ ℓ (0 : Fin 5) *
          barM M (spin4 ((vertexRightQ a f).g.field (0 : Fin 12)) (σ (0 : Fin 12)).1)
            (spin4 ((vertexRightQ a f).g.field (1 : Fin 12)) (σ (1 : Fin 12)).1) =
      conj (∑ σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeftQ a f) => tgtSpinOnly σ),
        colorFactorD s' σ * targetFactor (rightMirror a f t) σ (negL ℓ) (0 : Fin 5) *
          M (spin4 ((vertexLeftQ a f).g.field (0 : Fin 12)) (σ (0 : Fin 12)).1)
            (spin4 ((vertexLeftQ a f).g.field (1 : Fin 12)) (σ (1 : Fin 12)).1)) := by
  have hm : ∀ σ : Assign (vertexLeftQ a f), σ ∈ Finset.univ.filter (fun σ : Assign (vertexLeftQ a f) => tgtSpinOnly σ) ↔
      rightAssign a f σ ∈ Finset.univ.filter (fun σ : Assign (vertexRightQ a f) => tgtSpinOnly σ) := fun σ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (tgtSpinOnly_rightAssign a f σ).symm
  constructor <;>
  · rw [map_sum]
    symm
    refine Finset.sum_equiv (rightAssign a f) hm fun σ _ => ?_
    have l0 : spin4 ((vertexRightQ a f).g.field (0 : Fin 12)) (rightAssign a f σ (0 : Fin 12)).1 = _ := (rightAssign_labels a f σ 1).1
    have l1 : spin4 ((vertexRightQ a f).g.field (1 : Fin 12)) (rightAssign a f σ (1 : Fin 12)).1 = _ := (rightAssign_labels a f σ 0).1
    rw [colorFactorD_rightAssign a f s s' σ, targetFactor_rightMirror, l0, l1, barM_apply]
    simp only [map_mul, Complex.conj_conj, γ0sign_conj]
    ring

end DISFact
