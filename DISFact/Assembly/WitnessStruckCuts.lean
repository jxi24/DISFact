import DISFact.Assembly.WitnessStruckReduce

/-!
# The insertion on the three cuts of the struck line [P5.V.d2] (B99 (A))

`struckInsertion` is the factor of the label sum `preIntegrand_struck` that depends on the cut. With `P`, `s`, `l` the
momenta of the struck line, the loop quark and the gluon, and `g_s = 4π`:

* real cut (`s² = l² = 0`): `2 g_s² P²/((P²)² + η²) · l̸` (`struckInsertion_real`);
* virtual cuts with the rules of [GE.E27s]: `±2i g_s²/((s² ± iη)(l² ± iη)) · l̸` (`struckInsertion_left`,
  `struckInsertion_right`); these rules are what `struckSE` returns for every labelling
  (`struckSE_struck` in `WitnessStruckRules.lean`).

These are the integrands of the kernels `LF.struckRealK`, `LF.struckLeftK`, `LF.struckRightK` with the same `Φ`.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Dirac matrices -/

/-- **[P5.V.d2]** The insertion with quark propagators on both sides. -/
theorem struckMat_slash (α β γ' : ℂ) (P s : Fin 4 → ℂ) :
    struckMat (α • DiracModel4.γ P) (β • DiracModel4.γ s) (γ' • DiracModel4.γ P) =
      (-2 * (α * β * γ')) • (DiracModel4.γ P * DiracModel4.γ s * DiracModel4.γ P) := by
  have h : ∑ μ, DiracModel4.η μ • (DiracModel4.γ (Chain.basisSlot μ) * (β • DiracModel4.γ s) *
      DiracModel4.γ (Chain.basisSlot μ)) = (-2 * β) • DiracModel4.γ s := by
    rw [mul_comm, mul_smul, ← contract_sandwich_slash, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  rw [struckMat, h]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **[P5.V.d2]** The insertion with the residue rules [GE.E27s] on both sides. -/
theorem struckMat_res (α β γ' : ℂ) (l : Fin 4 → ℂ) :
    struckMat (α • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (β • DiracModel4.γ l)
        (γ' • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = (-2 * (α * β * γ')) • DiracModel4.γ l := by
  have h : ∑ μ, DiracModel4.η μ • (DiracModel4.γ (Chain.basisSlot μ) * (β • DiracModel4.γ l) *
      DiracModel4.γ (Chain.basisSlot μ)) = (-2 * β) • DiracModel4.γ l := by
    rw [mul_comm, mul_smul, ← contract_sandwich_slash, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  rw [struckMat, h]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one]
  congr 1
  ring

/-! ### Line matrices -/

/-- **[P5.V.d2]** The `γ` matrices of the evaluator's model. -/
theorem d4_gamma : D4.γ = DiracModel4.γ := rfl

/-- **[P5.V.d2]** An uncut quark line off the target without insertions and residue rule. -/
theorem quarkLineMat_uncut (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hi : ∀ h, t.ins h = 1) (k1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) (hc : Canon.isCut Γ h = false)
    (hr : t.res h = none) :
    quarkLineMat t L η h = (Chain.sideConj (Γ.side (Γ.g.vtx h)) Complex.I /
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (LC.dot (t.propMom h L) (t.propMom h L) : ℂ) η) •
        DiracModel4.γ (cvec (t.propMom h L)) := by
  simp [quarkLineMat, hi, k1, k2, hc, hr, d4_gamma]

/-- **[P5.V.d2]** An uncut line with the rule `prop`. -/
theorem quarkLineMat_prop (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hi : ∀ h, t.ins h = 1) (k1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) (hc : Canon.isCut Γ h = false)
    (hr : t.res h = some .prop) :
    quarkLineMat t L η h = Chain.sideConj (Γ.side (Γ.g.vtx h)) Complex.I •
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [quarkLineMat, hi, k1, k2, hc, hr]

/-- **[P5.V.d2]** An uncut line with the rule `num g`. -/
theorem quarkLineMat_num (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h g : Fin Γ.g.nH}
    (hi : ∀ h, t.ins h = 1) (k1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) (hc : Canon.isCut Γ h = false)
    (hr : t.res h = some (.num g)) :
    quarkLineMat t L η h = (Chain.sideConj (Γ.side (Γ.g.vtx h)) Complex.I /
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (LC.dot (t.propMom h L) (t.propMom h L) : ℂ) η) •
        DiracModel4.γ (cvec (t.propMom g L)) := by
  simp [quarkLineMat, hi, k1, k2, hc, hr, d4_gamma]

/-- **[P5.V.d2]** A cut quark line that leaves the left side along the flow. -/
theorem quarkLineMat_cut (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hi : ∀ h, t.ins h = 1) (k1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) (hc : Canon.isCut Γ h = true)
    (hs : Γ.side (Γ.g.vtx h) = true) (hr : t.res h = none) :
    quarkLineMat t L η h = (1 : ℂ) • DiracModel4.γ (cvec (t.propMom h L)) := by
  simp [quarkLineMat, hi, k1, k2, hc, hr, hs, d4_gamma]

/-- **[P5.V.d2]** The same with the rule `cut`. -/
theorem quarkLineMat_cutRes (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hi : ∀ h, t.ins h = 1) (k1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) (hc : Canon.isCut Γ h = true)
    (hs : Γ.side (Γ.g.vtx h) = true) (hr : t.res h = some .cut) :
    quarkLineMat t L η h = (1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [quarkLineMat, hi, k1, k2, hc, hr, hs]

/-! ### The insertion -/

/-- **[P5.V.d2]** The factor of `preIntegrand_struck` that depends on the cut. -/
noncomputable def struckInsertion (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (p q : Fin Γ.g.nV)
    (a b c g : Fin Γ.g.nH) : Matrix (Fin 4) (Fin 4) ℂ :=
  (gluonScalar t L η g * Chain.sideConj (Γ.side p) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
      Chain.sideConj (Γ.side q) (Complex.I * ((4 * Real.pi : ℝ) : ℂ))) •
    struckMat (quarkLineMat t L η a) (quarkLineMat t L η b) (quarkLineMat t L η c)

section

variable {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** `a : x → p` is cut if `x`, `p` are on opposite sides. -/
theorem StruckGraph.isCut_a (S : StruckGraph Γ f T p q x y a b c g l r) :
    Canon.isCut Γ a = (Γ.side x != Γ.side p) := by
  simp [Canon.isCut, S.ax, S.legs.Vp.vi, S.kx, S.legs.Vp.kind]

/-- **[P5.V.d2]** `b : p → q` is cut if `p`, `q` are on opposite sides. -/
theorem StruckGraph.isCut_b (S : StruckGraph Γ f T p q x y a b c g l r) :
    Canon.isCut Γ b = (Γ.side p != Γ.side q) := by
  simp [Canon.isCut, S.legs.Vp.vo, S.legs.Vq.vi, S.legs.Vq.kind, S.legs.Vp.kind]

/-- **[P5.V.d2]** `c : q → y` is cut if `q`, `y` are on opposite sides. -/
theorem StruckGraph.isCut_c (S : StruckGraph Γ f T p q x y a b c g l r) :
    Canon.isCut Γ c = (Γ.side q != Γ.side y) := by
  simp [Canon.isCut, S.cy, S.legs.Vq.vo, S.legs.Vq.kind, S.ky]

/-- **[P5.V.d2]** The gluon is cut together with `b`. -/
theorem StruckGraph.isCut_g (S : StruckGraph Γ f T p q x y a b c g l r) :
    Canon.isCut Γ g = (Γ.side p != Γ.side q) := by
  simp [Canon.isCut, S.legs.Vp.vg, S.legs.Vq.vg, S.legs.Vq.kind, S.legs.Vp.kind]

/-- **[P5.V.d2]** The lines of the insertion are off the target. -/
theorem StruckGraph.off_target (S : StruckGraph Γ f T p q x y a b c g l r) :
    (Γ.g.kind (Γ.g.vtx a) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target) ∧
    (Γ.g.kind (Γ.g.vtx b) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target) ∧
    (Γ.g.kind (Γ.g.vtx c) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target) := by
  refine ⟨⟨S.legs.ka, ?_⟩, ⟨?_, ?_⟩, ⟨?_, S.legs.kc⟩⟩
  · rw [S.legs.Vp.vi, S.legs.Vp.kind]; simp
  · rw [S.legs.Vp.vo, S.legs.Vp.kind]; simp
  · rw [S.legs.Vq.vi, S.legs.Vq.kind]; simp
  · rw [S.legs.Vq.vo, S.legs.Vq.kind]; simp

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] Real cut** (`p` left, `q` right): with `P = s + l` and `s² = l² = 0` on the lines, the insertion is
`2 g_s² P²/((P²)² + η²) · l̸`, i.e. `2 g_s² l̸/P²` at `η → 0`: one power of `1/P²`. -/
theorem struckInsertion_real (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (hi : ∀ h, t.ins h = 1) (hr : ∀ h, t.res h = none)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = false) (sy : Γ.side y = false)
    (hac : t.propMom c L = t.propMom a L)
    (hP : cvec (t.propMom a L) = cvec (t.propMom b L) + cvec (t.propMom g L))
    (hs : LC.dot (t.propMom b L) (t.propMom b L) = 0)
    (hl : LC.dot (t.propMom g L) (t.propMom g L) = 0) :
    struckInsertion t L η p q a b c g =
      ((2 * (4 * Real.pi) ^ 2 * LC.dot (t.propMom a L) (t.propMom a L) /
        (LC.dot (t.propMom a L) (t.propMom a L) ^ 2 + η ^ 2) : ℝ) : ℂ) •
        DiracModel4.γ (cvec (t.propMom g L)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := S.off_target
  have ca : Canon.isCut Γ a = false := by rw [S.isCut_a, sx, sp]; rfl
  have cb : Canon.isCut Γ b = true := by rw [S.isCut_b, sp, sq]; rfl
  have cc : Canon.isCut Γ c = false := by rw [S.isCut_c, sq, sy]; rfl
  have cg : Canon.isCut Γ g = true := by rw [S.isCut_g, sp, sq]; rfl
  have h := slash_struck_real hP (by rw [g_cvec, hs]; simp) (by rw [g_cvec, hl]; simp)
  rw [struckInsertion, quarkLineMat_uncut t L η hi a1 a2 ca (hr _),
    quarkLineMat_cut t L η hi b1 b2 cb (by rw [S.legs.Vp.vo, sp]) (hr _),
    quarkLineMat_uncut t L η hi c1 c2 cc (hr _), hac, struckMat_slash, h, g_cvec, gluonScalar, cg,
    S.ax, S.legs.Vq.vo, sx, sp, sq]
  set D := LC.dot (t.propMom a L) (t.propMom a L)
  simp only [smul_smul, ite_true, Chain.sideConj_left, Chain.sideConj_right,
    Model.SM.feynmanDenom, Chain.i0Sign, Bool.false_eq_true, ite_false]
  congr 1
  have hfac : ((D : ℂ) + η * Complex.I) * ((D : ℂ) - η * Complex.I) = (D : ℂ) ^ 2 + (η : ℂ) ^ 2 := by
    linear_combination (-(η : ℂ) ^ 2) * Complex.I_sq
  have hst : star (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = -(Complex.I * ((4 * Real.pi : ℝ) : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hsI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [hst, hsI]
  push_cast
  rw [show (D : ℂ) + -1 * η * Complex.I = D - η * Complex.I by ring,
    show (D : ℂ) + 1 * η * Complex.I = D + η * Complex.I by ring, ← hfac]
  generalize (D : ℂ) + η * Complex.I = X
  generalize (D : ℂ) - η * Complex.I = Y
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (32 * (Real.pi : ℂ) ^ 2 * D * X⁻¹ * Y⁻¹) * h4

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] Virtual cut, loop left** (`p`, `q` left) with the rules of [GE.E27s]: the insertion is
`2i g_s²/((s² + iη)(l² + iη)) · l̸`. -/
theorem struckInsertion_left (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (hi : ∀ h, t.ins h = 1) (ra : t.res a = some .prop)
    (rb : t.res b = some (.num g)) (rc : t.res c = some .cut)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = true) (sy : Γ.side y = false) :
    struckInsertion t L η p q a b c g =
      (2 * Complex.I * (4 * Real.pi) ^ 2 /
        (((LC.dot (t.propMom b L) (t.propMom b L) : ℂ) + η * Complex.I) *
          ((LC.dot (t.propMom g L) (t.propMom g L) : ℂ) + η * Complex.I))) •
        DiracModel4.γ (cvec (t.propMom g L)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := S.off_target
  have ca : Canon.isCut Γ a = false := by rw [S.isCut_a, sx, sp]; rfl
  have cb : Canon.isCut Γ b = false := by rw [S.isCut_b, sp, sq]; rfl
  have cc : Canon.isCut Γ c = true := by rw [S.isCut_c, sq, sy]; rfl
  have cg : Canon.isCut Γ g = false := by rw [S.isCut_g, sp, sq]; rfl
  rw [struckInsertion, quarkLineMat_prop t L η hi a1 a2 ca ra,
    quarkLineMat_num t L η hi b1 b2 cb rb,
    quarkLineMat_cutRes t L η hi c1 c2 cc (by rw [S.legs.Vq.vo, sq]) rc, struckMat_res, gluonScalar,
    cg, S.ax, S.legs.Vp.vo, S.legs.Vp.vg, sx, sp, sq]
  simp only [smul_smul, Bool.false_eq_true, ite_false, ite_true, Chain.sideConj_left,
    Model.SM.feynmanDenom, Chain.i0Sign]
  congr 1
  push_cast
  rw [one_mul]
  generalize (LC.dot (t.propMom b L) (t.propMom b L) : ℂ) + η * Complex.I = D₁
  generalize (LC.dot (t.propMom g L) (t.propMom g L) : ℂ) + η * Complex.I = D₂
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (32 * Complex.I * (Real.pi : ℂ) ^ 2 * D₁⁻¹ * D₂⁻¹) * h4

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] Virtual cut, loop right** (`p`, `q` right) with the rules of [GE.E27s]: the insertion is
`−2i g_s²/((s² − iη)(l² − iη)) · l̸`. -/
theorem struckInsertion_right (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (hi : ∀ h, t.ins h = 1) (ra : t.res a = some .cut)
    (rb : t.res b = some (.num g)) (rc : t.res c = some .prop)
    (sx : Γ.side x = true) (sp : Γ.side p = false) (sq : Γ.side q = false) (sy : Γ.side y = false) :
    struckInsertion t L η p q a b c g =
      (-(2 * Complex.I) * (4 * Real.pi) ^ 2 /
        (((LC.dot (t.propMom b L) (t.propMom b L) : ℂ) - η * Complex.I) *
          ((LC.dot (t.propMom g L) (t.propMom g L) : ℂ) - η * Complex.I))) •
        DiracModel4.γ (cvec (t.propMom g L)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := S.off_target
  have ca : Canon.isCut Γ a = true := by rw [S.isCut_a, sx, sp]; rfl
  have cb : Canon.isCut Γ b = false := by rw [S.isCut_b, sp, sq]; rfl
  have cc : Canon.isCut Γ c = false := by rw [S.isCut_c, sq, sy]; rfl
  have cg : Canon.isCut Γ g = false := by rw [S.isCut_g, sp, sq]; rfl
  rw [struckInsertion, quarkLineMat_cutRes t L η hi a1 a2 ca (by rw [S.ax, sx]) ra,
    quarkLineMat_num t L η hi b1 b2 cb rb,
    quarkLineMat_prop t L η hi c1 c2 cc rc, struckMat_res, gluonScalar,
    cg, S.legs.Vq.vo, S.legs.Vp.vo, S.legs.Vp.vg, sp, sq]
  have hst : star (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = -(Complex.I * ((4 * Real.pi : ℝ) : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hsI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  have hsI' : star (-Complex.I) = Complex.I := by rw [star_neg, hsI, neg_neg]
  simp only [smul_smul, Bool.false_eq_true, ite_false, Chain.sideConj_right,
    Model.SM.feynmanDenom, Chain.i0Sign, hst, hsI, hsI']
  congr 1
  push_cast
  rw [show (LC.dot (t.propMom b L) (t.propMom b L) : ℂ) + -1 * η * Complex.I =
      LC.dot (t.propMom b L) (t.propMom b L) - η * Complex.I by ring,
    show (LC.dot (t.propMom g L) (t.propMom g L) : ℂ) + -1 * η * Complex.I =
      LC.dot (t.propMom g L) (t.propMom g L) - η * Complex.I by ring]
  generalize (LC.dot (t.propMom b L) (t.propMom b L) : ℂ) - η * Complex.I = D₁
  generalize (LC.dot (t.propMom g L) (t.propMom g L) : ℂ) - η * Complex.I = D₂
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (-(32 * Complex.I * (Real.pi : ℂ) ^ 2 * D₁⁻¹ * D₂⁻¹)) * h4

/-! ### The residue rules chosen by `struckSE` -/

/-- **[P5.V.d2]** Filtering a list without duplicates by a property of a single member. -/
theorem filter_finRange_eq_singleton {n : ℕ} (P : Fin n → Bool) (z : Fin n) (hz : P z = true)
    (hu : ∀ w, P w = true → w = z) : (List.finRange n).filter P = [z] := by
  have hnd : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter P
  have hp : ((List.finRange n).filter P).Perm [z] :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton z)).mpr fun w => by
      simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton]
      exact ⟨hu w, fun h => h ▸ hz⟩
  exact List.perm_singleton.mp hp

/-- **[P5.V.d2]** The quark half-edges off the target are `a, b, c`. -/
theorem StruckGraph.quark_cases (S : StruckGraph Γ f T p q x y a b c g l r) {h : Fin Γ.g.nH}
    {f' : Fin nf} (hh : Γ.g.field h = .quark f') (h1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) : h = a ∨ h = b ∨ h = c := by
  have hw := S.legs.wf
  have hd : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → Γ.g.field k = .antiquark f' := by
    rintro k rfl; rw [hw.dual, hh]; rfl
  rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr e)
  · rw [e, S.legs.Vp.fg] at hh; cases hh
  · exact absurd (by rw [e, S.lT, S.kT]) h1
  · exact absurd (by rw [e, S.rT, S.kT]) h2
  · have := hd e; rw [S.legs.fa] at this; cases this
  · have := hd e; rw [S.legs.Vp.fo] at this; cases this
  · have := hd e; rw [S.legs.Vq.fo] at this; cases this
  · have := hd e; rw [S.legs.Vp.fg] at this; cases this
  · have := hd e; rw [S.fl] at this; cases this
  · have := hd e; rw [S.fr] at this; cases this

end

end GE

end DISFact
