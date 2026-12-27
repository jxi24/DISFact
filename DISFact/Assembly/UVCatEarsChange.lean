import DISFact.Assembly.UVCatEarsFreeLoop

/-!
# [R.15a.3.E.h2q] The `hG` input of the counterterm cat's ears (no cut line)

Step S3(b)(iii) of the E.h2 h2n plan (`NOTES/blockers/B67.md`, "E.h2 S3"): [R.15a.3.E.h2o16] needs
`hG`, the equality of the free minus integrals of the pre-integrands of two routings at matching
light-front momenta of lines `cl` (one per loop). Here, generically:
* matching light-front momenta plus the unimodular change `m ↦ C'⁻¹ (C m + shift)` of the minus
  components give equal full momenta of the lines `cl` ([R.15a.3.E.h2q2]);
* if every half-edge is a routing-independent integer combination of the lines `cl` (plus a
  multiple of `q`), all line momenta follow ([R.15a.3.E.h2q3], [R.15a.3.E.h2q4]), the coefficient
  matrices are unimodular ([R.15a.3.E.h2q5]) and, when the lines `cl` are target legs, no loop is
  a virtual free loop ([R.15a.3.E.h2q6]);
* hence `hG` from a pre-integrand that agrees at equal line momenta ([R.15a.3.E.h2q7]) and the
  routing independence of [GE.E29] integrals without cut lines ([R.15a.3.E.h2q8]);
* the combination data for the six `catEarsCt…FG` skeletons (lines `0`, `2`) ([R.15a.3.E.h2q9]).
-/

namespace DISFact.GE

open MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2q0]** Light-cone vectors with equal components are equal. -/
theorem lc_ext' {a b : LC} (h1 : a.plus = b.plus) (h2 : a.minus = b.minus)
    (h3 : a.perp = b.perp) : a = b := by
  cases a; cases b; simp_all

/-- **[R.15a.3.E.h2q1a]** Minus component of a line momentum at all-free minus components. -/
theorem lineMomentum_freeAll_minus (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH)
    (ℓ : LoopMomenta Γ) (m : Fin Γ.g.loops → ℝ) :
    (lineMomentum R q h (freeAll ℓ m)).minus =
      ∑ j, (R.loopCoeff h j : ℝ) * m j + R.qCoeff h * q.minus := by
  simp [lineMomentum, lcAdd, zlin, lcZsmul, freeAll]

/-- **[R.15a.3.E.h2q1b]** Plus and transverse components of a line momentum at all-free minus
components are its light-front momentum. -/
theorem lineMomentum_freeAll_lf (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH)
    (ℓ : LoopMomenta Γ) (m : Fin Γ.g.loops → ℝ) :
    ((lineMomentum R q h (freeAll ℓ m)).plus, (lineMomentum R q h (freeAll ℓ m)).perp) =
      lfMom R q h ℓ := by
  simp [lfMom, lineMomentum, lcAdd, zlin, lcZsmul, freeAll, fullOf]

/-- **[R.15a.3.E.h2q2] Change of the free minus components** (minus analogue of
[R.15a.3.E.h2o7]): for lines `cl` with unimodular coefficient matrices in `R` and `R'` and
matching light-front momenta at `ℓ`, `ℓ'`, integrands that agree whenever the full momenta of the
lines `cl` agree have equal integrals over all minus components. -/
theorem integral_freeAll_eq_of_lineMomentum (R R' : MomentumRouting Γ) (q : LC)
    (cl : Fin Γ.g.loops → Fin Γ.g.nH)
    (hC : |(Matrix.of fun i j => (R.loopCoeff (cl i) j : ℝ)).det| = 1)
    (hC' : |(Matrix.of fun i j => (R'.loopCoeff (cl i) j : ℝ)).det| = 1)
    (F F' : FullLoop Γ → ℂ)
    (hF : ∀ L L', (∀ i, lineMomentum R q (cl i) L = lineMomentum R' q (cl i) L') → F L = F' L')
    (ℓ ℓ' : LoopMomenta Γ) (h : ∀ i, lfMom R q (cl i) ℓ = lfMom R' q (cl i) ℓ') :
    ∫ m : Fin Γ.g.loops → ℝ, F (freeAll ℓ m) = ∫ m : Fin Γ.g.loops → ℝ, F' (freeAll ℓ' m) := by
  set C : Matrix (Fin Γ.g.loops) (Fin Γ.g.loops) ℝ :=
    Matrix.of fun i j => (R.loopCoeff (cl i) j : ℝ)
  set C' : Matrix (Fin Γ.g.loops) (Fin Γ.g.loops) ℝ :=
    Matrix.of fun i j => (R'.loopCoeff (cl i) j : ℝ)
  have hu : IsUnit C.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hC
  have hu' : IsUnit C'.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hC'
  let w : Fin Γ.g.loops → ℝ :=
    matMap C'⁻¹ fun i => ((R.qCoeff (cl i) : ℝ) - R'.qCoeff (cl i)) * q.minus
  have hmin : ∀ (ρ : MomentumRouting Γ) (ℓ : LoopMomenta Γ) m i,
      (lineMomentum ρ q (cl i) (freeAll ℓ m)).minus =
        matMap (Matrix.of fun i j => (ρ.loopCoeff (cl i) j : ℝ)) m i +
          (ρ.qCoeff (cl i) : ℝ) * q.minus := by
    intro ρ ℓ m i
    rw [lineMomentum_freeAll_minus]
    rfl
  let T := matMapAddEquiv (M := ℝ) (C'⁻¹ * C) (C⁻¹ * C')
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', Matrix.mul_nonsing_inv _ hu',
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hu])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hu']) w
  have hdet : |(C'⁻¹ * C).det| = 1 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv, hC, hC',
      inv_one, one_mul]
  have hT : MeasurePreserving T volume volume := measurePreserving_matMap_add _ hdet w
  rw [← hT.integral_comp' (fun m => F' (freeAll ℓ' m))]
  refine integral_congr_ae (ae_of_all _ fun m => hF _ _ fun i => ?_)
  have hlf := (lineMomentum_freeAll_lf R q (cl i) ℓ m).trans
    ((h i).trans (lineMomentum_freeAll_lf R' q (cl i) ℓ' (T m)).symm)
  refine lc_ext' (congrArg Prod.fst hlf) ?_ (congrArg Prod.snd hlf)
  rw [hmin R ℓ m i, hmin R' ℓ' (T m) i]
  change _ = matMap C' (matMap (C'⁻¹ * C) m + w) i + _
  rw [map_add, matMap_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.one_mul]
  simp only [w, matMap_mul, Matrix.mul_nonsing_inv _ hu', matMap_one, Pi.add_apply, sub_mul]
  ring

/-- **[R.15a.3.E.h2q3] A half-edge that is an integer combination of the lines `cl`** carries the
same combination of their momenta. -/
theorem lineMomentum_eq_comb (ρ : MomentumRouting Γ) (q : LC) (cl : Fin Γ.g.loops → Fin Γ.g.nH)
    (h : Fin Γ.g.nH) (a : Fin Γ.g.loops → ℤ) (b : ℤ)
    (hl : ∀ j, ρ.loopCoeff h j = ∑ i, a i * ρ.loopCoeff (cl i) j)
    (hq : ρ.qCoeff h = ∑ i, a i * ρ.qCoeff (cl i) + b) (L : FullLoop Γ) :
    lineMomentum ρ q h L = lcAdd (zlin a fun i => lineMomentum ρ q (cl i) L) (lcZsmul b q) := by
  refine lc_ext' ?_ ?_ ?_
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, hl, hq]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib, add_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    ring
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, hl, hq]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib, add_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    ring
  · simp only [lineMomentum, lcAdd, zlin, lcZsmul, hl, hq]
    push_cast
    simp only [Finset.sum_smul, Finset.smul_sum, smul_add, Finset.sum_add_distrib, add_smul,
      mul_smul]
    rw [Finset.sum_comm]
    abel

/-- **[R.15a.3.E.h2q4]** For half-edges that are routing-independent combinations of the lines
`cl`, equal momenta of the lines `cl` give equal momenta of every half-edge. -/
theorem lineMomentum_congr_comb (R R' : MomentumRouting Γ) (q : LC)
    (cl : Fin Γ.g.loops → Fin Γ.g.nH) (a : Fin Γ.g.nH → Fin Γ.g.loops → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h, (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h)
    (L L' : FullLoop Γ) (hL : ∀ i, lineMomentum R q (cl i) L = lineMomentum R' q (cl i) L')
    (h : Fin Γ.g.nH) : lineMomentum R q h L = lineMomentum R' q h L' := by
  rw [lineMomentum_eq_comb R q cl h (a h) (b h) (hco R h).1 (hco R h).2,
    lineMomentum_eq_comb R' q cl h (a h) (b h) (hco R' h).1 (hco R' h).2]
  congr 2
  exact funext hL

/-- **[R.15a.3.E.h2q5]** If every half-edge is an integer combination of the lines `cl` (one per
loop), their coefficient matrix is unimodular (the coordinate half-edges give `P * C = 1`). -/
theorem abs_det_eq_one_of_comb (ρ : MomentumRouting Γ) (cl : Fin Γ.g.loops → Fin Γ.g.nH)
    (a : Fin Γ.g.nH → Fin Γ.g.loops → ℤ)
    (hl : ∀ h j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) :
    |(Matrix.of fun i j => (ρ.loopCoeff (cl i) j : ℝ)).det| = 1 := by
  let A : Matrix (Fin Γ.g.loops) (Fin Γ.g.loops) ℤ := Matrix.of fun i j => ρ.loopCoeff (cl i) j
  let P : Matrix (Fin Γ.g.loops) (Fin Γ.g.loops) ℤ := Matrix.of fun j i => a (ρ.coord j) i
  have hPA : P * A = 1 := by
    ext j j'
    have := hl (ρ.coord j) j'
    rw [ρ.coord_loop j] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, P, A, ← this, Matrix.one_apply, Pi.single_apply,
      eq_comm (a := j')]
  have hdet : P.det * A.det = 1 := by rw [← Matrix.det_mul, hPA, Matrix.det_one]
  have key : (Matrix.of fun i j => (ρ.loopCoeff (cl i) j : ℝ)).det = ((A.det : ℤ) : ℝ) := by
    rw [show ((A.det : ℤ) : ℝ) = Int.castRingHom ℝ A.det from rfl, RingHom.map_det]
    rfl
  have hu : IsUnit A.det := ⟨⟨A.det, P.det, by rw [mul_comm]; exact hdet, hdet⟩, rfl⟩
  rw [key]
  rcases Int.isUnit_iff.1 hu with h | h <;> simp [h]

/-- **[R.15a.3.E.h2q6]** If the lines `cl` are target legs with a nonsingular coefficient matrix,
every loop is a target-leg loop, so no loop of the base term is a virtual free loop. -/
theorem virtFree_base_eq_false_of_tgt (k : Kin nf) (R : MomentumRouting Γ)
    (cl : Fin Γ.g.loops → Fin Γ.g.nH) (hT : ∀ i, Γ.g.kind (Γ.g.vtx (cl i)) = .target)
    (hC : |(Matrix.of fun i j => (R.loopCoeff (cl i) j : ℝ)).det| = 1)
    (j : FreeLoop (Term.base k R)) : virtFree (Term.base k R) j = false := by
  have hcol : ∃ i, R.loopCoeff (cl i) j.1 ≠ 0 := by
    by_contra hn
    push_neg at hn
    have : (Matrix.of fun i j => (R.loopCoeff (cl i) j : ℝ)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j.1 fun i => by simp [hn i]
    simp [this] at hC
  obtain ⟨i, hi⟩ := hcol
  have ht : tgtLoop (Term.base k R) j.1 = true := by
    simp only [tgtLoop, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    exact ⟨cl i, hT i, hi⟩
  simp [virtFree, ht]

/-- **[R.15a.3.E.h2q7] The `hG` input of [R.15a.3.E.h2o16]** from routing-independent combination
data: if every half-edge is a routing-independent combination of the lines `cl` and the
pre-integrands of `R` and `R'` agree at equal line momenta, the free minus integrals agree at
matching light-front momenta of the lines `cl`. -/
theorem integral_preIntegrandD_freeAll_eq_of_comb (k : Kin nf) (R R' : MomentumRouting Γ)
    (cl : Fin Γ.g.loops → Fin Γ.g.nH) (a : Fin Γ.g.nH → Fin Γ.g.loops → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h, (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h) (η : ℝ) (d : ℂ)
    (hF : ∀ L L' : FullLoop Γ, (∀ h, lineMomentum R k.q h L = lineMomentum R' k.q h L') →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η d)
    (ℓ ℓ' : LoopMomenta Γ) (h : ∀ i, lfMom R k.q (cl i) ℓ = lfMom R' k.q (cl i) ℓ') :
    ∫ m : Fin Γ.g.loops → ℝ, preIntegrandD (Term.base k R) ⟨0, freeAll ℓ m, 0, true⟩ η d =
      ∫ m : Fin Γ.g.loops → ℝ, preIntegrandD (Term.base k R') ⟨0, freeAll ℓ' m, 0, true⟩ η d :=
  integral_freeAll_eq_of_lineMomentum R R' k.q cl
    (abs_det_eq_one_of_comb R cl a fun h => (hco R h).1)
    (abs_det_eq_one_of_comb R' cl a fun h => (hco R' h).1) _ _
    (fun L L' hL => hF L L' (lineMomentum_congr_comb R R' k.q cl a b hco L L' hL)) ℓ ℓ' h

/-- **[R.15a.3.E.h2q8] Routing independence of [GE.E29] integrals without cut lines from
combination data** ([R.15a.3.E.h2o16] with [R.15a.3.E.h2q5]–[R.15a.3.E.h2q7]): only the
pre-integrand agreement at equal line momenta `hF` remains. -/
theorem integral_termEvalDAt_eq_noCut_of_comb (k : Kin nf) (R R' : MomentumRouting Γ)
    (hc : cutReps (Γ := Γ) = []) (cl : Fin Γ.g.loops → Fin Γ.g.nH)
    (hT : ∀ i, Γ.g.kind (Γ.g.vtx (cl i)) = .target)
    (a : Fin Γ.g.nH → Fin Γ.g.loops → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h, (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h) (η : ℝ) (ε : ℂ)
    (hF : ∀ L L' : FullLoop Γ, (∀ h, lineMomentum R k.q h L = lineMomentum R' k.q h L') →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η (4 - 2 * ε)) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε := by
  have hC := abs_det_eq_one_of_comb R cl a fun h => (hco R h).1
  have hC' := abs_det_eq_one_of_comb R' cl a fun h => (hco R' h).1
  exact integral_termEvalDAt_eq_noCut k R R' hc (virtFree_base_eq_false_of_tgt k R cl hT hC)
    (virtFree_base_eq_false_of_tgt k R' cl hT hC') cl cl hC hC' η ε
    (integral_preIntegrandD_freeAll_eq_of_comb k R R' cl a b hco η _ hF)

/-- **[R.15a.3.E.h2q8b] [R.15a.3.E.h2q8] for two loops**, with the lines and the combination data
indexed by `Fin 2` (the loop count of a skeleton is not definitionally `2` for the elaborator). -/
theorem integral_termEvalDAt_eq_noCut_of_comb_two (k : Kin nf) (R R' : MomentumRouting Γ)
    (hc : cutReps (Γ := Γ) = []) (hL : Γ.g.loops = 2) (cl : Fin 2 → Fin Γ.g.nH)
    (hT : ∀ i, Γ.g.kind (Γ.g.vtx (cl i)) = .target)
    (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i : Fin 2, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i : Fin 2, a h i * ρ.qCoeff (cl i) + b h) (η : ℝ) (ε : ℂ)
    (hF : ∀ L L' : FullLoop Γ, (∀ h, lineMomentum R k.q h L = lineMomentum R' k.q h L') →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η (4 - 2 * ε)) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε := by
  have e : ∀ f : Fin 2 → ℤ, ∑ i : Fin Γ.g.loops, f (Fin.cast hL i) = ∑ i, f i := fun f =>
    Fintype.sum_equiv (finCongr hL) _ _ fun i => rfl
  refine integral_termEvalDAt_eq_noCut_of_comb k R R' hc (fun i => cl (Fin.cast hL i))
    (fun i => hT _) (fun h i => a h (Fin.cast hL i)) b (fun ρ h => ⟨fun j => ?_, ?_⟩) η ε hF
  · exact ((hco ρ h).1 j).trans (e fun i => a h i * ρ.loopCoeff (cl i) j).symm
  · exact ((hco ρ h).2).trans (congrArg (· + b h) (e fun i => a h i * ρ.qCoeff (cl i)).symm)

/-- **[R.15a.3.E.h2q12]** At zero regulated direction the regulated coefficient [GE.E21a] is `0`
(a copy of `ltCoeff_dir_zero`, which is not imported here). -/
theorem ltCoeff_dir_zero' (t : Term Γ) (h : Fin Γ.g.nH) : ltCoeff t 0 h = 0 := by
  simp [ltCoeff]

section RouteCongr

/-! ### [R.15a.3.E.h2q12] Pre-integrands depend on the routing only through momenta -/
variable (t : Term Γ) (R' : MomentumRouting Γ) (L L' : FullLoop Γ) (lsq : ℝ) (ex : Bool)
  (hp : ∀ h, t.propMom h L = ({ t with route := R' } : Term Γ).propMom h L')
  (hv : ∀ h, t.vertexMom h L = ({ t with route := R' } : Term Γ).vertexMom h L')
include hp

/-- **[R.15a.3.E.h2q12b]** The eikonal plus component [GE.E32d] at equal propagator momenta. -/
theorem eikPropagatorPlus_route (h : Fin Γ.g.nH) :
    eikPropagatorPlus t ⟨0, L, lsq, ex⟩ h =
      eikPropagatorPlus ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ h := by
  simp only [eikPropagatorPlus, eikPlusAt, hp]

include hv

/-- **[R.15a.3.E.h2q12a] Gluon terms depend on the routing only through line and vertex momenta:** a
K-marked hard end reads the vertex momentum (B133 (A)). -/
theorem gluonTermsD_route_vtx (η : ℝ) (h : Fin Γ.g.nH) :
    gluonTermsD t ⟨0, L, lsq, ex⟩ η h =
      gluonTermsD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η h := by
  have h0 : ∀ (u : Term Γ) (e : Fin Γ.g.nH), vtxLtCoeff u 0 e = 0 := fun u e => by
    simp [vtxLtCoeff]
  simp only [gluonTermsD, sqD, momLine, vtxLine, vtxLineRev, ltCoeff_dir_zero', h0, hp, hv]

/-- **[R.15a.3.E.h2q12c]** The flat-line elements [GE.E24d] at equal propagator and vertex
momenta (zero regulated direction). -/
theorem chainElemsD_route (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    chainElemsD t ⟨0, L, lsq, ex⟩ η pm hs ch =
      chainElemsD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η pm hs ch := by
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    simp only [chainElemsD, quarkLineD, ctVertexLineD, sqD, momLine, ltCoeff_dir_zero', hp, hv]
    rfl

/-- **[R.15a.3.E.h2q12d]** The flat line of a chain [GE.E24d] at equal momenta. -/
theorem chainLineD_route (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    chainLineD t ⟨0, L, lsq, ex⟩ η pm hs ch =
      chainLineD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η pm hs ch := by
  simp only [chainLineD, chainElemsD_route t R' L L' lsq ex hp hv]

/-- **[R.15a.3.E.h2q12e]** The several-chain amplitude [GE.E24t] at equal momenta. -/
theorem multiChainAmpD_route (η : ℝ) (d : ℂ) (hss : List (List (Fin Γ.g.nH))) (σ : Assign Γ) :
    multiChainAmpD t ⟨0, L, lsq, ex⟩ η d hss σ =
      multiChainAmpD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η d hss σ := by
  simp only [multiChainAmpD, chainMatMD, chainLineD, chainElemsD_route t R' L L' lsq ex hp hv,
    gluonTermsD_route_vtx t R' L L' lsq ex hp hv]
  rfl

/-- **[R.15a.3.E.h2q12f]** The chain matrix [GE.E24l] at equal momenta. -/
theorem chainMatTD_route (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) :
    chainMatTD t ⟨0, L, lsq, ex⟩ η d pm hs μT =
      chainMatTD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η d pm hs μT := by
  unfold chainMatTD
  simp_rw [gluonTermsD_route_vtx t R' L L' lsq ex hp hv, chainLineD_route t R' L L' lsq ex hp hv]
  rfl

/-- **[R.15a.3.E.h2q12g]** The PDF flat line [GE.E32] at equal momenta. -/
theorem pdfLineD_route (η : ℝ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) :
    pdfLineD t ⟨0, L, lsq, ex⟩ η hs₁ hs₂ s =
      pdfLineD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η hs₁ hs₂ s := by
  funext ch
  simp only [pdfLineD, chainElemsD_route t R' L L' lsq ex hp hv]

/-- **[R.15a.3.E.h2q12h]** The PDF chain matrix at equal momenta. -/
theorem pdfMatD_route (η : ℝ) (d : ℂ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) :
    pdfMatD t ⟨0, L, lsq, ex⟩ η d hs₁ hs₂ s =
      pdfMatD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η d hs₁ hs₂ s := by
  unfold pdfMatD
  simp_rw [gluonTermsD_route_vtx t R' L L' lsq ex hp hv, pdfLineD_route t R' L L' lsq ex hp hv]
  rfl

/-- **[R.15a.3.E.h2q12i]** The three-leg-target PDF chain matrix at equal momenta. -/
theorem pdfTargetMatD_route (η : ℝ) (d : ℂ) (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ)
    (μT : Fin Γ.g.nH → Fin 4) :
    pdfTargetMatD t ⟨0, L, lsq, ex⟩ η d hs₁ hs₂ s μT =
      pdfTargetMatD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η d hs₁ hs₂ s μT := by
  unfold pdfTargetMatD
  simp_rw [gluonTermsD_route_vtx t R' L L' lsq ex hp hv, pdfLineD_route t R' L L' lsq ex hp hv]
  rfl

end RouteCongr

/-- **[R.15a.3.E.h2q12j]** The target factor [GE.E11] at equal vertex momenta of the target
legs (the ordered leg list does not depend on the routing). -/
theorem targetFactor_route (t : Term Γ) (R' : MomentumRouting Γ) (L L' : FullLoop Γ)
    (hv : ∀ h, t.vertexMom h L = ({ t with route := R' } : Term Γ).vertexMom h L')
    (σ : Assign Γ) (vT : Fin Γ.g.nV) :
    targetFactor t σ L vT = targetFactor ({ t with route := R' } : Term Γ) σ L' vT := by
  simp only [targetFactor, targetFactorOn, hv]
  rfl

/-- **[R.15a.3.E.h2q12n]** A graph without a three-gluon vertex is outside the scope of
[GE.E24g1]. -/
theorem openChainG_eq_none_of_noGgg (t : Term Γ) (hgg : ∀ v, Γ.g.kind v ≠ .ggg) :
    openChainG t = none := by
  unfold openChainG
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right_iff]
      intro h
      exfalso
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, -, hv⟩ := List.any_eq_true.mp h.1.2
      exact hgg v (beq_iff_eq.mp hv)

/-- **[R.15a.3.E.h2q12k]** Without pair projections and outside the scope of [GE.E24g1] (B85 (A))
the pair-projected pre-integrand [GE.E26c] is `0`. -/
theorem preIntegrandPPD_of_pairProj_nil (t : Term Γ) (hpp : t.pairProj = [])
    (hG : openChainG t = none) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandPPD t H η d = 0 := by
  simp [preIntegrandPPD, pairChain, hpp, preIntegrandGD, hG]

/-- **[R.15a.3.E.h2q12l] The pre-integrand [GE.E26] depends on the routing only through the
momenta** (E.h2 `hF`): for a term without pair projections whose factor term is itself, replacing
the routing by `R'` and the loop momenta `L` by `L'` leaves the pre-integrand at zero regulated
direction unchanged when all propagator and vertex momenta agree. All branches (single chain,
several chains, PDF) are covered. -/
theorem preIntegrandD_route (t : Term Γ) (hpp : t.pairProj = []) (hfac : t.factorTerm = t)
    (hG : openChainG t = none)
    (R' : MomentumRouting Γ) (L L' : FullLoop Γ) (lsq : ℝ) (ex : Bool)
    (hp : ∀ h, t.propMom h L = ({ t with route := R' } : Term Γ).propMom h L')
    (hv : ∀ h, t.vertexMom h L = ({ t with route := R' } : Term Γ).vertexMom h L')
    (η : ℝ) (d : ℂ) :
    preIntegrandD t ⟨0, L, lsq, ex⟩ η d =
      preIntegrandD ({ t with route := R' } : Term Γ) ⟨0, L', lsq, ex⟩ η d := by
  let t' : Term Γ := { t with route := R' }
  have hft : t'.factorTerm = t' := by
    have e : t'.factorTerm = ({ t.factorTerm with route := R' } : Term Γ) := by cases t; rfl
    rw [e, hfac]
  have hpp' : t'.pairProj = [] := hpp
  have hm := multiChainAmpD_route t R' L L' lsq ex hp hv η d
  have hT := chainMatTD_route t R' L L' lsq ex hp hv η d
  have hP := pdfMatD_route t R' L L' lsq ex hp hv η d
  have hPT := pdfTargetMatD_route t R' L L' lsq ex hp hv η d
  have hE : eikLinesD t ⟨0, L, lsq, ex⟩ η = eikLinesD t' ⟨0, L', lsq, ex⟩ η := by
    simp only [eikLinesD, eikPropagatorPlus_route t R' L L' lsq ex hp]
    rfl
  have htf : ∀ σ vT, targetFactor t σ L vT = targetFactor t' σ L' vT :=
    targetFactor_route t R' L L' hv
  have hc : ∀ σ, colorFactorD t' σ = colorFactorD t σ := fun _ => rfl
  have h1 : openChains t' = openChains t := rfl
  have h2 : openChain t' = openChain t := rfl
  have h3 : pdfChain t' = pdfChain t := rfl
  have h4 : t'.kin = t.kin := rfl
  change _ = preIntegrandD t' _ η d
  unfold preIntegrandD pdfPreIntegrandD preIntegrandMCD
  simp only [hfac, hft]
  simp only [h1, h2, h3, h4, hm, hT, hP, hPT, hE, htf, hc, preIntegrandPPD_of_pairProj_nil t hpp hG,
    preIntegrandPPD_of_pairProj_nil t' hpp' hG]
  rfl

/-- **[R.15a.3.E.h2q12m] `hF` for base terms:** two routings of the same graph give equal
pre-integrands [GE.E26] at zero regulated direction when all line momenta agree. -/
theorem preIntegrandD_base_route (k : Kin nf) (R R' : MomentumRouting Γ) (L L' : FullLoop Γ)
    (lsq : ℝ) (ex : Bool) (η : ℝ) (d : ℂ)
    (hF : ∀ h, lineMomentum R k.q h L = lineMomentum R' k.q h L')
    (hgg : ∀ v, Γ.g.kind v ≠ .ggg) :
    preIntegrandD (Term.base k R) ⟨0, L, lsq, ex⟩ η d =
      preIntegrandD (Term.base k R') ⟨0, L', lsq, ex⟩ η d :=
  preIntegrandD_route (Term.base k R) rfl (Term.factorTerm_base k R)
    (openChainG_eq_none_of_noGgg _ hgg) R' L L' lsq ex
    (fun h => by simp only [Term.propMom, Term.base, MomSub.id_apply]; exact hF h)
    (fun h => by simp only [Term.vertexMom, Term.base, MomSub.id_apply]; exact hF h) η d

end DISFact.GE

namespace DISFact

open GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2q9t] Combination table** (loop coefficients, current cat's ears). -/
abbrev catEarsCombA8 : Fin 8 → Fin 2 → ℤ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- **[R.15a.3.E.h2q9t] Combination table**
(loop coefficients, `ctQuark` on the ear of line `0`). -/
abbrev catEarsCombAL : Fin 10 → Fin 2 → ℤ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 0], ![-1, 0]]

/-- **[R.15a.3.E.h2q9t] Combination table**
(loop coefficients, `ctQuark` on the ear of line `2`). -/
abbrev catEarsCombAR : Fin 10 → Fin 2 → ℤ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![0, 1], ![0, -1]]

/-- **[R.15a.3.E.h2q9t] Combination table** (`q` shifts, current cat's ears). -/
abbrev catEarsCombB8 : Fin 8 → ℤ := ![0, -1, 0, 1, 1, 0, -1, 0]

/-- **[R.15a.3.E.h2q9t] Combination table** (`q` shifts, `ctQuarkLeft`/`RightFG`, `…Cut`). -/
abbrev catEarsCombBL : Fin 10 → ℤ := ![0, -1, 0, 1, 1, 0, -1, 0, 0, 0]

/-- **[R.15a.3.E.h2q9t] Combination table** (`q` shifts, `ctQuarkLeft'`). -/
abbrev catEarsCombBL' : Fin 10 → ℤ := ![0, -1, 0, 1, 1, 0, -1, 0, 1, -1]

/-- **[R.15a.3.E.h2q9t] Combination table** (`q` shifts, `ctQuarkRight'`). -/
abbrev catEarsCombBR' : Fin 10 → ℤ := ![0, -1, 0, 1, 1, 0, -1, 0, -1, 1]

/-- **[R.15a.3.E.h2q9a] Combination data of `catEarsCtCurrentLeftFG`** (input `hco` of
[R.15a.3.E.h2q8], lines `0`, `2`, one per ear): every half-edge is `±` the momentum of line `0` or
`2` plus a fixed multiple of `q`, for every routing. -/
theorem comb_catEarsCtCurrentLeftFG (f g : Fin nf)
    (ρ : MomentumRouting (catEarsCtCurrentLeftFG f g))
    (h : Fin 8) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombA8 h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 8) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombA8 h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 8) i) + catEarsCombB8 h := by
  refine ⟨fun j => ?_, ?_⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombA8, catEarsCombB8] at p0 p1 p2 p3 p4 p5 p6 p7 c1 c2 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombA8, catEarsCombB8] at p0 p1 p2 p3 p4 p5 p6 p7 c1 c2 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q9b] Combination data of `catEarsCtCurrentRightFG`** (input `hco` of
[R.15a.3.E.h2q8], lines `0`, `2`, one per ear): every half-edge is `±` the momentum of line `0` or
`2` plus a fixed multiple of `q`, for every routing. -/
theorem comb_catEarsCtCurrentRightFG (f g : Fin nf)
    (ρ : MomentumRouting (catEarsCtCurrentRightFG f g))
    (h : Fin 8) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombA8 h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 8) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombA8 h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 8) i) + catEarsCombB8 h := by
  refine ⟨fun j => ?_, ?_⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombA8, catEarsCombB8] at p0 p1 p2 p3 p4 p5 p6 p7 c1 c2 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombA8, catEarsCombB8] at p0 p1 p2 p3 p4 p5 p6 p7 c1 c2 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q9c] Combination data of `catEarsCtQuarkLeftFG`** (input `hco` of
[R.15a.3.E.h2q8], lines `0`, `2`, one per ear): every half-edge is `±` the momentum of line `0` or
`2` plus a fixed multiple of `q`, for every routing. -/
theorem comb_catEarsCtQuarkLeftFG (f g : Fin nf)
    (ρ : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (h : Fin 10) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAL h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAL h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBL h := by
  refine ⟨fun j => ?_, ?_⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAL, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAL, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q9d] Combination data of `catEarsCtQuarkLeft'FG`** (input `hco` of
[R.15a.3.E.h2q8], lines `0`, `2`, one per ear): every half-edge is `±` the momentum of line `0` or
`2` plus a fixed multiple of `q`, for every routing. -/
theorem comb_catEarsCtQuarkLeft'FG (f g : Fin nf)
    (ρ : MomentumRouting (catEarsCtQuarkLeft'FG f g))
    (h : Fin 10) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAL h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAL h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBL' h := by
  refine ⟨fun j => ?_, ?_⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAL, catEarsCombBL'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAL, catEarsCombBL'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q9e] Combination data of `catEarsCtQuarkRightFG`** (input `hco` of
[R.15a.3.E.h2q8], lines `0`, `2`, one per ear): every half-edge is `±` the momentum of line `0` or
`2` plus a fixed multiple of `q`, for every routing. -/
theorem comb_catEarsCtQuarkRightFG (f g : Fin nf)
    (ρ : MomentumRouting (catEarsCtQuarkRightFG f g))
    (h : Fin 10) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAR h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAR h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBL h := by
  refine ⟨fun j => ?_, ?_⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAR, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAR, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q9f] Combination data of `catEarsCtQuarkRight'FG`** (input `hco` of
[R.15a.3.E.h2q8], lines `0`, `2`, one per ear): every half-edge is `±` the momentum of line `0` or
`2` plus a fixed multiple of `q`, for every routing. -/
theorem comb_catEarsCtQuarkRight'FG (f g : Fin nf)
    (ρ : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (h : Fin 10) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAR h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAR h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBR' h := by
  refine ⟨fun j => ?_, ?_⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAR, catEarsCombBR'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAR, catEarsCombBR'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q10a] Combination data and cut line of `catEarsCtQuarkLeftCut`** (as
[R.15a.3.E.h2q9]; the only cut line is `5`, on the ear of line `0`). -/
theorem comb_catEarsCtQuarkLeftCut (f g : Fin nf) :
    GE.cutReps (Γ := catEarsCtQuarkLeftCut f g) = [5] ∧
    ∀ (ρ : MomentumRouting (catEarsCtQuarkLeftCut f g)) (h : Fin 10),
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAL h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAL h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBL h := by
  refine ⟨by simp [GE.cutReps, GE.Canon.isCut, List.finRange_succ], fun ρ h => ⟨fun j => ?_, ?_⟩⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAL, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAL, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q10b] Combination data and cut line of `catEarsCtQuarkLeft'Cut`** (as
[R.15a.3.E.h2q9]; the only cut line is `4`, on the ear of line `0`). -/
theorem comb_catEarsCtQuarkLeft'Cut (f g : Fin nf) :
    GE.cutReps (Γ := catEarsCtQuarkLeft'Cut f g) = [4] ∧
    ∀ (ρ : MomentumRouting (catEarsCtQuarkLeft'Cut f g)) (h : Fin 10),
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAL h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAL h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBL' h := by
  refine ⟨by simp [GE.cutReps, GE.Canon.isCut, List.finRange_succ], fun ρ h => ⟨fun j => ?_, ?_⟩⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAL, catEarsCombBL'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAL, catEarsCombBL'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q10c] Combination data and cut line of `catEarsCtQuarkRightCut`** (as
[R.15a.3.E.h2q9]; the only cut line is `8`, on the ear of line `2`). -/
theorem comb_catEarsCtQuarkRightCut (f g : Fin nf) :
    GE.cutReps (Γ := catEarsCtQuarkRightCut f g) = [8] ∧
    ∀ (ρ : MomentumRouting (catEarsCtQuarkRightCut f g)) (h : Fin 10),
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAR h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAR h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBL h := by
  refine ⟨by simp [GE.cutReps, GE.Canon.isCut, List.finRange_succ], fun ρ h => ⟨fun j => ?_, ?_⟩⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAR, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAR, catEarsCombBL] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q10d] Combination data and cut line of `catEarsCtQuarkRight'Cut`** (as
[R.15a.3.E.h2q9]; the only cut line is `9`, on the ear of line `2`). -/
theorem comb_catEarsCtQuarkRight'Cut (f g : Fin nf) :
    GE.cutReps (Γ := catEarsCtQuarkRight'Cut f g) = [9] ∧
    ∀ (ρ : MomentumRouting (catEarsCtQuarkRight'Cut f g)) (h : Fin 10),
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombAR h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 10) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombAR h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 10) i) +
      catEarsCombBR' h := by
  refine ⟨by simp [GE.cutReps, GE.Canon.isCut, List.finRange_succ], fun ρ h => ⟨fun j => ?_, ?_⟩⟩
  ·
    have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have p8 := congrFun (ρ.pair_loop 8) j
    have p9 := congrFun (ρ.pair_loop 9) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    have c3 := congrFun (ρ.cons_loop 3) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombAR, catEarsCombBR'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega
  ·
    have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have p8 := ρ.pair_q 8
    have p9 := ρ.pair_q 9
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    have c3 := ρ.cons_q 3
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombAR, catEarsCombBR'] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2q11a] Routing independence of the [GE.E29] integral of
`catEarsCtCurrentLeftFG`** ([R.15a.3.E.h2q8] with [R.15a.3.E.h2q9], [R.15a.3.E.h2o18]), given the
pre-integrand agreement at equal line momenta [R.15a.3.E.h2q12m]. -/
theorem integral_termEvalDAt_catEarsCtCurrentLeftFG_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtCurrentLeftFG f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsCtFG f g).1
    (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 8)
    (fun i => by fin_cases i <;> rfl)
    catEarsCombA8
    catEarsCombB8
    (comb_catEarsCtCurrentLeftFG f g) η ε
    fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp)

/-- **[R.15a.3.E.h2q11b] Routing independence of the [GE.E29] integral of
`catEarsCtCurrentRightFG`** ([R.15a.3.E.h2q8] with [R.15a.3.E.h2q9], [R.15a.3.E.h2o18]), given the
pre-integrand agreement at equal line momenta [R.15a.3.E.h2q12m]. -/
theorem integral_termEvalDAt_catEarsCtCurrentRightFG_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtCurrentRightFG f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsCtFG f g).2.1
    (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 8)
    (fun i => by fin_cases i <;> rfl)
    catEarsCombA8
    catEarsCombB8
    (comb_catEarsCtCurrentRightFG f g) η ε
    fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp)

/-- **[R.15a.3.E.h2q11c] Routing independence of the [GE.E29] integral of
`catEarsCtQuarkLeftFG`** ([R.15a.3.E.h2q8] with [R.15a.3.E.h2q9], [R.15a.3.E.h2o18]), given the
pre-integrand agreement at equal line momenta [R.15a.3.E.h2q12m]. -/
theorem integral_termEvalDAt_catEarsCtQuarkLeftFG_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkLeftFG f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsCtFG f g).2.2.1
    (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 10)
    (fun i => by fin_cases i <;> rfl)
    catEarsCombAL
    catEarsCombBL
    (comb_catEarsCtQuarkLeftFG f g) η ε
    fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp)

/-- **[R.15a.3.E.h2q11d] Routing independence of the [GE.E29] integral of
`catEarsCtQuarkLeft'FG`** ([R.15a.3.E.h2q8] with [R.15a.3.E.h2q9], [R.15a.3.E.h2o18]), given the
pre-integrand agreement at equal line momenta [R.15a.3.E.h2q12m]. -/
theorem integral_termEvalDAt_catEarsCtQuarkLeft'FG_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkLeft'FG f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsCtFG f g).2.2.2.1
    (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 10)
    (fun i => by fin_cases i <;> rfl)
    catEarsCombAL
    catEarsCombBL'
    (comb_catEarsCtQuarkLeft'FG f g) η ε
    fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp)

/-- **[R.15a.3.E.h2q11e] Routing independence of the [GE.E29] integral of
`catEarsCtQuarkRightFG`** ([R.15a.3.E.h2q8] with [R.15a.3.E.h2q9], [R.15a.3.E.h2o18]), given the
pre-integrand agreement at equal line momenta [R.15a.3.E.h2q12m]. -/
theorem integral_termEvalDAt_catEarsCtQuarkRightFG_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkRightFG f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsCtFG f g).2.2.2.2.1
    (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 10)
    (fun i => by fin_cases i <;> rfl)
    catEarsCombAR
    catEarsCombBL
    (comb_catEarsCtQuarkRightFG f g) η ε
    fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp)

/-- **[R.15a.3.E.h2q11f] Routing independence of the [GE.E29] integral of
`catEarsCtQuarkRight'FG`** ([R.15a.3.E.h2q8] with [R.15a.3.E.h2q9], [R.15a.3.E.h2o18]), given the
pre-integrand agreement at equal line momenta [R.15a.3.E.h2q12m]. -/
theorem integral_termEvalDAt_catEarsCtQuarkRight'FG_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkRight'FG f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_noCut_of_comb_two k R R' (cutReps_catEarsCtFG f g).2.2.2.2.2
    (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 10)
    (fun i => by fin_cases i <;> rfl)
    catEarsCombAR
    catEarsCombBR'
    (comb_catEarsCtQuarkRight'FG f g) η ε
    fun L L' hL => preIntegrandD_base_route k R R' L L' 0 true η _ hL (fun v => by fin_cases v <;> simp)

end DISFact
