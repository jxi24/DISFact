import DISFact.Assembly.UVVertexRightMirror

/-!
# [R.15a.3.p2] Conjugation of the matrices and scalars of the crossed line (B62 V9.5, step r3, algebra)

`M ↦ γ⁰ M† γ⁰` on the matrices [R.15a.3.p2.v94c], [R.15a.3.p2.v94d] and on the scalar [R.15a.3.p3.h5zz17], in plain variables.
-/

namespace DISFact

open Chain DISFact.GE CtGraphs DiracModel4 Matrix
open scoped ComplexConjugate

/-- **[R.15a.3.p2.v216]** `M ↦ γ⁰ M† γ⁰` is an involution and reverses products. -/
theorem barM_mul (M N : Matrix (Fin 4) (Fin 4) ℂ) : barM (barM M) = M ∧ barM (M * N) = barM N * barM M := by
  have h0 := DiracModel4Bar.γ0_mul_self
  have h1 : (DiracModel4Bar.γ0).conjTranspose = DiracModel4Bar.γ0 := by
    ext i j
    rw [Matrix.conjTranspose_apply, γ0_apply, γ0_apply]
    by_cases h : i = j
    · subst h; simpa using γ0sign_conj i
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
  constructor
  · simp only [barM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1]
    calc _ = (DiracModel4Bar.γ0 * DiracModel4Bar.γ0) * M * (DiracModel4Bar.γ0 * DiracModel4Bar.γ0) := by noncomm_ring
      _ = M := by rw [h0, one_mul, mul_one]
  · simp only [barM, Matrix.conjTranspose_mul]
    calc _ = DiracModel4Bar.γ0 * N.conjTranspose * 1 * M.conjTranspose * DiracModel4Bar.γ0 := by noncomm_ring
      _ = _ := by rw [← h0]; noncomm_ring

/-- **[R.15a.3.p2.v216a]** Additivity. -/
theorem barM_add (M N : Matrix (Fin 4) (Fin 4) ℂ) : barM (M + N) = barM M + barM N ∧ barM (M - N) = barM M - barM N := by
  constructor <;> simp [barM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- **[R.15a.3.p2.v216b]** On real vectors the conjugate of [R.15a.3.p2.v94c], [R.15a.3.p2.v94d] at `d̄` is the reversed word at `d`. -/
theorem barM_crossMat (d : ℂ) (s : ℝ) (P c b a : LC) :
    barM (crossMat (conj d) s (cvec c) (cvec b) (cvec a)) = cjM (crossMat d s (cvec c) (cvec b) (cvec a)) ∧
      barM (crossMatP (conj d) s (cvec P) (cvec c) (cvec b) (cvec a)) = cjM (crossMatP d s (cvec P) (cvec c) (cvec b) (cvec a)) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  have h8 : conj (8 : ℂ) = 8 := map_ofNat _ 8
  constructor
  · simp only [crossMat, (barM_add _ _).1, (barM_add _ _).2, barM_smul, (barM_mul _ _).2, barM_slash, map_sub, map_mul, map_add,
      map_smul, cjM_three, cjM_slash, Complex.conj_conj, h2, h4, h8, Complex.conj_ofReal, ← mul_assoc]
  · simp only [crossMatP, mul_add, mul_sub, mul_smul_comm, (barM_add _ _).1, (barM_add _ _).2, barM_smul, (barM_mul _ _).2,
      barM_slash, map_sub, map_mul, map_add, map_smul, Complex.conj_conj, h2, Complex.conj_ofReal, ← mul_assoc, cjM_five, cjM_three]

/-- **[R.15a.3.p2.v216c]** The Feynman denominators right of the cut are the conjugates of those left of it. -/
theorem feynmanDenom_conj (p : ℂ) (hp : conj p = p) (η : ℝ) :
    conj (Model.SM.feynmanDenom true p η) = Model.SM.feynmanDenom false p η := by
  simp [Model.SM.feynmanDenom, Chain.i0Sign, hp]

/-- **[R.15a.3.p2.v216d]** The squared momenta [GE.E21c] are real. -/
theorem sqD_conj {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) : conj (sqD t H h) = sqD t H h := by
  simp [sqD, ltCoeff]

/-- **[R.15a.3.p2.v216e]** Traces against the fixed matrix `γ⁻/2`. -/
theorem trace_barM (M : Matrix (Fin 4) (Fin 4) ℂ) (v : LC) :
    Matrix.trace (barM M * ((1 / 2 : ℂ) • γ (cvec v))) = conj (Matrix.trace (M * ((1 / 2 : ℂ) • γ (cvec v)))) := by
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have hv : barM (γ (cvec v)) = γ (cvec v) := barM_slash v
  have ht : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, Matrix.trace (barM X) = conj (Matrix.trace X) := fun X => by
    rw [barM, Matrix.trace_mul_comm, ← mul_assoc, DiracModel4Bar.γ0_mul_self, one_mul]
    exact Matrix.trace_conjTranspose X
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, map_mul, hc, ← ht,
    (barM_mul _ _).2, hv, Matrix.trace_mul_comm]

/-- **[R.15a.3.p2.v217] The numerators**, `K` conjugate: the reversed word at `d` is the image of the word at `d̄`. -/
theorem barM_num (d α β K : ℂ) (s : ℝ) (P c b a : LC) :
    barM (conj K • ((-conj α) • crossMat (conj d) s (cvec c) (cvec b) (cvec a) +
        conj β • crossMatP (conj d) s (cvec P) (cvec c) (cvec b) (cvec a))) =
      (-α) • (K • cjM (crossMat d s (cvec c) (cvec b) (cvec a))) + β • (K • cjM (crossMatP d s (cvec P) (cvec c) (cvec b) (cvec a))) := by
  obtain ⟨h1, h2⟩ := barM_crossMat d s P c b a
  rw [barM_smul, (barM_add _ _).1, barM_smul, barM_smul, h1, h2, map_neg]
  simp only [Complex.conj_conj, smul_add]
  rw [smul_comm K (-α), smul_comm K β]

/-- **[R.15a.3.p2.v217]** The same for the forward word (antiquark flow). -/
theorem barM_cjM_num (d α β K : ℂ) (s : ℝ) (P c b a : LC) :
    barM (cjM (conj K • ((-conj α) • crossMat (conj d) s (cvec c) (cvec b) (cvec a) +
        conj β • crossMatP (conj d) s (cvec P) (cvec c) (cvec b) (cvec a)))) =
      (-α) • (K • crossMat d s (cvec c) (cvec b) (cvec a)) + β • (K • crossMatP d s (cvec P) (cvec c) (cvec b) (cvec a)) := by
  have h := barM_crossMat (conj d) s P c b a
  rw [Complex.conj_conj] at h
  rw [map_smul, map_add, map_smul, map_smul, ← h.1, ← h.2, barM_smul, (barM_add _ _).1, barM_smul, barM_smul, (barM_mul _ 1).1,
    (barM_mul _ 1).1, map_neg]
  simp only [Complex.conj_conj, smul_add]
  rw [smul_comm K (-α), smul_comm K β]

/-- **[R.15a.3.p2.v218]** The scalar [R.15a.3.p3.h5zz17] as a function of its data: `x`, `y` the momenta of the propagator and of the cut
line, `D`, `D'` the two denominators, `n` the outer `n·p`. -/
noncomputable def s1Fun (d c e α β D D' n : ℂ) (P x y k : Fin 4 → ℂ) : ℂ :=
  let C : ℂ := Complex.I * e * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I / D * (Complex.I * e)))
  c * ((-α) * Matrix.trace ((C • ((2 : ℂ) • (γ x * γ y * γ k) - (2 : ℂ) • (γ k * γ y * γ x) + (2 - d) • (γ y * γ k * γ x))) *
        ((1 / 2 : ℂ) • γ (cvec ⟨1, 0, 0⟩))) +
      β * Matrix.trace ((C • (γ P * γ y * γ k * γ x * γ P)) * ((1 / 2 : ℂ) • γ (cvec ⟨1, 0, 0⟩)))) *
    (Complex.I / D' * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * n)

/-- **[R.15a.3.p2.v218a]** A slashed three- or five-word and its reversal have the same trace against a slashed vector. -/
theorem trace_rev_words (z : ℂ) (a b c P v : Fin 4 → ℂ) :
    Matrix.trace ((γ a * γ b * γ c) * (z • γ v)) = Matrix.trace ((γ c * γ b * γ a) * (z • γ v)) ∧
      Matrix.trace ((γ P * γ a * γ b * γ c * γ P) * (z • γ v)) = Matrix.trace ((γ P * γ c * γ b * γ a * γ P) * (z • γ v)) := by
  constructor <;> rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  · rw [← cjM_three a b c, trace_cjM_mul_slash]
  · rw [← cjM_five P a b c P, trace_cjM_mul_slash]

/-- **[R.15a.3.p2.v218b]** The scalar does not see the order of the hard word: `x ↔ y`. -/
theorem s1Fun_swap (d c e α β D D' n : ℂ) (P x y k : Fin 4 → ℂ) :
    s1Fun d c e α β D D' n P y x k = s1Fun d c e α β D D' n P x y k := by
  unfold s1Fun
  dsimp only
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub]
  rw [(trace_rev_words _ k x y P _).1, (trace_rev_words _ k y x P _).1, (trace_rev_words _ x k y P _).1, (trace_rev_words _ x k y P _).2,
    sub_self, sub_self]

/-- **[R.15a.3.p2.v218c]** The conjugate of the scalar: all data conjugate, real momenta; `c` and `k` change sign together. -/
theorem s1Fun_conj (d c e α β D D' n : ℂ) (P x y k : LC) (he : conj e = e) (hn : conj n = n) :
    conj (s1Fun (conj d) (-conj c) e (conj α) (conj β) (conj D) (conj D') n (cvec P) (cvec x) (cvec y) (cvec (lcNeg k))) =
      s1Fun d c e α β D D' n (cvec P) (cvec x) (cvec y) (cvec k) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have hneg : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, barM (-M) = -barM M := fun M => by simp [barM]
  have gneg : ∀ v : Fin 4 → ℂ, γ (-v) = -γ v := fun v => map_neg _ v
  have hC : conj (Complex.I * e * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I / conj D * (Complex.I * e)))) =
      Complex.I * e * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I / D * (Complex.I * e))) := by
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_conj, he, Complex.conj_ofReal]
    ring
  unfold s1Fun
  dsimp only
  generalize hK : Complex.I * e * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I / conj D * (Complex.I * e))) = K at hC
  rw [← hC]
  simp only [map_mul, map_add, map_neg, map_div₀, Complex.conj_I, Complex.conj_conj, hn, Complex.conj_ofReal, ← trace_barM, barM_smul,
    (barM_add _ _).1, (barM_add _ _).2, (barM_mul _ _).2, barM_slash, map_sub, h2, cvec_lcNeg_eq, gneg, hneg, ← mul_assoc]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, map_neg, mul_neg,
    neg_mul, Matrix.trace_neg, smul_eq_mul]
  rw [(trace_rev_words _ (cvec k) (cvec y) (cvec x) (cvec P) _).1, (trace_rev_words _ (cvec y) (cvec k) (cvec x) (cvec P) _).1,
    (trace_rev_words _ (cvec y) (cvec k) (cvec x) (cvec P) _).2]
  ring

/-- **[R.15a.3.p2.v218d]** The scalar does not see the direction of the two uncut lines. -/
theorem s1Fun_neg (d c e α β D D' n : ℂ) (P x y k : Fin 4 → ℂ) :
    s1Fun d c e α β D D' (-n) P (-x) y k = s1Fun d c e α β D D' n P x y k := by
  have gneg : ∀ v : Fin 4 → ℂ, γ (-v) = -γ v := fun v => map_neg _ v
  unfold s1Fun
  dsimp only
  simp only [gneg, mul_neg, neg_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, smul_neg, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, smul_eq_mul]
  ring

end DISFact
