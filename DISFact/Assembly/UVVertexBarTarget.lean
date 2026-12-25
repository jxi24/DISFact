import DISFact.Assembly.UVVertexAntiLeft

/-!
# [R.15a.3.p2] The target `γ⁰ T† γ⁰` for the Right vertex graphs (B62 V9.5, second lemma, target part)

The Right graph with `T` is the complex conjugate of the Left graph of the same flow with `T' = γ⁰ T† γ⁰`
(leg momenta, colours and flavours exchanged). Here: `T'` as a target, and the Born level: the residue with `T'` is the
conjugate of the residue with `T`, both flows.
-/

namespace DISFact.CtGraphs

open Chain DISFact.GE MeasureTheory Filter Matrix
open scoped Topology ComplexConjugate
open DiracModel4Bar

variable {nf : ℕ}

/-- **[R.15a.3.p2.v160]** `M ↦ γ⁰ M† γ⁰`. -/
noncomputable def barM (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := γ0 * M.conjTranspose * γ0

/-- **[R.15a.3.p2.v160f]** The diagonal of `γ⁰`. -/
def γ0sign : Fin 4 → ℂ := ![1, 1, -1, -1]

/-- **[R.15a.3.p2.v160f]** `γ⁰` is diagonal, with real entries. -/
theorem γ0_apply (i j : Fin 4) : γ0 i j = if i = j then γ0sign i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [γ0, γ0sign, DiracModel4.γ, DiracModel4.slashM, Pi.single_apply]

/-- **[R.15a.3.p2.v160f]** The signs are real. -/
theorem γ0sign_conj (i : Fin 4) : conj (γ0sign i) = γ0sign i := by
  fin_cases i <;> simp [γ0sign]

/-- **[R.15a.3.p2.v160f]** Entries of [R.15a.3.p2.v160]. -/
theorem barM_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    barM M i j = γ0sign i * conj (M j i) * γ0sign j := by
  simp [barM, Matrix.mul_apply, γ0_apply]

/-- **[R.15a.3.p2.v160a]** Conjugate-linearity of [R.15a.3.p2.v160]. -/
theorem barM_add_smul (c c' : ℂ) (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    barM (c • M + c' • N) = conj c • barM M + conj c' • barM N := by
  simp [barM, Matrix.mul_add, Matrix.add_mul]

/-- **[R.15a.3.p2.v160a]** Scalars are conjugated. -/
theorem barM_smul (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : barM (c • M) = conj c • barM M := by
  simp [barM]

/-- **[R.15a.3.p2.v160b]** A slashed real vector is fixed. -/
theorem barM_slash (v : LC) : barM (DiracModel4.γ (cvec v)) = DiracModel4.γ (cvec v) := by
  have h : star (cvec v) = cvec v := by funext μ; fin_cases μ <;> simp [cvec, DiracModel4.η]
  rw [barM, bar_slash, h]

/-- **[R.15a.3.p2.v160c]** `P̸ v̸ P̸` is fixed. -/
theorem barM_three (P v : LC) :
    barM (DiracModel4.γ (cvec P) * DiracModel4.γ (cvec v) * DiracModel4.γ (cvec P)) =
      DiracModel4.γ (cvec P) * DiracModel4.γ (cvec v) * DiracModel4.γ (cvec P) := by
  have h := barM_slash P
  have h' := barM_slash v
  unfold barM at *
  rw [bar_mul, bar_mul, h, h', mul_assoc]

/-- **[R.15a.3.p2.v160d]** The photon split at `d̄` is the conjugate: `P`, `q`, `Q` are real. -/
theorem photonSplit_conj (d : ℂ) (P q : LC) (Q : ℝ) (i : StructFn) :
    photonSplit (conj d) P q Q i = (conj (photonSplit d P q Q i).1, conj (photonSplit d P q Q i).2) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  cases i <;> simp [photonSplit, h2]

/-- **[R.15a.3.p2.v160e]** The projected Born matrix is fixed, with `d ↦ d̄`. -/
theorem barM_handbagMat (k : Kin nf) (d : ℂ) (v : LC) : barM (handbagMat k d v) = handbagMat k (conj d) v := by
  simp only [handbagMat, photonChainMat, barM_add_smul, barM_smul, barM_slash, barM_three, photonSplit_conj, map_neg,
    map_sub, Complex.conj_ofNat]

/-- **[R.15a.3.p2.v161]** `γ⁰ Φ† γ⁰`, entrywise. -/
noncomputable def barBlob (Φ : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  ∑ a, ∑ b, γ0 i a * conj (Φ b a) * γ0 b j

/-- **[R.15a.3.p2.v161]** Entries. -/
theorem barBlob_apply (Φ : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    barBlob Φ i j = γ0sign i * conj (Φ j i) * γ0sign j := by
  simp [barBlob, γ0_apply]

/-- **[R.15a.3.p2.v161a]** Contraction of [R.15a.3.p2.v161] with a matrix, both index orders (quark, antiquark flow). -/
theorem sum_barBlob (Φ : Fin 4 → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ i, ∑ j, barBlob Φ i j * M j i = conj (∑ a, ∑ b, Φ a b * barM M b a) ∧
      ∑ i, ∑ j, barBlob Φ i j * M i j = conj (∑ a, ∑ b, Φ a b * barM M a b) := by
  simp only [map_sum, map_mul, barBlob_apply, barM_apply, γ0sign_conj, Complex.conj_conj]
  constructor <;> rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **[R.15a.3.p2.v162]** The amplitude `γ⁰ T† γ⁰` on the two leg lists of the handbags; `0` on every other list. -/
noncomputable def barAmp (A : TargetLegAmplitude nf) : TargetLegAmplitude nf
  | [(.quark g, true), (.antiquark g', false)], ks, spins, colors =>
      barBlob (fun a b => A [(.quark g', true), (.antiquark g, false)] ![ks 1, ks 0]
        (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons (colors 1) (Fin.cons (colors 0) finZeroElim))) (spins 0) (spins 1)
  | [(.antiquark g, true), (.quark g', false)], ks, spins, colors =>
      barBlob (fun a b => A [(.antiquark g', true), (.quark g, false)] ![ks 1, ks 0]
        (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons (colors 1) (Fin.cons (colors 0) finZeroElim))) (spins 0) (spins 1)
  | _, _, _, _ => 0

/-- **[R.15a.3.p2.v162a]** The exchange law of [R.15a.3.p2.v162]: no two legs of either list are identical. -/
theorem barAmp_exchange (A : TargetLegAmplitude nf) : (barAmp A).ExchangeLaw FieldKind.exchangeSign := by
  intro legs s ks spins colors
  by_cases h : (∃ g g', legs = [(.quark g, true), (.antiquark g', false)]) ∨
      ∃ g g', legs = [(.antiquark g, true), (.quark g', false)]
  · obtain ⟨g, g', rfl⟩ | ⟨g, g', rfl⟩ := h <;>
    · exfalso
      obtain ⟨i, j, hd, hi⟩ := s
      revert hd hi
      fin_cases i <;> fin_cases j <;> simp
  · have h0 : ∀ ks spins colors, barAmp A legs ks spins colors = 0 := by
      intro ks spins colors
      unfold barAmp
      split
      · exact absurd (Or.inl ⟨_, _, rfl⟩) h
      · exact absurd (Or.inr ⟨_, _, rfl⟩) h
      · rfl
    rw [h0, h0, mul_zero]

/-- **[R.15a.3.p2.v162b]** The target `T' = γ⁰ T† γ⁰` (same `P⁺`, `m`). -/
noncomputable def barTarget (T : TargetSubgraph nf) : TargetSubgraph nf :=
  { T with amp := barAmp T.amp, amp_exchange := barAmp_exchange T.amp }

/-- **[R.15a.3.p2.v163]** Handbag sums with `γ⁰ T† γ⁰`: the conjugate of those with `T`, leg momenta exchanged. -/
theorem sum_handbagAmp_bar (k : Kin nf) (f : Fin nf) (m0 m1 : LC) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp { k with T := barTarget k.T } f m0 m1 x * M x.2.2 x.2.1 =
        conj (∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m1 m0 x * barM M x.2.2 x.2.1) ∧
      ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp { k with T := barTarget k.T } f m0 m1 x * M x.2.1 x.2.2 =
        conj (∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m1 m0 x * barM M x.2.1 x.2.2) := by
  constructor
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact (sum_barBlob (fun a b => handbagAmp k f m1 m0 (c, a, b)) M).1
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact (sum_barBlob (fun a b => antiHandbagAmp k f m1 m0 (c, a, b)) M).2

/-- **[R.15a.3.p2.v164]** The bare Born integrands with `γ⁰ T† γ⁰`. -/
theorem ctCurrentVal_bar (k : Kin nf) (f : Fin nf) (d : ℂ) (p : LF.Momentum) :
    ctCurrentVal { k with T := barTarget k.T } f d p = conj (ctCurrentVal k f (conj d) p) ∧
      antiCtCurrentVal { k with T := barTarget k.T } f d p = conj (antiCtCurrentVal k f (conj d) p) := by
  have h := sum_handbagAmp_bar k f (legMom k.q p) (legMom k.q p) (((k.charge f : ℂ) ^ 2) • handbagMat k d (LF.onShell p))
  have hc : conj ((k.charge f : ℂ) ^ 2) = (k.charge f : ℂ) ^ 2 := by simp
  rw [barM_smul, barM_handbagMat, hc] at h
  constructor
  · refine (congrArg ((LF.cutFactor p.1 : ℂ) * ·) h.1).trans ?_
    rw [ctCurrentVal, map_mul, Complex.conj_ofReal]
  · refine (congrArg ((LF.cutFactor p.1 : ℂ) * ·) h.2).trans ?_
    rw [antiCtCurrentVal, map_mul, Complex.conj_ofReal]

/-- **[R.15a.3.p2.v164a]** The tree densities with `γ⁰ T† γ⁰`, both flows. -/
theorem flowDensity_bar (a : Bool) (k : Kin nf) (f : Fin nf) (m : LC) :
    flowDensity a (barTarget k.T) f m = conj (flowDensity a k.T f m) := by
  have h := sum_handbagAmp_bar k f m m ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩))
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [barM_smul, barM_slash, hc] at h
  have e := sum_handbagAmp_gammaPlus k f m
  have e' := sum_handbagAmp_gammaPlus { k with T := barTarget k.T } f m
  cases a
  · exact e'.2.symm.trans (h.2.trans (congrArg _ e.2))
  · exact e'.1.symm.trans (h.1.trans (congrArg _ e.1))

/-- **[R.15a.3.p2.v164b]** The trace with `γ⁻/2` and [R.15a.3.p2.v160]. -/
theorem projTr_barM (M : Matrix (Fin 4) (Fin 4) ℂ) : projTr (barM M) = conj (projTr M) := by
  have hN : barM ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) = (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩) := by
    rw [barM_smul, map_div₀, map_one, map_ofNat]
    exact congrArg _ (barM_slash _)
  rw [projTr_eq_trace, projTr_eq_trace]
  generalize (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩) = N at hN ⊢
  calc Matrix.trace (barM M * N) = Matrix.trace (barM M * barM N) := by rw [hN]
    _ = Matrix.trace (γ0 * (M.conjTranspose * (γ0 * γ0) * N.conjTranspose * γ0)) := by simp only [barM, mul_assoc]
    _ = Matrix.trace (M.conjTranspose * N.conjTranspose * (γ0 * γ0)) := by
        rw [Matrix.trace_mul_comm]; simp only [γ0_mul_self, mul_one, mul_assoc]
    _ = Matrix.trace (M * N).conjTranspose := by
        rw [γ0_mul_self, mul_one, Matrix.trace_mul_comm, Matrix.conjTranspose_mul]
    _ = _ := Matrix.trace_conjTranspose _

/-- **[R.15a.3.p2.v164c]** The projected Born integrand with conjugate densities. -/
theorem bornTargetVal_conj (k : Kin nf) (T' : TargetSubgraph nf) (h1 : T'.Pplus = k.T.Pplus) (h2 : T'.m = k.T.m)
    (f : Fin nf) {ρ ρ' : LC → ℂ} (hρ : ∀ m, ρ' m = conj (ρ m)) (d : ℂ) (p : LF.Momentum) :
    bornTargetVal { k with T := T' } f ρ' d p = conj (bornTargetVal k f ρ (conj d) p) := by
  have q1 : Kin.q { k with T := T' } = k.q := by simp only [Kin.q, h1, h2]
  have q2 : (factorKin { k with T := T' }).q = (factorKin k).q := by simp only [Kin.q, h1, h2]
  have q3 : (factorKin { k with T := T' }).projectorP = (factorKin k).projectorP := by
    simp only [Kin.projectorP, TargetSubgraph.P, h1, h2]
  have hM : handbagMat (factorKin { k with T := T' }) d ⟨0, (factorKin k).q.minus, 0⟩ =
      barM (handbagMat (factorKin k) (conj d) ⟨0, (factorKin k).q.minus, 0⟩) := by
    rw [barM_handbagMat, Complex.conj_conj]
    simp only [handbagMat, q2, q3]
  have hc : ((k.charge f : ℂ) ^ 2) = conj ((k.charge f : ℂ) ^ 2) := by simp
  have key : projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin { k with T := T' }) d ⟨0, (factorKin k).q.minus, 0⟩) =
      conj (projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) (conj d) ⟨0, (factorKin k).q.minus, 0⟩)) := by
    rw [← projTr_barM, barM_smul, ← hc, hM]
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  simp only [bornTargetVal, q1, q2, key, hρ, map_mul, Complex.conj_ofReal, map_div₀, map_one, h4, map_natCast]

end DISFact.CtGraphs

namespace DISFact.CtGraphs

open Chain DISFact.GE MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v165] The Born-level identity of the Right side:** for both flows the subtracted Born value with
`γ⁰ T† γ⁰` is the conjugate of the one with `T` at `ε̄`. -/
theorem bornSub1_bar (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) (ε : ℂ) :
    bornSub1 ct (barTarget T) a f i x Q μr ε = conj (bornSub1 ct T a f i x Q μr (conj ε)) := by
  have hd : conj (4 - 2 * ε) = 4 - 2 * conj ε := by
    rw [map_sub, map_mul, map_ofNat, map_ofNat]
  have hh : conj handbagConst = handbagConst := by
    simp only [handbagConst, map_mul, map_inv₀, map_pow, map_div₀, map_one, Complex.conj_ofReal, map_natCast, map_ofNat]
  have hp : conj (((2 * Real.pi : ℂ) ^ 4)⁻¹) = ((2 * Real.pi : ℂ) ^ 4)⁻¹ := by
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_ofReal, map_ofNat]
  have hρ := fun a => flowDensity_bar a (disKin th ct T i x Q μr) f
  have hB := fun (ρ ρ' : LC → ℂ) (h : ∀ m, ρ' m = conj (ρ m)) p =>
    bornTargetVal_conj (disKin th ct T i x Q μr) (barTarget T) rfl rfl f h (4 - 2 * ε) p
  have hV := ctCurrentVal_bar (disKin th ct T i x Q μr) f (4 - 2 * ε)
  rw [hd] at hV
  rw [hd] at hB
  cases a
  · have h := evalD_antiHandbagB_eq radialDimReg ct (barTarget T) f i x Q μr ε
    have h' := evalD_antiHandbagB_eq radialDimReg ct T f i x Q μr (conj ε)
    simp only [bornSub1]
    rw [h.1, h.2, h'.1, h'.2, map_sub, map_mul, map_mul, hh, hp, ← integral_conj, ← integral_conj]
    exact congrArg₂ (· - ·) (congrArg _ (integral_congr_ae (ae_of_all _ fun p => (hV p).2)))
      (congrArg _ (integral_congr_ae (ae_of_all _ fun p => hB _ _ (hρ false) p)))
  · have h := evalD_handbag_eq radialDimReg ct (barTarget T) f i x Q μr ε
    have h' := evalD_handbag_eq radialDimReg ct T f i x Q μr (conj ε)
    simp only [bornSub1]
    rw [h.1, h.2, h'.1, h'.2, map_sub, map_mul, map_mul, hh, hp, ← integral_conj, ← integral_conj]
    exact congrArg₂ (· - ·) (congrArg _ (integral_congr_ae (ae_of_all _ fun p => (hV p).1)))
      (congrArg _ (integral_congr_ae (ae_of_all _ fun p => hB _ _ (hρ true) p)))

/-- **[R.15a.3.p2.v165a]** The residue [R.15a.3.p2.v184] of `T` is the conjugate of the one of `γ⁰ T† γ⁰`. -/
theorem vtxResidue_bar (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) : conj (vtxResidue ct (barTarget T) a f i x Q μr) = vtxResidue ct T a f i x Q μr := by
  rw [vtxResidue, vtxResidue, bornSub1_bar, map_zero, map_mul, Complex.conj_conj]
  refine congrArg (· * _) ?_
  simp only [FR.CF, map_mul, map_inv₀, map_div₀, Complex.conj_ofReal, map_natCast, map_ratCast]

/-- **[R.15a.3.p2.v166b]** Lebesgue measure of the outer variables is invariant under `z ↦ −z`. -/
theorem isNegInvariant_outer {ι : Type*} [Fintype ι] : (volume : Measure (ι → LF.Momentum)).IsNegInvariant := by
  haveI : (volume : Measure LF.Momentum).IsNegInvariant :=
    ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))).map_eq⟩
  exact ⟨(volume_preserving_pi fun _ : ι => Measure.measurePreserving_neg (volume : Measure LF.Momentum)).map_eq⟩

/-- **[R.15a.3.p2.v166] The outer step of the conjugation:** if at almost every outer point the `l⁻` integrand `F` is the
conjugate of `G` at the reflected loop momenta, its integral is `c̄ · conj B(−z)`. -/
theorem ae_integral_conj_reflect {ι : Type*} [Fintype ι] {F G : (ι → LF.Momentum) → ℝ → ℂ} {c : ℂ}
    {B : (ι → LF.Momentum) → ℂ} (hG : ∀ᵐ z, ∫ l, G z l = c * B z)
    (h : ∀ᵐ z, ∀ᵐ l, F z l = conj (G (-z) (-l))) : ∀ᵐ z, ∫ l, F z l = conj c * conj (B (-z)) := by
  haveI := isNegInvariant_outer (ι := ι)
  have hn := (Measure.measurePreserving_neg (volume : Measure (ι → LF.Momentum))).quasiMeasurePreserving.ae hG
  filter_upwards [hn, h] with z hz hF
  rw [integral_congr_ae hF, integral_conj, integral_neg_eq_self (fun l => G (-z) l), hz, map_mul]

/-- **[R.15a.3.p2.v166a]** The outer integral of the reflected conjugate tree. -/
theorem integral_conj_reflect {ι : Type*} [Fintype ι] (B : (ι → LF.Momentum) → ℂ) :
    ∫ z, conj (B (-z)) = conj (∫ z, B z) := by
  haveI := isNegInvariant_outer (ι := ι)
  rw [integral_conj, integral_neg_eq_self]

/-- **[R.15a.3.p2.v167] The loop input under conjugation:** if at almost every outer point the UV coefficients of the four
terms are the conjugates of functions `G j` at the reflected momenta, and the `G j` have the integrals of
[R.15a.3.p2.v171] with `c`, `B`, `B₀`, then the terms have the loop input with `c̄`, `conj B(−z)`, `conj B₀(−z)`, and
`c (∫B − ∫B₀)` is conjugated. -/
theorem loopInput_of_conj {Γ : CutGraph th.nf} {t : Fin 4 → Term Γ} {u : Fin Γ.g.loops} {c w : ℂ}
    {B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ} (G : Fin 4 → ({k // k ≠ u} → LF.Momentum) → ℝ → ℂ)
    (h0 : ∀ᵐ z, ∫ l, G 0 z l = c * B z) (h1 : ∀ j : Fin 4, j ≠ 0 → ∀ᵐ z, ∫ l, G j z l = vtxCoeff j * c * B₀ z)
    (hF : ∀ j, ∀ᵐ z, ∀ᵐ l : ℝ, uvLogCoeff (uvBarInput (t j) u (withHard u z l 0) 0) = conj (G j (-z) (-l)))
    (hw : c * ((∫ z, B z) - ∫ z, B₀ z) = w) :
    LoopInput t u (conj c) (fun z => conj (B (-z))) (fun z => conj (B₀ (-z))) ∧
      conj c * ((∫ z, conj (B (-z))) - ∫ z, conj (B₀ (-z))) = conj w := by
  have hv : ∀ j, conj (vtxCoeff j) = vtxCoeff j := fun j => by
    fin_cases j <;> simp only [vtxCoeff, map_one, map_neg, map_ofNat, map_zero]
  refine ⟨⟨ae_integral_conj_reflect h0 (hF 0), fun j hj => ?_⟩, ?_⟩
  · filter_upwards [ae_integral_conj_reflect (h1 j hj) (hF j)] with z hz
    rw [hz, map_mul, hv]
  · rw [integral_conj_reflect, integral_conj_reflect, ← map_sub, ← map_mul, hw]

end DISFact.CtGraphs
