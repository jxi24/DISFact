import DISFact.Assembly.UVCatEarsSplitR2Label

/-!
# [R.15a.3.E.h2y13v]–[R.15a.3.E.h2y13z] The several-chain `r = 2` pre-integrand is polynomial in `d`
(B67, N1c-poly step (c))

The N1 terms have a four-quark target, so [GE.E26] is the several-chain form [GE.E26b]
(`preIntegrandMCD`) with the chain matrices [GE.E24q] (`chainMatMD`). By [R.15a.3.E.h2y13o] each
chain matrix is polynomial in `d` off `d = 4` once its words are label-paired; at `d = 4` Lean's
reduction drops the `l_ε²` part (`(0 : ℂ)⁻¹ = 0`), so the polynomial form also holds at `d = 4`
when `l_reg² = 0` ([R.15a.3.E.h2y13w], by continuity of the separable form [R.15a.3.E.h2y13d]).
Products over the chains and sums over the assignments and the photon index keep the polynomial
form, so for `d ≠ 4` or `l_reg² = 0`
`preIntegrandMCD = −a(d) p_M(d) + b(d) p_N(d)` ([R.15a.3.E.h2y13x]) with the projector split
`(a, b)` [GE.E23b] and polynomials `p_M`, `p_N` that do not depend on `d`; at `d = 4 − 2ε` this
is the finite `ε`-split `∑ⱼ splitCoeff t j ε · cⱼ` of [R.15c.1.h109] ([R.15a.3.E.h2y13y]), with
no `(d − 4)⁻¹`. [R.15a.3.E.h2y13z]: the N1 base terms on the skeletons `catEarsVertexLeftFG`,
`catEarsVertexRightFG`.
-/

namespace DISFact.GE

open Polynomial Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y13v]** `f` agrees with a polynomial on `S`. -/
def PolyOn (S : Set ℂ) (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ d ∈ S, f d = p.eval d

namespace PolyOn

variable {S : Set ℂ}

/-- **[R.15a.3.E.h2y13v]** -/
theorem const (c : ℂ) : PolyOn S fun _ => c := ⟨C c, fun _ _ => by simp⟩

/-- **[R.15a.3.E.h2y13v]** -/
theorem mul {f g : ℂ → ℂ} (hf : PolyOn S f) (hg : PolyOn S g) :
    PolyOn S fun d => f d * g d := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun d hd => by simp only [eval_mul, hp d hd, hq d hd]⟩

/-- **[R.15a.3.E.h2y13v]** -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i, PolyOn S (f i)) :
    PolyOn S fun d => ∑ i ∈ s, f i d := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun d hd => by
    simp only [eval_finsetSum]; exact Finset.sum_congr rfl fun i _ => hp i d hd⟩

/-- **[R.15a.3.E.h2y13v]** -/
theorem list_prod {ι : Type*} (l : List ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ l, PolyOn S (f i)) :
    PolyOn S fun d => (l.map fun i => f i d).prod := by
  induction l with
  | nil => exact ⟨1, fun d _ => by simp⟩
  | cons a l ih =>
    obtain ⟨p, hp⟩ := hf a (by simp)
    obtain ⟨q, hq⟩ := ih fun i hi => hf i (by simp [hi])
    exact ⟨p * q, fun d hd => by
      simp only [List.map_cons, List.prod_cons, eval_mul, hp d hd, hq d hd]⟩

end PolyOn

/-- **[R.15a.3.E.h2y13v]** An entry of a matrix polynomial in `d` on `S` is polynomial on `S`. -/
theorem polyOn_entry {S : Set ℂ} {N : ℕ} {A : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : ∀ d ∈ S, M d = ∑ k ∈ Finset.range (N + 1), d ^ k • A k) (i j : Fin 4) :
    PolyOn S fun d => M d i j :=
  ⟨∑ k ∈ Finset.range (N + 1), C (A k i j) * X ^ k, fun d hd => by
    simp only [hM d hd, eval_finsetSum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [eval_mul, eval_C, eval_pow, eval_X, Matrix.smul_apply, smul_eq_mul, mul_comm]⟩

/-- **[R.15a.3.E.h2y13v]** The chain entry [GE.E24r] of a matrix polynomial in `d` on `S`. -/
theorem polyOn_chainEntryD {S : Set ℂ} {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : ∃ (N : ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℂ),
      ∀ d ∈ S, M d = ∑ k ∈ Finset.range (N + 1), d ^ k • A k)
    (σ : Assign Γ) (hs : List (Fin Γ.g.nH)) : PolyOn S fun d => chainEntryD (M d) σ hs := by
  obtain ⟨N, A, hM⟩ := hM
  unfold chainEntryD
  rcases hs.head? with _ | h0
  · exact PolyOn.const 0
  rcases hs.getLast? with _ | hk
  · exact PolyOn.const 0
  exact polyOn_entry hM _ _

/-- **[R.15a.3.E.h2y13w] The `r = 2` flat-line reduction, polynomial off `d = 4` or at
`l_reg² = 0`:** [R.15a.3.E.h2y13o] with the two parts merged; at `d = 4` and `l_reg² = 0` both
sides are continuous in `d` (the separable form [R.15a.3.E.h2y13d]) and agree off `d = 4`. -/
theorem flatMatD_eq_poly_r2_lsq (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ)))
    (hlab : ∀ s ∈ ts, s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) :
    ∃ (N : ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, (d ≠ 4 ∨ H.lsq = 0) →
      flatMatD H d ts = ∑ k ∈ Finset.range (N + 1), d ^ k • A k := by
  obtain ⟨N, A, hA⟩ := flatMatD_eq_poly_r2_of_paired H hx ts hlab
  refine ⟨N, fun k => A false k + (H.lsq : ℂ) • A true k, fun d hd => ?_⟩
  have key : ∀ d : ℂ, d ≠ 4 → flatMatD H d ts =
      ∑ k ∈ Finset.range (N + 1), d ^ k • (A false k + (H.lsq : ℂ) • A true k) := by
    intro d hd
    rw [hA d hd, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_comm]
  rcases hd with hd | hl
  · exact key d hd
  obtain ⟨W₀, W₁, -, hs⟩ := flatMatD_eq_sep_r2 H hx ts
  have hc : Continuous fun d : ℂ => flatMatD H d ts := by
    refine Continuous.congr (f := fun d : ℂ => (W₀.map fun s => s.1.eval d •
      (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum) ?_ fun d => ?_
    · exact continuous_list_sum _ fun s _ => s.1.continuous.smul continuous_const
    · rw [hs d, hl]; simp
  have hc' : Continuous fun d : ℂ =>
      ∑ k ∈ Finset.range (N + 1), d ^ k • (A false k + (H.lsq : ℂ) • A true k) :=
    continuous_finsetSum _ fun k _ => (continuous_pow k).smul continuous_const
  exact congrFun (hc.ext_on (dense_compl_singleton 4) hc' fun d hd => key d hd) d

/-- **[R.15a.3.E.h2y13w]** [R.15a.3.E.h2y13o] for `chainMatMD`, off `d = 4` or at `l_reg² = 0`. -/
theorem chainMatMD_eq_poly_r2_lsq (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (hlab : ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
        (mdLine t H η pm hs μT ρ),
      s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) :
    ∃ (N : ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, (d ≠ 4 ∨ H.lsq = 0) →
      chainMatMD t H η d pm hs μT ρ = ∑ k ∈ Finset.range (N + 1), d ^ k • A k := by
  obtain ⟨N, A, hA⟩ := flatMatD_eq_poly_r2_lsq H hx _ hlab
  refine ⟨N, A, fun d hd => ?_⟩
  rw [← hA d hd]
  unfold chainMatMD mdLine
  rcases ρ with _ | r <;> rfl

private theorem alg_split {ι : Type*} (a b K : ℂ) (s : Finset ι) (c X Y : ι → ℂ) :
    -a * (K * ∑ i ∈ s, c i * X i) + b * (K * ∑ i ∈ s, c i * Y i) =
      K * ∑ i ∈ s, c i * (-a * X i + b * Y i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **[R.15a.3.E.h2y13x] The several-chain `r = 2` pre-integrand is polynomial in `d`** (off
`d = 4`, or at `l_reg² = 0`) up to the projector split [GE.E23b]: if the term has open chains
[GE.E24n] `hss` (the photon joins two chains: each has fewer than two photon vertices) and the
chain matrices [GE.E24q] of its factor term are polynomial in the momenta part and in the
photon-index-fixed metric part, then
`preIntegrandMCD t H η d = −a(d) p_M(d) + b(d) p_N(d)` with `(a, b)` [GE.E23b]. -/
theorem preIntegrandMCD_eq_poly_r2 (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    {hss : List (List (Fin Γ.g.nH))} {vT : Fin Γ.g.nV} (hoc : openChains t = some hss)
    (hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hpc : ∀ hs ∈ hss, photonCount (Γ := Γ) hs < 2)
    (hP : ∀ hs ∈ hss, ∀ (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)),
      (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true) →
      ∃ (N : ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, (d ≠ 4 ∨ H.lsq = 0) →
        chainMatMD t.factorTerm H η d pm hs μT ρ = ∑ k ∈ Finset.range (N + 1), d ^ k • A k) :
    ∃ pM pN : ℂ[X], ∀ d : ℂ, (d ≠ 4 ∨ H.lsq = 0) →
      preIntegrandMCD t H η d =
        -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
            t.factorTerm.kin.i).1 * pM.eval d +
          (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
            t.factorTerm.kin.i).2 * pN.eval d := by
  classical
  let S : Set ℂ := {d | d ≠ 4 ∨ H.lsq = 0}
  let K : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
    (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)
  let E : PhotonMode → Option (Fin 4) → Assign Γ → ℂ → ℂ := fun pm ρ σ d =>
    (hss.map fun hs => chainEntryD (chainMatMD t.factorTerm H η d pm hs
      (fun h => spin4 (Γ.g.field h) (σ h).1) ρ) σ hs).prod
  have hE : ∀ pm ρ σ, ((pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) →
      PolyOn S (E pm ρ σ) := fun pm ρ σ h =>
    PolyOn.list_prod hss fun hs hs' => polyOn_chainEntryD (hP hs hs' pm _ ρ h) σ hs
  obtain ⟨pM, hpM⟩ : PolyOn S fun d => K * ∑ σ ∈ Finset.univ.filter
      (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t.factorTerm σ *
        targetFactor t σ H.loops vT * ∑ ρ : Fin 4, DiracModel4.η ρ * E .metric (some ρ) σ d :=
    (PolyOn.const K).mul (PolyOn.sum _ fun σ => (PolyOn.const _).mul
      (PolyOn.sum _ fun ρ => (PolyOn.const _).mul (hE _ _ σ (Or.inr ⟨rfl, rfl⟩))))
  obtain ⟨pN, hpN⟩ : PolyOn S fun d => K * ∑ σ ∈ Finset.univ.filter
      (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t.factorTerm σ *
        targetFactor t σ H.loops vT * E .momenta none σ d :=
    (PolyOn.const K).mul (PolyOn.sum _ fun σ => (PolyOn.const _).mul
      (hE _ _ σ (Or.inl ⟨rfl, rfl⟩)))
  have hany : (hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false := by
    rw [List.any_eq_false]
    intro hs h
    simpa using hpc hs h
  refine ⟨pM, pN, fun d hd => ?_⟩
  rw [← hpM d hd, ← hpN d hd, alg_split]
  unfold preIntegrandMCD
  rw [hoc, hv]
  simp only [multiChainAmpD, hany, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **[R.15a.3.E.h2y13y] The several-chain `r = 2` pre-integrand is a finite `ε`-split without
`(d − 4)⁻¹`:** under the hypotheses of [R.15a.3.E.h2y13x], for `ε ≠ 0` or `l_reg² = 0`,
`preIntegrandMCD t H η (4 − 2ε) = ∑ⱼ splitCoeff t j ε · cⱼ` over `j ∈ Bool × {0, …, N}`, with the
coefficients [R.15c.1.h109] (differentiable at `ε = 0`, [R.15a.3.E.h2y13h]) and `cⱼ` free of
`ε`. -/
theorem preIntegrandMCD_eq_split_r2 (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    {hss : List (List (Fin Γ.g.nH))} {vT : Fin Γ.g.nV} (hoc : openChains t = some hss)
    (hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hpc : ∀ hs ∈ hss, photonCount (Γ := Γ) hs < 2)
    (hP : ∀ hs ∈ hss, ∀ (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)),
      (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true) →
      ∃ (N : ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, (d ≠ 4 ∨ H.lsq = 0) →
        chainMatMD t.factorTerm H η d pm hs μT ρ = ∑ k ∈ Finset.range (N + 1), d ^ k • A k) :
    ∃ (N : ℕ) (c : Bool × ℕ → ℂ), ∀ ε : ℂ, (ε ≠ 0 ∨ H.lsq = 0) →
      preIntegrandMCD t H η (4 - 2 * ε) =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1), splitCoeff t j ε * c j := by
  obtain ⟨pM, pN, hp⟩ := preIntegrandMCD_eq_poly_r2 t H η hoc hv hpc hP
  refine ⟨pM.natDegree + pN.natDegree, fun j => if j.1 then pN.coeff j.2 else pM.coeff j.2,
    fun ε hε => ?_⟩
  have hd : (4 - 2 * ε ≠ 4) ∨ H.lsq = 0 := by
    rcases hε with h | h
    · exact Or.inl fun h' => h (by linear_combination -h' / 2)
    · exact Or.inr h
  rw [hp _ hd, eval_eq_sum_range' (n := pM.natDegree + pN.natDegree + 1) (by omega),
    eval_eq_sum_range' (n := pM.natDegree + pN.natDegree + 1) (by omega),
    Finset.sum_product, Fintype.sum_bool]
  simp only [splitCoeff, ↓reduceIte, Bool.false_eq_true, Finset.mul_sum]
  rw [add_comm]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
    (Finset.sum_congr rfl fun k _ => by ring)

section N1

open CtGraphs

variable (f g : Fin nf)

/-- **[R.15a.3.E.h2y13z] N1 on `catEarsVertexLeftFG`:** every base term (no PDF operator), every
hard split in the scheme `r = 2`, any `η`: [R.15a.3.E.h2y13y] holds (chains [R.15a.3.E.h2y13u],
pairing [R.15a.3.E.h2y13s]). -/
theorem n1L_preIntegrandMCD_eq_split_r2 (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsVertexLeftFG f g)) (H : HardSplit _) (hx : H.extra = true)
    (η : ℝ) :
    ∃ (N : ℕ) (c : Bool × ℕ → ℂ), ∀ ε : ℂ, (ε ≠ 0 ∨ H.lsq = 0) →
      preIntegrandMCD (Term.base k R) H η (4 - 2 * ε) =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
          splitCoeff (Term.base k R) j ε * c j := by
  have h1 : photonCount (Γ := catEarsVertexLeftFG f g) [0, 8, 4, 11] = 1 := rfl
  have h2 : photonCount (Γ := catEarsVertexLeftFG f g) [2, 6] = 1 := rfl
  refine preIntegrandMCD_eq_split_r2 _ H η (n1L_openChains f g k hk R) (vT := 0) rfl
    (fun hs hs' => ?_) fun hs hs' pm μT ρ hρ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl <;> omega
  · have hρ' : pm = .momenta ∨ ρ.isSome = true := by
      rcases hρ with ⟨h, -⟩ | ⟨-, h⟩
      exacts [Or.inl h, Or.inr h]
    have hhs : hs = [0, 8, 4, 11] ∨ hs = [2, 6] := by simpa using hs'
    exact chainMatMD_eq_poly_r2_lsq _ H hx η pm hs μT ρ fun s hs'' h0 _ =>
      n1L_mdLine_paired f g _ H η pm μT ρ hρ' hs hhs s hs'' h0

/-- **[R.15a.3.E.h2y13z] N1 on `catEarsVertexRightFG`** (as `n1L_preIntegrandMCD_eq_split_r2`;
chains `[0, 4]`, `[2, 8, 6, 11]`). -/
theorem n1R_preIntegrandMCD_eq_split_r2 (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsVertexRightFG f g)) (H : HardSplit _) (hx : H.extra = true)
    (η : ℝ) :
    ∃ (N : ℕ) (c : Bool × ℕ → ℂ), ∀ ε : ℂ, (ε ≠ 0 ∨ H.lsq = 0) →
      preIntegrandMCD (Term.base k R) H η (4 - 2 * ε) =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
          splitCoeff (Term.base k R) j ε * c j := by
  have h1 : photonCount (Γ := catEarsVertexRightFG f g) [2, 8, 6, 11] = 1 := rfl
  have h2 : photonCount (Γ := catEarsVertexRightFG f g) [0, 4] = 1 := rfl
  refine preIntegrandMCD_eq_split_r2 _ H η (n1R_openChains f g k hk R) (vT := 0) rfl
    (fun hs hs' => ?_) fun hs hs' pm μT ρ hρ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl <;> omega
  · have hρ' : pm = .momenta ∨ ρ.isSome = true := by
      rcases hρ with ⟨h, -⟩ | ⟨-, h⟩
      exacts [Or.inl h, Or.inr h]
    have hhs : hs = [2, 8, 6, 11] ∨ hs = [0, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      exact hs'.symm
    exact chainMatMD_eq_poly_r2_lsq _ H hx η pm hs μT ρ fun s hs'' h0 _ =>
      n1R_mdLine_paired f g _ H η pm μT ρ hρ' hs hhs s hs'' h0

end N1

end DISFact.GE
