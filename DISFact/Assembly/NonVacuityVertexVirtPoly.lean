import DISFact.Assembly.NonVacuityVertexVirtPerp
import DISFact.DimReg.SplitMassive

/-!
# [P5.V.1.X5] The transverse integral of the exact virtual vertex cut for polynomial numerators
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR

/-- **[P5.V.1.X5.h25]** Linearity of the regulated integral at one dimension where all summands are analytic. -/
theorem radialDimReg_sum_at {ι : Type*} {r : ℕ} (T : Finset ι) (c : ι → ℂ) (f : ι → DRIntegrand r) (s₀ : ℂ)
    (hf : ∀ i ∈ T, SplitGood r (f i)) (ha : ∀ i ∈ T, AnalyticAt ℂ (fun s => radialDimReg.integral s r (f i)) s₀) :
    radialDimReg.integral s₀ r (∑ i ∈ T, c i • f i) = ∑ i ∈ T, c i * radialDimReg.integral s₀ r (f i) :=
  eq_of_codiscrete_of_analyticAt (meromorphicNFOn_radialDimReg r _)
    (Finset.analyticAt_fun_sum T fun i hi => analyticAt_const.mul (ha i hi)) (splitGood_finsetSum T c f hf).2

/-- **[P5.V.1.X5.j4] The transverse integral for a polynomial numerator** `P` in `(v, ρ²)`: a finite sum of the values
[P5.V.1.X5.d25]. The decomposition depends on `P` only; the formula holds for all masses, centres, `η > 0` and
`0 < |ε| < 1/2`. -/
theorem exists_virt_poly {P : DRIntegrand 2} (hP : P ∈ polyNum 2) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (K : Fin n → ℕ) (e : ∀ i, Fin (K i) → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℕ),
      (∀ v ρ, P v ρ = ∑ i, c i * (linProd (e i) v * (ρ : ℂ) ^ (2 * m i))) ∧
      ∀ (c₁ c₂ Δ₁ Δ₂ η : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) (ε : ℂ), 0 < η → ε ≠ 0 → ‖ε‖ < 1 / 2 →
        radialDimReg.integral (FR.transverseDim ε) 2
            (fun v ρ => P v ρ / (virtDn (c₁ • kT) v ρ Δ₁ η * virtDn (c₂ • kT) v ρ Δ₂ η)) =
          ∑ i, c i * virtPerp (m i) (e i) c₁ c₂ Δ₁ Δ₂ η kT ε := by
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hP
  choose K e m hm using fun i => (g i).2
  have hv : ∀ v ρ, P v ρ = ∑ i, c i * (linProd (e i) v * (ρ : ℂ) ^ (2 * m i)) := fun v ρ => by
    rw [← hg, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hm i]
  refine ⟨n, c, K, e, m, hv, fun c₁ c₂ Δ₁ Δ₂ η kT ε hη h0 h1 => ?_⟩
  have h := fun i => radialDimReg_virt (m i) (e i) c₁ c₂ Δ₁ Δ₂ hη kT h0 h1
  have hs := radialDimReg_sum_at Finset.univ c _ (FR.transverseDim ε) (fun i _ => (h i).2.2) fun i _ => (h i).2.1
  simp only [fun i => (h i).1] at hs
  rw [← hs]
  congr 1
  funext v ρ
  rw [hv, Finset.sum_apply, Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- **[P5.V.1.X5.h26]** Polynomial numerators are closed under products. -/
theorem polyNum_mul {P R : DRIntegrand 2} (hP : P ∈ polyNum 2) (hR : R ∈ polyNum 2) :
    (fun v ρ => P v ρ * R v ρ) ∈ polyNum 2 := by
  change P * R ∈ polyNum 2
  have h := Submodule.mul_mem_mul hP hR
  refine (?_ : polyNum 2 * polyNum 2 ≤ polyNum 2) h
  unfold polyNum
  rw [Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨K, e, k, rfl⟩, _, ⟨K', e', k', rfl⟩, rfl⟩
  refine ⟨K + K', Fin.append e e', k + k', ?_⟩
  funext v ρ
  change linProd e v * (ρ : ℂ) ^ (2 * k) * (linProd e' v * (ρ : ℂ) ^ (2 * k')) = _
  simp only [linProd, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- **[P5.V.1.X5.h27]** Constants, linear forms and `ρ²` are polynomial numerators. -/
theorem polyNum_basic (z : ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    ((fun _ _ => z : DRIntegrand 2) ∈ polyNum 2) ∧ ((fun v _ => ((inner ℝ u v : ℝ) : ℂ) : DRIntegrand 2) ∈ polyNum 2) ∧
      ((fun _ ρ => (ρ : ℂ) ^ 2 : DRIntegrand 2) ∈ polyNum 2) := by
  refine ⟨?_, ?_, ?_⟩
  · convert (polyNum 2).smul_mem z (monomial_mem_polyNum (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2)) 0) using 1
    funext v ρ; simp [linProd]
  · convert monomial_mem_polyNum (fun _ : Fin 1 => u) 0 using 1
    funext v ρ; simp [linProd]
  · convert monomial_mem_polyNum (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2)) 1 using 1
    funext v ρ; simp [linProd]

/-- **[P5.V.1.X5.h28]** `|v|²` is a polynomial numerator. -/
theorem polyNum_normSq : (fun v _ => ((‖v‖ ^ 2 : ℝ) : ℂ) : DRIntegrand 2) ∈ polyNum 2 := by
  have h := fun i : Fin 2 => (polyNum_basic 0 (EuclideanSpace.single i (1 : ℝ))).2.1
  convert (polyNum 2).add_mem (polyNum_mul (h 0) (h 0)) (polyNum_mul (h 1) (h 1)) using 1
  funext v ρ
  simp only [Pi.add_apply, EuclideanSpace.inner_single_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    sq_abs, map_one, one_mul]
  push_cast
  ring

/-- **[P5.V.1.X5.h29]** The contraction of a fixed momentum with `k - l` is a polynomial in `l_T = c v`. -/
theorem polyNum_dot (a b : LC) (lp m c : ℝ) :
    (fun (v : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) => ((LC.dot a (lcSub b ⟨lp, m, c • v⟩) : ℝ) : ℂ)) ∈ polyNum 2 := by
  convert (polyNum 2).add_mem (polyNum_basic ((LC.dot a (lcSub b ⟨lp, m, 0⟩) : ℝ) : ℂ) 0).1
    (polyNum_basic 0 (c • a.perp)).2.1 using 1
  funext v ρ
  simp only [Pi.add_apply, LC.dot, lcSub, inner_sub_right, real_inner_smul_right, real_inner_smul_left, inner_zero_right]
  push_cast
  ring

/-- **[P5.V.1.X5.h30]** `r·s` in `d` dimensions is a polynomial in `(v, ρ²)`. -/
theorem polyNum_rs (k k' : LC) (lp m c : ℝ) :
    (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) =>
      ((LC.dot (lcSub k ⟨lp, m, c • v⟩) (lcSub k' ⟨lp, m, c • v⟩) - ρ ^ 2 : ℝ) : ℂ)) ∈ polyNum 2 := by
  have h1 := (polyNum_basic ((LC.dot (lcSub k ⟨lp, m, 0⟩) (lcSub k' ⟨lp, m, 0⟩) : ℝ) : ℂ) 0).1
  have h2 := (polyNum_basic 0 (c • (k.perp + k'.perp))).2.1
  have h3 := (polyNum 2).smul_mem (-(c : ℂ) ^ 2) polyNum_normSq
  have h4 := (polyNum 2).smul_mem (-1 : ℂ) (polyNum_basic 0 0).2.2
  convert (polyNum 2).add_mem ((polyNum 2).add_mem h1 h2) ((polyNum 2).add_mem h3 h4) using 1
  funext v ρ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LC.dot, lcSub, inner_sub_right, inner_sub_left, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, inner_zero_right, inner_zero_left, real_inner_self_eq_norm_sq,
    real_inner_comm k'.perp v, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- **[P5.V.1.X5.h31]** Sums and differences of polynomial numerators. -/
theorem polyNum_add_sub {P R : DRIntegrand 2} (hP : P ∈ polyNum 2) (hR : R ∈ polyNum 2) :
    (fun v ρ => P v ρ + R v ρ) ∈ polyNum 2 ∧ (fun v ρ => P v ρ - R v ρ) ∈ polyNum 2 :=
  ⟨(polyNum 2).add_mem hP hR, (polyNum 2).sub_mem hP hR⟩

/-- **[P5.V.1.X5.h32]** The numerator of the cut at fixed `l⁺`, `l⁻` is a polynomial in `(v, ρ²)`, `l_T = c v`. -/
theorem polyNum_virtNumL {nf : ℕ} (K : Kin nf) (ε : ℂ) (k k' : LC) (lp m c : ℝ) :
    (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) => virtNumL K ε ρ k k' ⟨lp, m, c • v⟩) ∈ polyNum 2 := by
  have hm : ∀ (b : LC) (v : EuclideanSpace ℝ (Fin 2)), (lcSub b ⟨lp, m, c • v⟩).minus = b.minus - m := fun _ _ => rfl
  have hsym : ∀ (a b : LC), LC.dot a b = LC.dot b a := fun a b => by
    simp only [LC.dot, real_inner_comm]; ring
  have C : ∀ z : ℂ, (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) => z) ∈ polyNum 2 := fun z => (polyNum_basic z 0).1
  have D := fun a b => polyNum_dot a b lp m c
  have R := polyNum_rs k k' lp m c
  have mu := fun {P R : DRIntegrand 2} (hP : P ∈ polyNum 2) (hR : R ∈ polyNum 2) => polyNum_mul hP hR
  have ad := fun {P R : DRIntegrand 2} (hP : P ∈ polyNum 2) (hR : R ∈ polyNum 2) => (polyNum_add_sub hP hR).1
  have su := fun {P R : DRIntegrand 2} (hP : P ∈ polyNum 2) (hR : R ∈ polyNum 2) => (polyNum_add_sub hP hR).2
  let P := K.projectorP
  let A := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
  let B := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2
  have N1 := su (mu (C ε) (ad (mu (D k' k') (C (k.minus - m))) (mu R (C k'.minus))))
    (mu (C (2 + ε)) (mu (D k' k) (C (k'.minus - m))))
  have N2 := su (su (ad
      (mu (C (1 - ε)) (ad (mu R (C (LC.dot k' P * P.minus - LC.dot P P * k'.minus / 2))) (mu (mu (C k'.minus) (D P k)) (D P k'))))
      (mu (C ε) (ad (mu (mu (C (LC.dot k' P)) (D P k)) (C (k'.minus - m))) (mu (mu (D k' k) (C P.minus)) (D P k')))))
      (ad (mu (mu (C (LC.dot k' P)) (D P k')) (C (k.minus - m))) (mu (mu (D k' k') (C P.minus)) (D P k))))
    (mu (C ((1 + ε) / 2)) (mu (C (LC.dot P P)) (su (mu (D k' k) (C (k'.minus - m))) (mu (D k' k') (C (k.minus - m))))))
  convert su (mu (C (A * (1 - ε))) N1) (mu (C B) N2) using 1
  funext v ρ
  simp only [virtNumL, virtNum, virtN1, virtN2, hm, hsym (lcSub k' _) k', A, B, P]
  push_cast
  ring

/-- **[P5.V.1.X5.j5] The numerator at the poles is polynomial:** for `l⁻ = M(v, ρ)` polynomial in `(v, ρ²)`. With [P5.V.1.X5.j4]
this gives the transverse integral of both terms [P5.V.1.X5.f2], [P5.V.1.X5.f3]. -/
theorem polyNum_virtNumC {nf : ℕ} (K : Kin nf) (ε : ℂ) (k k' : LC) (lp c : ℝ) {M : DRIntegrand 2} (hM : M ∈ polyNum 2) :
    (fun (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) => virtNumC K ε ρ k k' lp (c • v) (M v ρ)) ∈ polyNum 2 := by
  have h0 := polyNum_virtNumL K ε k k' lp 0 c
  have h1 := polyNum_virtNumL K ε k k' lp 1 c
  have hA := (polyNum_add_sub (polyNum_add_sub h1 h0).2 (polyNum_basic (virtA2 K ε k') 0).1).2
  convert (polyNum_add_sub (polyNum_add_sub h0 (polyNum_mul hA hM)).1
    (polyNum_mul (polyNum_basic (virtA2 K ε k') 0).1 (polyNum_mul hM hM))).1 using 1
  funext v ρ
  simp only [virtNumC, virtA1]
  ring

end DISFact.NonVac
