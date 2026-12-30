import DISFact.Assembly.GenericLadder
import DISFact.Assembly.NonVacuityVertexVirtPre

/-!
# [P5.G.d-v] The hard line of the vertex graph for a general target Dirac matrix, virtual cut

The hard line is `γ(v)` plus an axial part. A product of three slashes has the axial part `axM`, which is odd under reversal.

* Metric photon mode: the axial part has the factor `(d-4)(d-6)`, so it is `0` at `d = 4`. After the Feynman shift it is `0` for
  every `d`, because the three momenta lie in the span of `K` and `k`.
* Momentum photon mode: the axial part is not `0`, also at `d = 4`. After the Feynman shift it is `axM P K k` times an explicit
  polynomial ([P5.G.d-v.9]). It does not cancel inside this one graph.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval

variable {nf : ℕ} {f : Fin nf}

/-! ### Vector and axial part of three slashes -/

/-- **[P5.G.d-v.d1]** The axial part of `a̸ b̸ c̸`: half the difference with the reversed product. -/
noncomputable def axM (a b c : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ c - DiracModel4.γ c * DiracModel4.γ b * DiracModel4.γ a)

/-- **[P5.G.d-v.1]** Three slashes are a vector plus the axial part. -/
theorem triple_eq (a b c : Fin 4 → ℂ) : DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ c =
    DiracModel4.γ (DiracModel4.g a b • c - DiracModel4.g a c • b + DiracModel4.g b c • a) + axM a b c := by
  have ac : ∀ a b : Fin 4 → ℂ, DiracModel4.γ a * DiracModel4.γ b =
      (2 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ b * DiracModel4.γ a := fun a b => by
    have h := DiracModel4.anticomm a b
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact eq_sub_of_add_eq h
  have h1 : DiracModel4.γ c * DiracModel4.γ b * DiracModel4.γ a = (2 * DiracModel4.g b a) • DiracModel4.γ c -
      ((2 * DiracModel4.g c a) • DiracModel4.γ b - ((2 * DiracModel4.g c b) • DiracModel4.γ a -
        DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ c)) := by
    rw [mul_assoc, ac b a, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ac c a, sub_mul, smul_mul_assoc, one_mul,
      mul_assoc (DiracModel4.γ a), ac c b, mul_sub, mul_smul_comm, mul_one, mul_assoc]
  have s := (DiracModelD.rules 4).g_symm
  have s1 : DiracModel4.g b a = DiracModel4.g a b := s b a
  have s2 : DiracModel4.g c a = DiracModel4.g a c := s c a
  have s3 : DiracModel4.g c b = DiracModel4.g b c := s c b
  unfold axM
  rw [h1, s1, s2, s3]
  simp only [map_add, map_sub, map_smul]
  module

/-- **[P5.G.d-v.2]** The axial part has no vector component. -/
theorem trace_axM_vector (a b c τ : Fin 4 → ℂ) : (axM a b c * DiracModel4.γ τ).trace = 0 := by
  have h := congrArg (fun M => (M * DiracModel4.γ τ).trace) (triple_eq a b c)
  simp only [add_mul, Matrix.trace_add] at h
  have h4 : (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ c * DiracModel4.γ τ).trace = 4 * (DiracModel4.g a b * DiracModel4.g c τ -
      DiracModel4.g a c * DiracModel4.g b τ + DiracModel4.g a τ * DiracModel4.g b c) := by
    have ac : ∀ b, DiracModel4.γ a * DiracModel4.γ b =
        (2 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ b * DiracModel4.γ a := fun b => by
      have h := DiracModel4.anticomm a b
      rw [Algebra.algebraMap_eq_smul_one] at h
      exact eq_sub_of_add_eq h
    have acX : ∀ b X, DiracModel4.γ a * (DiracModel4.γ b * X) = (2 * DiracModel4.g a b) • X -
        DiracModel4.γ b * (DiracModel4.γ a * X) := fun b X => by
      rw [← mul_assoc, ac, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    have hc : (DiracModel4.γ b * (DiracModel4.γ c * (DiracModel4.γ τ * DiracModel4.γ a))).trace =
        (DiracModel4.γ a * (DiracModel4.γ b * (DiracModel4.γ c * DiracModel4.γ τ))).trace := by
      rw [Matrix.trace_mul_comm (DiracModel4.γ a)]; simp only [mul_assoc]
    have h := congrArg Matrix.trace (acX b (DiracModel4.γ c * DiracModel4.γ τ))
    rw [acX c, ac τ] at h
    simp only [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, mul_one, smul_eq_mul, hc, RegionReal.trace_two] at h
    simp only [mul_assoc]
    linear_combination h / 2
  rw [h4, RegionReal.trace_two] at h
  have g1 : DiracModel4.g (DiracModel4.g a b • c - DiracModel4.g a c • b + DiracModel4.g b c • a) τ =
      DiracModel4.g a b * DiracModel4.g c τ - DiracModel4.g a c * DiracModel4.g b τ + DiracModel4.g b c * DiracModel4.g a τ := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [g1] at h
  linear_combination -h

/-- **[P5.G.d-v.3]** The axial part is alternating. -/
theorem axM_alt (a b c : Fin 4 → ℂ) : axM a a b = 0 ∧ axM a b b = 0 ∧ axM a b a = 0 ∧ axM b a c = -axM a b c ∧ axM a c b = -axM a b c := by
  have ac : ∀ a b : Fin 4 → ℂ, DiracModel4.γ a * DiracModel4.γ b =
      (2 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ b * DiracModel4.γ a := fun a b => by
    have h := DiracModel4.anticomm a b
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact eq_sub_of_add_eq h
  have sq1 : ∀ a, DiracModel4.γ a * DiracModel4.γ a = (DiracModel4.g a a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun a =>
    DiracModel4.slash_mul_self a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold axM; rw [sq1, mul_assoc, sq1]; simp
  · unfold axM; rw [mul_assoc, sq1]; simp
  · unfold axM; simp
  · unfold axM
    rw [ac b a, mul_assoc (DiracModel4.γ c), ac a b, sub_mul, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    have : DiracModel4.g b a = DiracModel4.g a b := (DiracModelD.rules 4).g_symm b a
    rw [this]; module
  · unfold axM
    rw [ac b c, mul_assoc (DiracModel4.γ a), ac c b, sub_mul, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    have : DiracModel4.g b c = DiracModel4.g c b := (DiracModelD.rules 4).g_symm b c
    rw [this]; module

/-- **[P5.G.d-v.4]** The axial part is linear in the last two slots, for sums of two vectors. -/
theorem axM_lin (a b c x y : Fin 4 → ℂ) (α β : ℂ) : axM a b (α • x + β • y) = α • axM a b x + β • axM a b y ∧
    axM a (α • x + β • y) c = α • axM a x c + β • axM a y c := by
  constructor <;> unfold axM <;> simp only [map_add, map_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm] <;> module

/-! ### The two words -/

/-- **[P5.G.d-v.5] Metric photon mode: a vector, plus an axial part with the factor `(d-4)(d-6)`.** At `d = 4` the hard line is a
pure vector for every loop momentum. -/
theorem crossMat_eq (d z : ℂ) (K s r : Fin 4 → ℂ) : crossMat d z K s r =
    DiracModel4.γ ((d - 2) • ((4 - d) • (DiracModel4.g s K • r + (DiracModel4.g r s + z) • K) - (8 - d) • (DiracModel4.g K r • s))) +
      (-((d - 4) * (d - 6))) • axM K s r := by
  obtain ⟨-, -, -, h1, h2⟩ := axM_alt K s r
  obtain ⟨-, -, -, h3, -⟩ := axM_alt K r s
  obtain ⟨-, -, -, -, h4⟩ := axM_alt r K s
  have e : axM r K s = axM K s r := by rw [h3, h2, neg_neg]
  have s1 : DiracModel4.g K s = DiracModel4.g s K := (DiracModelD.rules 4).g_symm _ _
  have s2 : DiracModel4.g r K = DiracModel4.g K r := (DiracModelD.rules 4).g_symm _ _
  have s3 : DiracModel4.g s r = DiracModel4.g r s := (DiracModelD.rules 4).g_symm _ _
  unfold crossMat
  simp only [triple_eq, h1, h2, e, s1, s2, s3, map_add, map_sub, map_smul]
  module

/-- **[P5.G.d-v.d2]** The vector of the momentum photon mode. -/
noncomputable def virtV2 (d z : ℂ) (P K s r : Fin 4 → ℂ) : Fin 4 → ℂ :=
  (2 * (d - 2)) • ((DiracModel4.g r s + z) • (DiracModel4.g K P • P - (DiracModel4.g P P / 2) • K) +
      (DiracModel4.g P r * DiracModel4.g P s) • K) +
    (2 * (4 - d)) • ((DiracModel4.g K P * DiracModel4.g P r) • s + (DiracModel4.g K r * DiracModel4.g P s) • P) -
    (4 : ℂ) • ((DiracModel4.g K P * DiracModel4.g P s) • r + (DiracModel4.g K s * DiracModel4.g P r) • P) -
    ((6 - d) * DiracModel4.g P P) • (DiracModel4.g K r • s - DiracModel4.g K s • r)

/-- **[P5.G.d-v.6] Momentum photon mode: a vector plus an axial part.** The axial part is not `0` at `d = 4`. -/
theorem crossMatP_eq (d z : ℂ) (P K s r : Fin 4 → ℂ) : crossMatP d z P K s r = DiracModel4.γ (virtV2 d z P K s r) +
    (((8 - 2 * d) * DiracModel4.g P s) • axM P K r - (4 * DiracModel4.g P r) • axM P K s +
      ((12 - 2 * d) * DiracModel4.g K P) • axM P r s + ((6 - d) * DiracModel4.g P P) • axM K s r) := by
  have sg : ∀ v w, DiracModel4.g v w = DiracModel4.g w v := (DiracModelD.rules 4).g_symm
  have ac : ∀ a b : Fin 4 → ℂ, DiracModel4.γ a * DiracModel4.γ b =
      (2 * DiracModel4.g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ b * DiracModel4.γ a := fun a b => by
    have h := DiracModel4.anticomm a b
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact eq_sub_of_add_eq h
  have sq1 : DiracModel4.γ P * DiracModel4.γ P = (DiracModel4.g P P) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := DiracModel4.slash_mul_self P
  have pp : ∀ a, DiracModel4.γ P * DiracModel4.γ a * DiracModel4.γ P = (2 * DiracModel4.g a P) • DiracModel4.γ P -
      (DiracModel4.g P P) • DiracModel4.γ a := fun a => by
    rw [mul_assoc, ac a P, mul_sub, ← mul_assoc, sq1]; simp
  have w1 : DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ P * DiracModel4.γ s * DiracModel4.γ r) =
      (2 * DiracModel4.g K P) • (DiracModel4.γ P * DiracModel4.γ s * DiracModel4.γ r) -
        (DiracModel4.g P P) • (DiracModel4.γ K * DiracModel4.γ s * DiracModel4.γ r) := by
    rw [show DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ P * DiracModel4.γ s * DiracModel4.γ r) =
      DiracModel4.γ P * DiracModel4.γ K * DiracModel4.γ P * (DiracModel4.γ s * DiracModel4.γ r) by simp only [mul_assoc], pp]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  have w2 : DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ s * DiracModel4.γ P * DiracModel4.γ r) =
      (2 * DiracModel4.g P s) • (DiracModel4.γ P * DiracModel4.γ K * DiracModel4.γ r) -
        DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ P * DiracModel4.γ s * DiracModel4.γ r) := by
    rw [ac s P, sg s P]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul]
  have w3 : DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ r * DiracModel4.γ s * DiracModel4.γ P) =
      (2 * DiracModel4.g P s) • (DiracModel4.γ P * DiracModel4.γ K * DiracModel4.γ r) -
        ((2 * DiracModel4.g P r) • (DiracModel4.γ P * DiracModel4.γ K * DiracModel4.γ s) -
          DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ P * DiracModel4.γ r * DiracModel4.γ s)) := by
    rw [mul_assoc (DiracModel4.γ r), ac s P, sg s P, mul_sub, ← mul_assoc (DiracModel4.γ r), ac r P, sg r P]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have w4 : DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ P * DiracModel4.γ r * DiracModel4.γ s) =
      (2 * DiracModel4.g K P) • (DiracModel4.γ P * DiracModel4.γ r * DiracModel4.γ s) -
        (DiracModel4.g P P) • (DiracModel4.γ K * DiracModel4.γ r * DiracModel4.γ s) := by
    rw [show DiracModel4.γ P * DiracModel4.γ K * (DiracModel4.γ P * DiracModel4.γ r * DiracModel4.γ s) =
      DiracModel4.γ P * DiracModel4.γ K * DiracModel4.γ P * (DiracModel4.γ r * DiracModel4.γ s) by simp only [mul_assoc], pp]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  obtain ⟨-, -, -, -, x1⟩ := axM_alt P r s
  obtain ⟨-, -, -, -, x2⟩ := axM_alt K s r
  have s1 : DiracModel4.g P K = DiracModel4.g K P := sg _ _
  have s2 : DiracModel4.g s r = DiracModel4.g r s := sg _ _
  unfold crossMatP virtV2
  rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, w3, w4, w2, w1, pp]
  simp only [triple_eq, x1, x2, s1, s2, map_add, map_sub, map_smul]
  module

/-! ### The axial part after the Feynman shift -/

/-- **[P5.G.d-v.7] Metric mode: no axial part after the Feynman shift,** for every `d`. The shifted lines are `r = (1-x₁)k - x₂K - l`,
`s = (1-x₂)K - x₁k - l`; the terms linear in `l` integrate to `0`, and the terms quadratic in `l` have `axM K l l = 0`. -/
theorem axM_shift_metric (K k l : Fin 4 → ℂ) (x₁ x₂ : ℂ) :
    axM K ((1 - x₂) • K + (-x₁) • k) ((1 - x₁) • k + (-x₂) • K) = 0 ∧ axM K l l = 0 := by
  obtain ⟨a1, a2, a3, -, -⟩ := axM_alt K k K
  obtain ⟨b1, -, -, -, -⟩ := axM_alt K K k
  refine ⟨?_, (axM_alt K l l).2.1⟩
  rw [(axM_lin K _ 0 k K _ _).1, (axM_lin K 0 k K k _ _).2, (axM_lin K 0 K K k _ _).2, a1, a2, a3, b1]
  simp

/-- **[P5.G.d-v.8]** Momentum mode: the part of the axial term that is quadratic in the shifted loop momentum drops out after the
average `lᵃ lᵇ → gᵃᵇ`. For each vector `l` the two terms with two free `l` vanish; the others give `axM P K P`. -/
theorem axM_shift_quad (P K l : Fin 4 → ℂ) : axM P l l = 0 ∧ axM K l l = 0 ∧ axM P K P = 0 :=
  ⟨(axM_alt P l l).2.1, (axM_alt K l l).2.1, (axM_alt P K K).2.2.1⟩

/-- **[P5.G.d-v.9] Momentum mode: the axial part after the Feynman shift** is `axM P K k` times a polynomial. It is not `0`, also at
`d = 4`: at `x₁ = x₂ = 0` the factor is `-4 P·K`. -/
theorem axM_shift_momenta (d x₁ x₂ : ℂ) (P K k r s : Fin 4 → ℂ) (hr : r = (1 - x₁) • k + (-x₂) • K) (hs : s = (1 - x₂) • K + (-x₁) • k) :
    ((8 - 2 * d) * DiracModel4.g P s) • axM P K r - (4 * DiracModel4.g P r) • axM P K s +
      ((12 - 2 * d) * DiracModel4.g K P) • axM P r s + ((6 - d) * DiracModel4.g P P) • axM K s r =
    (-4 * DiracModel4.g P K * (1 - x₁ - x₂) + 2 * (2 - d) * DiracModel4.g P K * (x₁ * x₂) -
      2 * (2 - d) * DiracModel4.g P k * (x₁ * (1 - x₁))) • axM P K k := by
  have h0 : axM K s r = 0 := by rw [hr, hs]; exact (axM_shift_metric K k 0 x₁ x₂).1
  obtain ⟨-, a1, -, -, a2⟩ := axM_alt P K k
  obtain ⟨-, a3, -, -, -⟩ := axM_alt P k K
  have s1 : DiracModel4.g K P = DiracModel4.g P K := (DiracModelD.rules 4).g_symm _ _
  have gs : DiracModel4.g P s = (1 - x₂) * DiracModel4.g P K + (-x₁) * DiracModel4.g P k := by
    rw [hs]; simp only [map_add, map_smul, smul_eq_mul]
  have gr : DiracModel4.g P r = (1 - x₁) * DiracModel4.g P k + (-x₂) * DiracModel4.g P K := by
    rw [hr]; simp only [map_add, map_smul, smul_eq_mul]
  have e1 : axM P K r = (1 - x₁) • axM P K k := by rw [hr, (axM_lin P K 0 k K _ _).1, a1]; simp
  have e2 : axM P K s = (-x₁) • axM P K k := by rw [hs, (axM_lin P K 0 K k _ _).1, a1]; simp
  have e3 : axM P r s = (-((1 - x₁) * (1 - x₂)) + x₁ * x₂) • axM P K k := by
    rw [hr, hs, (axM_lin P _ 0 K k _ _).1, (axM_lin P 0 K k K _ _).2, (axM_lin P 0 k k K _ _).2, a1, a3, a2]; module
  rw [h0, gs, gr, e1, e2, e3, s1]
  module

/-! ### The traces and the pre-integrand for every target -/

/-- **[P5.G.d-v.d3]** The axial component of a Dirac matrix: `tr(axM(a,b,c) Φ)/2`. -/
noncomputable def axDot (Φ : Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 4 → ℂ) : ℂ := (axM a b c * Φ).trace / 2

/-- **[P5.G.d-v.d4]** The numerator of the metric mode for a target matrix `Φ`, `rs = r·s` in `d` dimensions. For `Φ = γ⁻/2` it is
`(1-ε) virtN1`. -/
noncomputable def diracN1 (ε : ℂ) (rs : ℝ) (K r s : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 - ε) * (ε * (LC.dot s K * dirDot Φ (cvec r) + rs * dirDot Φ (cvec K)) - (2 + ε) * (LC.dot K r * dirDot Φ (cvec s))) -
    ε * (1 + ε) * axDot Φ (cvec K) (cvec s) (cvec r)

/-- **[P5.G.d-v.d5]** The numerator of the momentum mode for a target matrix `Φ`. For `Φ = γ⁻/2` it is `virtN2`. -/
noncomputable def diracN2 (ε : ℂ) (rs : ℝ) (P K r s : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 - ε) * (rs * (LC.dot K P * dirDot Φ (cvec P) - LC.dot P P / 2 * dirDot Φ (cvec K)) + LC.dot P r * LC.dot P s * dirDot Φ (cvec K)) +
    ε * (LC.dot K P * LC.dot P r * dirDot Φ (cvec s) + LC.dot K r * LC.dot P s * dirDot Φ (cvec P)) -
    (LC.dot K P * LC.dot P s * dirDot Φ (cvec r) + LC.dot K s * LC.dot P r * dirDot Φ (cvec P)) -
    (1 + ε) / 2 * (LC.dot P P * (LC.dot K r * dirDot Φ (cvec s) - LC.dot K s * dirDot Φ (cvec r))) +
    (ε * LC.dot P s * axDot Φ (cvec P) (cvec K) (cvec r) - LC.dot P r * axDot Φ (cvec P) (cvec K) (cvec s) +
      (1 + ε) * LC.dot K P * axDot Φ (cvec P) (cvec r) (cvec s) + (1 + ε) / 2 * LC.dot P P * axDot Φ (cvec K) (cvec s) (cvec r))

/-- **[P5.G.d-v.10]** `dirDot` and the trace. -/
theorem trace_gamma_dirDot (Φ : Matrix (Fin 4) (Fin 4) ℂ) (v w : Fin 4 → ℂ) (a : ℂ) : (DiracModel4.γ v * Φ).trace = 2 * dirDot Φ v ∧
    dirDot Φ (v + w) = dirDot Φ v + dirDot Φ w ∧ dirDot Φ (v - w) = dirDot Φ v - dirDot Φ w ∧ dirDot Φ (a • v) = a * dirDot Φ v := by
  unfold dirDot
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [map_add, add_mul, Matrix.trace_add]; ring
  · rw [map_sub, sub_mul, Matrix.trace_sub]; ring
  · rw [map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring

/-- **[P5.G.d-v.11]** The trace of the metric word with any Dirac matrix. -/
theorem trace_cross_gen (ε : ℂ) (z : ℝ) (K r s : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) :
    (crossMat (4 - 2 * ε) z (cvec K) (cvec s) (cvec r) * Φ).trace = 8 * diracN1 ε (LC.dot r s + z) K r s Φ := by
  have l := trace_gamma_dirDot Φ
  rw [crossMat_eq, add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul, (l _ 0 0).1, smul_eq_mul,
    show (axM (cvec K) (cvec s) (cvec r) * Φ).trace = 2 * axDot Φ (cvec K) (cvec s) (cvec r) by unfold axDot; ring]
  simp only [(l _ _ 0).2.1, (l _ _ 0).2.2.1, (l _ 0 _).2.2.2, g_cvec, diracN1]
  push_cast; ring

/-- **[P5.G.d-v.12]** The trace of the momentum word with any Dirac matrix. -/
theorem trace_crossP_gen (ε : ℂ) (z : ℝ) (P K r s : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) :
    (crossMatP (4 - 2 * ε) z (cvec P) (cvec K) (cvec s) (cvec r) * Φ).trace = 8 * diracN2 ε (LC.dot r s + z) P K r s Φ := by
  have l := trace_gamma_dirDot Φ
  have x : ∀ a b c, (axM a b c * Φ).trace = 2 * axDot Φ a b c := fun a b c => by unfold axDot; ring
  rw [crossMatP_eq]
  simp only [add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub, smul_mul_assoc, Matrix.trace_smul, (l _ 0 0).1, smul_eq_mul, x,
    virtV2, (l _ _ 0).2.1, (l _ _ 0).2.2.1, (l _ 0 _).2.2.2, g_cvec, diracN2]
  push_cast; ring

/-- **[P5.G.d-v.13]** For `Φ = c γ⁻/2` the numerators are the old ones. -/
theorem diracN_gammaMinus (ε c : ℂ) (rs : ℝ) (P K r s : LC) :
    diracN1 ε rs K r s (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) = c * ((1 - ε) * virtN1 ε rs K r s) ∧
    diracN2 ε rs P K r s (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) = c * virtN2 ε rs P K r s := by
  have x : ∀ a b d, axDot (c • ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))) a b d = 0 := fun a b d => by
    unfold axDot; rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, trace_axM_vector]; simp
  have hn : ∀ A : LC, LC.dot A ⟨1, 0, 0⟩ = A.minus := fun A => by simp [LC.dot]
  constructor <;> simp only [diracN1, diracN2, x, dirDot_vector, g_cvec, hn, virtN1, virtN2] <;> push_cast <;> ring

set_option maxHeartbeats 3200000 in
/-- **[P5.G.d-v.14]** The two matrices of the exact virtual cut, before any trace. As [P5.V.1.X5.a]. -/
theorem virtMat_words (t : Term (vertexG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (vertexG f)) (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r s K P : LC} {σ : ℂ}
    {ll rr ss : ℝ} (hσ : σ * σ = 1) (m6 : t.propMom (6 : Fin 12) H.loops = r) (m2 : t.propMom (2 : Fin 12) H.loops = s)
    (m9 : t.propMom (9 : Fin 12) H.loops = K) (c6 : ltCoeff t H.dir (6 : Fin 12) = σ)
    (c2 : ltCoeff t H.dir (2 : Fin 12) = σ) (c9 : ltCoeff t H.dir (9 : Fin 12) = 0)
    (hr : rr = LC.dot r r + H.lsq) (hs : ss = LC.dot s s + H.lsq)
    (hP : t.kin.projectorP = P) :
    let C : ℂ := -I * ((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2) / virtDen ll rr ss η
    let c : ℂ := -I / Model.SM.feynmanDenom true (ll : ℂ) η
    virtMat t H η (4 - 2 * ε) c .metric = C • crossMat (4 - 2 * ε) H.lsq (cvec K) (cvec s) (cvec r) ∧
    virtMat t H η (4 - 2 * ε) c .momenta = C • crossMatP (4 - 2 * ε) H.lsq (cvec P) (cvec K) (cvec s) (cvec r) := by
  intro C c
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  have s6 : sqD t H (6 : Fin 12) = rr := by
    unfold sqD; rw [m6, c6, sq, hσ, hr]; push_cast; ring
  have s2 : sqD t H (2 : Fin 12) = ss := by
    unfold sqD; rw [m2, c2, sq, hσ, hs]; push_cast; ring
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have L3 := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  rw [m6, c6] at L1
  rw [m2, c2] at L2
  rw [m9, c9] at L3
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (c, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) c rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (c, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have p6 : propFac t H η (6 : Fin 12) = I / Model.SM.feynmanDenom true (rr : ℂ) η := by
    unfold propFac; rw [s6]; rfl
  have p2 : propFac t H η (2 : Fin 12) = I / Model.SM.feynmanDenom true (ss : ℂ) η := by
    unfold propFac; rw [s2]; rfl
  have hC : c * (star (I * (t.kin.charge f : ℂ)) * 1 * (I * ((4 * Real.pi : ℝ) : ℂ)) *
      (I / Model.SM.feynmanDenom true (ss : ℂ) η) * (I * (t.kin.charge f : ℂ)) *
      (I / Model.SM.feynmanDenom true (rr : ℂ) η) * (I * ((4 * Real.pi : ℝ) : ℂ))) = C := by
    simp only [C, c, virtDen]
    generalize Model.SM.feynmanDenom true (ll : ℂ) η = D1
    generalize Model.SM.feynmanDenom true (rr : ℂ) η = D2
    generalize Model.SM.feynmanDenom true (ss : ℂ) η = D3
    have h7 : I ^ 7 = -I := by rw [show 7 = 4 + 3 from rfl, pow_add, I_pow_four, I_pow_three]; ring
    simp only [star_mul', Complex.star_def, conj_I, conj_ofReal, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination ((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹) * h7
  constructor
  · have h := chain5_mat t H hx η (4 - 2 * ε) .metric (8 : Fin 12) c (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (fun i j l => match i, j, l with
        | false, false, false => crossMat (4 - 2 * ε) 0 (cvec K) (cvec s) (cvec r)
        | false, true, true => (H.lsq * ((4 - 2 * ε - 2) * (4 - (4 - 2 * ε))) : ℂ) • DiracModel4.γ (cvec K)
        | _, _, _ => 0) (by
        intro i j l a ha h3 _ _
        obtain ⟨n0, n1, -⟩ := rawMat_crossed H (d := 4 - 2 * ε) (k := a) (m := 12) (n := 8) hd (.inr ⟨rfl, rfl⟩)
          (cvec r) (cvec s) (cvec K) (cvec K)
        cases i
        · cases j <;> cases l
          · exact n0
          · exact rawMat_odd H _ a rfl
          · exact rawMat_odd H _ a rfl
          · exact n1
        · exact absurd rfl (h3 rfl))
    have h' : virtMat t H η (4 - 2 * ε) c .metric =
        C • crossMat (4 - 2 * ε) H.lsq (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p6, p2]
      refine congrArg₂ (· • ·) hC ?_
      simp only [hσ, smul_zero, zero_smul, zero_mul, add_zero, one_smul, crossMat]
    exact h'
  · have h := chain5_mat t H hx η (4 - 2 * ε) .momenta (8 : Fin 12) c (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (fun i j l => match i, j, l with
        | false, false, false => crossMatP (4 - 2 * ε) 0 (cvec P) (cvec K) (cvec s) (cvec r)
        | false, true, true => (H.lsq * (4 - 2 * ε - 2) : ℂ) •
            (DiracModel4.γ (cvec P) * DiracModel4.γ (cvec K) * DiracModel4.γ (cvec P))
        | _, _, _ => 0) (by
        intro i j l a ha h3 _ _
        obtain ⟨-, n0, n1, -⟩ := rawMat_momenta H (d := 4 - 2 * ε) (k := a) hd (cvec P) (cvec K) (cvec s) (cvec r)
        simp only [photonAtom, hP]
        cases i
        · cases j <;> cases l
          · refine n0.trans (congrArg some ?_)
            simp only [crossMatP, zero_mul, zero_smul, add_zero, mul_assoc]
          · exact rawMat_odd H _ a rfl
          · exact rawMat_odd H _ a rfl
          · refine n1.trans (congrArg some ?_)
            simp only [mul_smul_comm, mul_assoc]
        · exact absurd rfl (h3 rfl))
    have h' : virtMat t H η (4 - 2 * ε) c .momenta =
        C • crossMatP (4 - 2 * ε) H.lsq (cvec P) (cvec K) (cvec s) (cvec r) := by
      refine h.trans ?_
      rw [p6, p2]
      refine congrArg₂ (· • ·) hC ?_
      simp only [hσ, smul_zero, zero_smul, zero_mul, add_zero, one_smul, crossMatP]
    exact h'

set_option maxHeartbeats 1600000 in
/-- **[P5.G.d-v.15]** The pre-integrand of the exact virtual cut for every target amplitude, matrix form. -/
theorem preIntegrandD_virt_gen {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (l : List (UVSub (vertexG f))) (H : HardSplit (vertexG f)) (η : ℝ) (d : ℂ)
    {c : ℂ} (hc : c = -I / Model.SM.feynmanDenom true (sqD (exactT K R l) H (8 : Fin 12)) η) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • virtMat (exactT K R l) H η d c .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • virtMat (exactT K R l) H η d c .momenta) *
            pairMat K.T f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩) * (4 / 3)) := by
  set t := exactT K R l with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), 6, 2, 9, 4] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  have hin : innerGluonReps (Γ := vertexG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have htg : tgtGluonReps (Γ := vertexG f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := vertexG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  obtain ⟨e1, e2, hgt⟩ := gluonTermsD_uncut t H η (h := (8 : Fin 12)) rfl (fun _ => rfl) hG
  have hgt : gluonTermsD t H η (8 : Fin 12) = [(c, .label, .label), (0, e1, e2)] := by rw [hc]; exact hgt
  have L0 : quarkLineD t H η (0 : Fin 12) = fone := line_target t hins H η (by simp)
  have L4 : quarkLineD t H η (4 : Fin 12) = fone := line_target t hins H η (by simp)
  have hM : ∀ pm μT, chainMatTD t H η d pm [(0 : Fin 12), 6, 2, 9, 4] μT = virtMat t H η d c pm := by
    intro pm μT
    unfold chainMatTD
    rw [hin, htg]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [chainLineD_eq_hard t H η pm _ L0 L4]
    refine flatMatD_append_zero H d _ _ fun u hu => ?_
    simp only [chainLineD, List.map_cons, List.map_nil, List.prod_cons, zero_mul, GE.fsmul, List.mem_map] at hu
    obtain ⟨x, -, rfl⟩ := hu
    rfl
  have hv : (List.finRange (vertexG f).g.nV).find? (fun v => (vertexG f).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hcol := colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (hp := by decide) (sx := true) (sy := true) f t
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)
  obtain ⟨m0, m1⟩ := leg_exact_virt h K l H.loops
  unfold preIntegrandD
  rw [hoc, hv, show t.kin.pdf = none from hpdf]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  rw [factorTerm_exactT K R l, hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_exact_gen (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (hp := by decide) (sx := true) (sy := true)
      rfl rfl t t rfl H.loops m0 m1 hcol _)
  rw [hM, hM]
  rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.G.d-v.16] The pre-integrand of the exact virtual vertex cut for every target amplitude,** as [P5.V.1.X5.b]. The target
enters through the vector components of `Φ` and, in both modes, the axial ones. -/
theorem virt_pre_gen {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (u : List (UVSub (vertexG f))) (L : FullLoop (vertexG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {l r s K' : LC} (hl : lineMomentum R K.q (8 : Fin 12) L = l) (hr : lineMomentum R K.q (6 : Fin 12) L = r)
    (hs : lineMomentum R K.q (2 : Fin 12) L = s) (hK : lineMomentum R K.q (9 : Fin 12) L = K') {m : LC}
    (hm : m = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩) :
    preIntegrandD (exactT K R u) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      I * virtC (K.charge f) / virtDen (LC.dot l l - ρ ^ 2) (LC.dot r r - ρ ^ 2) (LC.dot s s - ρ ^ 2) η *
        ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * diracN1 ε (LC.dot r s - ρ ^ 2) K' r s (pairMat K.T f m) -
          (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 *
            diracN2 ε (LC.dot r s - ρ ^ 2) K.projectorP K' r s (pairMat K.T f m)) := by
  set H : HardSplit (vertexG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R u).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R u) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have ht := route_vertex R
  have a6 : R.loopCoeff (6 : Fin 12) j = R.loopCoeff (2 : Fin 12) j := by have := ht.eq (6 : Fin 12) j; simpa using this
  have a9 : R.loopCoeff (9 : Fin 12) j = 0 := by have := ht.eq (9 : Fin 12) j; simpa [h.pj] using this
  have a8 : R.loopCoeff (8 : Fin 12) j = -R.loopCoeff (2 : Fin 12) j := by
    have := ht.eq (8 : Fin 12) j; simpa [h.pj] using this
  have hσ : (R.loopCoeff (2 : Fin 12) j : ℂ) * (R.loopCoeff (2 : Fin 12) j : ℂ) = 1 := by
    have : R.loopCoeff (2 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := by rw [a8, neg_neg]
    rw [this]
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  have s8 : sqD (exactT K R u) H (8 : Fin 12) = ((LC.dot l l - ρ ^ 2 : ℝ) : ℂ) := by
    unfold sqD
    rw [(hprop 8).trans hl, show H.dir = Pi.single j 1 from rfl, hlc, a8, show H.lsq = -ρ ^ 2 from rfl]
    push_cast
    linear_combination (-(ρ : ℂ) ^ 2) * hσ
  obtain ⟨T1, T2⟩ := virtMat_words (exactT K R u) (fun _ => rfl) (fun _ => rfl) H rfl η hε
    (ll := LC.dot l l - ρ ^ 2) (rr := LC.dot r r - ρ ^ 2) (ss := LC.dot s s - ρ ^ 2) hσ
    ((hprop 6).trans hr) ((hprop 2).trans hs) ((hprop 9).trans hK) ((hlc 6).trans (by rw [a6])) (hlc 2)
    ((hlc 9).trans (by rw [a9]; simp)) (by rw [hH]; ring) (by rw [hH]; ring) (P := K.projectorP) rfl
  refine (preIntegrandD_virt_gen h K hpdf hG u H η (4 - 2 * ε)
    (c := -I / Model.SM.feynmanDenom true ((LC.dot l l - ρ ^ 2 : ℝ) : ℂ) η) (by rw [s8])).trans ?_
  change _ * (Matrix.trace (_ * pairMat K.T f ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
    (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩) * (4 / 3)) = _
  rw [← hm, T1, T2]
  have t1 := trace_cross_gen ε (H.lsq) K' r s (pairMat K.T f m)
  have t2 := trace_crossP_gen ε (H.lsq) K.projectorP K' r s (pairMat K.T f m)
  have hz : LC.dot r s + H.lsq = LC.dot r s - ρ ^ 2 := by rw [hH]; ring
  rw [hz] at t1 t2
  have hch : (exactT K R u).kin.charge f = K.charge f := rfl
  rw [hch, add_mul, Matrix.trace_add]
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, t1, t2, virtC]
  ring

end DISFact.NonVac
