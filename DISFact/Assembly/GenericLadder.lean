import DISFact.Assembly.NonVacuityLadderExact
import DISFact.Assembly.NonVacuityPdfLadder

/-!
# [P5.G.b.1] The ladder cut for a general quark pair amplitude

For [P5.V.1] the target amplitude is `γ⁻ δ_{cc'}` times a density. Here the amplitude is arbitrary. The colour sum leaves the
colour trace of the amplitude, a Dirac matrix `Φ`. The hard line of the ladder is `γ(v)` for an explicit vector `v`, in both
photon modes. So only the vector components `tr(γ_μ Φ)` enter; the other Dirac components and the colour octet give `0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {f : Fin nf}

/-! ### The Dirac matrix of the target -/

/-- **[P5.G.b.1.d1]** The colour trace of the quark pair amplitude at equal momenta, a Dirac matrix. -/
noncomputable def pairMat (T : TargetSubgraph nf) (f : Fin nf) (m : LC) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun s r => ∑ i : Fin 3, T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i finZeroElim))

/-- **[P5.G.b.1.d2]** The vector component of a Dirac matrix along `v`: `tr(v̸ Φ)/2`. For `Φ = τ̸/2` it is `v·τ`. -/
noncomputable def dirDot (Φ : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) : ℂ := (DiracModel4.γ v * Φ).trace / 2

/-- **[P5.G.b.1.a1]** The vector component of `c τ̸/2`. -/
theorem dirDot_vector (c : ℂ) (τ v : Fin 4 → ℂ) :
    dirDot (c • ((1 / 2 : ℂ) • DiracModel4.γ τ)) v = c * DiracModel4.g v τ := by
  unfold dirDot
  rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, RegionReal.trace_two, smul_eq_mul, smul_eq_mul]
  ring

/-- **[P5.G.b.1.a2]** The scalar, pseudoscalar, tensor and axial Dirac matrices have no vector component. -/
theorem dirDot_other (v a b : Fin 4 → ℂ) :
    dirDot 1 v = 0 ∧ dirDot DiracModel4.γ5 v = 0 ∧ dirDot (DiracModel4.γ a * DiracModel4.γ b) v = 0 ∧
      dirDot (DiracModel4.γ a * DiracModel4.γ5) v = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := DiracModel4.trace_prod_odd [v] (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h
    unfold dirDot; rw [h, zero_div]
  · unfold dirDot
    simp [DiracModel4.γ, DiracModel4.slashM, DiracModel4.γ5, Matrix.trace, Fin.sum_univ_four]
  · have h := DiracModel4.trace_prod_odd [v, a, b] ⟨1, rfl⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    unfold dirDot; rw [h, zero_div]
  · unfold dirDot
    simp [DiracModel4.γ, DiracModel4.slashM, DiracModel4.γ5, Matrix.trace, Fin.sum_univ_four]
    ring

/-- **[P5.G.b.1.a3]** An amplitude with a traceless colour matrix (octet) has `Φ = 0`. -/
theorem pairMat_octet {T : TargetSubgraph nf} {m : LC} (A : Matrix (Fin 4) (Fin 4) ℂ) (t : Matrix (Fin 3) (Fin 3) ℂ)
    (ht : t.trace = 0) (h : ∀ (s r : Fin 4) (i i' : Fin 3), T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
      (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) = A s r * t i i') :
    pairMat T f m = 0 := by
  ext s r
  have e : pairMat T f m s r = ∑ i, A s r * t i i := by
    unfold pairMat; rw [Matrix.of_apply]; exact Finset.sum_congr rfl fun i _ => h s r i i
  rw [e]
  rw [← Finset.mul_sum, show ∑ i, t i i = 0 from ht, mul_zero]; rfl

/-- **[P5.G.b.1.a4]** `γ(cvec (0,1,0)) = γ⁺`. -/
theorem gamma_cvec_gammaPlus : DiracModel4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaPlus, DiracModel4.γ, DiracModel4.slashM, DiracModel4.η, cvec, LC.toMink, neg_div]

/-- **[P5.G.b.1.a] The target region keeps one component.** The tree density, to which the region term `T_{T}` is proportional,
is the vector component of `Φ` along `(0,1,0)`. -/
theorem treeQuarkDensity_eq_dirDot (T : TargetSubgraph nf) (f : Fin nf) (m : LC) :
    T.treeQuarkDensity f m = dirDot (pairMat T f m) (cvec ⟨0, 1, 0⟩) := by
  unfold TargetSubgraph.treeQuarkDensity dirDot
  rw [gamma_cvec_gammaPlus]
  simp only [pairMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

/-- **[P5.G.b.1.d3]** The target has the vector component `ρ(m) τ(m)` only: `Φ = ρ τ̸/2`. -/
def VectorTarget (T : TargetSubgraph nf) (f : Fin nf) (ρ : LC → ℂ) (τ : LC → LC) : Prop :=
  ∀ m, pairMat T f m = ρ m • ((1 / 2 : ℂ) • DiracModel4.γ (cvec (τ m)))

/-- **[P5.G.b.1.a5]** The old class [P5.V.1.S1.d8] is the case `τ = (1,0,0)`. -/
theorem GammaTarget.vectorTarget {T : TargetSubgraph nf} (h : GammaTarget T f) :
    VectorTarget T f (T.treeQuarkDensity f) fun _ => ⟨1, 0, 0⟩ := by
  intro m
  ext s r
  simp only [pairMat, Matrix.of_apply, h m, ite_true, gamma_cvec_plus_eq_gammaMinus, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **[P5.G.b.1.a6]** The tree density of a vector target is `ρ τ⁺`. It is `0` for `τ` along `γ⁺` and for transverse `τ`. -/
theorem VectorTarget.density {T : TargetSubgraph nf} {ρ : LC → ℂ} {τ : LC → LC} (h : VectorTarget T f ρ τ) (m : LC) :
    T.treeQuarkDensity f m = ρ m * ((τ m).plus : ℂ) := by
  rw [treeQuarkDensity_eq_dirDot, h m, dirDot_vector, g_cvec]
  simp [LC.dot]

/-! ### The hard line is a vector -/

/-- **[P5.G.b.1.d4]** The vector of the hard line, metric photon mode. -/
noncomputable def ladV1 (X D : ℝ) (r k : LC) : Fin 4 → ℂ := (2 * D : ℂ) • cvec r - (X : ℂ) • cvec k

/-- **[P5.G.b.1.d5]** The vector of the hard line, momentum photon mode, massive `P`. -/
noncomputable def ladV2 (X D : ℝ) (P r k : LC) : Fin 4 → ℂ :=
  (2 * (2 * LC.dot P k * LC.dot P r - LC.dot P P * D) : ℂ) • cvec r -
    (X : ℂ) • ((2 * LC.dot P k : ℂ) • cvec P - (LC.dot P P : ℂ) • cvec k)

/-- **[P5.G.b.1.b1]** The metric words add up to a vector. -/
theorem nest_vector (d z : ℂ) (r k : Fin 4 → ℂ) :
    nestMat d r k r + ((z * (2 - d) ^ 2) • DiracModel4.γ r + ((-(z * (2 - d) ^ 2)) • DiracModel4.γ k +
      (z * (2 - d) ^ 2) • DiracModel4.γ r)) =
      (2 - d) ^ 2 • DiracModel4.γ ((2 * (DiracModel4.g r k + z)) • r - (DiracModel4.g r r + z) • k) := by
  have hr : DiracModel4.γ r * DiracModel4.γ r = (DiracModel4.g r r) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    DiracModel4.slash_mul_self r
  have hrX : ∀ X, DiracModel4.γ r * (DiracModel4.γ r * X) = (DiracModel4.g r r) • X := fun X => by
    rw [← mul_assoc, hr, smul_mul_assoc, one_mul]
  unfold nestMat
  simp only [slash_sandwich, hr, hrX, mul_smul_comm, mul_one, map_sub, map_smul]
  module

/-- **[P5.G.b.1.b2]** The momentum words add up to a vector, massive `P`. -/
theorem rung_vector (d z : ℂ) (P r k : Fin 4 → ℂ) :
    rungMat d P r k r + ((-(z * (2 - d) * DiracModel4.g P P)) • DiracModel4.γ r +
      ((-(z * (2 - d)) * (2 * DiracModel4.g P k)) • DiracModel4.γ P + (z * (2 - d) * DiracModel4.g P P) • DiracModel4.γ k +
        (-(z * (2 - d) * DiracModel4.g P P)) • DiracModel4.γ r)) =
      (2 - d) • DiracModel4.γ ((2 * (2 * DiracModel4.g P k * DiracModel4.g P r - DiracModel4.g P P * (DiracModel4.g r k + z))) • r -
        (DiracModel4.g r r + z) • ((2 * DiracModel4.g P k) • P - DiracModel4.g P P • k)) := by
  have sq1 : ∀ a, DiracModel4.γ a * DiracModel4.γ a = (DiracModel4.g a a) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun a =>
    DiracModel4.slash_mul_self a
  have sqX : ∀ a X, DiracModel4.γ a * (DiracModel4.γ a * X) = (DiracModel4.g a a) • X := fun a X => by
    rw [← mul_assoc, sq1, smul_mul_assoc, one_mul]
  have hwX : ∀ w X, DiracModel4.γ P * (DiracModel4.γ w * (DiracModel4.γ P * X)) =
      (2 * DiracModel4.g P w) • (DiracModel4.γ P * X) - (DiracModel4.g P P) • (DiracModel4.γ w * X) := fun w X => by
    rw [← mul_assoc (DiracModel4.γ w), ← mul_assoc, slash_sandwich, sub_mul, smul_mul_assoc, smul_mul_assoc]
  have h2 : ∀ v w X, DiracModel4.γ P * (DiracModel4.γ v * (DiracModel4.γ w * (DiracModel4.γ P * X))) =
      (2 * DiracModel4.g P w) • (DiracModel4.γ P * (DiracModel4.γ v * X)) -
        ((2 * DiracModel4.g P v) • (DiracModel4.γ P * (DiracModel4.γ w * X)) -
          (DiracModel4.g P P) • (DiracModel4.γ v * (DiracModel4.γ w * X))) := fun v w X => by
    have h := DiracModel4.anticomm P w
    rw [Algebra.algebraMap_eq_smul_one] at h
    have h1 : DiracModel4.γ w * DiracModel4.γ P = (2 * DiracModel4.g P w) • 1 - DiracModel4.γ P * DiracModel4.γ w :=
      eq_sub_of_add_eq' h
    rw [← mul_assoc (DiracModel4.γ w), h1, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
      mul_assoc, hwX]
  have s3 : DiracModel4.g r P = DiracModel4.g P r := (DiracModelD.rules 4).g_symm r P
  unfold rungMat
  simp only [h2, hwX, slash_sandwich, sq1, sqX, mul_smul_comm, mul_one, mul_sub, map_sub, map_smul, smul_sub, s3]
  module

set_option maxHeartbeats 3200000 in
/-- **[P5.G.b.1.b] The hard line of the exact ladder cut is a vector**, in both photon modes. So its trace with any Dirac
matrix reads the vector component only. -/
theorem hardMat_ladder (t : Term (ladderG f)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 4) {r k P : LC} {σ : ℂ}
    {X : ℝ} (hσ : σ * σ = 1) (m6 : t.propMom (6 : Fin 12) H.loops = r) (m2 : t.propMom (2 : Fin 12) H.loops = k)
    (m4 : t.propMom (4 : Fin 12) H.loops = r) (c6 : ltCoeff t H.dir (6 : Fin 12) = σ)
    (c2 : ltCoeff t H.dir (2 : Fin 12) = σ) (c4 : ltCoeff t H.dir (4 : Fin 12) = σ)
    (hX : X = LC.dot r r + H.lsq) (hP : t.kin.projectorP = P) :
    hardMat t H η d [0, 6, 2, 4, 9] .metric =
      (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) •
        ((2 - d) ^ 2 • DiracModel4.γ (ladV1 X (LC.dot r k + H.lsq) r k)) ∧
    hardMat t H η d [0, 6, 2, 4, 9] .momenta =
      (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 / ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) •
        ((2 - d) • DiracModel4.γ (ladV2 X (LC.dot r k + H.lsq) P r k)) := by
  have s6 : sqD t H (6 : Fin 12) = X := by
    unfold sqD; rw [m6, c6, sq, hσ, hX]; push_cast; ring
  have s4 : sqD t H (4 : Fin 12) = X := by
    unfold sqD; rw [m4, c4, sq, hσ, hX]; push_cast; ring
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  rw [m6, c6] at L1
  rw [m2, c2] at L2
  rw [m4, c4] at L3
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have hf := rung_factor (t.kin.charge f) X η
  have p6 : propFac t H η (6 : Fin 12) = Chain.sideConj true I / Model.SM.feynmanDenom true X η := by
    unfold propFac; rw [s6]; rfl
  have p4 : propFac t H η (4 : Fin 12) = Chain.sideConj false I / Model.SM.feynmanDenom false X η := by
    unfold propFac; rw [s4]; rfl
  constructor
  · have h := chain5_mat t H hx η d .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (rungWord d H.lsq (cvec r) (cvec k)) (by
        intro i j l a ha _ _ _
        have n0 := rawMat_nested H (d := d) (m := 8) (n := 12) ha (by decide) (cvec r) (cvec k) (cvec r)
        obtain ⟨n1, n2, -⟩ := rawMat_nested_lT H (k := a) (m := 8) (n := 12) hd (by decide) (.inl rfl) (.inr rfl) (cvec r)
        obtain ⟨-, -, n3⟩ := rawMat_nested_lT H (k := a) (m := 8) (n := 12) hd (by decide) (.inl rfl) (.inr rfl) (cvec k)
        cases i <;> cases j <;> cases l
        · exact n0
        · exact rawMat_odd H d a rfl
        · exact rawMat_odd H d a rfl
        · exact n2
        · exact rawMat_odd H d a rfl
        · exact n3
        · exact n1
        · exact rawMat_odd H d a (by simp [ltCount, lineAtom, photonAtom, Atom.isLT, List.countP_cons]))
    have h' : hardMat t H η d [0, 6, 2, 4, 9] .metric = (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 /
        ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) • (nestMat d (cvec r) (cvec k) (cvec r) +
          ((H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ (cvec r) + ((-(H.lsq * (2 - d) ^ 2) : ℂ) • DiracModel4.γ (cvec k) +
            (H.lsq * (2 - d) ^ 2 : ℂ) • DiracModel4.γ (cvec r)))) := by
      refine h.trans ?_
      rw [p6, p4]
      refine congrArg₂ (· • ·) hf ?_
      simp only [rungWord, hσ, smul_zero, add_zero, one_smul]
      abel
    rw [h', nest_vector]
    simp only [ladV1, g_cvec, hX]
    push_cast
    rfl
  · have h := chain5_mat t H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
      (rungWordM d H.lsq (cvec P) (cvec r) (cvec k)) (by
        intro i j l a ha _ _ _
        obtain ⟨n0, n1, n2, -⟩ := rawMat_rung_massive (H := H) (k := a) hd (cvec P) (cvec r) (cvec k) (cvec r) (cvec r)
        obtain ⟨-, -, -, n3⟩ := rawMat_rung_massive (H := H) (k := a) hd (cvec P) (cvec r) (cvec k) (cvec r) (cvec k)
        simp only [photonAtom, hP]
        cases i <;> cases j <;> cases l
        · exact n0
        · exact rawMat_odd H d a rfl
        · exact rawMat_odd H d a rfl
        · exact n2
        · exact rawMat_odd H d a rfl
        · exact n3
        · exact n1
        · exact rawMat_odd H d a (by simp [ltCount, lineAtom, photonAtom, Atom.isLT, List.countP_cons]))
    have h' : hardMat t H η d [0, 6, 2, 4, 9] .momenta = (-((4 * Real.pi) ^ 2 * (t.kin.charge f : ℂ) ^ 2 /
        ((X ^ 2 + η ^ 2 : ℝ) : ℂ))) • (rungMat d (cvec P) (cvec r) (cvec k) (cvec r) +
          ((-(H.lsq * (2 - d) * DiracModel4.g (cvec P) (cvec P)) : ℂ) • DiracModel4.γ (cvec r) +
          ((-(H.lsq * (2 - d)) * (2 * DiracModel4.g (cvec P) (cvec k)) : ℂ) • DiracModel4.γ (cvec P) +
            (H.lsq * (2 - d) * DiracModel4.g (cvec P) (cvec P) : ℂ) • DiracModel4.γ (cvec k) +
            (-(H.lsq * (2 - d) * DiracModel4.g (cvec P) (cvec P)) : ℂ) • DiracModel4.γ (cvec r)))) := by
      refine h.trans ?_
      rw [p6, p4]
      refine congrArg₂ (· • ·) hf ?_
      simp only [rungWordM, hσ, smul_zero, add_zero, one_smul]
      abel
    rw [h', rung_vector]
    simp only [ladV2, g_cvec, hX]
    push_cast
    rfl

/-! ### The pre-integrand for every target -/

section Real

variable {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

set_option maxRecDepth 4000 in
/-- **[P5.G.b.1.c1]** The target sum of the exact term for every amplitude: `C_F` and the trace with `Φ`. -/
theorem sum_exact_gen (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t t' : Term (realG f p hp sx sy)) (hb : t.blobMap = none)
    (L : FullLoop (realG f p hp sx sy)) {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m)
    (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m)
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t' σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) =
        4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        M (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (spin4 (.quark f) (σ (0 : Fin 12)).1) =
      Matrix.trace (M * pairMat t.kin.T f m) * (4 / 3) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    have hl : hList (realG f p hp sx sy) (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
      simp (config := {decide := true}) [hList, List.finRange_succ]
    have a0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair (0 : Fin 12))) =
        true := hs0
    have a1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx ((realG f p hp sx sy).g.pair (1 : Fin 12))) =
        false := hs1
    unfold targetFactorEdges
    rw [hl]
    simp at a0 a1
    simp [a0, a1]
  have h1 := hcol fun s r i i' => t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) * M r s
  have htf : ∀ σ : Assign (realG f p hp sx sy), targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    have aux : ∀ b0 b1 : Bool, b0 = true → b1 = false → t.kin.T.amp [(.quark f, b0), (.antiquark f, b1)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) =
      t.kin.T.amp [(.quark f, true), (.antiquark f, false)] ![m, m]
        (Fin.cons (spin4 (.quark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.antiquark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.quark f) (σ (0 : Fin 12)).2)
          (Fin.cons (col3 (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
      rintro _ _ rfl rfl
      rfl
    rw [targetFactor_eq_on_of_edges he (by simp), ← aux _ _ hs0 hs1]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact (ite_eq_left (show (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true
          from hs0)).trans m0
      | ⟨1, _⟩ => exact (ite_eq_right (show ¬ (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = true by
          rw [hs1]; exact Bool.false_ne_true)).trans e1
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h1.trans ?_)
  · rw [htf σ, mul_assoc]
  · simp only [pairMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

/-- **[P5.G.b.1.c2]** The pre-integrand of an exact real-emission term for every amplitude. -/
theorem preIntegrandD_exact_gen (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (t : Term (realG f p hp sx sy)) (hft : t.factorTerm = t)
    (hpdf : t.kin.pdf = none) (hb : t.blobMap = none) (hins : ∀ h, t.ins h = 1)
    (H : HardSplit (realG f p hp sx sy)) (η : ℝ) (d : ℂ) {h1 h2 h3 : Fin 12}
    (hoc : openChain t = some [(0 : Fin 12), h1, h2, h3, p 1])
    (hin : innerGluonReps (Γ := realG f p hp sx sy) = [(8 : Fin 12)])
    (htg : tgtGluonReps (Γ := realG f p hp sx sy) = [])
    (hcl : closedFermionLoops (Γ := realG f p hp sx sy) = 0)
    (hgt : gluonTermsD t H η (8 : Fin 12) = [(-1, .label, .label)])
    (hcol : ∀ F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (realG f p hp sx sy) => tgtSpinOnly σ),
        colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1)
          (spin4 (.antiquark f) (σ (1 : Fin 12)).1) (col3 (.quark f) (σ (0 : Fin 12)).2)
            (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i)
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) •
          hardMat t H η d [0, h1, h2, h3, p 1] .metric +
        (photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 •
          hardMat t H η d [0, h1, h2, h3, p 1] .momenta) * pairMat t.kin.T f m) *
        (4 / 3)) := by
  have L0 : quarkLineD t H η (0 : Fin 12) = fone := line_target t hins H η (by simp)
  have L4 : quarkLineD t H η (p 1) = fone := line_target t hins H η (by simp [hp])
  have hM : ∀ pm μT, chainMatTD t H η d pm [(0 : Fin 12), h1, h2, h3, p 1] μT =
      hardMat t H η d [0, h1, h2, h3, p 1] pm := by
    intro pm μT
    unfold chainMatTD
    rw [hin, htg]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [chainLineD_eq_hard t H η pm _ L0 L4]
    rfl
  have hv : (List.finRange (realG f p hp sx sy).g.nV).find? (fun v => (realG f p hp sx sy).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  unfold preIntegrandD
  rw [hoc, hv, hpdf]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  rw [hft, hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (sum_exact_gen hs0 hs1 t t hb H.loops m0 m1 hcol _)
  rw [hM, hM]
  have h1' : (realG f p hp sx sy).g.pair (p 1) = (1 : Fin 12) := hp 1
  have key : ∀ e : Fin 12, e = 1 → spin4 ((realG f p hp sx sy).g.field e) (σ e).1 =
      spin4 (.antiquark f) (σ (1 : Fin 12)).1 := by rintro _ rfl; rfl
  exact congrArg (fun z => colorFactorD t σ * targetFactor t σ H.loops (0 : Fin 5) *
    (_ : Matrix (Fin 4) (Fin 4) ℂ) z (spin4 (.quark f) (σ (0 : Fin 12)).1)) (key _ h1')

end Real

set_option maxHeartbeats 1600000 in
/-- **[P5.G.b.1.c3]** The pre-integrand of the exact ladder cut for every amplitude, matrix form. -/
theorem preIntegrandD_ladder_gen {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (ladderG f))) (H : HardSplit (ladderG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • hardMat (exactT K R l) H η d [0, 6, 2, 4, 9] .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • hardMat (exactT K R l) H η d [0, 6, 2, 4, 9] .momenta) *
            pairMat K.T f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩) * (4 / 3)) := by
  refine preIntegrandD_exact_gen (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) (by rfl) (by rfl)
    (exactT K R l) (factorTerm_exactT K R l) hpdf rfl (fun _ => rfl) H η d
    (h1 := 6) (h2 := 2) (h3 := 4) ?_ ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl (fun _ => rfl))
    (colourSum_real (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) f _
      ![0, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (leg_exact_ladder h K l H.loops).1 (leg_exact_ladder h K l H.loops).2
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

set_option maxHeartbeats 1600000 in
/-- **[P5.G.b.1.c] The pre-integrand of the exact ladder cut for every target amplitude**, as [P5.V.1.L2.b]. The numerators are
the vector components of `Φ` along [P5.G.b.1.d4] and [P5.G.b.1.d5]. -/
theorem ladder_pre_gen {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (ladderG f))) (L : FullLoop (ladderG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r c : LC} {X D : ℝ}
    (hr : lineMomentum R K.q (6 : Fin 12) L = r) (hc : lineMomentum R K.q (2 : Fin 12) L = c)
    (hX : X = LC.dot r r - ρ ^ 2) (hD : D = LC.dot r c - ρ ^ 2) {m : LC}
    (hm : m = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
      (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩) :
    preIntegrandD (exactT K R l) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      struckC (K.charge f) ε / ((X ^ 2 + η ^ 2 : ℝ) : ℂ) *
        ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) * dirDot (pairMat K.T f m) (ladV1 X D r c) +
          (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 * dirDot (pairMat K.T f m) (ladV2 X D K.projectorP r c)) := by
  obtain ⟨a1, a2, -, a4, a5, -, -⟩ := ladder_lines h
  set H : HardSplit (ladderG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R l).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R l) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have h4 : lineMomentum R K.q (4 : Fin 12) L = r := by
    rw [← hr, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, a1, a1, a2]
  have hσ : (R.loopCoeff (6 : Fin 12) j : ℂ) * (R.loopCoeff (6 : Fin 12) j : ℂ) = 1 := by
    rw [a5]
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  obtain ⟨T1, T2⟩ := hardMat_ladder (exactT K R l) (fun _ => rfl) (fun _ => rfl) H rfl η hd (X := X) hσ
    ((hprop 6).trans hr) ((hprop 2).trans hc) ((hprop 4).trans h4) (hlc 6) ((hlc 2).trans (by rw [a4]))
    ((hlc 4).trans (by rw [a1])) (hX.trans (by rw [hH]; ring)) (P := K.projectorP) rfl
  have hD' : LC.dot r c + H.lsq = D := by rw [hD, hH]; ring
  rw [hD'] at T1 T2
  refine (preIntegrandD_ladder_gen h K hpdf l H η (4 - 2 * ε)).trans ?_
  change _ * (Matrix.trace (_ * pairMat K.T f ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
    R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩) * (4 / 3)) = _
  rw [← hm, T1, T2]
  have h1 : ∀ v, Matrix.trace (DiracModel4.γ v * pairMat K.T f m) = 2 * dirDot (pairMat K.T f m) v := fun v => by
    unfold dirDot; ring
  have hch : (exactT K R l).kin.charge f = K.charge f := rfl
  rw [hch]
  simp only [add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul, h1, smul_eq_mul, struckC]
  ring

end DISFact.NonVac
