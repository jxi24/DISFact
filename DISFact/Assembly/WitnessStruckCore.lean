import DISFact.Assembly.WitnessStruckLine
import DISFact.Assembly.LowOrderChainDirac

/-!
# The struck-line insertion inside `preIntegrand` [P5.V.d2] (B99 (A))

`Σ_σ` over the labels at the two quark-gluon vertices `p, q` of the struck line, done once for any term:
the factors of `p`, `q` and of the lines `a : x → p`, `b : p → q`, `c : q → y`, `g : p → q` (gluon) are the matrix
`L_c · γ^μ L_b γ_μ · L_a` between the labels at `x` and `y`, times the colour `Σ_A T^A T^A`
(`sum_struck_core`). Then the Dirac algebra of the cuts: `P̸ γ^μ s̸ γ_μ P̸ = −2 P² l̸` at `P = s + l`, `s² = l² = 0`
(`slash_struck_real`), against `γ^μ l̸ γ_μ = −2 l̸` for the residue rules [GE.E27s].
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Dirac algebra -/

/-- **[P5.V.d2]** `γ^μ a̸ γ_μ = −2 a̸` in four dimensions. -/
theorem contract_sandwich_slash (a : Fin 4 → ℂ) :
    ∑ μ, DiracModel4.η μ • (DiracModel4.γ (Chain.basisSlot μ) * DiracModel4.γ a *
      DiracModel4.γ (Chain.basisSlot μ)) = (-2 : ℂ) • DiracModel4.γ a := by
  have h1 := DiracModel4.contract_sandwich_slash_mul a 1
  have h2 : DiracModel4.contract (DiracTraceRules.sandwich DiracModel4.γ 1) =
      (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [DiracModel4.contract_sandwich]
    simp only [mul_one, DiracModel4.slash_mul_self, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [DiracModel4.g, DiracModel4.η, Fin.sum_univ_four, Pi.single_apply]
    norm_num
  rw [h2, DiracModel4.contract_sandwich, mul_one] at h1
  refine h1.trans ?_
  rw [one_mul, mul_smul_comm, mul_one, ← sub_smul]
  norm_num

/-- **[P5.V.d2] Numerator of the real cut:** `P̸ s̸ P̸ = P² l̸` for `P = s + l`, `s² = l² = 0`. -/
theorem slash_struck_real {P s l : Fin 4 → ℂ} (hP : P = s + l) (hs : DiracModel4.g s s = 0)
    (hl : DiracModel4.g l l = 0) :
    DiracModel4.γ P * DiracModel4.γ s * DiracModel4.γ P =
      DiracModel4.g P P • DiracModel4.γ l := by
  have hsym : DiracModel4.g l s = DiracModel4.g s l := D4.g_symm l s
  have e1 : DiracModel4.g P s = DiracModel4.g s l := by
    rw [hP, map_add, LinearMap.add_apply, hs, zero_add, hsym]
  have e2 : DiracModel4.g P P = 2 * DiracModel4.g s l := by
    rw [hP]
    simp only [map_add, LinearMap.add_apply, hs, hl, hsym]
    ring
  have h := DiracModel4.anticomm P s
  rw [e1, ← e2, Algebra.algebraMap_eq_smul_one] at h
  have h' : DiracModel4.γ P * DiracModel4.γ s =
      DiracModel4.g P P • (1 : Matrix (Fin 4) (Fin 4) ℂ) - DiracModel4.γ s * DiracModel4.γ P := by
    rw [← h]; abel
  rw [h', sub_mul, mul_assoc, DiracModel4.slash_mul_self, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, ← smul_sub, ← map_sub]
  congr 2
  rw [hP]; abel

/-! ### Sums over the labels of one half-edge -/

/-- **[P5.V.d2]** The colour `δ` of a quark line, as a matrix. -/
def colOne : Matrix (Fin 3) (Fin 3) ℂ := 1

/-- **[P5.V.d2]** Colour label of a half-edge. -/
def colOf (σ : Assign Γ) (h : Fin Γ.g.nH) : Fin 3 := col3 (Γ.g.field h) (σ h).2

/-- **[P5.V.d2]** Adjoint colour label of a half-edge. -/
def adjLab (σ : Assign Γ) (h : Fin Γ.g.nH) : Model.SM.Adj := adjOf (Γ.g.field h) (σ h).2

/-- **[P5.V.d2]** Averaging over one label changes a sum over assignments by the number of labels. -/
theorem card_mul_sum_assign (h : Fin Γ.g.nH) (F : Assign Γ → ℂ) :
    (Fintype.card (HIdx Γ h) : ℂ) * ∑ σ : Assign Γ, F σ =
      ∑ σ : Assign Γ, ∑ i : HIdx Γ h, F (Function.update σ h i) := by
  classical
  let e : (Assign Γ × HIdx Γ h) ≃ (Assign Γ × HIdx Γ h) :=
    { toFun := fun x => (Function.update x.1 h x.2, x.1 h)
      invFun := fun x => (Function.update x.1 h x.2, x.1 h)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h1 : ∑ x : Assign Γ × HIdx Γ h, F (e x).1 = ∑ x : Assign Γ × HIdx Γ h, F x.1 :=
    e.sum_comp fun x => F x.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  refine Eq.trans ?_ h1.symm
  simp [Finset.mul_sum]

/-- **[P5.V.d2]** The labels of a quark or antiquark half-edge: spin and colour. -/
theorem sum_label_quark {k : FieldKind nf} {f : Fin nf} (hk : k = .quark f ∨ k = .antiquark f)
    (F : Fin 4 → Fin 3 → ℂ) :
    (∑ i : k.spinIdx × evColor k, F (spin4 k i.1) (col3 k i.2) = ∑ s, ∑ c, F s c) ∧
      Fintype.card (k.spinIdx × evColor k) = 12 := by
  rcases hk with rfl | rfl
  · exact ⟨Fintype.sum_prod_type (fun i : Fin 4 × Fin 3 => F i.1 i.2),
      (Fintype.card_prod (Fin 4) (Fin 3)).trans (by simp)⟩
  · exact ⟨Fintype.sum_prod_type (fun i : Fin 4 × Fin 3 => F i.1 i.2),
      (Fintype.card_prod (Fin 4) (Fin 3)).trans (by simp)⟩

/-- **[P5.V.d2]** The labels of a gluon half-edge: Lorentz index and adjoint colour. -/
theorem sum_label_gluon {k : FieldKind nf} (hk : k = .gluon) (F : Fin 4 → Model.SM.Adj → ℂ) :
    (∑ i : k.spinIdx × evColor k, F (spin4 k i.1) (adjOf k i.2) = ∑ s, ∑ c, F s c) ∧
      Fintype.card (k.spinIdx × evColor k) = 32 := by
  subst hk
  refine ⟨?_, (Fintype.card_prod (Fin 4) (Fin 8)).trans (by simp)⟩
  refine (Fintype.sum_prod_type (fun i : Fin 4 × Fin 8 =>
    F i.1 (Fin.cast (by norm_num) i.2))).trans (Finset.sum_congr rfl fun s _ => ?_)
  exact (finCongr (by norm_num : 8 = 3 ^ 2 - 1)).sum_comp (fun c => F s c)

/-- **[P5.V.d2]** The sum over the labels of a quark half-edge joining two matrices. -/
theorem sum_assign_quark {h : Fin Γ.g.nH} {f : Fin nf}
    (hq : Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f) (O : Assign Γ → ℂ)
    (M N : Assign Γ → Matrix (Fin 4) (Fin 4) ℂ) (C D : Assign Γ → Matrix (Fin 3) (Fin 3) ℂ)
    (u v : Assign Γ → Fin 4) (k l : Assign Γ → Fin 3)
    (hinv : ∀ σ i, O (Function.update σ h i) = O σ ∧ M (Function.update σ h i) = M σ ∧
      N (Function.update σ h i) = N σ ∧ C (Function.update σ h i) = C σ ∧
      D (Function.update σ h i) = D σ ∧ u (Function.update σ h i) = u σ ∧
      v (Function.update σ h i) = v σ ∧ k (Function.update σ h i) = k σ ∧
      l (Function.update σ h i) = l σ) :
    12 * ∑ σ : Assign Γ, O σ * ((M σ (u σ) (spinOf σ h) * C σ (k σ) (colOf σ h)) *
        (N σ (spinOf σ h) (v σ) * D σ (colOf σ h) (l σ))) =
      ∑ σ : Assign Γ, O σ * ((M σ * N σ) (u σ) (v σ) * (C σ * D σ) (k σ) (l σ)) := by
  have h1 := card_mul_sum_assign h fun σ => O σ * ((M σ (u σ) (spinOf σ h) * C σ (k σ) (colOf σ h)) *
        (N σ (spinOf σ h) (v σ) * D σ (colOf σ h) (l σ)))
  rw [(sum_label_quark hq fun _ _ => 0).2] at h1
  refine (by simpa using h1 : _ = _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  have h2 := (sum_label_quark hq fun s c => O σ * ((M σ (u σ) s * C σ (k σ) c) *
    (N σ s (v σ) * D σ c (l σ)))).1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h2.trans ?_)
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hinv σ i
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, spinOf, colOf, Function.update_self]
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- **[P5.V.d2]** The sum over the labels of a gluon half-edge. -/
theorem sum_assign_gluon {h : Fin Γ.g.nH} (hq : Γ.g.field h = .gluon) (O : Assign Γ → ℂ)
    (K : Assign Γ → Fin 4 → Model.SM.Adj → ℂ)
    (hinv : ∀ σ i, O (Function.update σ h i) = O σ ∧ K (Function.update σ h i) = K σ) :
    32 * ∑ σ : Assign Γ, O σ * K σ (spinOf σ h) (adjLab σ h) =
      ∑ σ : Assign Γ, O σ * ∑ μ, ∑ A, K σ μ A := by
  have h1 := card_mul_sum_assign h fun σ => O σ * K σ (spinOf σ h) (adjLab σ h)
  rw [(sum_label_gluon hq fun _ _ => 0).2] at h1
  refine (by simpa using h1 : _ = _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  have h2 := (sum_label_gluon hq fun s c => O σ * K σ s c).1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h2.trans ?_)
  · obtain ⟨e1, e2⟩ := hinv σ i
    simp only [e1, e2, spinOf, adjLab, Function.update_self]
  · simp only [Finset.mul_sum]

/-! ### Factors of the two quark-gluon vertices and of the gluon line -/

/-- **[P5.V.d2]** The three half-edges at a quark-gluon vertex, by slot. -/
structure VertexLegs (Γ : CutGraph nf) (v : Fin Γ.g.nV) (f : Fin nf) (hi ho hg : Fin Γ.g.nH) :
    Prop where
  kind : Γ.g.kind v = .qqg f
  vi : Γ.g.vtx hi = v
  vo : Γ.g.vtx ho = v
  vg : Γ.g.vtx hg = v
  fi : Γ.g.field hi = .antiquark f
  fo : Γ.g.field ho = .quark f
  fg : Γ.g.field hg = .gluon
  uniq : ∀ h h', Γ.g.vtx h = v → Γ.g.vtx h' = v → Γ.g.field h = Γ.g.field h' → h = h'

/-- **[P5.V.d2]** The factor [GE.E9] of a quark-gluon vertex: `±i g_s γ^μ` times `T^A`, rows at the
outgoing quark. -/
theorem vertexFactor_qqg {v : Fin Γ.g.nV} {f : Fin nf} {hi ho hg : Fin Γ.g.nH}
    (V : VertexLegs Γ v f hi ho hg) (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (ρL ρR : Fin 4) :
    vertexFactor t σ L ρL ρR v =
      (Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) •
          DiracModel4.γ (Chain.basisSlot (spinOf σ hg))) (spinOf σ ho) (spinOf σ hi) *
        SU3.su3.t (adjLab σ hg) (colOf σ ho) (colOf σ hi) := by
  have k0 : slotHE Γ v [.antiquark f, .quark f, .gluon] 0 = some hi := by
    simpa [slotHE, slotField] using findField_zero_of_unique (Γ := Γ) V.vi V.fi fun h' a b =>
      V.uniq _ _ a V.vi (b.trans V.fi.symm)
  have k1 : slotHE Γ v [.antiquark f, .quark f, .gluon] 1 = some ho := by
    simpa [slotHE, slotField] using findField_zero_of_unique (Γ := Γ) V.vo V.fo fun h' a b =>
      V.uniq _ _ a V.vo (b.trans V.fo.symm)
  have k2 : slotHE Γ v [.antiquark f, .quark f, .gluon] 2 = some hg := by
    simpa [slotHE, slotField] using findField_zero_of_unique (Γ := Γ) V.vg V.fg fun h' a b =>
      V.uniq _ _ a V.vg (b.trans V.fg.symm)
  rw [vertexFactor_eq_mul t σ L ρL ρR v (by simp [V.kind]),
    vertexDirac_qqg t σ L ρL ρR V.kind k1 k0 k2]
  congr 1
  simp [vertexColor, V.kind, isPdfOp, Model.SM.slotKinds, Model.SM.lineRule, k0, k1, k2,
    Model.SM.qqg_color_eq, adjLab, colOf]

/-- **[P5.V.d2]** Scalar factor of a Feynman gluon line [GE.E10b] in Feynman gauge: `−1` if cut,
`∓i/(k² ± iη)` if not. -/
noncomputable def gluonScalar (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (g : Fin Γ.g.nH) : ℂ :=
  if Canon.isCut Γ g then -1 else
    Chain.sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I) /
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx g)) (LC.dot (t.propMom g L) (t.propMom g L) : ℂ) η

/-- **[P5.V.d2]** The metric in the slot basis. -/
theorem g_basisSlot (μ ν : Fin 4) :
    DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot ν) = if μ = ν then DiracModel4.η μ else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [DiracModel4.g, DiracModel4.η, Chain.basisSlot, Fin.sum_univ_four, Pi.single_apply]

/-- **[P5.V.d2]** The factor [GE.E10] of an unmarked gluon line off the target in Feynman gauge. -/
theorem lineFactor_gluon {t : Term Γ} {g : Fin Γ.g.nH} (hg : Γ.g.field g = .gluon)
    (h1 : Γ.g.kind (Γ.g.vtx g) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .target)
    (n1 : t.gnum g = .feynman) (n2 : t.gnum (Γ.g.pair g) = .feynman) (hξ : t.kin.gaugeParam = 1)
    (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ) :
    lineFactor t σ L η g = gluonScalar t L η g *
      ((if spinOf σ g = spinOf σ (Γ.g.pair g) then DiracModel4.η (spinOf σ g) else 0) *
        if adjLab σ g = adjLab σ (Γ.g.pair g) then 1 else 0) := by
  simp only [lineFactor, hg]
  rw [← mul_assoc]
  congr 1
  have b1 : (Γ.g.kind (Γ.g.vtx g) == VertexKind.target) = false := by simpa using h1
  have b2 : (Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) == VertexKind.target) = false := by simpa using h2
  simp only [gluonLineNum, gluonScalar, b1, b2, n1, n2, Bool.or_self, Bool.false_eq_true, ite_false,
    spinOf, hg]
  split_ifs <;> simp_all [g_basisSlot] <;> ring

/-! ### The sum over the labels at `p` and `q` -/

/-- **[P5.V.d2] Half-edges of the struck-line insertion:** quark lines `a` into `p`, `b` from `p` to `q`,
`c` out of `q` (outgoing half-edges along the flow) and the gluon `g` from `p` to `q`. -/
structure StruckLegs (Γ : CutGraph nf) (f : Fin nf) (p q : Fin Γ.g.nV) (a b c g : Fin Γ.g.nH) :
    Prop where
  wf : Γ.g.WellFormed
  hpq : p ≠ q
  Vp : VertexLegs Γ p f (Γ.g.pair a) b g
  Vq : VertexLegs Γ q f (Γ.g.pair b) c (Γ.g.pair g)
  fa : Γ.g.field a = .quark f
  ap : Γ.g.vtx a ≠ p
  aq : Γ.g.vtx a ≠ q
  cp : Γ.g.vtx (Γ.g.pair c) ≠ p
  cq : Γ.g.vtx (Γ.g.pair c) ≠ q
  ka : Γ.g.kind (Γ.g.vtx a) ≠ .target
  kc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target

/-- **[P5.V.d2]** Changing the label of one half-edge leaves the spin labels of the others. -/
theorem spinOf_update_ne {σ : Assign Γ} {h h' : Fin Γ.g.nH} (hn : h' ≠ h) (i : HIdx Γ h) :
    spinOf (Function.update σ h i) h' = spinOf σ h' := by
  simp [spinOf, Function.update_of_ne hn]

/-- **[P5.V.d2]** The same for the colour labels. -/
theorem colOf_update_ne {σ : Assign Γ} {h h' : Fin Γ.g.nH} (hn : h' ≠ h) (i : HIdx Γ h) :
    colOf (Function.update σ h i) h' = colOf σ h' := by
  simp [colOf, Function.update_of_ne hn]

/-- **[P5.V.d2]** The same for the adjoint labels. -/
theorem adjLab_update_ne {σ : Assign Γ} {h h' : Fin Γ.g.nH} (hn : h' ≠ h) (i : HIdx Γ h) :
    adjLab (Function.update σ h i) h' = adjLab σ h' := by
  simp [adjLab, Function.update_of_ne hn]

/-- **[P5.V.d2]** Labels at the struck-line insertion: the product of the factors of `p`, `q` and of the
lines `a, b, c, g`, with line matrices `La, Lb, Lc`, vertex couplings `κp, κq`, gluon scalar `w`. -/
noncomputable def struckBody (a b c g : Fin Γ.g.nH) (La Lb Lc : Matrix (Fin 4) (Fin 4) ℂ)
    (κp κq w : ℂ) (σ : Assign Γ) : ℂ :=
  ((κp • DiracModel4.γ (Chain.basisSlot (spinOf σ g))) (spinOf σ b) (spinOf σ (Γ.g.pair a)) *
      SU3.su3.t (adjLab σ g) (colOf σ b) (colOf σ (Γ.g.pair a))) *
    ((κq • DiracModel4.γ (Chain.basisSlot (spinOf σ (Γ.g.pair g)))) (spinOf σ c)
        (spinOf σ (Γ.g.pair b)) *
      SU3.su3.t (adjLab σ (Γ.g.pair g)) (colOf σ c) (colOf σ (Γ.g.pair b))) *
    (La (spinOf σ (Γ.g.pair a)) (spinOf σ a) *
      colOne (colOf σ (Γ.g.pair a)) (colOf σ a)) *
    (Lb (spinOf σ (Γ.g.pair b)) (spinOf σ b) *
      colOne (colOf σ (Γ.g.pair b)) (colOf σ b)) *
    (Lc (spinOf σ (Γ.g.pair c)) (spinOf σ c) *
      colOne (colOf σ (Γ.g.pair c)) (colOf σ c)) *
    (w * ((if spinOf σ g = spinOf σ (Γ.g.pair g) then DiracModel4.η (spinOf σ g) else 0) *
      if adjLab σ g = adjLab σ (Γ.g.pair g) then 1 else 0))

/-- **[P5.V.d2]** The matrix left between the labels at `x` and `y`: `L_c (γ^μ L_b γ_μ) L_a`. -/
noncomputable def struckMat (La Lb Lc : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Lc * (∑ μ, DiracModel4.η μ • (DiracModel4.γ (Chain.basisSlot μ) * Lb *
    DiracModel4.γ (Chain.basisSlot μ))) * La

/-- **[P5.V.d2]** The colour of the insertion, `Σ_A T^A T^A`. -/
noncomputable def struckCol : Matrix (Fin 3) (Fin 3) ℂ := ∑ A, SU3.su3.t A * SU3.su3.t A

set_option maxHeartbeats 1000000 in
/-- **[P5.V.d2] The label sum of the struck-line insertion**, for any other factor `O` that does not read
the labels at `p` and `q`. `12⁴ · 32²` is the number of these labels. -/
theorem sum_struck_core {f : Fin nf} {p q : Fin Γ.g.nV} {a b c g : Fin Γ.g.nH}
    (S : StruckLegs Γ f p q a b c g) (O : Assign Γ → ℂ)
    (hO : ∀ h, Γ.g.vtx h = p ∨ Γ.g.vtx h = q → ∀ σ i, O (Function.update σ h i) = O σ)
    (La Lb Lc : Matrix (Fin 4) (Fin 4) ℂ) (κp κq w : ℂ) :
    (12 ^ 4 * 32 ^ 2) * ∑ σ : Assign Γ, O σ * struckBody a b c g La Lb Lc κp κq w σ =
      ∑ σ : Assign Γ, O σ * (w * κp * κq *
        struckMat La Lb Lc (spinOf σ (Γ.g.pair c)) (spinOf σ a) *
        struckCol (colOf σ (Γ.g.pair c)) (colOf σ a)) := by
  classical
  have ne : ∀ {x y : Fin Γ.g.nH}, Γ.g.vtx x ≠ Γ.g.vtx y ∨ Γ.g.field x ≠ Γ.g.field y → x ≠ y := by
    rintro x y h rfl
    exact h.elim (fun h => h rfl) fun h => h rfl
  have a1 := S.Vp.vi
  have b1 := S.Vp.vo
  have g1 := S.Vp.vg
  have b2 := S.Vq.vi
  have c1 := S.Vq.vo
  have g2 := S.Vq.vg
  have fa' := S.Vp.fi
  have fb := S.Vp.fo
  have fg := S.Vp.fg
  have fb' := S.Vq.fi
  have fc := S.Vq.fo
  have fg' := S.Vq.fg
  have hpq := S.hpq
  have hqp := S.hpq.symm
  have ap := S.ap
  have aq := S.aq
  have cp := S.cp
  have cq := S.cq
  -- the half-edges at `p` and `q` differ from each other and from the ends `a`, `pair c`
  have n1 : b ≠ Γ.g.pair a := ne (.inr (by simp [fb, fa']))
  have n2 : g ≠ Γ.g.pair a := ne (.inr (by simp [fg, fa']))
  have n3 : c ≠ Γ.g.pair a := ne (.inl (by rw [c1, a1]; exact hqp))
  have n4 : Γ.g.pair b ≠ Γ.g.pair a := ne (.inl (by rw [b2, a1]; exact hqp))
  have n5 : Γ.g.pair g ≠ Γ.g.pair a := ne (.inl (by rw [g2, a1]; exact hqp))
  have n6 : a ≠ Γ.g.pair a := ne (.inl (by rw [a1]; exact ap))
  have n7 : Γ.g.pair c ≠ Γ.g.pair a := ne (.inl (by rw [a1]; exact cp))
  have m2 : g ≠ b := ne (.inr (by simp [fg, fb]))
  have m3 : c ≠ b := ne (.inl (by rw [c1, b1]; exact hqp))
  have m4 : Γ.g.pair b ≠ b := ne (.inl (by rw [b2, b1]; exact hqp))
  have m5 : Γ.g.pair g ≠ b := ne (.inl (by rw [g2, b1]; exact hqp))
  have m6 : a ≠ b := ne (.inl (by rw [b1]; exact ap))
  have m7 : Γ.g.pair c ≠ b := ne (.inl (by rw [b1]; exact cp))
  have k2 : g ≠ Γ.g.pair b := ne (.inl (by rw [g1, b2]; exact hpq))
  have k3 : c ≠ Γ.g.pair b := ne (.inr (by simp [fc, fb']))
  have k5 : Γ.g.pair g ≠ Γ.g.pair b := ne (.inr (by simp [fg', fb']))
  have k6 : a ≠ Γ.g.pair b := ne (.inl (by rw [b2]; exact aq))
  have k7 : Γ.g.pair c ≠ Γ.g.pair b := ne (.inl (by rw [b2]; exact cq))
  have l2 : g ≠ c := ne (.inl (by rw [g1, c1]; exact hpq))
  have l5 : Γ.g.pair g ≠ c := ne (.inr (by simp [fg', fc]))
  have l6 : a ≠ c := ne (.inl (by rw [c1]; exact aq))
  have l7 : Γ.g.pair c ≠ c := ne (.inl (by rw [c1]; exact cq))
  have j5 : Γ.g.pair g ≠ g := ne (.inl (by rw [g2, g1]; exact hqp))
  have j6 : a ≠ g := ne (.inl (by rw [g1]; exact ap))
  have j7 : Γ.g.pair c ≠ g := ne (.inl (by rw [g1]; exact cp))
  have i6 : a ≠ Γ.g.pair g := ne (.inl (by rw [g2]; exact aq))
  have i7 : Γ.g.pair c ≠ Γ.g.pair g := ne (.inl (by rw [g2]; exact cq))
  have Oa := hO _ (.inl a1)
  have Ob := hO _ (.inl b1)
  have Og := hO _ (.inl g1)
  have Ob' := hO _ (.inr b2)
  have Oc := hO _ (.inr c1)
  have Og' := hO _ (.inr g2)
  let T : Assign Γ → Matrix (Fin 3) (Fin 3) ℂ := fun σ => SU3.su3.t (adjLab σ g)
  let T' : Assign Γ → Matrix (Fin 3) (Fin 3) ℂ := fun σ => SU3.su3.t (adjLab σ (Γ.g.pair g))
  let Vp : Assign Γ → Matrix (Fin 4) (Fin 4) ℂ := fun σ =>
    κp • DiracModel4.γ (Chain.basisSlot (spinOf σ g))
  let Vq : Assign Γ → Matrix (Fin 4) (Fin 4) ℂ := fun σ =>
    κq • DiracModel4.γ (Chain.basisSlot (spinOf σ (Γ.g.pair g)))
  let W : Assign Γ → ℂ := fun σ =>
    w * ((if spinOf σ g = spinOf σ (Γ.g.pair g) then DiracModel4.η (spinOf σ g) else 0) *
      if adjLab σ g = adjLab σ (Γ.g.pair g) then 1 else 0)
  let Ec : Assign Γ → ℂ := fun σ => Lc (spinOf σ (Γ.g.pair c)) (spinOf σ c) *
    colOne (colOf σ (Γ.g.pair c)) (colOf σ c)
  let Eb : Assign Γ → ℂ := fun σ => Lb (spinOf σ (Γ.g.pair b)) (spinOf σ b) *
    colOne (colOf σ (Γ.g.pair b)) (colOf σ b)
  let Eq : Assign Γ → ℂ := fun σ => Vq σ (spinOf σ c) (spinOf σ (Γ.g.pair b)) *
    T' σ (colOf σ c) (colOf σ (Γ.g.pair b))
  have s1 := sum_assign_quark (h := Γ.g.pair a) (.inr fa') (fun σ => O σ * W σ * Ec σ * Eb σ * Eq σ)
    Vp (fun _ => La) T (fun _ => colOne) (fun σ => spinOf σ b) (fun σ => spinOf σ a)
    (fun σ => colOf σ b) (fun σ => colOf σ a) (fun σ i => by
      simp only [Oa, W, Ec, Eb, Eq, Vp, Vq, T, T', spinOf_update_ne n1, spinOf_update_ne n2,
        spinOf_update_ne n3, spinOf_update_ne n4, spinOf_update_ne n5, spinOf_update_ne n6,
        spinOf_update_ne n7, colOf_update_ne n1, colOf_update_ne n3, colOf_update_ne n4,
        colOf_update_ne n6, colOf_update_ne n7, adjLab_update_ne n2, adjLab_update_ne n5,
        and_self])
  have s2 := sum_assign_quark (h := b) (.inl fb) (fun σ => O σ * W σ * Ec σ * Eq σ)
    (fun _ => Lb) (fun σ => Vp σ * La) (fun _ => colOne) (fun σ => T σ * colOne)
    (fun σ => spinOf σ (Γ.g.pair b)) (fun σ => spinOf σ a)
    (fun σ => colOf σ (Γ.g.pair b)) (fun σ => colOf σ a) (fun σ i => by
      simp only [Ob, W, Ec, Eq, Vp, Vq, T, T', spinOf_update_ne m2,
        spinOf_update_ne m3, spinOf_update_ne m4, spinOf_update_ne m5, spinOf_update_ne m6,
        spinOf_update_ne m7, colOf_update_ne m3, colOf_update_ne m4,
        colOf_update_ne m6, colOf_update_ne m7, adjLab_update_ne m2, adjLab_update_ne m5,
        and_self])
  have s3 := sum_assign_quark (h := Γ.g.pair b) (.inr fb') (fun σ => O σ * W σ * Ec σ)
    Vq (fun σ => Lb * (Vp σ * La)) T' (fun σ => colOne * (T σ * colOne))
    (fun σ => spinOf σ c) (fun σ => spinOf σ a)
    (fun σ => colOf σ c) (fun σ => colOf σ a) (fun σ i => by
      simp only [Ob', W, Ec, Vp, Vq, T, T', spinOf_update_ne k2,
        spinOf_update_ne k3, spinOf_update_ne k5, spinOf_update_ne k6,
        spinOf_update_ne k7, colOf_update_ne k3,
        colOf_update_ne k6, colOf_update_ne k7, adjLab_update_ne k2, adjLab_update_ne k5,
        and_self])
  have s4 := sum_assign_quark (h := c) (.inl fc) (fun σ => O σ * W σ)
    (fun _ => Lc) (fun σ => Vq σ * (Lb * (Vp σ * La))) (fun _ => colOne)
    (fun σ => T' σ * (colOne * (T σ * colOne)))
    (fun σ => spinOf σ (Γ.g.pair c)) (fun σ => spinOf σ a)
    (fun σ => colOf σ (Γ.g.pair c)) (fun σ => colOf σ a) (fun σ i => by
      simp only [Oc, W, Vp, Vq, T, T', spinOf_update_ne l2, spinOf_update_ne l5,
        spinOf_update_ne l6, spinOf_update_ne l7, colOf_update_ne l6, colOf_update_ne l7,
        adjLab_update_ne l2, adjLab_update_ne l5, and_self])
  -- the gluon labels
  let K : Fin 4 → Fin 4 → Model.SM.Adj → Model.SM.Adj → Assign Γ → ℂ := fun μ ν A B σ =>
    (w * ((if μ = ν then DiracModel4.η μ else 0) * if A = B then 1 else 0)) *
      ((Lc * ((κq • DiracModel4.γ (Chain.basisSlot ν)) *
          (Lb * ((κp • DiracModel4.γ (Chain.basisSlot μ)) * La)))) (spinOf σ (Γ.g.pair c)) (spinOf σ a) *
        (colOne * (SU3.su3.t B * (colOne * (SU3.su3.t A * colOne))))
          (colOf σ (Γ.g.pair c)) (colOf σ a))
  have s5 := sum_assign_gluon (h := g) fg O
    (fun σ μ A => K μ (spinOf σ (Γ.g.pair g)) A (adjLab σ (Γ.g.pair g)) σ) (fun σ i => by
      simp only [Og, K, spinOf_update_ne j5, spinOf_update_ne j6, spinOf_update_ne j7,
        colOf_update_ne j6, colOf_update_ne j7, adjLab_update_ne j5, and_self])
  have s6 := sum_assign_gluon (h := Γ.g.pair g) fg' O
    (fun σ ν B => ∑ μ, ∑ A, K μ ν A B σ) (fun σ i => by
      simp only [Og', K, spinOf_update_ne i6, spinOf_update_ne i7,
        colOf_update_ne i6, colOf_update_ne i7, and_self])
  have e0 : ∑ σ : Assign Γ, O σ * struckBody a b c g La Lb Lc κp κq w σ =
      ∑ σ : Assign Γ, O σ * W σ * Ec σ * Eb σ * Eq σ *
        ((Vp σ (spinOf σ b) (spinOf σ (Γ.g.pair a)) * T σ (colOf σ b) (colOf σ (Γ.g.pair a))) *
          (La (spinOf σ (Γ.g.pair a)) (spinOf σ a) *
            colOne (colOf σ (Γ.g.pair a)) (colOf σ a))) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [struckBody, W, Ec, Eb, Eq, Vp, Vq, T, T']
    ring
  have e1 := Finset.sum_congr (rfl : (Finset.univ : Finset (Assign Γ)) = _) fun σ _ =>
    (by simp only [Eb]; ring : O σ * W σ * Ec σ * Eb σ * Eq σ *
        ((Vp σ * La) (spinOf σ b) (spinOf σ a) * (T σ * colOne) (colOf σ b) (colOf σ a)) =
      O σ * W σ * Ec σ * Eq σ * ((Lb (spinOf σ (Γ.g.pair b)) (spinOf σ b) *
        colOne (colOf σ (Γ.g.pair b)) (colOf σ b)) *
        ((Vp σ * La) (spinOf σ b) (spinOf σ a) * (T σ * colOne) (colOf σ b) (colOf σ a))))
  have e2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Assign Γ)) = _) fun σ _ =>
    (by simp only [Eq]; ring : O σ * W σ * Ec σ * Eq σ *
        ((Lb * (Vp σ * La)) (spinOf σ (Γ.g.pair b)) (spinOf σ a) *
          (colOne * (T σ * colOne)) (colOf σ (Γ.g.pair b)) (colOf σ a)) =
      O σ * W σ * Ec σ * ((Vq σ (spinOf σ c) (spinOf σ (Γ.g.pair b)) *
        T' σ (colOf σ c) (colOf σ (Γ.g.pair b))) *
        ((Lb * (Vp σ * La)) (spinOf σ (Γ.g.pair b)) (spinOf σ a) *
          (colOne * (T σ * colOne)) (colOf σ (Γ.g.pair b)) (colOf σ a))))
  have e3 := Finset.sum_congr (rfl : (Finset.univ : Finset (Assign Γ)) = _) fun σ _ =>
    (by simp only [Ec]; ring : O σ * W σ * Ec σ *
        ((Vq σ * (Lb * (Vp σ * La))) (spinOf σ c) (spinOf σ a) *
          (T' σ * (colOne * (T σ * colOne))) (colOf σ c) (colOf σ a)) =
      O σ * W σ * ((Lc (spinOf σ (Γ.g.pair c)) (spinOf σ c) *
        colOne (colOf σ (Γ.g.pair c)) (colOf σ c)) *
        ((Vq σ * (Lb * (Vp σ * La))) (spinOf σ c) (spinOf σ a) *
          (T' σ * (colOne * (T σ * colOne))) (colOf σ c) (colOf σ a))))
  have e4 := Finset.sum_congr (rfl : (Finset.univ : Finset (Assign Γ)) = _) fun σ _ =>
    (by simp only [K, W, Vp, Vq, T, T']; ring : O σ * W σ *
        ((Lc * (Vq σ * (Lb * (Vp σ * La)))) (spinOf σ (Γ.g.pair c)) (spinOf σ a) *
          (colOne * (T' σ * (colOne * (T σ * colOne)))) (colOf σ (Γ.g.pair c)) (colOf σ a)) =
      O σ * K (spinOf σ g) (spinOf σ (Γ.g.pair g)) (adjLab σ g) (adjLab σ (Γ.g.pair g)) σ)
  have e5 : ∀ σ : Assign Γ, ∑ ν, ∑ B, ∑ μ, ∑ A, K μ ν A B σ = w * κp * κq *
        struckMat La Lb Lc (spinOf σ (Γ.g.pair c)) (spinOf σ a) *
        struckCol (colOf σ (Γ.g.pair c)) (colOf σ a) := by
    intro σ
    have h1 : ∀ ν B, ∑ μ, ∑ A, K μ ν A B σ = w * DiracModel4.η ν *
        ((Lc * ((κq • DiracModel4.γ (Chain.basisSlot ν)) *
          (Lb * ((κp • DiracModel4.γ (Chain.basisSlot ν)) * La)))) (spinOf σ (Γ.g.pair c)) (spinOf σ a) *
        (SU3.su3.t B * SU3.su3.t B) (colOf σ (Γ.g.pair c)) (colOf σ a)) := by
      intro ν B
      rw [Finset.sum_eq_single ν (fun μ _ h => Finset.sum_eq_zero fun A _ => by simp [K, h])
        (by simp), Finset.sum_eq_single B (fun A _ h => by simp [K, h]) (by simp)]
      simp [K, mul_assoc, colOne]
    simp only [h1, ← Finset.mul_sum, ← mul_assoc]
    simp only [mul_assoc, ← Finset.sum_mul]
    have h2 : ∑ B, (SU3.su3.t B * SU3.su3.t B) (colOf σ (Γ.g.pair c)) (colOf σ a) =
        struckCol (colOf σ (Γ.g.pair c)) (colOf σ a) := by
      rw [struckCol, Matrix.sum_apply]
    have h3 : struckMat La Lb Lc = ∑ ν, DiracModel4.η ν • (Lc * (DiracModel4.γ (Chain.basisSlot ν) *
        (Lb * (DiracModel4.γ (Chain.basisSlot ν) * La)))) := by
      simp only [struckMat, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [h2, h3, Matrix.sum_apply]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ => by ring
  calc (12 ^ 4 * 32 ^ 2) * ∑ σ : Assign Γ, O σ * struckBody a b c g La Lb Lc κp κq w σ
      = 32 * (32 * (12 * (12 * (12 * (12 *
          ∑ σ : Assign Γ, O σ * struckBody a b c g La Lb Lc κp κq w σ))))) := by ring
    _ = ∑ σ : Assign Γ, O σ * ∑ ν, ∑ B, ∑ μ, ∑ A, K μ ν A B σ := by
        rw [e0, s1, e1, s2, e2, s3, e3, s4, e4, s5, s6]
    _ = _ := Finset.sum_congr rfl fun σ _ => by rw [e5 σ]

end GE

end DISFact
