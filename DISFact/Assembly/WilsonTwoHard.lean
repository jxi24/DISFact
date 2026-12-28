import DISFact.Assembly.WilsonTwoDirac
import DISFact.Assembly.OrderTwoSkeleton

/-!
# [P4.h12.b] Hard matrix of the DIS graphs with two target K gluons

The pair-projected hard matrix [GE.E24x] of the representative `repGraphW` [P4.h10.a.d4e] on its quark flow, for both gluons left,
both right, and one on each side of the cut: two K-gluon entries, the two uncut struck propagators, and `(2 q̂⁻)²` times the Born
matrix. Model: `pairHardMatD_adjChain` [P4.h8.w.h5].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.a10]** [P4.h12.b.3] for multiples of the five vectors. -/
theorem flatMatD_ward_two_smul {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ) (d c : ℂ)
    (P p n : Fin 4 → ℂ) (a₁ a₂ a₃ s₁ s₂ s₃ r₁ r₂ : ℂ) (hp : DiracModel4.g p p = 0) (hn : DiracModel4.g n n = 0)
    {v₁ v₂ v₃ n₁ n₂ : Fin 4 → ℂ} (h1 : n₁ = r₁ • n) (h2 : n₂ = r₂ • n) (e1 : v₁ = s₁ • (p + a₁ • n))
    (e2 : v₂ = s₂ • (p + a₂ • n)) (e3 : v₃ = s₃ • (p + a₃ • n)) :
    flatMatD H d (hardLineFive (.idx j) (.idx j) c v₁ n₁ v₂ n₂ v₃) =
        (c * (s₁ * r₁ * s₂ * r₂ * s₃) * (2 * DiracModel4.g p n) ^ 2) • photonChainMat d P p .metric ∧
      flatMatD H d (hardLineFive (.vec P) (.vec P) c v₁ n₁ v₂ n₂ v₃) =
        (c * (s₁ * r₁ * s₂ * r₂ * s₃) * (2 * DiracModel4.g p n) ^ 2) • photonChainMat d P p .momenta := by
  have w1 := ward_exchange_outer p n hp hn a₁ a₂ a₃
  have w2 := ward_exchange_inner n hn (p + a₁ • n) (p + a₂ • n) (p + a₃ • n)
  have w3 := ward_exchange_inner' p n hp hn a₁ a₂ (p + a₃ • n)
  have w4 := ward_step_two p n hp hn a₁ a₂ a₃
  simp only [← mul_assoc] at w1 w2 w3
  rw [flatMatD_metric_vec5_lT H hx, flatMatD_momenta_vec5_lT H hx, h1, h2, e1, e2, e3]
  generalize p + a₁ • n = x₁ at *
  generalize p + a₂ • n = x₂ at *
  generalize p + a₃ • n = x₃ at *
  constructor
  · simp only [map_smul, smul_mul_assoc, mul_smul_comm, w1, w2, w3, w4, photonChainMat]; module
  · simp only [map_smul, smul_mul_assoc, mul_smul_comm, w4, photonChainMat]; module

/-- **[P4.h12.b.d3]** The quark flow of `repGraphW` [P4.h10.a.d4e], as outgoing quark half-edges. -/
def wilChain (anti : Bool) : List (Fin 14) := if anti then [1, 5, 10, 7, 3] else [0, 2, 6, 9, 4]

/-- **[P4.h12.b.d4]** Denominators of the two uncut struck lines, `gᵢ` the plus momentum missing on the `i`-th line after the left
current (`c = some b`: both gluons on side `b`; `none`: one on each side). -/
noncomputable def struckDen (c : Option Bool) (qm g₁ g₂ g₃ η : ℝ) : ℂ :=
  match c with
  | some true => Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η
  | some false => Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η
  | none => Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η

/-- **[P4.h12.b.4a]** A struck momentum as the cut quark plus a multiple of the gluon direction. -/
theorem cvec_struck (g qm : ℝ) : cvec ⟨-g, qm, 0⟩ = (1 : ℂ) • (cvec ⟨0, qm, 0⟩ + (-g : ℂ) • cvec ⟨1, 0, 0⟩) := by
  funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring

/-- **[P4.h12.b.4b]** The same for the reversed momentum. -/
theorem cvec_struck_neg (g qm : ℝ) : cvec ⟨g, -qm, 0⟩ = (-1 : ℂ) • (cvec ⟨0, qm, 0⟩ + (-g : ℂ) • cvec ⟨1, 0, 0⟩) := by
  funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring

/-- **[P4.h12.b.4e]** Even powers of `i` in the coupling factors. -/
theorem I_pow_even_values : Complex.I ^ 2 = -1 ∧ Complex.I ^ 4 = 1 ∧ Complex.I ^ 6 = -1 ∧ Complex.I ^ 8 = 1 := by
  have h := Complex.I_sq
  refine ⟨h, Complex.I_pow_four, ?_, ?_⟩
  · rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, h]; norm_num
  · rw [show Complex.I ^ 8 = (Complex.I ^ 2) ^ 4 by ring, h]; norm_num

/-- **[P4.h12.b.d3a]** `repGraphW` [P4.h10.a.d4e] with its tables written out, reducible for the evaluation of the hard line. -/
abbrev wilD (f : Fin nf) (anti sx sy : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11]
      pair_invol := by decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
          .antiquark f, .gluon, .quark f, .antiquark f, .gluon, .gluon, .gluon] : Fin 14 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, sx, sy]

/-- **[P4.h12.b.4d]** It is `repGraphW`. -/
theorem wilD_eq (f : Fin nf) (anti sx sy : Bool) : wilD f anti sx sy = repGraphW f anti sx sy := rfl

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.4c1]** One case of [P4.h12.b.4]: sides `(true, false)`, antiquark flow `false`, photon mode `.metric`. -/
private theorem pairHardMatD_wilLR_quark_g (f : Fin nf) (t : Term (wilD f false true false)) (L : FullLoop (wilD f false true false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .metric (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .metric := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f false true false) = [] ∧
      tgtGluonReps (Γ := wilD f false true false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f false true false) ⟨0, L, 0, true⟩ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _)).1.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.4c2]** One case of [P4.h12.b.4]: sides `(true, false)`, antiquark flow `false`, photon mode `.momenta`. -/
private theorem pairHardMatD_wilLR_quark_P (f : Fin nf) (t : Term (wilD f false true false)) (L : FullLoop (wilD f false true false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .momenta (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .momenta := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f false true false) = [] ∧
      tgtGluonReps (Γ := wilD f false true false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f false true false) ⟨0, L, 0, true⟩ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _)).2.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 40000000 in
/-- **[P4.h12.b.4c3]** One case of [P4.h12.b.4]: sides `(true, false)`, antiquark flow `true`, photon mode `.metric`. -/
private theorem pairHardMatD_wilLR_anti_g (f : Fin nf) (t : Term (wilD f true true false)) (L : FullLoop (wilD f true true false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .metric (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .metric := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f true true false) = [] ∧
      tgtGluonReps (Γ := wilD f true true false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  trace_state
  refine (flatMatD_ward_two_smul (Γ := wilD f true true false) ⟨0, L, 0, true⟩ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _)).1.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 40000000 in
/-- **[P4.h12.b.4c4]** One case of [P4.h12.b.4]: sides `(true, false)`, antiquark flow `true`, photon mode `.momenta`. -/
private theorem pairHardMatD_wilLR_anti_P (f : Fin nf) (t : Term (wilD f true true false)) (L : FullLoop (wilD f true true false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .momenta (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .momenta := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f true true false) = [] ∧
      tgtGluonReps (Γ := wilD f true true false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f true true false) ⟨0, L, 0, true⟩ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _)).2.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.4c5]** One case of [P4.h12.b.4]: sides `(false, false)`, antiquark flow `false`, photon mode `.metric`. -/
private theorem pairHardMatD_wilRR_quark_g (f : Fin nf) (t : Term (wilD f false false false)) (L : FullLoop (wilD f false false false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .metric (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .metric := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f false false false) = [] ∧
      tgtGluonReps (Γ := wilD f false false false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f false false false) ⟨0, L, 0, true⟩ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _)).1.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.4c6]** One case of [P4.h12.b.4]: sides `(false, false)`, antiquark flow `false`, photon mode `.momenta`. -/
private theorem pairHardMatD_wilRR_quark_P (f : Fin nf) (t : Term (wilD f false false false)) (L : FullLoop (wilD f false false false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .momenta (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .momenta := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f false false false) = [] ∧
      tgtGluonReps (Γ := wilD f false false false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f false false false) ⟨0, L, 0, true⟩ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _)).2.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 40000000 in
/-- **[P4.h12.b.4c7]** One case of [P4.h12.b.4]: sides `(false, false)`, antiquark flow `true`, photon mode `.metric`. -/
private theorem pairHardMatD_wilRR_anti_g (f : Fin nf) (t : Term (wilD f true false false)) (L : FullLoop (wilD f true false false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .metric (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .metric := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f true false false) = [] ∧
      tgtGluonReps (Γ := wilD f true false false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f true false false) ⟨0, L, 0, true⟩ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _)).1.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 40000000 in
/-- **[P4.h12.b.4c8]** One case of [P4.h12.b.4]: sides `(false, false)`, antiquark flow `true`, photon mode `.momenta`. -/
private theorem pairHardMatD_wilRR_anti_P (f : Fin nf) (t : Term (wilD f true false false)) (L : FullLoop (wilD f true false false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .momenta (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .momenta := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f true false false) = [] ∧
      tgtGluonReps (Γ := wilD f true false false) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f true false false) ⟨0, L, 0, true⟩ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _)).2.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.4c9]** One case of [P4.h12.b.4]: sides `(true, true)`, antiquark flow `false`, photon mode `.metric`. -/
private theorem pairHardMatD_wilLL_quark_g (f : Fin nf) (t : Term (wilD f false true true)) (L : FullLoop (wilD f false true true))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .metric (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .metric := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f false true true) = [] ∧
      tgtGluonReps (Γ := wilD f false true true) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f false true true) ⟨0, L, 0, true⟩ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _)).1.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 4000000 in
/-- **[P4.h12.b.4c10]** One case of [P4.h12.b.4]: sides `(true, true)`, antiquark flow `false`, photon mode `.momenta`. -/
private theorem pairHardMatD_wilLL_quark_P (f : Fin nf) (t : Term (wilD f false true true)) (L : FullLoop (wilD f false true true))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .momenta (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .momenta := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f false true true) = [] ∧
      tgtGluonReps (Γ := wilD f false true true) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f false true true) ⟨0, L, 0, true⟩ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _)).2.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 40000000 in
/-- **[P4.h12.b.4c11]** One case of [P4.h12.b.4]: sides `(true, true)`, antiquark flow `true`, photon mode `.metric`. -/
private theorem pairHardMatD_wilLL_anti_g (f : Fin nf) (t : Term (wilD f true true true)) (L : FullLoop (wilD f true true true))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .metric (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .metric := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f true true true) = [] ∧
      tgtGluonReps (Γ := wilD f true true true) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f true true true) ⟨0, L, 0, true⟩ rfl _ d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _)).1.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

set_option maxHeartbeats 40000000 in
/-- **[P4.h12.b.4c12]** One case of [P4.h12.b.4]: sides `(true, true)`, antiquark flow `true`, photon mode `.momenta`. -/
private theorem pairHardMatD_wilLL_anti_P (f : Fin nf) (t : Term (wilD f true true true)) (L : FullLoop (wilD f true true true))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d .momenta (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) .momenta := by
  have hl : ∀ h, ltCoeff t 0 h = 0 := ltCoeff_zero t
  have hgl : innerGluonReps (Γ := wilD f true true true) = [] ∧
      tgtGluonReps (Γ := wilD f true true true) = [(8 : Fin 14), (11 : Fin 14)] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have er : ∀ r : ℝ, cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := fun r => by
    funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  have d1 : ∀ r : ℝ, LC.dot wilsonDir ⟨r, 0, 0⟩ = r := fun r => by simp [LC.dot, wilsonDir]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hgl, chainElemsD, wilChain, quarkLineD, vertexLineD, ctVertexLineD, ht, htr, matLine, fone, fmul, fsmul, momLine, hl,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hList,
      List.finRange_succ, Chain.sideConj, tgtGluonKEntry, hg8, hg11, h8, h11, h2, h7, h6, h10, h9, h5, sqD, d1, d2, d3]
  refine (flatMatD_ward_two_smul (Γ := wilD f true true true) ⟨0, L, 0, true⟩ rfl 0 d _ (cvec t.kin.projectorP) _ _ _ _ _ _ _ _ _ _
    hp hn (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _)).2.trans ?_
  rw [hpn]
  refine congrArg (· • _) ?_
  clear * - hrC₁ hrC₂
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring_nf
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  try simp only [i2, i4, i6, i8, map_ofNat]
  try ring

/-- **[P4.h12.b.4] Hard matrix with two target K gluons** on the quark flow, for the three placements of the gluons and both flows:
`e_f² (4π · 2q̂⁻)² / (D₁ D₂)`, the two target slots contracted with `n`, times the Born matrix. -/
theorem pairHardMatD_wilChain (f : Fin nf) (anti : Bool) (c : Option Bool)
    (t : Term (repGraphW f anti (c.getD true) (c.getD false))) (L : FullLoop (repGraphW f anti (c.getD true) (c.getD false)))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain anti) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / struckDen c qm g₁ g₂ g₃ η *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  rcases c with _ | _ | _ <;> cases anti <;> cases pm
  · exact pairHardMatD_wilLR_quark_g f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLR_quark_P f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLR_anti_g f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLR_anti_P f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilRR_quark_g f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilRR_quark_P f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilRR_anti_g f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilRR_anti_P f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLL_quark_g f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLL_quark_P f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLL_anti_g f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT
  · exact pairHardMatD_wilLL_anti_P f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d μT

end OrderTwo

end DISFact
