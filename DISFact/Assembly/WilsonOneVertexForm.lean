import DISFact.Assembly.WilsonOneVertexKernel
import DISFact.Assembly.HardKernelVertexRegionForms

/-!
# [P4.h12.a3.f] Terms with the kernel of the virtual gluon between quark and Wilson line

`VirForm`: a two-loop region term with one cut line whose pre-integrand is a constant times the kernel [P4.h12.a3.k.d1], with the
eikonal `i0` at `η/(2 q̂⁻)`. Its bare value [GE.E30] is a constant times the continued limit of the common integral
[P4.h12.a3.k.d8], for every `|ε| < 1`.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.OrderTwo
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal

/-- **[P4.h12.a3.f.h1]** The Feynman denominators on the two sides have the same size. -/
theorem norm_feynmanDenom_side (b : Bool) (r η : ℝ) :
    ‖Model.SM.feynmanDenom b (r : ℂ) η‖ = ‖Model.SM.feynmanDenom true (r : ℂ) η‖ := by
  cases b
  · rw [← conj_feynmanDenom, Complex.norm_conj]
  · rfl

/-- **[P4.h12.a3.f.h2]** The kernel is integrable in `l⁻` for `y ≠ 0, 1`. -/
theorem integrable_virKer (b : Bool) (X η' : ℝ) {η : ℝ} (hη : 0 < η) (B : LF.Momentum → ℂ) {y : ℝ} (h0 : y ≠ 0) (h1 : y ≠ 1)
    (m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : Integrable fun t : ℝ => virKer b X η η' B y m kT t v ρ := by
  unfold virKer
  refine Integrable.const_mul ?_ _
  obtain ⟨c1, p1, b1⟩ := linear_denom_bound (a := 2 * y) (by simpa) (-(‖v‖ ^ 2 + ρ ^ 2)) hη
  obtain ⟨c2, p2, b2⟩ := linear_denom_bound (a := 2 * y - 2) (by
    intro h; exact h1 (by linarith)) (2 * (1 - y) * (X * m) - (‖kT - v‖ ^ 2 + ρ ^ 2)) hη
  have e1 : ∀ t : ℝ, 2 * y * t + -(‖v‖ ^ 2 + ρ ^ 2) = 2 * y * t - (‖v‖ ^ 2 + ρ ^ 2) := fun t => by ring
  have e2 : ∀ t : ℝ, (2 * y - 2) * t + (2 * (1 - y) * (X * m) - (‖kT - v‖ ^ 2 + ρ ^ 2)) =
      2 * (1 - y) * (X * m - t) - (‖kT - v‖ ^ 2 + ρ ^ 2) := fun t => by ring
  simp only [e1] at b1
  simp only [e2] at b2
  refine Integrable.mono' (g := fun t => (c1 * c2)⁻¹ * (1 + t ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul _) ?_ (Filter.Eventually.of_forall fun t => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold Model.SM.feynmanDenom
    fun_prop
  have hm : 0 < 1 + |t| := by positivity
  rw [norm_inv, norm_mul, norm_feynmanDenom_side b, norm_feynmanDenom_side b, ← mul_inv]
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  refine inv_anti₀ (by positivity) ?_
  calc c1 * c2 * (1 + t ^ 2) ≤ c1 * c2 * (1 + |t|) ^ 2 := by gcongr
    _ = (c1 * (1 + |t|)) * (c2 * (1 + |t|)) := by ring
    _ ≤ _ := mul_le_mul (b1 t) (b2 t) (by positivity) (norm_nonneg _)

/-- **[P4.h12.a3.f.h3]** The kernel is linear in the weight. -/
theorem virKer_const_mul (b : Bool) (X η η' : ℝ) (B : LF.Momentum → ℂ) (c : ℂ) (y m : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    virKer b X η η' (fun k => c * B k) y m kT t v ρ = c * virKer b X η η' B y m kT t v ρ := by
  unfold virKer; ring

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h12.a3.f.d1]** A density of the target leg at fixed `k⁺ = X`. -/
def legDens (dens : LC → ℂ) (X : ℝ) (k : LF.Momentum) : ℂ := dens ⟨X, k.1, k.2⟩

/-- **[P4.h12.a3.f.d2] The form of `T_{T,x} Γ` with one cut line and a virtual K gluon** on the side `s` of the cut: loop `o` through
the target, loop `u` the gluon loop, `y = −b ℓ_u⁺/X`, `X = k̂⁺`. -/
structure VirForm (t : Term Γ) (s : Bool) (o u : Fin Γ.g.loops) (hq : Fin Γ.g.nH) (a b : ℤ) (X qm : ℝ) (C : ℂ → ℂ)
    (dens : LC → ℂ) : Prop where
  one : OneCutLoop t o u hq a
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one u (Pi.single u 1)
  q : t.factorTerm.kin.q = ⟨-X, qm, 0⟩
  hb : b = 1 ∨ b = -1
  pre : ∀ (ℓ : LoopMomenta Γ) (m ρ η : ℝ) (ε : ℂ), -(b * (ℓ u).1) / X ≠ 0 →
    preIntegrandD t ⟨Pi.single u 1, oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * virKer s X η ((2 * qm)⁻¹ * η) (legDens dens X) (-(b * (ℓ u).1) / X) (a * (ℓ o).1) ((a : ℝ) • (ℓ o).2)
        (X * -(b * m)) ((-b : ℝ) • (ℓ u).2) ρ

namespace VirForm

variable {t : Term Γ} {s : Bool} {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {a b : ℤ} {X qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P4.h12.a3.f.h4]** The value [GE.E29l] at fixed `l⁺`, `l_T`, for `y ≠ 0, 1`. -/
theorem termEvalDBlobAt_eq (h : VirForm t s o u hq a b X qm C dens) (hX : 0 < X) (hqm : 0 < qm)
    (ℓ : LoopMomenta Γ) (ρ : ℝ) {η : ℝ} (hη : 0 < η) {ε : ℂ} (h0 : -(b * (ℓ u).1) / X ≠ 0) (h1 : -(b * (ℓ u).1) / X ≠ 1) :
    termEvalDBlobAt t true (Pi.single u 1) (-ρ ^ 2) ℓ η ε =
      ∫ τ : ℝ, virKer s X η ((2 * qm)⁻¹ * η) (fun k => vertexFormConst C qm ε * (X : ℂ)⁻¹ * legDens dens X k)
        (-(b * (ℓ u).1) / X) (a * (ℓ o).1) ((a : ℝ) • (ℓ o).2) τ ((-b : ℝ) • (ℓ u).2) ρ := by
  have hpre := fun m => h.pre ℓ m ρ η ε h0
  set y : ℝ := -(b * (ℓ u).1) / X with hy
  have hs : ∀ m : ℝ, X * -(b * m) = (-(X * b)) * m := fun m => by ring
  have ha : -(X * (b : ℝ)) ≠ 0 := by
    rcases h.hb with e | e <;> rw [e] <;> simp [hX.ne']
  have habs : |(-(X * (b : ℝ)))⁻¹| = X⁻¹ := by
    rw [abs_inv, abs_neg, abs_mul, abs_of_pos hX]
    rcases h.hb with e | e <;> rw [e] <;> simp
  have hV := integrable_virKer s X ((2 * qm)⁻¹ * η) hη (legDens dens X) h0 h1 (a * (ℓ o).1) ((a : ℝ) • (ℓ o).2)
    ((-b : ℝ) • (ℓ u).2) ρ
  have hint : Integrable fun m : ℝ => preIntegrandD t ⟨Pi.single u 1,
      oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) := by
    simp only [hpre, hs]
    exact (hV.comp_mul_left' ha).const_mul _
  have hL : 4 * Γ.g.loops = 8 := by rw [h.loops]
  have hq2 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus h.q
  refine (h.one.termEvalDBlobAt_eq (-ρ ^ 2) η ℓ ε hint).trans ?_
  rw [hq2, ite_eq_left hqm, abs_of_pos hqm]
  have hI : ∫ m : ℝ, preIntegrandD t ⟨Pi.single u 1,
      oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * ((X : ℂ)⁻¹ * ∫ τ : ℝ, virKer s X η ((2 * qm)⁻¹ * η) (legDens dens X) y (a * (ℓ o).1) ((a : ℝ) • (ℓ o).2) τ
        ((-b : ℝ) • (ℓ u).2) ρ) := by
    simp only [hpre, hs]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun τ => virKer s X η ((2 * qm)⁻¹ * η) (legDens dens X) y
      (a * (ℓ o).1) ((a : ℝ) • (ℓ o).2) τ ((-b : ℝ) • (ℓ u).2) ρ), habs, real_smul, ofReal_inv]
  refine (congrArg (fun z => _ * (_ * z)) hI).trans ?_
  simp only [virKer_const_mul]
  rw [integral_const_mul, hL]
  unfold vertexFormConst
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.a3.f.h5]** The hard loop's value [GE.E29n]. -/
theorem hardValueOne_eq (h : VirForm t s o u hq a b X qm C dens) (hX : 0 < X) (hqm : 0 < qm)
    (z : {k // k ≠ u} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg t u (Pi.single u 1) z η ε =
      vertexFormConst C qm ε *
        ∫ y : ℝ, virInt s X η ((2 * qm)⁻¹ * η) ε (legDens dens X) (y, (a : ℝ) • z ⟨o, h.one.ne⟩) := by
  have hwo : ∀ lp v, withHard u z lp v o = z ⟨o, h.one.ne⟩ := fun lp v => by simp [withHard, h.one.ne]
  have hwu : ∀ lp v, withHard u z lp v u = (lp, v) := fun lp v => by simp [withHard]
  set kk : LF.Momentum := (a : ℝ) • z ⟨o, h.one.ne⟩ with hkk
  set c : ℝ := -(b : ℝ) / X with hc
  have hc0 : c ≠ 0 := by rw [hc]; rcases h.hb with e | e <;> rw [e] <;> simp [hX.ne']
  have habs : |c⁻¹| = X := by
    rw [hc, abs_inv, abs_div, abs_neg, abs_of_pos hX]
    rcases h.hb with e | e <;> rw [e] <;> simp
  have hbb : (-b : ℝ) * (-b : ℝ) = 1 := by rcases h.hb with e | e <;> rw [e] <;> norm_num
  have hY : ∀ lp : ℝ, -((b : ℝ) * lp) / X = c * lp := fun lp => by rw [hc]; ring
  rw [hardValueOne_of_not_hasLT _ _ _ _ _ _ _ (pinPlus_dis _ h.pdf _) h.one.hard h.one.not_hasLT]
  set K : ℂ := vertexFormConst C qm ε * (X : ℂ)⁻¹ with hK
  have hae : (fun lp : ℝ => radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
      termEvalDBlobAt t true (Pi.single u 1) (-ρ ^ 2) (withHard u z lp v) η ε) =ᵐ[volume]
      fun lp => virInt s X η ((2 * qm)⁻¹ * η) ε (fun k => K * legDens dens X k) (c * lp, kk) := by
    have hz : ∀ᵐ lp : ℝ, lp ∉ ({0, c⁻¹} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
    filter_upwards [hz] with lp hlp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hlp
    have h0 : c * lp ≠ 0 := mul_ne_zero hc0 hlp.1
    have h1 : c * lp ≠ 1 := fun e => hlp.2 (eq_inv_of_mul_eq_one_right e)
    refine Eq.trans ?_ (splitDR_virKer (b := s) (X := X) (η' := (2 * qm)⁻¹ * η) (B := fun k => K * legDens dens X k)
      hη hε hε1 h0 h1 kk hbb)
    refine congrArg (radialDimReg.integral (FR.transverseDim ε) 2) (funext fun v => funext fun ρ => ?_)
    have := h.termEvalDBlobAt_eq hX hqm (withHard u z lp v) ρ hη (ε := ε)
      (by rw [hwu, hY]; exact h0) (by rw [hwu, hY]; exact h1)
    rw [this, hwu, hwo, hY]
    rfl
  rw [integral_congr_ae hae, Measure.integral_comp_mul_left
    (fun y => virInt s X η ((2 * qm)⁻¹ * η) ε (fun k => K * legDens dens X k) (y, kk)), habs, real_smul]
  have hl : ∀ y, virInt s X η ((2 * qm)⁻¹ * η) ε (fun k => K * legDens dens X k) (y, kk) =
      K * virInt s X η ((2 * qm)⁻¹ * η) ε (legDens dens X) (y, kk) := fun y => by
    unfold virInt
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hy]; unfold virPhi; ring
    · simp only [indicator_of_notMem hy, mul_zero]
  simp only [hl]
  rw [integral_const_mul, hK]
  have hpC : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp

/-- **[P4.h12.a3.f.h6]** The outer integral, for `Re ε < 0`. -/
theorem integral_hardValueOne (h : VirForm t s o u hq a b X qm C dens) (hX : 0 < X) (hqm : 0 < qm)
    (hB : LegAmp (legDens dens X)) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1) =
      vertexFormConst C qm ε * ∫ z, virInt s X η ((2 * qm)⁻¹ * η) ε (legDens dens X) z := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  rw [integral_one_loop t h.pdf h.one.ne h.one.all _
    (fun p => vertexFormConst C qm ε * ∫ y : ℝ, virInt s X η ((2 * qm)⁻¹ * η) ε (legDens dens X) (y, (a : ℝ) • p))
    fun z => h.hardValueOne_eq hX hqm z hη hε0 hε1, integral_const_mul]
  refine congrArg _ ((integral_sign_smul h.one.ha fun p =>
    ∫ y : ℝ, virInt s X η ((2 * qm)⁻¹ * η) ε (legDens dens X) (y, p)).trans ?_)
  exact (wilPhi_fubini (integrable_virInt hX hη hB (by positivity) hε hε1)).2

/-- **[P4.h12.a3.f] The bare value [GE.E30] of a term of this form**, for every `|ε| < 1`. -/
theorem termEvalDBare_eq (h : VirForm t s o u hq a b X qm C dens) (hX : 0 < X) (hqm : 0 < qm) (hB : LegAmp (legDens dens X))
    (hs : ∀ k, legDens dens X k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2) {w₀ : ℂ} {C' : ℂ → ℂ}
    (hC : ∀ ε : ℂ, ε.re < 0 → vertexFormConst C qm ε = w₀ * C' ε) {ε : ℂ} (hε : ‖ε‖ < 1) :
    termEvalDBare radialDimReg t ε = ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
      (w₀ * limCont (virU s X (legDens dens X) C') ε) := by
  have hl := limCont_vir s hX hB (κ := (2 * qm)⁻¹) (by positivity) hs (w₀ := w₀) (C := C')
    (v := fun η ε => ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1))
    (fun z hre hz η hη _ => by rw [h.integral_hardValueOne hX hqm hB hη hre hz, hC z hre]) hε
  unfold termEvalDBare
  rw [h.pct, h.ons, h.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact congrArg _ hl

end VirForm

/-- **[P4.h12.a3.f.h7]** The form of a term of a labelling, from that of its pull-back. -/
theorem VirForm.of_unrelabel {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    {t : Term (Γ.relabel σV σH)} {s : Bool} {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {a b : ℤ} {X qm : ℝ} {C : ℂ → ℂ}
    {dens : LC → ℂ} (h : VirForm t.unrelabel s o u hq a b X qm C dens) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d = preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) :
    VirForm (Γ := Γ.relabel σV σH) t s o u (σH hq) a b X qm C dens where
  one := h.one.of_unrelabel
  loops := h.loops
  pdf := h.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans h.ons
  shape := (hardShape_unrelabel t.route).trans h.shape
  q := h.q
  hb := h.hb
  pre := fun ℓ m ρ η ε h0 => (hpre _ _ _ _).trans (h.pre ℓ m ρ η ε h0)

/-! ### The densities of both flows -/

/-- **[P4.h12.a3.f.h8]** The tree densities of quark and antiquark at `k⁺ = X < P⁺` are weights and vanish at timelike momentum
(H3). -/
theorem legAmp_flow {T : TargetSubgraph nf} (hT : T.CollinearScaling) (a : Bool) (f : Fin nf) {X : ℝ} (hX : 0 < X)
    (hP : X < T.Pplus) :
    LegAmp (legDens (CtGraphs.flowDensity a T f) X) ∧
      ∀ k, legDens (CtGraphs.flowDensity a T f) X k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2 := by
  cases a
  swap
  · exact legAmp_densW hT f hX hP
  have hX2 := half_pos hX
  have hh : X / 2 < X := half_lt_self hX
  have h := LadderAmp.sum (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 4)) (X := X / 2) (P := T.Pplus) hT.three_lt_topPower
    (fun c => ((1 / 2 : ℂ) • gammaPlus) c.2.1 c.2.2) fun c _ =>
      ladderAmp_of_H3 hT hX2 (.antiquark f) (.quark f) (Fin.cons c.2.1 (Fin.cons c.2.2 finZeroElim))
        (Fin.cons c.1 (Fin.cons c.1 finZeroElim))
  have h1 : LadderAmp hT.topPower (X / 2) T.Pplus fun p y => T.treeAntiquarkDensity f ⟨p, y.1, y.2⟩ := by
    refine cast (congrArg _ (funext fun p => funext fun y => ?_)) h
    unfold TargetSubgraph.treeAntiquarkDensity
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨⟨?_, fun N => ?_⟩, fun y hne => ?_⟩
  · exact h1.cont.comp_continuous (f := fun k : LF.Momentum => ((k, X) : LF.Momentum × ℝ)) (by fun_prop)
      fun k => ⟨mem_univ _, hh, hP⟩
  · obtain ⟨C, hC0, hC⟩ := h1.decay X hP N
    exact ⟨C, hC0, hC X hh le_rfl⟩
  · change T.treeAntiquarkDensity f ⟨X, y.1, y.2⟩ ≠ 0 at hne
    unfold TargetSubgraph.treeAntiquarkDensity at hne
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have h := hT.spacelike _ _ _ _ (right_ne_zero_of_mul hj)
    have e : ∀ {M : Type} [AddCommMonoid M] (g : LC → M),
        (∑ j : Fin ([(.antiquark f, true), (.quark f, false)] : List (FieldKind nf × Bool)).length with
          (([(.antiquark f, true), (.quark f, false)] : List (FieldKind nf × Bool)).get j).2 = true,
            g ((![(⟨X, y.1, y.2⟩ : LC), ⟨X, y.1, y.2⟩] : Fin 2 → LC) j)) = g ⟨X, y.1, y.2⟩ := by
      intro M _ g
      rw [Finset.sum_filter]
      exact (Fin.sum_univ_two _).trans (by simp)
    rw [e LC.plus, e LC.minus, e LC.perp] at h
    simp only [LC.dot, real_inner_self_eq_norm_sq] at h
    linarith

end DISFact.WilsonOne
