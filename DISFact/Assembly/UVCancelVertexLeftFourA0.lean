import DISFact.Assembly.UVCancelVertexLeftFourShell

/-!
# The four terms on `vertexLeft`: shell limits, and `A₀` of `T_{0,3} b`, `T_{0} T_{0,3} b` (B62 V9.2 c, V9.3 b)
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v104a]** Equal data. -/
theorem LF.LineForm.congr {σ : ℝ} {G : (EuclideanSpace ℝ (Fin 2)) → ℝ → ℂ} {a a' : Fin 3 → ℝ} {b b' : (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : LF.LineForm σ G a b N) (ha : a = a') (hb : b = b') : LF.LineForm σ G a' b' N := by
  subst ha hb; exact h

/-- **[R.15a.3.p2.v104b] The conclusion of V9.2 c:** at `ε = 0`, `l_reg² = 0` the pointwise UV input has the value
form, and for large `tt` the shell average [GE.E30c] tends to the shell value as `η → 0⁺` and [GE.E30a] is the shell
value. -/
structure GE.ShellForm {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ)
    (σ : ℝ) (a B c : Fin 3 → ℝ) (w : Fin 3 → (EuclideanSpace ℝ (Fin 2))) (N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]) : Prop where
  form : LF.LineForm σ (GE.uvBarPoint t u ℓ 0 0) a (LF.circleB B c w) N
  slope : ∀ j, a j ≠ 0
  apart : LF.PolesApart a B c w
  shell : ∀ᶠ tt in atTop, Tendsto (fun η => GE.uvBarShell t u ℓ 0 tt η 0) (𝓝[>] 0)
    (𝓝 (LF.shellSum σ a (LF.circleB B c w) N tt))
  input : ∀ᶠ tt in atTop, GE.uvBarInput t u ℓ 0 tt = LF.shellSum σ a (LF.circleB B c w) N tt

/-- **[R.15a.3.p2.v104b]** From the value form, nonzero slopes and separated poles. -/
theorem GE.ShellForm.of {nf : ℕ} {Γ : CutGraph nf} {t : GE.Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ}
    {σ : ℝ} {a B c : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (h : LF.LineForm σ (GE.uvBarPoint t u ℓ 0 0) a (LF.circleB B c w) N) (ha : ∀ j, a j ≠ 0)
    (hP : LF.PolesApart a B c w) : GE.ShellForm t u ℓ σ a B c w N :=
  ⟨h, ha, hP, GE.tendsto_uvBarShell_of_lineForm h ha hP, GE.uvBarInput_zero_of_lineForm h ha hP⟩

/-- **[R.15a.3.p2.v104c]** `δ = s x ℓ_o⁻`: the minus component of the quark line `2` that `ℓ_o` brings, times the sign
`s` of `ℓ_u` on it. -/
noncomputable def vertexLeftDelta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (m : ℝ) : ℝ :=
  t.route.loopCoeff 2 u * (t.route.loopCoeff 7 o * m)

/-- **[R.15a.3.p2.v104c]** `e = s r q⁻`, with the `q` of the factors of the term. -/
noncomputable def vertexLeftE (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (u : Fin (CtGraphs.vertexLeft f).g.loops) : ℝ :=
  t.route.loopCoeff 2 u * (t.route.qCoeff 7 * t.factorTerm.kin.q.minus)

/-- **[R.15a.3.p2.v104d] The outer points of V9.2:** `k⁻ ≠ 0`, `q⁻ ≠ 0`, `k⁻ + q⁻ ≠ 0`, `q⁺ ≠ 0`. -/
def VertexLeftOuter (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (m : ℝ) : Prop :=
  vertexLeftDelta f t o u m ≠ 0 ∧ vertexLeftE f t u ≠ 0 ∧
    vertexLeftDelta f t o u m + vertexLeftE f t u ≠ 0 ∧ (t.route.qCoeff 7 : ℝ) * t.factorTerm.kin.q.plus ≠ 0

/-- **[R.15a.3.p2.v104d] The values of `l⁻` of V9.2:** `l⁻` differs from `0`, `k⁻`, `−q⁻`, `k⁻ + q⁻` up to signs. -/
def VertexLeftInner (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (m l : ℝ) : Prop :=
  l ≠ 0 ∧ l + vertexLeftE f t u ≠ 0 ∧ l + vertexLeftDelta f t o u m ≠ 0 ∧
    l + vertexLeftDelta f t o u m + vertexLeftE f t u ≠ 0

/-- **[R.15a.3.p2.v104d]** Almost every `l⁻` is allowed. -/
theorem ae_vertexLeftInner (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (m : ℝ) : ∀ᵐ l : ℝ, VertexLeftInner f t o u m l := by
  have h : ∀ c : ℝ, ∀ᵐ l : ℝ, l ≠ c := fun c => compl_mem_ae_iff.mpr (measure_singleton c)
  filter_upwards [h 0, h (-vertexLeftE f t u), h (-vertexLeftDelta f t o u m),
    h (-(vertexLeftDelta f t o u m + vertexLeftE f t u))] with l h1 h2 h3 h4
  exact ⟨h1, fun h => h2 (by linarith), fun h => h3 (by linarith), fun h => h4 (by linarith)⟩

/-- **[R.15a.3.p2.v104d]** Almost every outer loop momentum is allowed, for `q⁺, q⁻ ≠ 0`. -/
theorem ae_vertexLeftOuter (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route 1 o u) (hq7 : t.route.qCoeff 7 = 1)
    (hp : t.factorTerm.kin.q.plus ≠ 0) (hm : t.factorTerm.kin.q.minus ≠ 0) :
    ∀ᵐ z : LF.Momentum, VertexLeftOuter f t o u z.1 := by
  have hs : (t.route.loopCoeff 2 u : ℝ) ≠ 0 := by
    have : t.route.loopCoeff 2 u = 1 ∨ t.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> rw [h] <;> norm_num
  have hx : (t.route.loopCoeff 7 o : ℝ) ≠ 0 := by
    have : t.route.loopCoeff 7 o = 1 ∨ t.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [h] <;> norm_num
  have h : ∀ c : ℝ, ∀ᵐ l : ℝ, l ≠ c := fun c => compl_mem_ae_iff.mpr (measure_singleton c)
  have h' : ∀ c : ℝ, ∀ᵐ z : LF.Momentum, z.1 ≠ c := fun c =>
    Measure.quasiMeasurePreserving_fst.ae (h c)
  have he : vertexLeftE f t u ≠ 0 := by
    unfold vertexLeftE
    rw [hq7]
    exact mul_ne_zero hs (mul_ne_zero (by norm_num) hm)
  filter_upwards [h' 0, h' (-(t.factorTerm.kin.q.minus / t.route.loopCoeff 7 o))] with z h1 h2
  refine ⟨mul_ne_zero hs (mul_ne_zero hx h1), he, fun h3 => h2 ?_, ?_⟩
  · unfold vertexLeftDelta vertexLeftE at h3
    rw [hq7, ← mul_add] at h3
    have := (mul_eq_zero.mp h3).resolve_left hs
    push_cast at this
    field_simp
    linarith
  · rw [hq7]
    exact mul_ne_zero (by norm_num) hp

/-- **[R.15a.3.p2.v104e] V9.2 c for the exact term `b`** on `vertexLeft`. -/
theorem vertexLeft_shellForm_exact (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hh : b.hardPlus = none) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
    (ho : VertexLeftOuter f b o u (ℓ o).1) (hi : VertexLeftInner f b o u (ℓ o).1 (ℓ u).1) :
    let l := (ℓ u).1
    let δ := vertexLeftDelta f b o u (ℓ o).1
    let e := vertexLeftE f b u
    ∃ B w N, GE.ShellForm b u ℓ 1 ![2 * l, 2 * (l + δ + e), 2 * (l + δ)] B ![1, 1, 1] w N ∧
      (LF.circleB B ![1, 1, 1] w = fun v j =>
        GE.lineB b.factorTerm o u ℓ v (GE.exactPlus b 7 o ℓ) 0 (vertexLeftLines j)) ∧
      ∀ v (y : ℝ), (N v).eval (y : ℂ) = GE.exactFactor b 7 o ℓ * (vertexLeftKappa f b.factorTerm *
        vertexLeftEntry f b o u ℓ (GE.exactPlus b 7 o ℓ) (vertexLeftNumMat f b.factorTerm
          ⟨Pi.single u 1, GE.frameLoops o u ℓ v (GE.exactPlus b 7 o ℓ) y, 0, true⟩ (4 - 2 * 0))) := by
  intro l δ e
  obtain ⟨N, hN, hn⟩ := vertexLeft_uvBarPoint_exact f b hp hpdf hins hres h4 h9 hξ hv (hl 7) hh hC ℓ 0 0
    (Or.inr rfl)
  have hid : ∀ h L j, (b.factorTerm.lsub h).apply L j = L j := fun h L j => by
    change (b.lsub h).apply L j = _
    rw [hl, GE.MomSub.id_apply]
  have hid' : ∀ h L, (b.factorTerm.lsub h).apply L o =
      ⟨(L o).plus, 1 * (L o).minus, (1 : ℝ) • (L o).perp⟩ := fun h L => by
    rw [hid, one_mul, one_smul]
  obtain ⟨ea, eb⟩ := vertexLeft_cross_denoms f b.factorTerm hC hq2 hq4 hq5 1 (fun L => hid 4 L u)
    (fun L => hid 2 L u) (hid' 2) (fun L => hid 5 L u) (hid' 5) ℓ (GE.exactPlus b 7 o ℓ)
  have ea' := ea.trans (show _ = ![2 * l, 2 * (l + δ + e), 2 * (l + δ)] by
    simp only [one_mul]; rfl)
  refine ⟨_, _, N, GE.ShellForm.of (hN.congr ea' eb) (fun j => ?_)
    (LF.polesApart_three ho.2.1 ho.2.2.1 hi.1 (Or.inl ho.1)), eb.symm, hn⟩
  fin_cases j
  exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero hi.2.2.2,
    mul_ne_zero two_ne_zero hi.2.2.1]

/-- **[R.15a.3.p2.v104f]** The `v`-independent numerator of `T_{0,3} b`, `T_{0} T_{0,3} b` with all factors, at `d = 4`. -/
noncomputable def vertexLeftPairCoeff (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) : ℂ :=
  vertexLeftHardFactor f t * vertexLeftPairConst f t o u ℓ 4

/-- **[R.15a.3.p2.v104f]** It is linear in `y`. -/
theorem vertexLeft_pairNum_eq (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (o u : Fin (CtGraphs.vertexLeft f).g.loops) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    C (vertexLeftHardFactor f t) * vertexLeftPairNum f t o u ℓ (4 - 2 * 0) =
      C (vertexLeftPairCoeff f t o u ℓ * ((t.route.loopCoeff 2 u : ℤ) : ℝ)) * X +
        C (vertexLeftPairCoeff f t o u ℓ * (-(t.route.qCoeff 7 * t.factorTerm.kin.q.plus) : ℝ)) := by
  rw [mul_zero, sub_zero]
  simp only [vertexLeftPairNum, vertexLeftPairCoeff, C_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v104g] V9.2 c for the three region terms** `T_{0} b`, `T_{0,3} b`, `T_{0} (T_{0,3} b)` on
`vertexLeft`. In the last one, and in the first, two lines have the same slope (`δ` drops out). -/
theorem vertexLeft_shellForm_regions (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) :
    let T₀ := GE.pairRegionTerm (.quark 0 1) {0} b
    let T₁ := GE.pairRegionTerm (.quark 2 1) {0, 3} b
    let T₀₁ := GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)
    let l := (ℓ u).1
    let δ := vertexLeftDelta f T₁ o u (ℓ o).1
    let e := vertexLeftE f T₁ u
    VertexLeftOuter f T₁ o u (ℓ o).1 → VertexLeftInner f T₁ o u (ℓ o).1 l →
      (∃ B w N, GE.ShellForm T₀ u ℓ 1 ![2 * l, 2 * (l + 0 + e), 2 * (l + 0)] B ![1, 1, 1] w N ∧
        (LF.circleB B ![1, 1, 1] w = fun v j => GE.lineB T₀.factorTerm o u ℓ v
          (-(T₀.route.loopCoeff 7 o * (T₀.route.qCoeff 7 * T₀.factorTerm.kin.q.plus))) 0 (vertexLeftLines j)) ∧ ∀ v (y : ℝ), (N v).eval (y : ℂ) = vertexLeftHardFactor f T₀ *
        (vertexLeftKappa f T₀.factorTerm * vertexLeftTrace f T₀ o u ℓ
          (-(T₀.route.loopCoeff 7 o * (T₀.route.qCoeff 7 * T₀.factorTerm.kin.q.plus)))
          (vertexLeftNumMat f T₀.factorTerm ⟨Pi.single u 1, GE.frameLoops o u ℓ v
            (-(T₀.route.loopCoeff 7 o * (T₀.route.qCoeff 7 * T₀.factorTerm.kin.q.plus))) y, 0, true⟩ (4 - 2 * 0)))) ∧
      (∃ B w, GE.ShellForm T₁ u ℓ 1 ![2 * l, 2 * e, 2 * (l + δ)] B ![1, 0, 1] w
        (fun _ => C (vertexLeftHardFactor f T₁) * vertexLeftPairNum f T₁ o u ℓ (4 - 2 * 0))) ∧
      ∃ B₂, B₂ ≠ 0 ∧ GE.ShellForm T₀₁ u ℓ 1 ![2 * l, 2 * e, 2 * (l + 0)] ![0, 0, B₂] ![1, 0, 1] (fun _ => 0)
        (fun _ => C (vertexLeftHardFactor f T₀₁) * vertexLeftPairNum f T₀₁ o u ℓ (4 - 2 * 0)) := by
  intro T₀ T₁ T₀₁ l δ e ho hi
  obtain ⟨io, iu, ia⟩ := vertexLeft_inflow f b.route hC
  obtain ⟨r0, r1, r01⟩ := vertexLeft_uvBarPoint_regions_line f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2
    hq4 hq5 ℓ 0 0
  obtain ⟨N, r0, hn⟩ := r0 (Or.inr rfl)
  have hid : ∀ h L j, (b.lsub h).apply L j = L j := fun h L j => by rw [hl, GE.MomSub.id_apply]
  have hc0 : ∀ x : LC, LC.collinearProj x = ⟨x.plus, 0 * x.minus, (0 : ℝ) • x.perp⟩ := fun x => by
    rw [zero_mul, zero_smul]; rfl
  have c0 : ∀ (h : Fin 12), h = 2 ∨ h = 4 ∨ h = 5 ∨ h = 7 →
      (CtGraphs.vertexLeft f).g.vtx h ∉ ({0} : Finset (Fin 5)) ∧
        (CtGraphs.vertexLeft f).g.vtx ((CtGraphs.vertexLeft f).g.pair h) ∉ ({0} : Finset (Fin 5)) := by
    rintro h (rfl | rfl | rfl | rfl) <;> simp
  have a0 : ∀ (t : GE.Term (CtGraphs.vertexLeft f)) (_ : t.route = b.route) (h : Fin 12) (L),
      (h = 2 ∨ h = 4 ∨ h = 5 ∨ h = 7) →
      ((GE.pairRegionTerm (.quark 0 1) {0} t).lsub h).apply L o = LC.collinearProj ((t.lsub h).apply L o) ∧
        ((GE.pairRegionTerm (.quark 0 1) {0} t).lsub h).apply L u = (t.lsub h).apply L u := by
    intro t ht h L hh
    rw [GE.pairRegionTerm_lsub_apply, GE.pairRegionTerm_lsub_apply, ht, if_pos ⟨c0 h hh, io⟩,
      if_neg fun h => iu h.2]
    exact ⟨rfl, rfl⟩
  have a1 : ∀ (h : Fin 12) L j, (T₁.lsub h).apply L j =
      if (h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 11) then LC.collinearProj (L j) else L j := by
    intro h L j
    rw [GE.pairRegionTerm_lsub_apply, hid]
    simp only [ia j, and_true]
    refine if_congr ?_ rfl rfl
    fin_cases h <;> simp
  have a1n : ∀ (h : Fin 12) L j, (h = 2 ∨ h = 4) → (T₁.lsub h).apply L j = L j := by
    rintro h L j (rfl | rfl) <;> rw [a1] <;> simp
  have a1p : ∀ (h : Fin 12) L j, (h = 5 ∨ h = 7) → (T₁.lsub h).apply L j = ⟨(L j).plus, 0, 0⟩ := by
    rintro h L j (rfl | rfl) <;> rw [a1] <;> simp [LC.collinearProj]
  have hproj : ∀ p : ℝ, LC.collinearProj ⟨p, 0, 0⟩ = ⟨p, 0, 0⟩ := fun p => rfl
  have hP : ∀ x P : ℝ, x * x = 1 → x * -(x * P) = -P := fun x P h => by linear_combination -P * h
  have hx : ((b.route.loopCoeff 7 o : ℤ) : ℝ) * (b.route.loopCoeff 7 o : ℤ) = 1 := by
    have : b.route.loopCoeff 7 o = 1 ∨ b.route.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> rw [h] <;> norm_num
  have hs : ((b.route.loopCoeff 2 u : ℤ) : ℝ) ≠ 0 := by
    have : b.route.loopCoeff 2 u = 1 ∨ b.route.loopCoeff 2 u = -1 := hC.tu
    rcases this with h | h <;> rw [h] <;> norm_num
  -- the constant of line `2` for the terms with `T_{0}`
  have hB : 2 * ((b.route.loopCoeff 7 o : ℝ) * -((b.route.loopCoeff 7 o : ℝ) *
      ((b.route.qCoeff 7 : ℝ) * T₁.factorTerm.kin.q.plus))) *
        (0 * ((b.route.loopCoeff 7 o : ℝ) * (ℓ o).1) + (b.route.loopCoeff 2 u : ℝ) * (ℓ u).1) -
          ‖(0 * (b.route.loopCoeff 7 o : ℝ)) • (ℓ o).2‖ ^ 2 ≠ 0 := by
    rw [hP _ _ hx]
    simp only [zero_mul, zero_add, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (neg_ne_zero.mpr ho.2.2.2)) (mul_ne_zero hs hi.1)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ea, eb⟩ := vertexLeft_cross_denoms f T₀.factorTerm hC hq2 hq4 hq5 0
      (fun L => ((a0 b rfl 4 L (by simp)).2.trans (hid _ _ _)))
      (fun L => ((a0 b rfl 2 L (by simp)).2.trans (hid _ _ _)))
      (fun L => (a0 b rfl 2 L (by simp)).1.trans ((congrArg _ (hid _ _ _)).trans (hc0 _)))
      (fun L => ((a0 b rfl 5 L (by simp)).2.trans (hid _ _ _)))
      (fun L => (a0 b rfl 5 L (by simp)).1.trans ((congrArg _ (hid _ _ _)).trans (hc0 _))) ℓ
      (-(T₀.route.loopCoeff 7 o * (T₀.route.qCoeff 7 * T₀.factorTerm.kin.q.plus)))
    have ea' := ea.trans (show _ = ![2 * l, 2 * (l + 0 + e), 2 * (l + 0)] by
      simp only [zero_mul]; rfl)
    refine ⟨_, _, N, GE.ShellForm.of (LF.LineForm.congr r0 ea' eb) (fun j => ?_)
      (LF.polesApart_three ho.2.1 (by rw [zero_add]; exact ho.2.1) hi.1
        (Or.inr ⟨rfl, by simp, fun h => hB h.symm⟩)), eb.symm, hn⟩
    fin_cases j
    exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero (by rw [add_zero]; exact hi.2.1),
      mul_ne_zero two_ne_zero (by rw [add_zero]; exact hi.1)]
  · obtain ⟨ea, eb⟩ := vertexLeft_pair_denoms f T₁.factorTerm hC hq2 hq4 hq5 1
      (fun L => a1n 4 L u (by simp)) (fun L => a1n 2 L u (by simp))
      (fun L => (a1n 2 L o (by simp)).trans (by rw [one_mul, one_smul]))
      (fun L => a1p 7 L o (by simp)) (fun L j => a1p 5 L j (by simp)) ℓ
    have ea' := ea.trans (show _ = ![2 * l, 2 * e, 2 * (l + δ)] by simp only [one_mul]; rfl)
    refine ⟨_, _, GE.ShellForm.of (LF.LineForm.congr r1 ea' eb) (fun j => ?_)
      (LF.polesApart_pair ho.2.1 hi.1 (Or.inl ho.1))⟩
    fin_cases j
    exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero ho.2.1,
      mul_ne_zero two_ne_zero hi.2.2.1]
  · have a01 : ∀ (h : Fin 12) L, (h = 5 ∨ h = 7) → (T₀₁.lsub h).apply L o = ⟨(L o).plus, 0, 0⟩ :=
      fun h L hh => (a0 T₁ rfl h L (by tauto)).1.trans ((congrArg _ (a1p h L o hh)).trans (hproj _))
    obtain ⟨ea, eb⟩ := vertexLeft_pair_denoms f T₀₁.factorTerm hC hq2 hq4 hq5 0
      (fun L => (a0 T₁ rfl 4 L (by simp)).2.trans (a1n 4 L u (by simp)))
      (fun L => (a0 T₁ rfl 2 L (by simp)).2.trans (a1n 2 L u (by simp)))
      (fun L => (a0 T₁ rfl 2 L (by simp)).1.trans ((congrArg _ (a1n 2 L o (by simp))).trans (hc0 _)))
      (fun L => a01 7 L (by simp))
      (fun L j => (hC.all j).elim (fun h => h ▸ a01 5 L (by simp))
        fun h => h ▸ (a0 T₁ rfl 5 L (by simp)).2.trans (a1p 5 L u (by simp))) ℓ
    have ea' := ea.trans (show _ = ![2 * l, 2 * e, 2 * (l + 0)] by simp only [zero_mul]; rfl)
    have hw : ∀ (s : ℝ) (x : ℝ), (![0, 0, -(2 * s) • (0 * x) • (ℓ o).2] : Fin 3 → (EuclideanSpace ℝ (Fin 2))) = fun _ => 0 := by
      intro s x; funext j; fin_cases j <;> simp
    rw [hw] at eb
    refine ⟨_, hB, GE.ShellForm.of (LF.LineForm.congr r01 ea' eb) (fun j => ?_)
      (LF.polesApart_pair ho.2.1 hi.1 (Or.inr ⟨rfl, rfl, fun h => hB h.symm⟩))⟩
    fin_cases j
    exacts [mul_ne_zero two_ne_zero hi.1, mul_ne_zero two_ne_zero ho.2.1,
      mul_ne_zero two_ne_zero (by rw [add_zero]; exact hi.1)]

/-! ### `A₀` of the two terms with a linear numerator -/

/-- **[R.15a.3.p2.v105a] `A₀` for three lines of which one does not see `v`**, linear numerator free of `v`: a step
function of `l⁻`, nonzero only between the zeros of the two other slopes. Any graph, both sides of the cut. -/
theorem GE.ShellForm.uvLogCoeff_pair {nf : ℕ} {Γ : CutGraph nf} {t : GE.Term Γ} {u : Fin Γ.g.loops}
    {ℓ : LoopMomenta Γ} {σ l δ e : ℝ} {B : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} {n₀ n₁ : ℂ}
    (h : GE.ShellForm t u ℓ σ ![2 * l, 2 * e, 2 * (l + δ)] B ![1, 0, 1] w (fun _ => C n₁ * X + C n₀))
    (he : e ≠ 0) (hδ : δ ≠ 0) :
    uvLogCoeff (GE.uvBarInput t u ℓ 0) = 2 * Real.pi * Complex.I * n₁ / (4 * e * δ) *
      ((if σ * (2 * l) < 0 then 1 else 0) - (if σ * (2 * (l + δ)) < 0 then 1 else 0)) := by
  rw [GE.uvLogCoeff_of_lineForm h.form h.slope h.apart
    (LF.tendsto_mul_shellSum_linear B w n₀ n₁ h.slope (LF.pair_scaled_ne he hδ)),
    LF.lineSum_step h.slope (fun h' => hδ (by simp at h'; linarith))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 2
  push_cast
  ring

/-- **[R.15a.3.p2.v105b] `A₀ = 0`** if the two lines that see `v` have the same slope. -/
theorem GE.ShellForm.uvLogCoeff_same {nf : ℕ} {Γ : CutGraph nf} {t : GE.Term Γ} {u : Fin Γ.g.loops}
    {ℓ : LoopMomenta Γ} {σ l e B : ℝ} {n₀ n₁ : ℂ}
    (h : GE.ShellForm t u ℓ σ ![2 * l, 2 * e, 2 * (l + 0)] ![0, 0, B] ![1, 0, 1] (fun _ => 0)
      (fun _ => C n₁ * X + C n₀)) (hB : B ≠ 0) : uvLogCoeff (GE.uvBarInput t u ℓ 0) = 0 :=
  GE.uvLogCoeff_of_lineForm h.form h.slope h.apart
    (LF.tendsto_mul_shellSum_same n₀ n₁ h.slope (by simp) hB)

/-- **[R.15a.3.p2.v105] V9.3 b: `∫ dl⁻ A₀` of `T_{0,3} b` and `T_{0} (T_{0,3} b)` on `vertexLeft`**, at an outer point of
[R.15a.3.p2.v104d]: for `T_{0,3} b` it is `iπ K s/(2 e)`, `K` the coefficient [R.15a.3.p2.v104f] and `e = s r q⁻`,
finite and without `k⁻`; for `T_{0} (T_{0,3} b)` it is `0`, because `A₀ = 0` for almost every `l⁻`. -/
theorem vertexLeft_integral_uvLogCoeff_pair (f : Fin th.nf) (b : GE.Term (CtGraphs.vertexLeft f))
    (hp : b.pairProj = []) (hpdf : b.kin.pdf = none) (hins : ∀ h, b.ins h = 1)
    (hres : ∀ e, b.res e = none) (h4 : b.gnum 4 = .feynman) (h9 : b.gnum 9 = .feynman)
    (hξ : b.kin.gaugeParam = 1) (hv : b.vsub 0 = GE.MomSub.id _) (hl : ∀ h, b.lsub h = GE.MomSub.id _) (hv4 : b.vsub 4 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) b.route 1 o u)
    (hq2 : b.route.qCoeff 2 = 0) (hq4 : b.route.qCoeff 4 = 0)
    (hq5 : b.route.qCoeff 5 = b.route.qCoeff 7) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (x : (EuclideanSpace ℝ (Fin 2))) :
    let T₁ := GE.pairRegionTerm (.quark 2 1) {0, 3} b
    let T₀₁ := GE.pairRegionTerm (.quark 0 1) {0} (GE.pairRegionTerm (.quark 2 1) {0, 3} b)
    VertexLeftOuter f T₁ o u (ℓ o).1 →
      (∫ l : ℝ, uvLogCoeff (GE.uvBarInput T₁ u (Function.update ℓ u (l, x)) 0) =
        Real.pi * Complex.I * (vertexLeftPairCoeff f T₁ o u ℓ * ((b.route.loopCoeff 2 u : ℤ) : ℝ)) /
          (2 * vertexLeftE f T₁ u)) ∧
      ∫ l : ℝ, uvLogCoeff (GE.uvBarInput T₀₁ u (Function.update ℓ u (l, x)) 0) = 0 := by
  intro T₁ T₀₁ ho
  set δ := vertexLeftDelta f T₁ o u (ℓ o).1 with hδ
  set e := vertexLeftE f T₁ u with he
  have huo : ∀ l : ℝ, Function.update ℓ u (l, x) o = ℓ o := fun l => Function.update_of_ne hC.ne _ _
  have huu : ∀ l : ℝ, Function.update ℓ u (l, x) u = (l, x) := fun l => Function.update_self _ _ _
  have key : ∀ᵐ l : ℝ,
      uvLogCoeff (GE.uvBarInput T₁ u (Function.update ℓ u (l, x)) 0) = 2 * Real.pi * Complex.I *
          (vertexLeftPairCoeff f T₁ o u ℓ * ((b.route.loopCoeff 2 u : ℤ) : ℝ)) / (4 * e * δ) *
        ((if (1 : ℝ) * (2 * l) < 0 then 1 else 0) - (if (1 : ℝ) * (2 * (l + δ)) < 0 then 1 else 0)) ∧
      uvLogCoeff (GE.uvBarInput T₀₁ u (Function.update ℓ u (l, x)) 0) = 0 := by
    filter_upwards [ae_vertexLeftInner f T₁ o u (ℓ o).1] with l hi
    have hS := vertexLeft_shellForm_regions f b hp hpdf hins hres h4 h9 hξ hv hl hv4 hC hq2 hq4 hq5
      (Function.update ℓ u (l, x))
    simp only [huo, huu] at hS
    obtain ⟨-, ⟨B, w, h1⟩, B₂, hB, h2⟩ := hS ho hi
    rw [vertexLeft_pairNum_eq] at h1 h2
    refine ⟨?_, h2.uvLogCoeff_same hB⟩
    have h3 := h1.uvLogCoeff_pair ho.2.1 ho.1
    have hK : vertexLeftPairCoeff f T₁ o u (Function.update ℓ u (l, x)) = vertexLeftPairCoeff f T₁ o u ℓ := by
      rw [vertexLeftPairCoeff, vertexLeftPairConst_update, vertexLeftPairCoeff]
    rw [hK] at h3
    exact h3
  constructor
  · rw [integral_congr_ae (key.mono fun l h => h.1), integral_const_mul, LF.integral_step (Or.inl rfl)]
    have h1 : (δ : ℂ) ≠ 0 := by exact_mod_cast ho.1
    have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast ho.2.1
    push_cast
    field_simp
    ring
  · rw [integral_congr_ae (key.mono fun l h => h.2), integral_zero]

end DISFact
