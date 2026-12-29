import DISFact.Assembly.WilsonTwoValue

/-!
# [P4.h12.b] The two-pole integral of the DIS and of the PDF graph

[P4.h12.b.i1] and [P4.h12.b.i2]: for every routing the loop integrals at `η > 0` are constants times the same integral
[P4.h12.b.i.d1] over the slice variables, at `η/(2q̂⁻)` and at `η`.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne MeasureTheory

variable {nf : ℕ}

/-- **[P4.h12.b.i.d1]** The common two-pole integral at total plus momentum `A`. -/
noncomputable def poleInt (T : TargetSubgraph nf) (f : Fin nf) (anti : Bool) (c : Option Bool) (A η : ℝ) : ℂ :=
  ∫ q : TwoVar × ℝ × ℝ, wardKernel (c.getD true) η q.2.1 * wardKernel (c.getD false) η q.2.2 * twoSlice T f anti c A q.1 q.2.1 q.2.2

/-- **[P4.h12.b.i.d2]** Its integrand in the plus momenta of the gluons. -/
noncomputable def poleFun (T : TargetSubgraph nf) (f : Fin nf) (anti : Bool) (c : Option Bool) (A η : ℝ) (q : TwoVar × ℝ × ℝ) : ℂ :=
  polesAt c η q.2.1 q.2.2 * twoSum T f anti c ⟨A, q.1.1.1, q.1.1.2⟩ ⟨q.2.1, q.1.2.1.1, q.1.2.1.2⟩ ⟨q.2.2, q.1.2.2.1, q.1.2.2.2⟩

/-- **[P4.h12.b.i0]** Integrability of [P4.h12.b.i.d2] and its integral. -/
theorem poleFun_integral {T : TargetSubgraph nf} (hT : TwoGluonPoleRegular T) (f : Fin nf) (anti : Bool) (c : Option Bool) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) {η : ℝ} (hη : 0 < η) :
    Integrable (poleFun T f anti c A η) ∧ ∫ q, poleFun T f anti c A η q = poleInt T f anti c A η := by
  obtain ⟨a, ha, h⟩ := hT f anti c A hA hAP
  have hi : Integrable (fun q : TwoVar × ℝ × ℝ => wardKernel (c.getD true) η q.2.1 * wardKernel (c.getD false) η q.2.2 *
      twoSlice T f anti c A q.1 q.2.1 q.2.2) := integrable_twoPole ha h (c.getD true) (c.getD false) hη
  have hm := measurePreserving_poleVars c
  have e : poleFun T f anti c A η = (fun q : TwoVar × ℝ × ℝ => wardKernel (c.getD true) η q.2.1 * wardKernel (c.getD false) η q.2.2 *
      twoSlice T f anti c A q.1 q.2.1 q.2.2) ∘ fun q : TwoVar × ℝ × ℝ => (q.1, poleVars c q.2) := by
    funext q
    have hp := polePlus_poleVars c q.2
    simp only [poleFun, Function.comp_apply, twoSlice, polesAt_eq c η q.2, hp]
  refine ⟨e ▸ hm.integrable_comp_of_integrable hi, ?_⟩
  have := integral_map (μ := (volume : Measure (TwoVar × ℝ × ℝ))) hm.measurable.aemeasurable
    (f := fun q : TwoVar × ℝ × ℝ => wardKernel (c.getD true) η q.2.1 * wardKernel (c.getD false) η q.2.2 *
      twoSlice T f anti c A q.1 q.2.1 q.2.2) (by rw [hm.map_eq]; exact hi.1)
  rw [hm.map_eq] at this
  rw [e]
  exact this.symm

/-- **[P4.h12.b.i0a]** Three rows as a function on `Fin 3`. -/
theorem cons_rows {α : Type*} (g : Fin 3 → α) : g = ![g 0, g 1, g 2] := by
  funext i; fin_cases i <;> rfl

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.i1] Loop integral of the region term with two target K gluons** at `η > 0`: the Born factor with the cut weight
`π/q̂⁻` times [P4.h12.b.i.d1] at `η/(2q̂⁻)`. -/
theorem integral_wilTerm (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf) (hk : k.pdf = none)
    (hT : TwoGluonPoleRegular k.T) (hqT : k.q.perp = 0) (hqm : 0 < (factorKin k).q.minus) (hqhT : (factorKin k).q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus) (hAP : -(factorKin k).q.plus < k.T.Pplus)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false)))
    (hq : ∀ h, (wilD f anti (c.getD true) (c.getD false)).g.vtx h = (0 : Fin 5) → R.qCoeff h = 0) {η : ℝ} (hη : 0 < η) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (wilTerm f anti c k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 12)⁻¹ * (((Real.pi : ℂ) / (factorKin k).q.minus * (1 / (4 * Real.pi : ℂ) *
        Matrix.trace (wardBorn (factorKin k) f (4 - 2 * ε) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) *
          (twoConst * poleInt k.T f anti c (-(factorKin k).q.plus) (η / (2 * (factorKin k).q.minus)))) := by
  set qh := (factorKin k).q with hqh
  set A := -qh.plus with hAd
  set Bn := 1 / (4 * Real.pi : ℂ) * Matrix.trace (wardBorn (factorKin k) f (4 - 2 * ε) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) with hB
  have hη' : 0 < η / (2 * qh.minus) := by positivity
  have H := rowData_wilD f anti c R
  have hL := (loops_two f anti c).1
  obtain ⟨j, hs, Λ, hΛ, hV⟩ := wilTerm_cut f anti c k R hq hqm
  refine (integral_congr_ae (ae_of_all _ fun ℓ => hV ℓ η ε)).trans ?_
  have hpow : 4 * (wilD f anti (c.getD true) (c.getD false)).g.loops = 12 := by rw [hL]
  rw [integral_const_mul, hpow]
  refine congrArg (((2 * Real.pi : ℂ) ^ 12)⁻¹ * ·) ?_
  -- the three momenta at the variables `(κ, g₁, g₂)`, `(y₁, y₂)`
  let X : LF.Momentum × (Fin 2 → LF.Momentum) → (Fin 2 → ℝ) → Fin 3 → LC := fun p y =>
    ![cutHat k.q qh p.1, ⟨(p.2 0).1, y 0, (p.2 0).2⟩, ⟨(p.2 1).1, y 1, (p.2 1).2⟩]
  let F : LF.Momentum × (Fin 2 → LF.Momentum) → (Fin 2 → ℝ) → ℂ := fun p y => (cutWeight k.q qh p.1 : ℂ) *
    preIntegrandD (wilTerm f anti c k R) ⟨0, loopsOf R (tabD c) (X p y), 0, true⟩ η (4 - 2 * ε)
  have hcut : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (e : Fin 14)
      (Y : Fin (wilD f anti (c.getD true) (c.getD false)).g.loops → M), ∑ x, (R.loopCoeff e x : ℝ) • Y x = zcomb R e Y :=
    fun e Y => rfl
  have hlf : ∀ (e : Fin 14) (Y : Fin (wilD f anti (c.getD true) (c.getD false)).g.loops → LF.Momentum),
      zcomb R e Y = (zcomb R e fun x => (Y x).1, zcomb R e fun x => (Y x).2) := by
    intro e Y
    refine Prod.ext ?_ ?_ <;> simp [zcomb, Prod.fst_sum, Prod.snd_sum]
  have h1 : ∫ ℓ, ∫ m, (cutWeight k.q qh (zcomb R (cutD c) ℓ) : ℂ) *
      preIntegrandD (wilTerm f anti c k R) ⟨0, Λ ℓ m, 0, true⟩ η (4 - 2 * ε) = ∫ p, ∫ y, F p y := by
    refine integral_three_cut hL (fun i x => (R.loopCoeff (rowsD c i) x : ℝ)) (H.abs_det hL) j
      (by rcases hs with h | h
          · exact Or.inl (by change (R.loopCoeff (cutD c) j : ℝ) = 1; rw [h]; simp)
          · exact Or.inr (by change (R.loopCoeff (cutD c) j : ℝ) = -1; rw [h]; simp))
      (fun κ => (cutHat k.q qh κ).minus) (fun κ => (-qh.plus, κ.2)) (by fun_prop) _ F ?_
    intro ℓ m ℓ' M hℓ hr hM hrM
    have hr' : zcomb R (cutD c) ℓ' = (-qh.plus, (zcomb R (cutD c) ℓ).2) := hr
    have hrM' : zcomb R (cutD c) M = (cutHat k.q qh (zcomb R (cutD c) ℓ)).minus := hrM
    have hΛe : Λ ℓ m = fun x => ⟨(ℓ' x).1, M x, (ℓ' x).2⟩ := by
      have hz : zlc R (cutD c) (Λ ℓ m) = zlc R (cutD c) fun x => ⟨(ℓ' x).1, M x, (ℓ' x).2⟩ := by
        rw [(hΛ ℓ m).2]
        have g := hlf (cutD c) ℓ'
        rw [hr'] at g
        have g1 := congrArg Prod.fst g
        have g2 := congrArg Prod.snd g
        simp only at g1 g2
        unfold zlc
        simp only
        rw [← g1, ← g2, hrM']
        rfl
      have off : ∀ x, x ≠ j → Λ ℓ m x = ⟨(ℓ' x).1, M x, (ℓ' x).2⟩ := fun x hx => by
        rw [(hΛ ℓ m).1 ⟨x, hx⟩, hℓ x hx, hM ⟨x, hx⟩]
      have sj : ((R.loopCoeff (cutD c) j : ℝ)) * R.loopCoeff (cutD c) j = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have solve : ∀ {M' : Type} [AddCommGroup M'] [Module ℝ M']
          (U W : Fin (wilD f anti (c.getD true) (c.getD false)).g.loops → M'), (∀ x, x ≠ j → U x = W x) →
          zcomb R (cutD c) U = zcomb R (cutD c) W → U j = W j := by
        intro M' _ _ U W hUW hz
        unfold zcomb at hz
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          Finset.sum_congr rfl fun x hx => by rw [hUW x (Finset.ne_of_mem_erase hx)]] at hz
        have h2 := add_right_cancel hz
        have h3 := congrArg (fun z => (R.loopCoeff (cutD c) j : ℝ) • z) h2
        simpa only [smul_smul, sj, one_smul] using h3
      funext x
      by_cases hx : x = j
      · subst hx
        exact lc_ext' (solve (fun x => (Λ ℓ m x).plus) (fun x => (ℓ' x).1) (fun x hx => congrArg LC.plus (off x hx)) (congrArg LC.plus hz))
          (solve (fun x => (Λ ℓ m x).minus) M (fun x hx => congrArg LC.minus (off x hx)) (congrArg LC.minus hz))
          (solve (fun x => (Λ ℓ m x).perp) (fun x => (ℓ' x).2) (fun x hx => congrArg LC.perp (off x hx)) (congrArg LC.perp hz))
      · exact off x hx
    have hrow : ∀ e : Fin 14, zlc R e (Λ ℓ m) = ⟨(zcomb R e ℓ').1, zcomb R e M, (zcomb R e ℓ').2⟩ := by
      intro e
      rw [hΛe, hlf e ℓ']
      rfl
    have hX : ∀ i, zlc R (rowsD c i) (Λ ℓ m) = X (zcomb R (cutD c) ℓ, fun i => zcomb R (rowsD c i.succ) ℓ')
        (fun i => zcomb R (rowsD c i.succ) M) i := by
      intro i
      fin_cases i
      · exact (hΛ ℓ m).2
      · exact hrow _
      · exact hrow _
    exact congrArg (fun L => (cutWeight k.q qh (zcomb R (cutD c) ℓ) : ℂ) *
      preIntegrandD (wilTerm f anti c k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε)) (H.eq_loopsOf _ hX)
  refine h1.trans ?_
  let v : LF.Momentum := (k.q.plus, 0)
  let G : TwoVar × ℝ × ℝ → ℂ := fun q => (Real.pi : ℂ) / qh.minus * (Bn * (twoConst * poleFun k.T f anti c A (η / (2 * qh.minus)) q))
  obtain ⟨hi, hI⟩ := poleFun_integral hT f anti c hA hAP hη'
  have hG : Integrable G := ((hi.const_mul twoConst).const_mul Bn).const_mul _
  have hae : ∀ᵐ p : LF.Momentum × (Fin 2 → LF.Momentum), ∫ y, F p y = ∫ y : Fin 2 → ℝ, (cutSlopeAbs (p.1 + v) : ℂ) *
      G ((cutMinusMap (-k.q.minus) (p.1 + v), ((y 0, (p.2 0).2), (y 1, (p.2 1).2))), ((p.2 0).1, (p.2 1).1)) := by
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    have h01 : ∀ᵐ z : LF.Momentum, z.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h0
    have h02 : ∀ i : Fin 2, ∀ᵐ z : Fin 2 → LF.Momentum, (z i).1 ≠ 0 := fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure LF.Momentum)) i).ae h01
    have h03 : ∀ i : Fin 2, ∀ᵐ p : LF.Momentum × (Fin 2 → LF.Momentum), (p.2 i).1 ≠ 0 := fun i =>
      Measure.quasiMeasurePreserving_snd.ae (h02 i)
    filter_upwards [h03 0, h03 1] with p hp0 hp1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hpre := preIntegrandD_wilTerm f anti c k hk hqm hqhT R hq (loopsOf R (tabD c) (X p y)) (H.zlc_loopsOf hL (X p y) 0)
      (H.zlc_loopsOf hL (X p y) 1) (H.zlc_loopsOf hL (X p y) 2) rfl hp0 hp1 η (4 - 2 * ε)
    have v1 : (p.1 + v).1 = p.1.1 + k.q.plus := rfl
    have v2 : (p.1 + v).2 = p.1.2 := add_zero _
    have hw : cutWeight k.q qh p.1 = Real.pi / qh.minus * cutSlopeAbs (p.1 + v) := by
      have e : ∀ w a : ℝ, w / 2 * (-(a ^ 2)⁻¹) = -(w / (2 * a) / a) := fun w a => by ring
      unfold cutWeight cutSlopeAbs LF.onShellMinus
      rw [v1, v2, hqT, add_zero, e, abs_neg]
      ring
    have hKv : cutHat k.q qh p.1 = ⟨A, (cutMinusMap (-k.q.minus) (p.1 + v)).1, (cutMinusMap (-k.q.minus) (p.1 + v)).2⟩ := by
      have hm : ∀ w a c : ℝ, w / (2 * a) - c = w / 2 * a⁻¹ + -c := fun w a c => by ring
      unfold cutHat cutMinusMap LF.onShellMinus
      rw [v1, v2, hqT, add_zero]
      exact congrArg (fun m => LC.mk (-qh.plus) m p.1.2) (hm _ _ _)
    change (cutWeight k.q qh p.1 : ℂ) * _ = _
    refine (congrArg (_ * ·) hpre).trans ?_
    change (cutWeight k.q qh p.1 : ℂ) * (Bn * (twoConst * (polesAt c (η / (2 * qh.minus)) (p.2 0).1 (p.2 1).1 *
      twoSum k.T f anti c (cutHat k.q qh p.1) ⟨(p.2 0).1, y 0, (p.2 0).2⟩ ⟨(p.2 1).1, y 1, (p.2 1).2⟩))) = _
    rw [hw, hKv]
    simp only [G, poleFun]
    push_cast
    ring
  refine (integral_congr_ae hae).trans ((integral_twoCut_slice (-k.q.minus) v hG).trans ?_)
  simp only [G]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hI]
  ring

/-! ### PDF side -/

/-- **[P4.h12.b.i.h1]** Momenta of a base term. -/
theorem base_momenta {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) (e : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base k R).vertexMom e L = lineMomentum R k.q e L ∧ (Term.base k R).propMom e L = lineMomentum R k.q e L := by
  constructor
  · unfold Term.vertexMom; simp only [Term.base, MomSub.id_apply]
  · unfold Term.propMom; simp only [Term.base, MomSub.id_apply]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.i.h2]** Pre-integrand of `wilG` at total momentum `K` and gluon momenta `g₁`, `g₂`. -/
theorem preIntegrandD_wilG_rows (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (ladderParton f anti, ξ)) (R : MomentumRouting (wilG f anti c)) (hq : ∀ h, R.qCoeff h = 0)
    (L : FullLoop (wilG f anti c)) {K g₁ g₂ : LC} (hK : zlc R (rowsG c 0) L = K)
    (hg₁ : zlc R (rowsG c 1) L = g₁) (hg₂ : zlc R (rowsG c 2) L = g₂) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      twoConst * (polesAt c η g₁.plus g₂.plus * twoSum k.T f anti c K g₁ g₂) := by
  have H := rowData_wilG f anti c R
  have hX : (fun i => zlc R (rowsG c i) L) = ![K, g₁, g₂] := by
    funext i; fin_cases i
    · exact hK
    · exact hg₁
    · exact hg₂
  have hV : ∀ e : Fin 14, (Term.base k R).vertexMom e L = lc3 (tabG c e) 0 ![K, g₁, g₂] k.q := fun e => by
    rw [(base_momenta k R e L).1, H.lineMomentum, hq e, hX]
  have hP : ∀ e : Fin 14, (Term.base k R).propMom e L = lc3 (tabG c e) 0 ![K, g₁, g₂] k.q := fun e => by
    rw [(base_momenta k R e L).2, H.lineMomentum, hq e, hX]
  have v0 := hV 0
  have v1 := hV 1
  have v2 := hV 2
  have v3 := hV 3
  have p2 := hP 2
  have p3 := hP 3
  have p10 := hP 10
  have p13 := hP 13
  obtain ⟨Kp, Km, KT⟩ := K
  obtain ⟨ap, am, aT⟩ := g₁
  obtain ⟨bp, bm, bT⟩ := g₂
  clear hV hP hX hK hg₁ hg₂ H
  rcases c with _ | _ | _
  · refine preIntegrandD_wilG f anti none k hk R L η d (g₁ := ⟨ap, am, aT⟩) (g₂ := ⟨bp, bm, bT⟩) (K := ⟨Kp, Km, KT⟩)
      (v0.trans ?_) ((congrArg lcNeg v1).trans ?_) ((congrArg (fun z : LC => if (none : Option Bool).getD true then z else lcNeg z) v2).trans ?_)
      ((congrArg (fun z : LC => if (none : Option Bool).getD false then z else lcNeg z) v3).trans ?_)
      (eikLinesD_wilG_both f anti _ _ η (g₁ := ap) (g₃ := bp) ap ((congrArg LC.plus p10).trans ?_) ((congrArg LC.plus p3).trans ?_))
    all_goals first
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; done)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; ring1)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; refine ⟨by ring1, by ring1, by module⟩)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; module)
  · refine preIntegrandD_wilG f anti (some false) k hk R L η d (g₁ := ⟨ap, am, aT⟩) (g₂ := ⟨bp, bm, bT⟩) (K := ⟨Kp, Km, KT⟩)
      (v0.trans ?_) ((congrArg lcNeg v1).trans ?_) ((congrArg (fun z : LC => if (some false).getD true then z else lcNeg z) v2).trans ?_)
      ((congrArg (fun z : LC => if (some false).getD false then z else lcNeg z) v3).trans ?_)
      (eikLinesD_wilG_right f anti _ _ η (ap + bp) (g₂ := ap) (g₃ := ap + bp)
        ((congrArg₂ (fun a b : LC => a.plus + b.plus) p3 p2).trans ?_) ((congrArg LC.plus p2).trans ?_))
    all_goals first
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; done)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; ring1)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; refine ⟨by ring1, by ring1, by module⟩)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; module)
  · refine preIntegrandD_wilG f anti (some true) k hk R L η d (g₁ := ⟨ap, am, aT⟩) (g₂ := ⟨bp, bm, bT⟩) (K := ⟨Kp, Km, KT⟩)
      (v0.trans ?_) ((congrArg lcNeg v1).trans ?_) ((congrArg (fun z : LC => if (some true).getD true then z else lcNeg z) v2).trans ?_)
      ((congrArg (fun z : LC => if (some true).getD false then z else lcNeg z) v3).trans ?_)
      (eikLinesD_wilG_left f anti _ _ η (g₁ := ap + bp) (g₂ := bp) (ap + bp)
        ((congrArg₂ (fun a b : LC => a.plus + b.plus) p10 p13).trans ?_) ((congrArg LC.plus p13).trans ?_))
    all_goals first
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; done)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; ring1)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; refine ⟨by ring1, by ring1, by module⟩)
      | (simp [lc3, tabG, legTab, twoLegs, lcSub, lcNeg]; module)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.i2] Loop integral of the PDF graph with two gluons on the Wilson line** at `η > 0`. -/
theorem integral_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (ladderParton f anti, ξ))
    (hT : TwoGluonPoleRegular k.T) (hξ : 0 < ξ) (hξ1 : ξ < 1) (R : MomentumRouting (wilG f anti c)) (hq : ∀ h, R.qCoeff h = 0)
    (hc : ∃ j, R.coord j = cutG c) {η : ℝ} (hη : 0 < η) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      ((2 * Real.pi : ℂ) ^ 12)⁻¹ * (twoConst * poleInt k.T f anti c (ξ * k.T.Pplus) η) := by
  have hP := k.T.Pplus_pos
  have H := rowData_wilG f anti c R
  have hL := (loops_two f anti c).2
  have hcr := (cutReps_two f anti c).2
  obtain ⟨j, hj⟩ := hc
  have hcut : Canon.isCut (wilG f anti c) (cutG c) = true ∧ ((wilG f anti c).g.field (cutG c) == .eikonal) = true ∧
      (wilG f anti c).side ((wilG f anti c).g.vtx (cutG c)) = true := by
    rcases c with _ | _ | _ <;> cases anti <;> exact ⟨rfl, rfl, rfl⟩
  have pj : pinPlus (Term.base k R) j = some (ξ * k.T.Pplus) := by
    refine (pinPlus_of_eikCoord k hk R j).1 ?_ ?_ (hq _)
    · unfold eikCoord; rw [hj, hcut.1, hcut.2.1]; rfl
    · rw [hj]; exact hcut.2.2
  have pi' : ∀ i, i ≠ j → pinPlus (Term.base k R) i = none := by
    intro i hij
    refine (pinPlus_of_eikCoord k hk R i).2 ?_
    rw [Bool.eq_false_iff]
    intro h
    unfold eikCoord at h
    have hcl : R.coord i = cutG c ∨ R.coord i = (wilG f anti c).g.pair (cutG c) := by
      revert h
      generalize R.coord i = e
      revert e
      rcases c with _ | _ | _ <;> cases anti <;> intro e <;> fin_cases e <;>
        simp (config := {decide := true}) [cutG, FieldKind.dual, Canon.isCut]
    have h1 : R.loopCoeff (R.coord i) i = 1 := by rw [R.coord_loop]; simp
    have h2 : R.loopCoeff (cutG c) i = 0 := by rw [← hj, R.coord_loop]; simp [Pi.single_apply, hij]
    rcases hcl with h | h
    · rw [h, h2] at h1; exact zero_ne_one h1
    · rw [h, R.pair_loop, Pi.neg_apply, h2] at h1
      simp at h1
  have hval : ∀ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε = _ := fun ℓ =>
    termEvalDAt_of_noCut (Term.base k R) hcr rfl (fun x => tgtLoop_of_spans _ (targetSpans_wilG f anti c _) x) ℓ η ε
  simp only [hval, integral_const_mul]
  have hpow : 4 * (wilG f anti c).g.loops = 12 := by rw [hL]
  rw [hpow]
  refine congrArg (((2 * Real.pi : ℂ) ^ 12)⁻¹ * ·) ?_
  let G : ℝ → TwoVar × ℝ × ℝ → ℂ := fun A q => twoConst * poleFun k.T f anti c A η q
  obtain ⟨hi, hI⟩ := poleFun_integral hT f anti c (mul_pos hξ hP) (by nlinarith : ξ * k.T.Pplus < k.T.Pplus) hη
  let M : Option ℝ → Measure LF.Momentum := fun o => match o with
    | some x => (Measure.dirac x).prod volume
    | none => volume
  haveI hM : ∀ o, SigmaFinite (M o) := by
    intro o; cases o <;> dsimp only [M] <;> infer_instance
  have hlf : ∀ (e : Fin 14) (Y : Fin (wilG f anti c).g.loops → LF.Momentum),
      zcomb R e Y = (zcomb R e fun x => (Y x).1, zcomb R e fun x => (Y x).2) := by
    intro e Y
    refine Prod.ext ?_ ?_ <;> simp [zcomb, Prod.fst_sum, Prod.snd_sum]
  let F : LF.Momentum × (Fin 2 → LF.Momentum) → (Fin 3 → ℝ) → ℂ := fun p y =>
    G p.1.1 (((y 0, p.1.2), ((y 1, (p.2 0).2), (y 2, (p.2 1).2))), ((p.2 0).1, (p.2 1).1))
  have h1 := integral_three_pinned hL (fun i x => (R.loopCoeff (rowsG c i) x : ℝ)) (H.abs_det hL) j
    (fun x => by
      change (R.loopCoeff (cutG c) x : ℝ) = _
      rw [← hj, R.coord_loop]
      simp [Pi.single_apply]) (fun i => M (pinPlus (Term.base k R) i))
    ((Measure.dirac (ξ * k.T.Pplus)).prod volume) (congrArg M pj) (fun x hx => congrArg M (pi' x hx))
    (fun ℓ x => preIntegrandD (Term.base k R) ⟨0, fun j => ⟨(ℓ j).1, x j, (ℓ j).2⟩, 0, true⟩ η (4 - 2 * ε)) F
    (fun ℓ m => by
      have hrow : ∀ e : Fin 14, zlc R e (fun j => ⟨(ℓ j).1, m j, (ℓ j).2⟩) = ⟨(zcomb R e ℓ).1, zcomb R e m, (zcomb R e ℓ).2⟩ := by
        intro e
        rw [hlf e ℓ]
        rfl
      exact preIntegrandD_wilG_rows f anti c k hk R hq _ (hrow _) (hrow _) (hrow _) η _)
  refine Eq.trans h1 ?_
  refine (integral_twoPinned_slice (ξ * k.T.Pplus) G (hi.const_mul twoConst)).trans ?_
  simp only [G]
  rw [integral_const_mul, hI]

end OrderTwo

end DISFact
