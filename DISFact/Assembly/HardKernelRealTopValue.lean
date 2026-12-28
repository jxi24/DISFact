import DISFact.Assembly.HardKernelRealTopLimit
import DISFact.Assembly.HardKernelRealNestedClass

/-!
# [P4.h13.reg.c.t] The value of the region term `T_{T,x} Γ` of the interference cuts

On every labelling, `F₁` and `F₂`: `weight x · e_f² · (1/2 | 1)` times the continued limit of the common integral
[P4.h13.reg.c.u.d6], with the couplings.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs

/-- **[P4.h13.reg.c.t.d1]** The constant of the common integral: `(2π)` powers, labelling factor, couplings and `C_F`. -/
noncomputable def wilConst (b : Bool) (ε : ℂ) : ℂ :=
  loopNorm ε * (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (-(4 * Real.pi : ℂ) ^ 2 * Chain.sideConj b I * (4 / 3)))

section Form

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.c.t.d2] The form of `T_{T,x} Γ` with two cut lines**: the pre-integrand is a constant times the common integrand
[P4.h13.reg.c.u.d2], with the eikonal `i0` at `η/(2q⁻)`. -/
structure TopForm (t : Term Γ) (k j : Fin Γ.g.loops) (hq hg : Fin Γ.g.nH) (a s : ℤ) (b : Bool) (X qm : ℝ)
    (C : ℂ → ℂ) (T : TargetSubgraph nf) (f : Fin nf) : Prop where
  two : TwoCutNest t k j hq hg a (-s) s
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  q : t.factorTerm.kin.q = ⟨-X, qm, 0⟩
  pre : ∀ (ℓ : LoopMomenta Γ) (ρ η : ℝ) (ε : ℂ), 0 < s * (ℓ j).1 →
    preIntegrandD t ⟨Pi.single j 1, twoCutMom k j a (-s) s (-X) ρ ℓ, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * (Model.SM.eikonalProp (!b) (s * (ℓ j).1) (η / (2 * qm)) * (2 * X) *
        densW T f (s * (ℓ j).1 + X) (a * (ℓ k).1, (a : ℝ) • (ℓ k).2) *
          (Model.SM.feynmanDenom b ((topS2 X (s * (ℓ j).1) (a * (ℓ k).1) ((a : ℝ) • (ℓ k).2) ((s : ℝ) • (ℓ j).2) ρ : ℝ) : ℂ) η)⁻¹)

namespace TopForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {b : Bool} {X qm : ℝ} {C : ℂ → ℂ}
  {T : TargetSubgraph nf} {f : Fin nf}

/-- **[P4.h13.reg.c.t.h1]** The two forms of `S²`. -/
theorem topS2_eq (X l m : ℝ) (kT lT : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    topS2 X l m kT lT ρ = ladVirt X (l + X) m kT (kT - lT) ρ := by
  unfold topS2 ladVirt pdfGluonMinus LF.onShellMinus
  dsimp only
  rw [add_sub_cancel_right, sub_sub_cancel]
  ring

/-- **[P4.h13.reg.c.t.c1]** The hard loop's value [GE.E29n] at fixed target momentum. -/
theorem hardValueOne_eq (H : TopForm t k j hq hg a s b X qm C T f) (hX : 0 < X) (hqm : 0 < qm)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      loopNorm ε * ((Real.pi / qm : ℝ) : ℂ) * C ε *
        ∫ p, wilPhi b X η ((2 * qm)⁻¹ * η) ε (densW T f) p ((a : ℝ) • z ⟨k, H.two.ne⟩) := by
  have hwo : ∀ lp v, withHard j z lp v k = z ⟨k, H.two.ne⟩ := fun lp v => by simp [withHard, H.two.ne]
  have hwu : ∀ lp v, withHard j z lp v j = (lp, v) := fun lp v => by simp [withHard]
  have h1 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus H.q
  have h2 : t.factorTerm.kin.q.plus = -X := congrArg LC.plus H.q
  have hL : 4 * Γ.g.loops = 8 := by rw [H.loops]
  rw [hardValueOne_of_not_hasLT _ _ _ _ _ _ _ (pinPlus_dis _ H.pdf _) H.two.hard H.two.not_hasLT]
  have habs : |((s : ℝ))⁻¹| = 1 := by rcases H.two.hs with e | e <;> rw [e] <;> norm_num
  have hss : (s : ℝ) * s = 1 := by rcases H.two.hs with e | e <;> rw [e] <;> norm_num
  set y : LF.Momentum := (a : ℝ) • z ⟨k, H.two.ne⟩ with hy
  set c : ℂ := loopNorm ε * ((Real.pi / qm : ℝ) : ℂ) * C ε with hc
  have hsub := Measure.integral_comp_mul_left
    (fun l : ℝ => wilPhi b X η ((2 * qm)⁻¹ * η) ε (fun p y => c * densW T f p y) (l + X) y) (s : ℝ)
  rw [habs, one_smul, integral_add_right_eq_self
    (fun p : ℝ => wilPhi b X η ((2 * qm)⁻¹ * η) ε (fun p y => c * densW T f p y) p y)] at hsub
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun lp => ?_)) (hsub.trans (integral_congr_ae (.of_forall fun p => ?_)))
  · dsimp only
    simp only [H.two.termEvalDBlobAt_eq, h1, h2, hL, hwu]
    refine Eq.trans (congrArg _ (funext fun v => funext fun ρ => ?_))
      (splitDR_wilKer (b := b) (η' := (2 * qm)⁻¹ * η) (B := fun p y => c * densW T f p y) hX hη hε hε1 (s * lp + X) y hss)
    by_cases hl : 0 < s * lp
    · have hpre := H.pre (withHard j z lp v) ρ η ε (by rw [hwu]; exact hl)
      rw [hpre, hwo, hwu, topS2_eq]
      unfold wilKer
      rw [add_sub_cancel_right, ite_eq_left hqm, abs_of_pos hqm, mul_one, hc, loopNorm, div_eq_inv_mul η]
      rw [hy, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · have e : LF.cutFactor (s * lp) = 0 := by unfold LF.cutFactor; exact ite_eq_right hl
      rw [(wil_of_le (by linarith)).1, e]
      simp
  · unfold wilPhi; ring

/-- **[P4.h13.reg.c.t.c2]** The outer integral, for `Re ε < 0`. -/
theorem integral_hardValueOne (H : TopForm t k j hq hg a s b X qm C T f) (hX : 0 < X) (hqm : 0 < qm)
    (hT : T.CollinearScaling) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1) =
      loopNorm ε * ((Real.pi / qm : ℝ) : ℂ) * C ε *
        ∫ z : ℝ × LF.Momentum, wilPhi b X η ((2 * qm)⁻¹ * η) ε (densW T f) z.1 z.2 := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  rw [integral_one_loop t H.pdf H.two.ne H.two.all _
    (fun p => loopNorm ε * ((Real.pi / qm : ℝ) : ℂ) * C ε *
      ∫ p', wilPhi b X η ((2 * qm)⁻¹ * η) ε (densW T f) p' ((a : ℝ) • p))
    fun z => H.hardValueOne_eq hX hqm z hη hε0 hε1, integral_const_mul]
  refine congrArg _ ((integral_sign_smul H.two.ha fun p => ∫ p', wilPhi b X η ((2 * qm)⁻¹ * η) ε (densW T f) p' p).trans ?_)
  exact (wilPhi_fubini (integrable_wilPhi hX hη hη1 (ladderAmp_densW hT f hX).1 hε hε1)).2

/-- **[P4.h13.reg.c.t.c] The bare value [GE.E30] of a term of this form**, for every `|ε| < 1`. -/
theorem termEvalDBare_eq (H : TopForm t k j hq hg a s b X qm C T f) (hX : 0 < X) (hqm : 0 < qm) (hT : T.CollinearScaling)
    {w₀ : ℂ} (hC : ∀ ε : ℂ, ε.re < 0 → loopNorm ε * ((Real.pi / qm : ℝ) : ℂ) * C ε = w₀ * wilConst b ε) {ε : ℂ}
    (hε : ‖ε‖ < 1) :
    termEvalDBare radialDimReg t ε = ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
      (w₀ * limCont (wilU b X (densW T f) (wilConst b)) ε) := by
  have hB := ladderAmp_densW hT f hX
  have hl := limCont_wil b ((2 * qm)⁻¹) hX hB.1 hB.2 (w₀ := w₀) (C := wilConst b)
    (v := fun η ε => ∫ z, hardValueOne radialDimReg t j (Pi.single j 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ j} => pinPlus t i.1))
    (fun z hre hz η hη hη1 => by rw [H.integral_hardValueOne hX hqm hT hη hη1 hre hz, hC z hre]) hε
  unfold termEvalDBare
  rw [H.pct, H.ons, H.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact congrArg _ hl

end TopForm

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h13.reg.c.t.h2]** The form of a term of a labelling, from that of its pull-back. -/
theorem TopForm.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {b : Bool}
    {X qm : ℝ} {C : ℂ → ℂ} {T : TargetSubgraph nf} {f : Fin nf} (F : TopForm t.unrelabel k j hq hg a s b X qm C T f)
    (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = s) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d) :
    TopForm (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s b X qm C T f where
  two := RegionReal.TwoCutNest.of_unrelabel F.two he hcg hcq hlg
  loops := F.loops
  pdf := F.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans F.ons
  shape := (hardShape_unrelabel t.route).trans F.shape
  q := F.q
  pre := fun ℓ ρ η ε h3 => (hpre _ _ _ _).trans (F.pre ℓ ρ η ε h3)

end Form

/-! ### The two interference cuts -/

section Graphs

variable {nf : ℕ} {f : Fin nf}

/-- **[P4.h13.reg.c.t.d3]** The constant of `T_{T,x} Γ`: Born factor, labelling factor, couplings, `C_F`. -/
noncomputable def topC (b : Bool) (K : Kin nf) (f : Fin nf) (qm : ℝ) (ε : ℂ) : ℂ :=
  bornX K f qm (4 - 2 * ε) * (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
    (-(4 * Real.pi : ℂ) ^ 2 * Chain.sideConj b I * (4 / 3)))

/-- **[P4.h13.reg.c.t.l1]** The interference, gluon from the left target leg. -/
theorem topForm_outerLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P x qm : ℝ} (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (hqm : qm ≠ 0) :
    TopForm (realTx K R l 6 1) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (8 : Fin 12) j) true (x * P) qm (topC true (factorKin K) f qm) K.T f where
  two := h.twoCutTop (by decide) (by decide) rfl (c := 1) (by decide) (by decide) hq0 K l 6 1 (by unfold OffX; decide)
    (by unfold OffX; decide) (by decide) (nestForm_outerLeft h hq0 K hpdf l hK hP).two
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := (insertions_outerLeft f R _ rfl).2
  shape := h.shape
  q := hK
  pre := fun ℓ ρ η ε hl => by
    have e := preIntegrandD_topLeft h hq0 K hpdf l hK hP hqm ℓ ρ η (4 - 2 * ε) hl.ne'
    refine e.trans ?_
    unfold topC densW
    simp only [Bool.not_true]
    push_cast
    ring

/-- **[P4.h13.reg.c.t.r1]** The interference, gluon from the right target leg. -/
theorem topForm_outerRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (hq0 : R.qCoeff (11 : Fin 12) = 0) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P x qm : ℝ} (hK : (factorKin K).q = ⟨-(x * P), qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (hqm : qm ≠ 0) :
    TopForm (realTx K R l 0 7) k j (9 : Fin 12) (11 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (11 : Fin 12) j) false (x * P) qm (topC false (factorKin K) f qm) K.T f where
  two := h.twoCutTop (by decide) (by decide) rfl (c := 0) (by decide) (by decide) hq0 K l 0 7 (by unfold OffX; decide)
    (by unfold OffX; decide) (by decide) (nestForm_outerRight h hq0 K hpdf l hK hP).two
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := (insertions_outerRight f R _ rfl).2
  shape := h.shape
  q := hK
  pre := fun ℓ ρ η ε hl => by
    have e := preIntegrandD_topRight h hq0 K hpdf l hK hP hqm ℓ ρ η (4 - 2 * ε) hl.ne'
    refine e.trans ?_
    unfold topC densW
    simp only [Bool.not_false]
    push_cast
    ring

end Graphs

attribute [local irreducible] CtGraphs.labellings

section Value

variable {th : QCDTheory}

/-- **[P4.h13.reg.c.t.a1] `T_{T,x} Γ` on a labelling of `realG`**, from the form for the representative. -/
theorem evalD_top_relabel {i : StructFn} {f : Fin th.nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    (hD : (realG f p hp sx sy).IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q μ : ℝ} (hx : 0 < x) (hQ : 0 < Q) {hq hg qa qb : Fin 12} {b : Bool}
    (h8 : p 8 = 11) (hg8 : hg = 8 ∨ hg = 11) (hgx : ¬ OffX p hg)
    (t3 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5), 3} : Finset (Fin 5)) true = {qa})
    (t4 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5), 3} : Finset (Fin 5)) false = {qb})
    {hs : List (Fin 12)} (hG : OneGluonChain (realG f p hp sx sy) (0 : Fin 5) (8 : Fin 12) hs)
    (hcu : (pairCuts (Γ := realG f p hp sx sy) hs [.quark qa qb]).isSome = true)
    {R₁ : Region (realG f p hp sx sy)} (hR₁ : R₁.A = ({(0 : Fin 5), 3} : Finset (Fin 5)))
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    (hroute : ∀ {R' : MomentumRouting ((realG f p hp sx sy).relabel σV σH)},
      routing ((realG f p hp sx sy).relabel σV σH) = some R' → ∃ k j, LoopRoute R'.unrelabel hq hg k j)
    (form : ∀ {R : MomentumRouting (realG f p hp sx sy)} {k j : Fin (realG f p hp sx sy).g.loops},
      LoopRoute R hq hg k j → R.qCoeff hg = 0 → ∀ l : List (UVSub (realG f p hp sx sy)),
        TopForm (realTx (disKin th ct T i x Q μ) R l qa qb) k j hq hg (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j) b
          (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus))
          (topC b (factorKin (disKin th ct T i x Q μ)) f (Q ^ 2 / (2 * x * T.Pplus))) T f) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (realG f p hp sx sy).relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (realG f p hp sx sy).g.nV) σV.toEmbedding))
        (disExpr th ct T ((realG f p hp sx sy).relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        (FR.couplingFactor μ ε 2 * limCont (wilU b (x * T.Pplus) (densW T f) (wilConst b)) ε) := by
  have hPp := T.Pplus_pos
  have hqm : 0 < Q ^ 2 / (2 * x * T.Pplus) := by positivity
  have hsum : ∑ v, qSource (realG f p hp sx sy) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (realG f p hp sx sy)) rfl
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := hroute hR'
  have hq0 := qCoeff_gluon hD h8 hg8 hR₁ σV σH hR'
  obtain ⟨t, l, e1, e2, e3, e4⟩ := evalD_approx_relabel (Γ := realG f p hp sx sy) radialDimReg (σV := σV) (σH := σH)
    ({(0 : Fin 5), 3} : Finset (Fin 5)) t3 t4 ct T i x Q μ hR'
  have F := form hL hq0 l
  let S : Fin 12 → Fin 12 → Prop := fun a b =>
    (pairOnTargets (Γ := realG f p hp sx sy) hs [.quark a b] ||
      (pairCuts (Γ := realG f p hp sx sy) hs [.quark a b]).isSome) = true
  have hr₁ : (8 : Fin 12) ∉ hardAttach (realG f p hp sx sy) ({(0 : Fin 5), 3} : Finset (Fin 5)) := by
    simp [hardAttach, h8]
  have hc : PairClass (Γ := realG f p hp sx sy) S (0 : Fin 5) (8 : Fin 12) t.unrelabel := by
    rw [e3]
    exact (PairClass.base (Γ := realG f p hp sx sy) S (0 : Fin 5) (8 : Fin 12) _ R'.unrelabel l).approx
      (Finset.mem_insert_self _ _) hr₁ (Bool.or_eq_true_iff.2 (.inr hcu))
      (fun _ h => (List.not_mem_nil h).elim)
  have hr : t.unrelabel.route = R'.unrelabel := by rw [e3]; rfl
  have hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = (R'.unrelabel.loopCoeff hg j : ℂ) := by
    intro i
    have e : ({ t.unrelabel with kin := (cutTerm t i).kin } : Term (realG f p hp sx sy)) =
        realTx (cutTerm t i).kin R'.unrelabel l qa qb := by rw [e3]; rfl
    refine (congrArg (fun u : Term (realG f p hp sx sy) => ltCoeff u (Pi.single j 1) hg) e).trans ?_
    unfold ltCoeff
    dsimp only
    rw [LoopRoute.tx_on _ l qa qb hgx, LoopRoute.tx_on _ l qa qb hgx, lineMomentum_two _ _ _ hL.ne hL.all,
      lineMomentum_two _ _ _ hL.ne hL.all, hq0]
    simp [hL.ne]
  have h3' : realTx (disKin th ct T i x Q μ) R'.unrelabel l qa qb = t.unrelabel := e3.symm
  rw [h3'] at F
  have G := F.of_unrelabel (by rw [hr]; exact HardKernelReal.eikCoord_false _ LoopRoute.field_ne)
    (by rw [hr]; exact hL.cg) (by rw [hr]; exact hL.cq) hlg e1 fun L lsq η d =>
      hc.preIntegrandD hG (fun _ _ h => h) (by rw [e2]; rfl) ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have hB := fun (ε : ℂ) (hre : ε.re < 0) => bornX_eq (factorKin (disKin th ct T i x Q μ)) f (d := 4 - 2 * ε)
    (fun e => by have : ε = 1 := by linear_combination (-1 / 2 : ℂ) * e
                 rw [this] at hre; norm_num at hre) hPp hx hqm k2 k1
      (show Q ^ 2 = 2 * (x * T.Pplus) * (Q ^ 2 / (2 * x * T.Pplus)) by field_simp)
  have hv := G.termEvalDBare_eq (mul_pos hx hPp) hqm hT
    (w₀ := (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) (fun ε hre => by
      have h := hB ε hre
      change _ = (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) at h
      rw [← h]; unfold topC wilConst; ring) hε
  refine (congrFun e4 ε).trans (hv.trans ?_)
  have c1 : ctCoeff t ε = 1 := by
    rw [ctCoeff_relabel (realG f p hp sx sy) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  have c2 : FR.couplingFactor t.kin.μ ε (((realG f p hp sx sy).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (realG f p hp sx sy).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
    rw [couplingFactor_relabel, e2]; rfl
  rw [c1, c2]
  ring

/-- **[P4.h13.reg.c.t.l] The region value of `T_{T,x} Γ`**, gluon from the left target leg, every labelling, `F₁` and `F₂`. -/
theorem evalD_topLeft_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV))
    (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerLeftG f).relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerLeftG f).g.nV) σV.toEmbedding))
        (disExpr th ct T ((outerLeftG f).relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        (FR.couplingFactor μ ε 2 * limCont (wilU true (x * T.Pplus) (densW T f) (wilConst true)) ε) := by
  have hPp := T.Pplus_pos
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨-, -, t3, t4⟩ := (quarkAttach_outer f).1
  obtain ⟨-, R₁, -, -, -, hR₁⟩ := (regions_outer f).1
  exact evalD_top_relabel (isDIS_real f).2.1 ct T hT hx hQ (hq := 2) (hg := 8) rfl (by decide)
    (by unfold OffX; decide) t3 t4 (outerLeftG_oneGluonChain f) (by rw [pairCuts_singleton]; rfl) hR₁ σV σH
    (exists_loopRoute_outerLeft σV σH)
    (fun {R k j} h hq0 l => topForm_outerLeft h hq0 (disKin th ct T i x Q μ) rfl l k1 k2 (by positivity)) hε

/-- **[P4.h13.reg.c.t.r] The region value of `T_{T,x} Γ`**, gluon from the right target leg, every labelling, `F₁` and `F₂`. -/
theorem evalD_topRight_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV))
    (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerRightG f).relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerRightG f).g.nV) σV.toEmbedding))
        (disExpr th ct T ((outerRightG f).relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        (FR.couplingFactor μ ε 2 * limCont (wilU false (x * T.Pplus) (densW T f) (wilConst false)) ε) := by
  have hPp := T.Pplus_pos
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨-, -, t3, t4⟩ := (quarkAttach_outer f).2
  obtain ⟨-, R₁, -, -, -, hR₁⟩ := (regions_outer f).2
  exact evalD_top_relabel (isDIS_real f).2.2.1 ct T hT hx hQ (hq := 9) (hg := 11) rfl (by decide)
    (by unfold OffX; decide) t3 t4 (outerRightG_oneGluonChain f) (by rw [pairCuts_singleton]; rfl) hR₁ σV σH
    (exists_loopRoute_outerRight σV σH)
    (fun {R k j} h hq0 l => topForm_outerRight h hq0 (disKin th ct T i x Q μ) rfl l k1 k2 (by positivity)) hε

end Value

end DISFact.RegionReal
