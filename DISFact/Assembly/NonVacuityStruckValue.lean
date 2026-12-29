import DISFact.Assembly.NonVacuityStruckKin
import DISFact.DimReg.SplitNeg
import DISFact.Graphs.LowOrderBubble

/-!
# [P5.V.1.S1] The value of the hard loop of an exact self-energy cut

`ExactForm.hardValueOne_eq`: at `Re ε < 0` and `η > 0` the hard loop [GE.E29n] at a fixed target leg is one radial
integral over the virtuality `K` of the final state.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.S1.d12]** The constant in front of the radial integral: `(2π)^{-8+2ε} C(ε) π^{3-ε} B(2-ε,1-ε)/Γ(1-ε)`. -/
noncomputable def struckN (C : ℂ → ℂ) (ε : ℂ) : ℂ :=
  RegionReal.loopNorm ε * C ε * Real.pi ^ 2 * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) * betaIntegral (2 - ε) (1 - ε)

/-- **[P5.V.1.S1.e9]** The transverse integral of `0`. -/
theorem radialDimReg_integral_zero (s : ℂ) (r : ℕ) : radialDimReg.integral s r (fun _ _ => 0) = 0 := by
  have h := radialDimReg_integral_neg s r (fun _ _ => 0)
  have e : (-(fun _ _ => 0 : DRIntegrand r)) = fun _ _ => 0 := by funext v ρ; simp
  rw [e] at h
  linear_combination (1 / 2 : ℂ) * h

namespace ExactForm

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {qp qm : ℝ} {C α β : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P5.V.1.S1.e10]** The breakpoints [GE.E29b] of the hard loop: `l⁺ = 0` and `l⁺ = X`. -/
theorem breakpoints_eq (F : ExactForm t k j hq hg a s qp qm C α β dens) (z : {i // i ≠ j} → LF.Momentum) {X : ℝ}
    (hX : X = a * (z ⟨k, F.ne⟩).1 + qp) (h0 : 0 < X) {lo : ℝ}
    (hlo : (s = 1 ∧ lo = -(t.route.qCoeff hg * qp)) ∨ (s = -1 ∧ lo = t.route.qCoeff hg * qp - X)) :
    breakpoints t j (withHard j z 0 0) = [lo, lo + X] := by
  have hP : ∀ h L, t.propMom h L = lineMomentum t.route t.kin.q h L := fun h L => by
    unfold Term.propMom
    rw [F.lsub]
    exact congrArg _ (funext fun i => by simp only [MomSub.id_apply])
  have hc : ∀ h, plusCoeff t j h = t.route.loopCoeff h j := fun h => by
    unfold plusCoeff
    dsimp only
    rw [hP, hP, lineMomentum_two _ _ _ F.ne F.all, lineMomentum_two _ _ _ F.ne F.all]
    simp [F.ne]
  have hv : ∀ h, (t.factorTerm.propMom h (WilsonOne.bpLoops j (withHard j z 0 0))).plus =
      t.route.loopCoeff h k * (z ⟨k, F.ne⟩).1 + t.route.qCoeff h * qp := fun h => by
    rw [F.exact, hP, lineMomentum_two _ _ _ F.ne F.all, F.q]
    simp [WilsonOne.bpLoops, withHard, F.ne]
  have hs0 : (s : ℝ) ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> norm_num
  have hgl : t.route.loopCoeff hg j ≠ 0 := by rw [F.gj]; rcases F.hs with e | e <;> rw [e] <;> decide
  have hql : t.route.loopCoeff hq j ≠ 0 := by rw [F.qj]; rcases F.hs with e | e <;> rw [e] <;> decide
  have e1 : -(t.route.qCoeff hg * qp) / (s : ℝ) = lo ∨ -(t.route.qCoeff hg * qp) / (s : ℝ) = lo + X := by
    rcases hlo with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e, h]
    · left; simp
    · right; push_cast; ring
  have e2 : (X - t.route.qCoeff hg * qp) / (s : ℝ) = lo ∨ (X - t.route.qCoeff hg * qp) / (s : ℝ) = lo + X := by
    rcases hlo with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e, h]
    · right; push_cast; ring
    · left; push_cast; ring
  have e3 : ∀ v, (v = -(t.route.qCoeff hg * qp) / (s : ℝ) ∨ v = (X - t.route.qCoeff hg * qp) / (s : ℝ)) ↔
      v = lo ∨ v = lo + X := by
    intro v
    rcases hlo with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e, h]
    · push_cast; rw [div_one, div_one, show X - t.route.qCoeff hg * qp = -(t.route.qCoeff hg * qp) + X by ring]
    · push_cast
      rw [show -(t.route.qCoeff hg * qp) / (-1 : ℝ) = t.route.qCoeff hg * qp - X + X by ring,
        show (X - t.route.qCoeff hg * qp) / (-1 : ℝ) = t.route.qCoeff hg * qp - X by ring]
      exact or_comm
  refine WilsonOne.breakpoints_eq_two t j _ (by linarith) fun v => Iff.trans ?_ (e3 v)
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [hc] at h1 h2
    rw [hv] at h2
    have h1' : t.route.loopCoeff h j ≠ 0 := fun e => h1 (by rw [e]; simp)
    obtain ⟨u, hu, ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩⟩ := F.lines h h1'
    · left
      rw [← h2, c1, c2, c3]
      rcases hu with e | e <;> rw [e] <;> push_cast <;> field_simp <;> ring
    · right
      rw [← h2, c1, c2, c3, hX]
      rcases hu with e | e <;> rw [e] <;> push_cast <;> field_simp <;> ring
  · rintro (h | h)
    · refine ⟨hg, by rw [hc]; exact_mod_cast hgl, ?_⟩
      rw [hc, hv, F.gk, F.gj, h]; simp
    · refine ⟨hq, by rw [hc]; exact_mod_cast hql, ?_⟩
      rw [hc, hv, F.qk, F.qj, F.qq, h, hX]; push_cast; field_simp; ring

/-- **[P5.V.1.S1.e11] The value of the hard loop** at `Re ε < 0`, `η > 0` and a fixed target leg `k`, `X = k⁺ + q⁺`:
`N(ε)/X` times the radial integral [P5.V.1.S1.d7] if `X > 0`, else `0`. -/
theorem hardValueOne_eq (F : ExactForm t k j hq hg a s qp qm C α β dens) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε.re < 0)
    (hg' : SliceReg fun u => dens ⟨a * (z ⟨k, F.ne⟩).1, u, (a : ℝ) • (z ⟨k, F.ne⟩).2⟩) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      if 0 < a * (z ⟨k, F.ne⟩).1 + qp then
        struckN C ε / (a * (z ⟨k, F.ne⟩).1 + qp : ℝ) *
          radInt (fun u => dens ⟨a * (z ⟨k, F.ne⟩).1, u, (a : ℝ) • (z ⟨k, F.ne⟩).2⟩) (a * (z ⟨k, F.ne⟩).1 + qp)
            (‖(a : ℝ) • (z ⟨k, F.ne⟩).2‖ ^ 2) qm η (α ε) (β ε) ε
      else 0 := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hpin : pinPlus t j = none := pinPlus_dis _ F.pdf _
  obtain ⟨X, hX⟩ : ∃ X, X = a * (z ⟨k, F.ne⟩).1 + qp := ⟨_, rfl⟩
  rw [← hX]
  split_ifs with h0
  swap
  · -- the cut factors exclude each other
    have hz : ∀ lp, hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε lp = 0 := by
      intro lp
      unfold hardPlusIntegrand
      refine Eq.trans (congrArg _ ?_) (radialDimReg_integral_zero _ 2)
      funext v ρ
      obtain ⟨m, hm⟩ := F.termEvalDAt_eq ρ η (withHard j z lp v) ε
      unfold hardIntegrand
      have hwk : withHard j z lp v k = z ⟨k, F.ne⟩ := by simp [withHard, F.ne]
      rw [hm, F.cutJac_eq, hwk, ← hX]
      set lq := s * (withHard j z lp v j).1 + t.route.qCoeff hg * qp
      have : LF.cutFactor (X - lq) * LF.cutFactor lq = 0 := by
        unfold LF.cutFactor
        by_cases c : 0 < lq
        · rw [ite_eq_right (show ¬ 0 < X - lq by linarith), zero_mul]
        · rw [ite_eq_right c, mul_zero]
      rw [this]; simp
    rw [hardValueOne_of_none _ _ _ _ _ _ _ hpin F.hard]
    unfold hardValue endpointDR
    simp only [hz, endpointRegAny_zero_fun]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
  set g : ℝ → ℂ := fun u => dens ⟨a * (z ⟨k, F.ne⟩).1, u, (a : ℝ) • (z ⟨k, F.ne⟩).2⟩ with hgd
  set κ := ‖(a : ℝ) • (z ⟨k, F.ne⟩).2‖ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set D : ℂ := RegionReal.loopNorm ε * C ε * Real.pi ^ 2 / X ^ 2 * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) with hD
  set A₁ : ℂ := α ε * ((2 * X)⁻¹ : ℝ) * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * (K * virtDens g X κ qm η K) with hA₁
  set A₀ : ℂ := (α ε * (κ / (2 * X) : ℝ) + β ε * X) * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtDens g X κ qm η K with hA₀
  let G : ℝ → ℂ := fun lp => D * ((lp / X * (1 - lp / X) : ℝ) : ℂ) ^ (-ε) * ((1 - lp / X : ℝ) * A₁ + (lp / X : ℝ) * A₀)
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hy : ∀ lp ∈ Ioo (0 : ℝ) X, lp / X ∈ Ioo (0 : ℝ) 1 := fun lp h =>
    ⟨div_pos h.1 h0, (div_lt_one h0).2 h.2⟩
  have hI : ∀ l0, s * l0 + t.route.qCoeff hg * qp ∈ Ioo (0 : ℝ) X →
      hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l0 = G (s * l0 + t.route.qCoeff hg * qp) := by
    intro l0 hl
    unfold hardPlusIntegrand
    rw [F.hardIntegrand_eq z hη hε0 hX l0 hl.1 hl.2]
    refine (splitDR_exact hg' hη h0 hκ0 (hy _ hl) hε _ _).trans ?_
    dsimp only [G]
    obtain ⟨y, hyd⟩ : ∃ y, y = (s * l0 + t.route.qCoeff hg * qp) / X := ⟨_, rfl⟩
    have hyI := hy _ hl
    rw [← hyd] at hyI ⊢
    have hc : ((y * (1 - y) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hyI.1 (sub_pos.2 hyI.2)).ne'
    rw [show (1 - ε : ℂ) = 1 + -ε by ring, cpow_add _ _ hc, cpow_one, hD, hA₁, hA₀,
      show (1 + -ε : ℂ) = 1 - ε by ring]
    have e : ((Real.pi ^ 2 / (y * (1 - y) * X ^ 2) : ℝ) : ℂ) * ((y * (1 - y) : ℝ) : ℂ) = Real.pi ^ 2 / X ^ 2 := by
      push_cast at hc ⊢; field_simp; exact div_self hc
    linear_combination (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * RegionReal.loopNorm ε * C ε *
      ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ((1 - y : ℝ) * A₁ + (y : ℝ) * A₀) * e
  have hGc : ContinuousOn G (Ioo 0 X) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_) (by fun_prop)
    refine ContinuousOn.cpow (by fun_prop) continuousOn_const fun lp h => ?_
    exact ofReal_mem_slitPlane.2 (mul_pos (hy _ h).1 (sub_pos.2 (hy _ h).2))
  have hGb : ∀ lp ∈ Ioo (0 : ℝ) X, ‖G lp‖ ≤ ‖D‖ * (‖A₁‖ + ‖A₀‖) := by
    intro lp h
    obtain ⟨y1, y2⟩ := hy _ h
    have hb0 : 0 < lp / X * (1 - lp / X) := mul_pos y1 (sub_pos.2 y2)
    have e1 : ‖((lp / X * (1 - lp / X) : ℝ) : ℂ) ^ (-ε)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hb0]
      exact Real.rpow_le_one hb0.le (by nlinarith) (by simp; linarith)
    have e2 : ‖((1 - lp / X : ℝ) : ℂ) * A₁ + (lp / X : ℝ) * A₀‖ ≤ ‖A₁‖ + ‖A₀‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 y2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos y1]
        exact mul_le_of_le_one_left (norm_nonneg _) y2.le
    dsimp only [G]
    rw [norm_mul, norm_mul]
    refine mul_le_mul ?_ e2 (norm_nonneg _) (norm_nonneg _)
    exact mul_le_of_le_one_right (norm_nonneg _) e1
  have hval : ∫ lp in (0 : ℝ)..X, G lp = struckN C ε / X * radInt g X κ qm η (α ε) (β ε) ε := by
    refine (integral_plus hg' hη h0 hκ0 hε D).trans ?_
    rw [hD, struckN]
    field_simp
  rw [← hval]
  have hend : ∀ {G' : ℝ → ℂ} {φ : ℝ → ℂ}, (∀ x ∈ Ioo (0 : ℝ) X, φ x = G' x) → ContinuousOn G' (Ioo 0 X) →
      (∀ x ∈ Ioo (0 : ℝ) X, ‖G' x‖ ≤ ‖D‖ * (‖A₁‖ + ‖A₀‖)) → endpointRegAny φ X = ∫ x in (0 : ℝ)..X, G' x := by
    intro G' φ h1 h2 h3
    rw [endpointRegAny_of_bounded h0 (h2.congr h1) fun x hx => by rw [h1 x hx]; exact h3 x hx,
      intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h0.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h1
  rcases F.hs with e | e
  · rw [WilsonOne.hardValueOne_two_bps _ _ _ _ _ _ _ hpin F.hard (F.breakpoints_eq z hX h0 (.inl ⟨e, rfl⟩))]
    refine hend (fun x hx => ?_) hGc hGb
    have h5 : (s : ℝ) * (-(t.route.qCoeff hg * qp) + x) + t.route.qCoeff hg * qp = x := by rw [e]; push_cast; ring
    rw [hI _ (by rw [h5]; exact hx), h5]
  · rw [WilsonOne.hardValueOne_two_bps _ _ _ _ _ _ _ hpin F.hard (F.breakpoints_eq z hX h0 (.inr ⟨e, rfl⟩))]
    have hr : ∀ x ∈ Ioo (0 : ℝ) X, X - x ∈ Ioo (0 : ℝ) X := fun x hx => ⟨sub_pos.2 hx.2, by linarith [hx.1]⟩
    refine (hend (G' := fun x => G (X - x)) (fun x hx => ?_) (hGc.comp (by fun_prop) hr) fun x hx => hGb _ (hr x hx)).trans ?_
    · have h5 : (s : ℝ) * (t.route.qCoeff hg * qp - X + x) + t.route.qCoeff hg * qp = X - x := by
        rw [e]; push_cast; ring
      rw [hI _ (by rw [h5]; exact hr x hx), h5]
    · rw [intervalIntegral.integral_comp_sub_left G X, sub_self, sub_zero]

end ExactForm

end DISFact.NonVac
