import DISFact.Assembly.NonVacuityVertexVirtRes

/-!
# [P5.V.1.X5] The hard integrand of the exact virtual vertex cut at finite `η` in the two regions of `l⁺`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.RegionReal

variable {nf : ℕ} {Γ : CutGraph nf} {t : Term Γ} {k j : Fin Γ.g.loops} {hc hg : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {C : ℂ}
  {dens : LC → ℂ}

/-- **[P5.V.1.X5.d20]** The numerator at a complex value `M` of `l⁻`. -/
noncomputable def virtNumC (K : Kin nf) (ε : ℂ) (ρ : ℝ) (k k' : LC) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (M : ℂ) : ℂ :=
  virtNumL K ε ρ k k' ⟨lp, 0, v⟩ + virtA1 K ε ρ k k' lp v * M + virtA2 K ε k' * M ^ 2

/-- **[P5.V.1.X5.h19]** The residue numerator is linear in a common factor. -/
theorem threeRes_const_mul (p : Fin 3 → ℂ) (c A₀ A₁ A₂ : ℂ) (i : Fin 3) :
    threeRes p (c * A₀) (c * A₁) (c * A₂) i = c * threeRes p A₀ A₁ A₂ i := by
  unfold threeRes; ring

/-- **[P5.V.1.X5.f2] The hard integrand for `0 < l⁺ < K⁺`.** The first term does not depend on `(v, ρ)`. In the second,
`l⁻` is at the pole `l² = -iη` of the gluon. -/
theorem VirtForm.hardIntegrand_low (F : VirtForm t k j hc hg a s K C dens) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (l₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) {pp X lp : ℝ}
    {kT : EuclideanSpace ℝ (Fin 2)} (hpp : a * (z ⟨k, F.one.ne⟩).1 = pp) (hkT : (a : ℝ) • (z ⟨k, F.one.ne⟩).2 = kT)
    (hX : K.q.plus = -X) (hX0 : 0 < X) (hlp : s * l₀ + t.route.qCoeff hg * K.q.plus = lp) (h0 : 0 < lp) (h1 : lp < pp - X) :
    let Km : ℝ := LF.onShellMinus (pp - X) kT
    let k₀ : LC := ⟨pp, Km - K.q.minus, kT⟩
    let k' : LC := ⟨pp - X, Km, kT⟩
    let w : EuclideanSpace ℝ (Fin 2) := (s : ℝ) • v
    hardIntegrand t j (Pi.single j 1) z η ε l₀ v ρ =
      loopNorm ε * LF.cutFactor (pp - X) * (I * C * dens k₀) * (2 * Real.pi * I) *
        ((∏ i, (2 * (virtX pp (pp - X) lp i : ℂ)))⁻¹ * (if s = 1 then virtA2 K ε k' else 0) -
          ((lp / (2 * pp * (pp - X)) : ℝ) : ℂ) *
            (virtNumC K ε ρ k₀ k' lp w (((‖w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * lp)) /
              (virtDn ((lp / pp) • kT) w ρ (lp / pp * (1 - lp / pp) * virtKappa pp X K.q.minus kT) η *
                virtDn ((lp / (pp - X)) • kT) w ρ 0 η))) := by
  intro Km k₀ k' w
  have hp0 : 0 < pp := by linarith
  have hK0 : 0 < pp - X := h0.trans h1
  let U : Unique (FreeLoop t) := ⟨⟨⟨j, F.one.free⟩⟩, fun i => Subtype.ext ((F.one.all i.1).resolve_left fun e => by
    have := i.2; rw [F.one.cutLoop_eq, e] at this; simp at this)⟩
  have hx : ∀ i, virtX pp (pp - X) lp i ≠ 0 := fun i => by
    fin_cases i
    exacts [h0.ne', (show lp - pp < 0 by linarith).ne, (show lp - (pp - X) < 0 by linarith).ne]
  have h := F.hardIntegrand_eq z η hε l₀ v ρ
  dsimp only at h
  rw [hpp, hkT, hlp, hX, ← sub_eq_add_neg] at h
  have hm := minusValue_three_low (ι := FreeLoop t) F.hs (t.route.qCoeff hg * K.q.minus) (virtX pp (pp - X) lp)
    (virtR (Km - K.q.minus) Km) (virtE kT w ρ) hη h0 (show lp - pp < 0 by linarith) (show lp - (pp - X) < 0 by linarith)
    (show lp - pp ≠ lp - (pp - X) by intro e; linarith)
    (I * C * dens k₀ * virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩) (I * C * dens k₀ * virtA1 K ε ρ k₀ k' lp w)
    (I * C * dens k₀ * virtA2 K ε k')
  refine h.trans ((congrArg _ hm).trans ?_)
  obtain ⟨hr, -⟩ := threeRes_div (virtX pp (pp - X) lp) (virtR (Km - K.q.minus) Km) (virtE kT w ρ) η hx
    (virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩) (virtA1 K ε ρ k₀ k' lp w) (virtA2 K ε k')
  obtain ⟨d1, d2⟩ := dens_at_gluon (qm := K.q.minus) (ρ := ρ) (η := η) (kT := kT) (v := w) hp0.ne' hK0.ne' h0.ne'
  dsimp only at hr d1 d2
  rw [d1, d2] at hr
  have hM : LF.lfPole (virtX pp (pp - X) lp 0) (virtR (Km - K.q.minus) Km 0) (virtE kT w ρ 0) η =
      ((‖w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * lp) := by simp [LF.lfPole, virtX, virtR, virtE]
  rw [hM] at hr
  rw [threeRes_const_mul]
  have hr' : (∏ i, (2 * (virtX pp (pp - X) lp i : ℂ)))⁻¹ * threeRes (fun i => LF.lfPole (virtX pp (pp - X) lp i)
      (virtR (Km - K.q.minus) Km i) (virtE kT w ρ i) η) (virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩) (virtA1 K ε ρ k₀ k' lp w)
        (virtA2 K ε k') 0 = ((lp / (2 * pp * (pp - X)) : ℝ) : ℂ) *
            (virtNumC K ε ρ k₀ k' lp w (((‖w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * lp)) /
              (virtDn ((lp / pp) • kT) w ρ (lp / pp * (1 - lp / pp) * virtKappa pp X K.q.minus kT) η *
                virtDn ((lp / (pp - X)) • kT) w ρ 0 η)) := by
    refine hr.trans ?_
    unfold virtNumC
    generalize virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩ + _ + _ = N
    generalize virtDn _ _ _ _ _ = A
    generalize virtDn _ _ _ _ _ = B
    have e : (2 * (virtX pp (pp - X) lp 0 : ℂ) * (-((pp / lp : ℝ) : ℂ) * A * (-(((pp - X) / lp : ℝ) : ℂ) * B))) =
        ((lp / (2 * pp * (pp - X)) : ℝ) : ℂ)⁻¹ * (A * B) := by
      have a1 : (lp : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have a2 : (pp : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      have a3 : (pp : ℂ) - X ≠ 0 := by exact_mod_cast hK0.ne'
      simp only [virtX, Matrix.cons_val_zero]
      push_cast
      field_simp
    rw [e]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [← hr']
  split_ifs <;> ring

/-- **[P5.V.1.X5.f3] The hard integrand for `K⁺ < l⁺ < k⁺`,** `l⁻` at the pole `(k - l)² = -iη`. -/
theorem VirtForm.hardIntegrand_high (F : VirtForm t k j hc hg a s K C dens) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (l₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) {pp X lp : ℝ}
    {kT : EuclideanSpace ℝ (Fin 2)} (hpp : a * (z ⟨k, F.one.ne⟩).1 = pp) (hkT : (a : ℝ) • (z ⟨k, F.one.ne⟩).2 = kT)
    (hX : K.q.plus = -X) (hK0 : 0 < pp - X) (hlp : s * l₀ + t.route.qCoeff hg * K.q.plus = lp) (h0 : pp - X < lp)
    (h1 : lp < pp) :
    let Km : ℝ := LF.onShellMinus (pp - X) kT
    let k₀ : LC := ⟨pp, Km - K.q.minus, kT⟩
    let k' : LC := ⟨pp - X, Km, kT⟩
    let w : EuclideanSpace ℝ (Fin 2) := (s : ℝ) • v
    hardIntegrand t j (Pi.single j 1) z η ε l₀ v ρ =
      loopNorm ε * LF.cutFactor (pp - X) * (I * C * dens k₀) * (2 * Real.pi * I) *
        (-((∏ i, (2 * (virtX pp (pp - X) lp i : ℂ)))⁻¹ * (if s = 1 then 0 else virtA2 K ε k')) -
          (((pp - lp) / (2 * pp * X) : ℝ) : ℂ) *
            (virtNumC K ε ρ k₀ k' lp w ((Km - K.q.minus : ℝ) - ((‖kT - w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * (pp - lp : ℝ))) /
              (virtDn ((lp / pp) • kT) w ρ (lp / pp * (1 - lp / pp) * virtKappa pp X K.q.minus kT) η *
                virtDn ((1 : ℝ) • kT) w ρ ((pp - lp) / X * (1 - (pp - lp) / X) * (2 * X * K.q.minus)) η))) := by
  intro Km k₀ k' w
  have hl0 : 0 < lp := hK0.trans h0
  have hp0 : 0 < pp := hl0.trans h1
  have hX0 : 0 < X := by linarith
  have hlp' : 0 < pp - lp := sub_pos.2 h1
  let U : Unique (FreeLoop t) := ⟨⟨⟨j, F.one.free⟩⟩, fun i => Subtype.ext ((F.one.all i.1).resolve_left fun e => by
    have := i.2; rw [F.one.cutLoop_eq, e] at this; simp at this)⟩
  have hx : ∀ i, virtX pp (pp - X) lp i ≠ 0 := fun i => by
    fin_cases i
    exacts [hl0.ne', (show lp - pp < 0 by linarith).ne, (show 0 < lp - (pp - X) by linarith).ne']
  have h := F.hardIntegrand_eq z η hε l₀ v ρ
  dsimp only at h
  rw [hpp, hkT, hlp, hX, ← sub_eq_add_neg] at h
  have hm := minusValue_three_high (ι := FreeLoop t) F.hs (t.route.qCoeff hg * K.q.minus) (virtX pp (pp - X) lp)
    (virtR (Km - K.q.minus) Km) (virtE kT w ρ) hη hl0 (show lp - pp < 0 by linarith) (show 0 < lp - (pp - X) by linarith)
    (show lp ≠ lp - (pp - X) by intro e; linarith)
    (I * C * dens k₀ * virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩) (I * C * dens k₀ * virtA1 K ε ρ k₀ k' lp w)
    (I * C * dens k₀ * virtA2 K ε k')
  refine h.trans ((congrArg _ hm).trans ?_)
  obtain ⟨-, hr⟩ := threeRes_div (virtX pp (pp - X) lp) (virtR (Km - K.q.minus) Km) (virtE kT w ρ) η hx
    (virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩) (virtA1 K ε ρ k₀ k' lp w) (virtA2 K ε k')
  obtain ⟨d1, d2⟩ := dens_at_quark (qm := K.q.minus) (ρ := ρ) (η := η) (kT := kT) (v := w) hp0.ne' hX0.ne'
    (show lp - pp ≠ 0 by intro e; linarith) hK0.ne'
  dsimp only at hr d1 d2
  rw [d1, d2] at hr
  have a1 : (pp : ℂ) - lp ≠ 0 := by exact_mod_cast hlp'.ne'
  have a2 : (pp : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have a3 : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have a4 : (lp : ℂ) - pp = -(pp - lp) := by ring
  have hM : LF.lfPole (virtX pp (pp - X) lp 1) (virtR (Km - K.q.minus) Km 1) (virtE kT w ρ 1) η =
      (Km - K.q.minus : ℝ) - ((‖kT - w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * (pp - lp : ℝ)) := by
    simp only [LF.lfPole, virtX, virtR, virtE, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    rw [a4, mul_neg, div_neg]
    ring
  rw [hM] at hr
  rw [threeRes_const_mul]
  have hr' : (∏ i, (2 * (virtX pp (pp - X) lp i : ℂ)))⁻¹ * threeRes (fun i => LF.lfPole (virtX pp (pp - X) lp i)
      (virtR (Km - K.q.minus) Km i) (virtE kT w ρ i) η) (virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩) (virtA1 K ε ρ k₀ k' lp w)
        (virtA2 K ε k') 1 = -((((pp - lp) / (2 * pp * X) : ℝ) : ℂ) *
            (virtNumC K ε ρ k₀ k' lp w ((Km - K.q.minus : ℝ) - ((‖kT - w‖ ^ 2 + ρ ^ 2 : ℝ) - η * I) / (2 * (pp - lp : ℝ))) /
              (virtDn ((lp / pp) • kT) w ρ (lp / pp * (1 - lp / pp) * virtKappa pp X K.q.minus kT) η *
                virtDn ((1 : ℝ) • kT) w ρ ((pp - lp) / X * (1 - (pp - lp) / X) * (2 * X * K.q.minus)) η))) := by
    refine hr.trans ?_
    unfold virtNumC
    generalize virtNumL K ε ρ k₀ k' ⟨lp, 0, w⟩ + _ + _ = N
    generalize virtDn _ _ _ _ _ = A
    generalize virtDn _ _ _ _ _ = B
    have e : (2 * (virtX pp (pp - X) lp 1 : ℂ) * (-((pp / (pp - lp) : ℝ) : ℂ) * A * (-((X / (pp - lp) : ℝ) : ℂ) * B))) =
        -((((pp - lp) / (2 * pp * X) : ℝ) : ℂ)⁻¹ * (A * B)) := by
      simp only [virtX, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      rw [a4]
      field_simp
    rw [e]
    simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv]
    ring
  have hfin : ∀ (n c d P R B : ℂ), P * R = -B → n * (P * (2 * Real.pi * I * (c * R - c * d))) =
      n * c * (2 * Real.pi * I) * (-(P * d) - B) := fun n c d P R B e => by
    linear_combination (n * c * (2 * Real.pi * I)) * e
  have := hfin (loopNorm ε * LF.cutFactor (pp - X)) (I * C * dens k₀) (if s = 1 then 0 else virtA2 K ε k') _ _ _ hr'
  refine Eq.trans ?_ this
  split_ifs <;> ring

end DISFact.NonVac
