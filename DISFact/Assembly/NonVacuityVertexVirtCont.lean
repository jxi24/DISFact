import DISFact.Assembly.NonVacuityVertexVirtReg

/-!
# [P5.V.1.X6] Joint continuity and holomorphy of the numerators of the exact virtual vertex cut
-/

namespace DISFact.NonVac

set_option maxHeartbeats 1600000

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.RegionReal

section Cont

variable {α : Type*} [TopologicalSpace α] {ε t S M : α → ℂ} {p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ : α → ℝ} (A B : ℂ) (Pp Pm : ℝ)

/-- **[P5.V.1.X6.h15c]** The numerator as a polynomial in the products of momenta is continuous. -/
theorem continuous_virtF_aux {ε rm sm rs Kr Ks KP Pr Ps Km : α → ℂ} (h0 : Continuous ε) (h1 : Continuous rm) (h2 : Continuous sm)
    (h3 : Continuous rs) (h4 : Continuous Kr) (h5 : Continuous Ks) (h6 : Continuous KP) (h7 : Continuous Pr) (h8 : Continuous Ps)
    (h9 : Continuous Km) :
    Continuous fun x => A * (1 - ε x) * (ε x * (Ks x * rm x + rs x * Km x) - (2 + ε x) * (Kr x * sm x)) -
      B * ((1 - ε x) * (rs x * (KP x * Pm - Pp * Pm * Km x) + Km x * Pr x * Ps x) + ε x * (KP x * Pr x * sm x + Kr x * Pm * Ps x) -
        (KP x * Ps x * rm x + Ks x * Pm * Pr x) - (1 + ε x) * (Pp * Pm) * (Kr x * sm x - Ks x * rm x)) := by
  have m1 := h5.mul h1
  have m2 := h3.mul h9
  have m3 := h4.mul h2
  have m4 : Continuous fun x => KP x * (Pm : ℂ) - (Pp : ℂ) * Pm * Km x := (h6.mul continuous_const).sub (continuous_const.mul h9)
  have m5 := h3.mul m4
  have m6 := (h9.mul h7).mul h8
  have m7 := (h6.mul h7).mul h2
  have m8 : Continuous fun x => Kr x * (Pm : ℂ) * Ps x := (h4.mul continuous_const).mul h8
  have m9 := (h6.mul h8).mul h1
  have m10 : Continuous fun x => Ks x * (Pm : ℂ) * Pr x := (h5.mul continuous_const).mul h7
  have e1 : Continuous fun x => 1 - ε x := continuous_const.sub h0
  have e2 : Continuous fun x => 2 + ε x := continuous_const.add h0
  have e3 : Continuous fun x => (1 + ε x) * ((Pp : ℂ) * Pm) := (continuous_const.add h0).mul continuous_const
  have n1 : Continuous fun x => A * (1 - ε x) := continuous_const.mul e1
  have n2 := n1.mul ((h0.mul (m1.add m2)).sub (e2.mul m3))
  have n3 := (((e1.mul (m5.add m6)).add (h0.mul (m7.add m8))).sub (m9.add m10)).sub (e3.mul (m3.sub m1))
  exact n2.sub (continuous_const.mul n3)

/-- **[P5.V.1.X6.h15]** The numerator is jointly continuous. -/
@[fun_prop]
theorem continuous_virtF (he : Continuous ε) (hp : Continuous p) (hkm : Continuous km) (hKp : Continuous Kp) (hKm : Continuous Km)
    (hT : Continuous T) (hl : Continuous lp) (ht : Continuous t) (hS : Continuous S) (hM : Continuous M) :
    Continuous fun x => virtF A B (ε x) Pp Pm (p x) (km x) (Kp x) (Km x) (T x) (lp x) (t x) (S x) (M x) := by
  have r1 : Continuous fun x => ((km x : ℂ) - M x) := by fun_prop
  have r2 : Continuous fun x => ((Km x : ℂ) - M x) := by fun_prop
  have r3 : Continuous fun x => (((p x : ℂ) - lp x) * (Km x - M x) + (km x - M x) * (Kp x - lp x) - (T x - 2 * t x + S x)) := by
    fun_prop
  have r4 : Continuous fun x => ((Kp x : ℂ) * (km x - M x) + Km x * (p x - lp x) - (T x - t x)) := by fun_prop
  have r5 : Continuous fun x => ((Kp x : ℂ) * (Km x - M x) + Km x * (Kp x - lp x) - (T x - t x)) := by fun_prop
  have r6 : Continuous fun x => ((Kp x : ℂ) * Pm + Km x * Pp) := by fun_prop
  have r7 : Continuous fun x => ((Pp : ℂ) * (km x - M x) + Pm * (p x - lp x)) := by fun_prop
  have r8 : Continuous fun x => ((Pp : ℂ) * (Km x - M x) + Pm * (Kp x - lp x)) := by fun_prop
  have r9 : Continuous fun x => (Km x : ℂ) := by fun_prop
  refine (continuous_virtF_aux A B Pp Pm he r1 r2 r3 r4 r5 r6 r7 r8 r9).congr fun x => ?_
  simp only [virtF]

/-- **[P5.V.1.X6.h15a]** The coefficients are jointly continuous. -/
@[fun_prop]
theorem continuous_virtF2 (he : Continuous ε) (hKp : Continuous Kp) (hKm : Continuous Km) :
    Continuous fun x => virtF2 A B (ε x) Pp Pm (Kp x) (Km x) := by
  have k1 : Continuous fun x => (Kp x : ℂ) := continuous_ofReal.comp hKp
  have k2 : Continuous fun x => (Km x : ℂ) := continuous_ofReal.comp hKm
  have e1 : Continuous fun x => 1 - ε x := continuous_const.sub he
  have k3 : Continuous fun x => (Kp x : ℂ) * Pm + Km x * Pp := (k1.mul continuous_const).add (k2.mul continuous_const)
  have k4 : Continuous fun x => (Km x : ℂ) * (Pp : ℂ) ^ 2 - (Kp x * Pm + Km x * Pp) * Pp - Kp x * Pm * Pp :=
    ((k2.mul continuous_const).sub (k3.mul continuous_const)).sub ((k1.mul continuous_const).mul continuous_const)
  have k5 : Continuous fun x => A * (1 - ε x) * (-2 * (Kp x : ℂ)) := (continuous_const.mul e1).mul (continuous_const.mul k1)
  exact k5.sub (continuous_const.mul (e1.mul k4))

@[fun_prop, inherit_doc continuous_virtF2]
theorem continuous_virtFS (he : Continuous ε) (hKp : Continuous Kp) (hKm : Continuous Km) :
    Continuous fun x => virtFS A B (ε x) Pp Pm (Kp x) (Km x) := by
  have k1 : Continuous fun x => (Kp x : ℂ) := continuous_ofReal.comp hKp
  have k2 : Continuous fun x => (Km x : ℂ) := continuous_ofReal.comp hKm
  have e1 : Continuous fun x => 1 - ε x := continuous_const.sub he
  have k3 : Continuous fun x => (Kp x : ℂ) * Pm + Km x * Pp := (k1.mul continuous_const).add (k2.mul continuous_const)
  have k4 : Continuous fun x => ((Kp x : ℂ) * Pm + Km x * Pp) * Pm - Pp * Pm * Km x :=
    (k3.mul continuous_const).sub (continuous_const.mul k2)
  have k5 : Continuous fun x => A * (1 - ε x) * (ε x * (Km x : ℂ)) := (continuous_const.mul e1).mul (he.mul k2)
  exact k5.neg.add (continuous_const.mul (e1.mul k4))

/-- **[P5.V.1.X6.h15b]** The reduced numerators are jointly continuous. -/
@[fun_prop]
theorem continuous_virtQ (he : Continuous ε) (hp : Continuous p) (hkm : Continuous km) (hKp : Continuous Kp) (hKm : Continuous Km)
    (hT : Continuous T) (hl : Continuous lp) (hh : Continuous h) (h0 : Continuous s₀) (h1 : Continuous s₁) (he1 : Continuous e₁)
    (hb1 : Continuous b₁) (ht : Continuous t) :
    Continuous fun x => virtQ A B (ε x) Pp Pm (p x) (km x) (Kp x) (Km x) (T x) (lp x) (h x) (s₀ x) (s₁ x) (e₁ x) (b₁ x) (t x) := by
  unfold virtQ virtG
  exact continuous_virtF A B Pp Pm he hp hkm hKp hKm hT hl ht (by fun_prop) (by fun_prop)

@[fun_prop, inherit_doc continuous_virtQ]
theorem continuous_virtQ2 (he : Continuous ε) (hp : Continuous p) (hkm : Continuous km) (hKp : Continuous Kp) (hKm : Continuous Km)
    (hT : Continuous T) (hl : Continuous lp) (hh : Continuous h) (h0 : Continuous s₀) (h1 : Continuous s₁) (he1 : Continuous e₁)
    (hb1 : Continuous b₁) :
    Continuous fun x => virtQ2 A B (ε x) Pp Pm (p x) (km x) (Kp x) (Km x) (T x) (lp x) (h x) (s₀ x) (s₁ x) (e₁ x) (b₁ x) := by
  unfold virtQ2
  have q := fun z : ℂ => continuous_virtQ A B Pp Pm he hp hkm hKp hKm hT hl hh h0 h1 he1 hb1 (continuous_const (y := z))
  exact (((q 1).add (q (-1))).div_const 2).sub (q 0)

@[fun_prop, inherit_doc continuous_virtQ]
theorem continuous_virtW (he : Continuous ε) (hp : Continuous p) (hkm : Continuous km) (hKp : Continuous Kp) (hKm : Continuous Km)
    (hT : Continuous T) (hl : Continuous lp) (hh : Continuous h) (h0 : Continuous s₀) (h1 : Continuous s₁) (he1 : Continuous e₁)
    (hb1 : Continuous b₁) (he2 : Continuous e₂) (hb2 : Continuous b₂) (ht : Continuous t) :
    Continuous fun x => virtW A B (ε x) Pp Pm (p x) (km x) (Kp x) (Km x) (T x) (lp x) (h x) (s₀ x) (s₁ x) (e₁ x) (b₁ x) (e₂ x) (b₂ x)
      (t x) := by
  unfold virtW virtG
  have q := fun z : ℂ => continuous_virtF A B Pp Pm he hp hkm hKp hKm hT hl ht
    (S := fun x => h x * z + s₀ x + s₁ x * t x) (by fun_prop) (continuous_const (y := z))
  exact (((q 1).sub (q 0)).sub (continuous_virtF2 A B Pp Pm he hKp hKm)).add
    ((continuous_virtF2 A B Pp Pm he hKp hKm).mul (by fun_prop))

end Cont

/-- **[P5.V.1.X6.h16]** The numerators are polynomials in `ε`. -/
theorem differentiable_virtNum (A B : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ : ℝ) (t : ℂ) :
    (Differentiable ℂ fun ε => virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t) ∧
      (Differentiable ℂ fun ε => virtQ2 A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁) ∧
      (Differentiable ℂ fun ε => virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t) ∧
      Differentiable ℂ fun ε => virtFS A B ε Pp Pm Kp Km := by
  have hF : ∀ t S M : ℂ, Differentiable ℂ fun ε => virtF A B ε Pp Pm p km Kp Km T lp t S M := fun t S M => by
    unfold virtF; fun_prop
  have hQ : ∀ t : ℂ, Differentiable ℂ fun ε => virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t := fun t => hF _ _ _
  have h2 : Differentiable ℂ fun ε => virtF2 A B ε Pp Pm Kp Km := by unfold virtF2; fun_prop
  refine ⟨hQ t, (((hQ 1).add (hQ (-1))).div_const 2).sub (hQ 0), ?_, by unfold virtFS; fun_prop⟩
  exact (((hF _ _ _).sub (hF _ _ _)).sub h2).add (h2.mul_const _)

end DISFact.NonVac
