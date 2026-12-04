import DISFact.Graphs.Model.SM

/-!
# Chapter 3 — Checks of the generated model file against the decided conventions (Agent N)

`DISFact/Graphs/Model/SM.lean` is generated from a UFO by `scripts/ufo2lean.py`, which is not
trusted. This file restates each generated rule in the form fixed by `NOTES/questions.md` Q4, Q5
and Q7 and proves the two agree:

* qq̄g `+i g_s γ^μ T^a` ([N.K1]); qq̄γ `+i e Q_q γ^μ` with `Q_d = −1/3`, `Q_u = 2/3` ([N.K2]);
* ggg `−g_s f^{abc}` times the standard three-gluon tensor ([N.K3]);
* gggg `i g_s²` times `f f` and metric products ([N.K4]);
* ghost `−g_s f^{abc} (p₂ + p₃)^μ = g_s f^{abc} p₁^μ` by momentum conservation ([N.K5]);
* right of the cut every scalar factor is conjugated ([N.K6]); eikonal rules of Q7 ([N.K7]);
* `g_s = 2√(π α_s)` ([N.K8]); Feynman-gauge gluon propagator `−i g^{μν}` ([N.K9]).
-/

namespace DISFact

namespace Model.SM

open Complex
open scoped Matrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[N.K1] Quark–gluon vertex** (Q4): left of the cut the UFO rule is `+i g_s γ^μ` with colour
`T^a`; right of the cut it is `−i g_s γ^μ`. -/
theorem qqg_eval {d : ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (D : DiracTraceRules d V A)
    (left : Bool) (G ee : ℝ) (x : Fin 3 → V) :
    (qqg left G ee x).toWord.eval D =
      (if left then I * G else -(I * G)) • D.γ (x 2) := by
  cases left <;> simp [qqg, V_74, GC_11, Chain.LineElem.toWord, Chain.sideConj, conj_ofReal]

/-- **[N.K1]** Colour of the quark–gluon vertex: `T^a` with `a` the gluon's label. -/
theorem qqg_color_eq (a : Fin 3 → Adj) : qqg_color a = SU3.su3.t (a 2) := rfl

/-- **[N.K2] Photon vertex of a down-type quark** (Q4: `+i e Q_q γ^μ`, `Q_d = −1/3`). -/
theorem qqaDown_coupling (G ee : ℝ) : GC_1 G ee = I * ee * (-1 / 3 : ℝ) := by
  simp [GC_1]; ring

/-- **[N.K2] Photon vertex of an up-type quark** (Q4: `+i e Q_q γ^μ`, `Q_u = 2/3`). -/
theorem qqaUp_coupling (G ee : ℝ) : GC_2 G ee = I * ee * (2 / 3 : ℝ) := by
  simp [GC_2]; ring

/-- **[N.K2]** The photon vertex is colour-diagonal. -/
theorem qqa_color (a : Fin 3 → Adj) : qqaDown_color a = 1 ∧ qqaUp_color a = 1 := ⟨rfl, rfl⟩

/-- **[N.K3] Three-gluon vertex** (Q4: `−g_s f^{abc}` times the UFO tensor `VVV1`), in the
standard form `g^{μν}(p₁ − p₂)^ρ + g^{νρ}(p₂ − p₃)^μ + g^{ρμ}(p₃ − p₁)^ν`, all momenta outgoing
(Q-UFO). -/
theorem ggg_eq (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (a : Fin 3 → Adj) (x p : Fin 3 → V) :
    ggg g G ee a x p = -(G : ℂ) * SU3.su3.structConst (a 0) (a 1) (a 2) *
      (g (x 0) (x 1) * g (x 2) (p 0 - p 1) + g (x 1) (x 2) * g (x 0) (p 1 - p 2) +
        g (x 0) (x 2) * g (x 1) (p 2 - p 0)) := by
  simp only [ggg, V_36, GC_10, VVV1, map_sub]
  ring

/-- **[N.K4] Four-gluon vertex** (Q4: `i g_s²` times `f f` and metric products), with the
structure constants in the form `f^{a₁a₂e} f^{a₃a₄e}`:
`i g_s² ∑_e [f^{12e}f^{34e}(g₁₄g₂₃ − g₁₃g₂₄) + f^{13e}f^{24e}(g₁₄g₂₃ − g₁₂g₃₄)
  + f^{14e}f^{23e}(g₁₃g₂₄ − g₁₂g₃₄)]`. -/
theorem gggg_eq (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (a : Fin 4 → Adj) (x p : Fin 4 → V) :
    gggg g G ee a x p = I * (G : ℂ) ^ 2 *
      ((∑ e, SU3.su3.structConst (a 0) (a 1) e * SU3.su3.structConst (a 2) (a 3) e) *
          (g (x 0) (x 3) * g (x 1) (x 2) - g (x 0) (x 2) * g (x 1) (x 3)) +
        (∑ e, SU3.su3.structConst (a 0) (a 2) e * SU3.su3.structConst (a 1) (a 3) e) *
          (g (x 0) (x 3) * g (x 1) (x 2) - g (x 0) (x 1) * g (x 2) (x 3)) +
        (∑ e, SU3.su3.structConst (a 0) (a 3) e * SU3.su3.structConst (a 1) (a 2) e) *
          (g (x 0) (x 2) * g (x 1) (x 3) - g (x 0) (x 1) * g (x 2) (x 3))) := by
  have hc : ∀ i j k l : Adj, (∑ e, SU3.su3.structConst e i j * SU3.su3.structConst k l e) =
      ∑ e, SU3.su3.structConst i j e * SU3.su3.structConst k l e := fun i j k l =>
    Finset.sum_congr rfl fun e _ => by rw [SU3.su3.structConst_cyclic e i j]
  simp only [gggg, V_37, GC_12, VVVV1, VVVV3, VVVV4, hc]
  ring

/-- **[N.K5] Ghost–gluon vertex** (Q4: `−g_s f^{abc}` · UUV1 = `−g_s f^{abc}(p₂ + p₃)^μ`, particles
(ghost, antighost, gluon), momenta outgoing, Q-UFO): with momentum conservation it is
`g_s f^{abc} p₁^μ`. -/
theorem ghost_eq_of_conservation (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (a : Fin 3 → Adj)
    (x p : Fin 3 → V) (hp : p 0 + p 1 + p 2 = 0) :
    ghost g G ee a x p = (G : ℂ) * SU3.su3.structConst (a 0) (a 1) (a 2) * g (x 2) (p 0) := by
  have h12 : p 1 + p 2 = -p 0 := by rw [eq_neg_iff_add_eq_zero, ← hp]; abel
  simp only [ghost, V_35, GC_10, UUV1, ← map_add, h12, map_neg]
  ring

/-- **[N.K6] Right of the cut** a quark propagator numerator is `−i p̸` and a quark–gluon vertex
is `−i g_s γ^μ`, the complex conjugates of the left rules (Q4). -/
theorem right_of_cut {d : ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (D : DiracTraceRules d V A)
    (G ee : ℝ) (p : V) (x : Fin 3 → V) :
    (quarkProp false p).toWord.eval D = (-I) • D.γ p ∧
      (qqg false G ee x).toWord.eval D = (-(I * G)) • D.γ (x 2) := by
  refine ⟨?_, by simpa using qqg_eval D false G ee x⟩
  simp [quarkProp, Chain.LineElem.toWord, Chain.sideConj, conj_I]

/-- **[N.K7] Eikonal vertex** (Q7): `+i g_s n^μ` (colour `T^a`) left of the cut and `−i g_s n^μ`
right of the cut. -/
theorem eikonalVertex_eq (g : LinearMap.BilinForm ℂ V) (G : ℝ) (n x : V) :
    eikonalVertex g true G n x = I * G * g n x ∧
      eikonalVertex g false G n x = -(I * G) * g n x := by
  constructor <;> simp [eikonalVertex, Chain.sideConj, conj_ofReal]

/-- **[N.K7] Eikonal propagator** (Q7): `i/(n·p + iδ)` left of the cut, `−i/(n·p − iδ)` right of
the cut, and the right rule is the complex conjugate of the left one. -/
theorem eikonalProp_eq (np δ : ℝ) :
    eikonalProp true np δ = I / (np + δ * I) ∧
      eikonalProp false np δ = -I / (np - δ * I) ∧
      eikonalProp false np δ = star (eikonalProp true np δ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [eikonalProp, Chain.sideConj, Chain.i0Sign]
  · simp [eikonalProp, Chain.sideConj, Chain.i0Sign, conj_I]; ring
  · simp [eikonalProp, Chain.sideConj, Chain.i0Sign, conj_I, conj_ofReal]

/-- **[N.K8] Strong coupling** (Q4: `g_s = 2√(π α_s)`): the UFO parameter `G`. -/
theorem G_of_aS_eq (aS : ℝ) (h : 0 ≤ aS) : G_of_aS aS = 2 * Real.sqrt (Real.pi * aS) := by
  rw [G_of_aS, mul_comm Real.pi, Real.sqrt_mul h]
  push_cast; ring

/-- **[N.K9] Feynman gauge** (Q5, `ξ = 1`): the gluon propagator numerator is `−i g^{μν}` left of
the cut and `+i g^{μν}` right of the cut. -/
theorem gluonPropNum_feynman (g : LinearMap.BilinForm ℂ V) (k x y : V) :
    gluonPropNum g true 1 k x y = -I * g x y ∧ gluonPropNum g false 1 k x y = I * g x y := by
  constructor <;> simp [gluonPropNum, Chain.sideConj, conj_I]

/-- **[N.K9]** General covariant gauge (Q5): `−i [g^{μν} − (1 − ξ) k^μ k^ν / k²]`. -/
theorem gluonPropNum_left (g : LinearMap.BilinForm ℂ V) (ξ : ℝ) (k x y : V) :
    gluonPropNum g true ξ k x y = -I * (g x y - (1 - ξ) * g k x * g k y / g k k) := rfl

/-- **[N.K10] Counterterm vertices** (decision Q-H1): `ctQuark` is `+i δ₂ p̸` and `ctCurrent`
is `+i e Q δ₁ γ^μ` left of the cut; right of the cut the `i` (and the real `e`, `Q`) are
conjugated and `δ₁`, `δ₂` are not (Q-N1). -/
theorem ct_eval {d : ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (D : DiracTraceRules d V A)
    (δ₁ δ₂ : ℂ) (ee Q : ℝ) (p x : V) :
    (ctQuark true δ₂ p).toWord.eval D = (I * δ₂) • D.γ p ∧
      (ctQuark false δ₂ p).toWord.eval D = (-I * δ₂) • D.γ p ∧
      (ctCurrent true ee Q δ₁ x).toWord.eval D = (I * ee * Q * δ₁) • D.γ x ∧
      (ctCurrent false ee Q δ₁ x).toWord.eval D = (-(I * ee * Q) * δ₁) • D.γ x := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;>
    simp [ctQuark, ctCurrent, Chain.LineElem.toWord, Chain.sideConj, conj_I, conj_ofReal]

/-- **[N.K11] Colour invariance of the quark–gluon vertex** (Q-H3-colour): for unitary `U`,
`U · qqg_color · U† = Σ_c R(U)_{c a} T^c`, with the gluon label `a = a 2`. The outgoing quark
(row, slot `.quark f`) is in **3**, the outgoing antiquark (column, `.antiquark f`) in **3̄**, the
gluon in the adjoint ([F2.14]). -/
theorem qqg_color_invariant {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (a : Fin 3 → Adj) :
    U * qqg_color a * Uᴴ = ∑ c, SU3.su3.adj U c (a 2) • SU3.su3.t c :=
  SU3.su3.conj_gen (by norm_num) hU (a 2)

/-- **[N.K11] Colour invariance of the three-gluon vertex**: all three gluon labels in the
adjoint ([F2.15]). -/
theorem ggg_invariant {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1)
    (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (a' b' c' : Adj) (x p : Fin 3 → V) :
    ∑ a, ∑ b, ∑ c, SU3.su3.adj U a a' * SU3.su3.adj U b b' * SU3.su3.adj U c c' *
      ggg g G ee ![a, b, c] x p = ggg g G ee ![a', b', c'] x p := by
  have h := SU3.su3.structConst_invariant (by norm_num) hU a' b' c'
  simp only [ggg, V_36, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h ⊢
  rw [← h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **[N.K11] Colour invariance of the ghost–gluon vertex**: ghost, antighost and gluon labels
in the adjoint ([F2.15]). -/
theorem ghost_invariant {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1)
    (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (a' b' c' : Adj) (x p : Fin 3 → V) :
    ∑ a, ∑ b, ∑ c, SU3.su3.adj U a a' * SU3.su3.adj U b b' * SU3.su3.adj U c c' *
      ghost g G ee ![a, b, c] x p = ghost g G ee ![a', b', c'] x p := by
  have h := SU3.su3.structConst_invariant (by norm_num) hU a' b' c'
  simp only [ghost, V_35, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h ⊢
  rw [← h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

end Model.SM

end DISFact
