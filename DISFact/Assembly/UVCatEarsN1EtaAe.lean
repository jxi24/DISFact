import DISFact.Assembly.UVCatEarsN1EtaLimit
import DISFact.Assembly.UVCatEarsHaarNull
import DISFact.Assembly.UVCancelTwo
import DISFact.Assembly.PartnerIdentityRegroup

/-!
# [R.15a.3.E.h2y28] N1c-η at almost every outer point

The minus components of the three lines of the N1 vertex loop are nonzero and distinct for a.e. outer
point `b` and a.e. `l⁻` (`q⁻ ≠ 0`), so the hypotheses of [R.15a.3.E.h2y27h] hold almost everywhere.
-/

namespace DISFact.GE

open MeasureTheory Filter Topology

variable {nf : ℕ} {Γ : CutGraph nf}

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **[R.15a.3.E.h2y28a]** A nonzero combination of the outer minus components avoids any value a.e. -/
theorem ae_minus_ne {J : Type} [Fintype J] (c : J → ℤ) (hc : ∃ j, c j ≠ 0) (r : ℝ) :
    ∀ᵐ b : J → LF.Momentum, ∑ j, (c j : ℝ) * (b j).1 + r ≠ 0 := by
  classical
  let φ : (J → LF.Momentum) →ₗ[ℝ] ℝ :=
    { toFun := fun b => ∑ j, (c j : ℝ) * (b j).1
      map_add' := fun z w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s z => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, Prod.smul_fst]
        exact Finset.sum_congr rfl fun i _ => by ring }
  obtain ⟨j, hj⟩ := hc
  have hx : φ (Pi.single j (1, 0)) ≠ 0 := by
    have : φ (Pi.single j (1, 0)) = c j := by
      change ∑ i, (c i : ℝ) * ((Pi.single j (1, 0) : J → LF.Momentum) i).1 = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [this]; exact_mod_cast hj
  have : (volume : Measure LF.Momentum).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (J → LF.Momentum)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun _ : J => (volume : Measure LF.Momentum)
  filter_upwards [CtGraphs.ae_linearMap_ne (volume : Measure (J → LF.Momentum)) φ hx (-r)] with z hz h
  exact hz (by linarith [show φ z = ∑ i, (c i : ℝ) * (z i).1 from rfl])

/-- **[R.15a.3.E.h2y28b]** Minus component of a line at the outer point `(b, l⁻)`. -/
theorem lineMinus_withHard (R : MomentumRouting Γ) (q : LC) (u : Fin Γ.g.loops)
    (b : {j // j ≠ u} → LF.Momentum) (lm : ℝ) (w : E2) (h : Fin Γ.g.nH) :
    lineMinus R q (withHard u b lm w) h = R.loopCoeff h u * lm +
      (∑ j : {j // j ≠ u}, (R.loopCoeff h j.1 : ℝ) * (b j).1 + R.qCoeff h * q.minus) := by
  rw [lineMinus, Fintype.sum_eq_add_sum_subtype_ne _ u, add_assoc]
  have h1 : ∀ j : {j // j ≠ u}, (withHard u b lm w : LoopMomenta Γ) j.1 = b j := fun j => by
    simp [withHard, j.2]
  simp only [h1]
  simp [withHard]

/-- **[R.15a.3.E.h2y28c] The minus components of the vertex-loop lines `a, b', g` are nonzero and distinct a.e.:**
`a` and `b'` differ by one photon momentum, `a + g` is the target leg `c`. -/
theorem ae_loopX_good (k : Kin nf) (hq : k.q.minus ≠ 0) (R : MomentumRouting Γ) (u : Fin Γ.g.loops)
    (a b' g e : Fin Γ.g.nH) (S : Bool) (ha : (R.loopCoeff a u : ℝ) * R.loopCoeff a u = 1)
    (hab : R.loopCoeff b' = R.loopCoeff a) (hqab : R.qCoeff b' ≠ R.qCoeff a)
    (hag : R.loopCoeff a + R.loopCoeff g = R.loopCoeff e) (he : R.loopCoeff e u = 0)
    (hne : R.loopCoeff e ≠ 0) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ᵐ lm : ℝ, ∀ w : E2,
      (∀ n, loopX k R (withHard u b lm w) u ![a, b', g] S n ≠ 0) ∧
        Function.Injective (loopX k R (withHard u b lm w) u ![a, b', g] S) := by
  have hc : ∃ j : {j // j ≠ u}, R.loopCoeff e j.1 ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact ⟨⟨j, fun h => hj (by rw [h, he]; rfl)⟩, hj⟩
  have hgu : (R.loopCoeff g u : ℝ) = -R.loopCoeff a u := by
    have := congrFun hag u
    rw [Pi.add_apply, he] at this
    exact_mod_cast (by omega : R.loopCoeff g u = -R.loopCoeff a u)
  filter_upwards [ae_minus_ne (fun j : {j // j ≠ u} => R.loopCoeff e j.1) hc
      ((R.qCoeff a + R.qCoeff g : ℤ) * k.q.minus),
    ae_minus_ne (fun j : {j // j ≠ u} => R.loopCoeff e j.1) hc
      ((R.qCoeff b' + R.qCoeff g : ℤ) * k.q.minus)] with b h1 h2
  set ca : ℝ := (R.loopCoeff a u : ℝ) with hca
  set A : ℝ := ∑ j : {j // j ≠ u}, (R.loopCoeff a j.1 : ℝ) * (b j).1 with hA
  set G : ℝ := ∑ j : {j // j ≠ u}, (R.loopCoeff g j.1 : ℝ) * (b j).1 with hG
  have hAG : ∑ j : {j // j ≠ u}, (R.loopCoeff e j.1 : ℝ) * (b j).1 = A + G := by
    rw [hA, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hag, Pi.add_apply]; push_cast; ring
  rw [hAG] at h1 h2
  push_cast at h1 h2
  have hca0 : ca ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hS : (Chain.i0Sign S : ℝ) ≠ 0 := by cases S <;> simp [Chain.i0Sign]
  have hq' : ((R.qCoeff b' : ℝ) - R.qCoeff a) * k.q.minus ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hqab)) hq
  have ne : ∀ x : ℝ, ∀ᵐ lm : ℝ, lm ≠ x := fun x => by simp [ae_iff, measure_singleton]
  filter_upwards [ne (-(ca * (A + R.qCoeff a * k.q.minus))), ne (-(ca * (A + R.qCoeff b' * k.q.minus))),
    ne (ca * (G + R.qCoeff g * k.q.minus))] with lm l1 l2 l3 w
  have xa : loopX k R (withHard u b lm w) u ![a, b', g] S 0 =
      Chain.i0Sign S * (lm + ca * (A + R.qCoeff a * k.q.minus)) := by
    simp only [loopX, Matrix.cons_val_zero, lineMinus_withHard, ← hca, ← hA]
    linear_combination (Chain.i0Sign S * lm) * ha
  have xb : loopX k R (withHard u b lm w) u ![a, b', g] S 1 =
      Chain.i0Sign S * (lm + ca * (A + R.qCoeff b' * k.q.minus)) := by
    simp only [loopX, Matrix.cons_val_one, Matrix.cons_val_zero, lineMinus_withHard, hab, ← hca, ← hA]
    linear_combination (Chain.i0Sign S * lm) * ha
  have xg : loopX k R (withHard u b lm w) u ![a, b', g] S 2 =
      Chain.i0Sign S * (lm - ca * (G + R.qCoeff g * k.q.minus)) := by
    have : (![a, b', g] : Fin 3 → Fin Γ.g.nH) 2 = g := rfl
    simp only [loopX, this, lineMinus_withHard, hgu, ← hG]
    linear_combination (Chain.i0Sign S * lm) * ha
  have dab : loopX k R (withHard u b lm w) u ![a, b', g] S 0 ≠ loopX k R (withHard u b lm w) u ![a, b', g] S 1 := by
    rw [xa, xb]
    intro h
    have h := mul_left_cancel₀ hS h
    exact mul_ne_zero hca0 hq' (by linear_combination -h)
  have dag : loopX k R (withHard u b lm w) u ![a, b', g] S 0 ≠ loopX k R (withHard u b lm w) u ![a, b', g] S 2 := by
    rw [xa, xg]
    intro h
    have h := mul_left_cancel₀ hS h
    exact mul_ne_zero hca0 h1 (by linear_combination h)
  have dbg : loopX k R (withHard u b lm w) u ![a, b', g] S 1 ≠ loopX k R (withHard u b lm w) u ![a, b', g] S 2 := by
    rw [xb, xg]
    intro h
    have h := mul_left_cancel₀ hS h
    exact mul_ne_zero hca0 h2 (by linear_combination h)
  refine ⟨fun n => ?_, fun n n' h => ?_⟩
  · fin_cases n
    · exact fun h => mul_ne_zero hS (fun h' => l1 (by linarith)) (xa.symm.trans h)
    · exact fun h => mul_ne_zero hS (fun h' => l2 (by linarith)) (xb.symm.trans h)
    · exact fun h => mul_ne_zero hS (fun h' => l3 (by linarith)) (xg.symm.trans h)
  · fin_cases n <;> fin_cases n' <;>
      first
      | rfl
      | exact absurd h dab
      | exact absurd h.symm dab
      | exact absurd h dag
      | exact absurd h.symm dag
      | exact absurd h dbg
      | exact absurd h.symm dbg

/-- **[R.15a.3.E.h2y28d]** `q⁻ ≠ 0` from `q⁺ ≠ 0` and `Q ≠ 0`. -/
theorem kin_q_minus_ne (k : Kin nf) (hq : k.q.plus ≠ 0) (hQ : k.Q ≠ 0) : k.q.minus ≠ 0 := by
  simp only [Kin.q, photonMom, neg_ne_zero] at hq ⊢
  refine div_ne_zero (pow_ne_zero 2 hQ) ?_
  rw [mul_assoc]
  exact mul_ne_zero two_ne_zero hq

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **[R.15a.3.E.h2y28e]** The loop lines of N1, left vertex: `c₄ = c₈`, `q₄ ≠ q₈`, `c₈ + c₁₀ = c₀`. -/
theorem n1L_loopLines (f g : Fin nf) (R : MomentumRouting (catEarsVertexLeftFG f g)) :
    R.loopCoeff 4 = R.loopCoeff 8 ∧ R.qCoeff 4 ≠ R.qCoeff 8 ∧
      R.loopCoeff 8 + R.loopCoeff 10 = R.loopCoeff 0 := by
  have p0 : R.loopCoeff 9 = -R.loopCoeff 0 := R.pair_loop 0
  have p8 : R.loopCoeff 5 = -R.loopCoeff 8 := R.pair_loop 8
  have q8 : R.qCoeff 5 = -R.qCoeff 8 := R.pair_q 8
  have d1 := R.cons_q 1
  have c1 := R.cons_loop 1
  have c3 := R.cons_loop 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at d1
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at c1 c3
  refine ⟨?_, by omega, ?_⟩
  · funext i
    have := congrFun c1 i; have := congrFun p8 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at *
    omega
  · funext i
    have := congrFun c3 i; have := congrFun p0 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at *
    omega

/-- **[R.15a.3.E.h2y28f] N1c-η for N1, left vertex, almost everywhere:** on every labelling and routing, `ξ = 1`,
`0 < x < 1`, `Q ≠ 0`, for a.e. outer point `b` and a.e. `l⁻` the shell average [GE.E30c] at `ε = 0`, `σ = 0`
converges as `η → 0⁺` for all large `tt`, and [GE.E30a] at `ε = 0` is that limit. -/
theorem n1L_ae_tendsto_uvBarShell (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) (hQ : k.Q ≠ 0)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ᵐ lm : ℝ, ∀ w : E2, ∀ᶠ tt in atTop,
      Tendsto (fun η => uvBarShell (Term.base k R) u (withHard u b lm w) 0 tt η 0) (𝓝[>] 0)
        (𝓝 (shellLimit k R hc (withHard u b lm w) u (σV 0) (n1LConst f g σV σH k) (σH 0) (σH 11) (σH 2)
          (σH 6) ![σH 8, σH 4, σH 10] true tt)) ∧
      uvBarInput (Term.base k R) u (withHard u b lm w) 0 tt =
        shellLimit k R hc (withHard u b lm w) u (σV 0) (n1LConst f g σV σH k) (σH 0) (σH 11) (σH 2)
          (σH 6) ![σH 8, σH 4, σH 10] true tt := by
  have z0 : R.loopCoeff (σH 0) u = 0 := hu _ (by simp [CutGraph.relabel])
  have z2 : R.loopCoeff (σH 2) u = 0 := hu _ (by simp [CutGraph.relabel])
  obtain ⟨c8, -, -, -⟩ := n1L_loopCoeff_sq f g R.unrelabel u z0 z2
  obtain ⟨l1, l2, l3⟩ := n1L_loopLines f g R.unrelabel
  obtain ⟨-, -, -, hall⟩ := n1L_legRouting f g R.unrelabel
  obtain ⟨n0, n2⟩ := legs_ne_zero_of_span R.unrelabel (by simp [FGraph.loops]) _ _ _ hall
  filter_upwards [n1L_tendsto_uvBarShell f g σV σH k hk hξ hT hx0 hx1 R hc u hu,
    ae_loopX_good k (kin_q_minus_ne k (kin_q_plus_ne k hx0 hx1).1 hQ) R u (σH 8) (σH 4) (σH 10) (σH 0) true
      c8 l1 l2 l3 z0 n0] with b h1 h2
  filter_upwards [h2] with lm h3 w
  exact h1 lm w (h3 w).1 (h3 w).2

/-- **[R.15a.3.E.h2y28e]** The loop lines of N1, right vertex: `c₆ = c₈`, `q₆ ≠ q₈`, `c₈ + c₁₀ = c₂`. -/
theorem n1R_loopLines (f g : Fin nf) (R : MomentumRouting (catEarsVertexRightFG f g)) :
    R.loopCoeff 6 = R.loopCoeff 8 ∧ R.qCoeff 6 ≠ R.qCoeff 8 ∧
      R.loopCoeff 8 + R.loopCoeff 10 = R.loopCoeff 2 := by
  have p0 : R.loopCoeff 9 = -R.loopCoeff 2 := R.pair_loop 2
  have p8 : R.loopCoeff 7 = -R.loopCoeff 8 := R.pair_loop 8
  have q8 : R.qCoeff 7 = -R.qCoeff 8 := R.pair_q 8
  have d1 := R.cons_q 2
  have c1 := R.cons_loop 2
  have c3 := R.cons_loop 3
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
    VertexKind.photonFlavor] at d1
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at c1 c3
  refine ⟨?_, by omega, ?_⟩
  · funext i
    have := congrFun c1 i; have := congrFun p8 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at *
    omega
  · funext i
    have := congrFun c3 i; have := congrFun p0 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at *
    omega

/-- **[R.15a.3.E.h2y28f] N1c-η for N1, right vertex, almost everywhere:** on every labelling and routing, `ξ = 1`,
`0 < x < 1`, `Q ≠ 0`, for a.e. outer point `b` and a.e. `l⁻` the shell average [GE.E30c] at `ε = 0`, `σ = 0`
converges as `η → 0⁺` for all large `tt`, and [GE.E30a] at `ε = 0` is that limit. -/
theorem n1R_ae_tendsto_uvBarShell (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1) (hQ : k.Q ≠ 0)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base k R) j = false)
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᵐ b : {j // j ≠ u} → LF.Momentum, ∀ᵐ lm : ℝ, ∀ w : E2, ∀ᶠ tt in atTop,
      Tendsto (fun η => uvBarShell (Term.base k R) u (withHard u b lm w) 0 tt η 0) (𝓝[>] 0)
        (𝓝 (shellLimit k R hc (withHard u b lm w) u (σV 0) (n1RConst f g σV σH k) (σH 2) (σH 11) (σH 0)
          (σH 4) ![σH 8, σH 6, σH 10] false tt)) ∧
      uvBarInput (Term.base k R) u (withHard u b lm w) 0 tt =
        shellLimit k R hc (withHard u b lm w) u (σV 0) (n1RConst f g σV σH k) (σH 2) (σH 11) (σH 0)
          (σH 4) ![σH 8, σH 6, σH 10] false tt := by
  have z0 : R.loopCoeff (σH 0) u = 0 := hu _ (by simp [CutGraph.relabel])
  have z2 : R.loopCoeff (σH 2) u = 0 := hu _ (by simp [CutGraph.relabel])
  obtain ⟨c8, -, -, -⟩ := n1R_loopCoeff_sq f g R.unrelabel u z0 z2
  obtain ⟨l1, l2, l3⟩ := n1R_loopLines f g R.unrelabel
  obtain ⟨-, -, -, hall⟩ := n1R_legRouting f g R.unrelabel
  obtain ⟨n0, n2⟩ := legs_ne_zero_of_span R.unrelabel (by simp [FGraph.loops]) _ _ _ hall
  filter_upwards [n1R_tendsto_uvBarShell f g σV σH k hk hξ hT hx0 hx1 R hc u hu,
    ae_loopX_good k (kin_q_minus_ne k (kin_q_plus_ne k hx0 hx1).1 hQ) R u (σH 8) (σH 6) (σH 10) (σH 2) false
      c8 l1 l2 l3 z2 n2] with b h1 h2
  filter_upwards [h2] with lm h3 w
  exact h1 lm w (h3 w).1 (h3 w).2

/-- **[R.15a.3.E.h2y28g]** The hypothesis `hu` of [R.15a.3.E.h2y28f] for the loop of a `uvSub` entry on a
labelling, from [R.15a.3.p3.h4i]: no target half-edge carries it. -/
theorem loopCoeff_target_eq_zero_of_uvSub {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (R : MomentumRouting (Γ.relabel σV σH)) {e : UVSub (Γ.relabel σV σH)} (he : e ∈ uvSubsOf R)
    (h : Fin (Γ.relabel σV σH).g.nH)
    (ht : (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx h) = .target) :
    R.loopCoeff h e.loop = 0 := by
  by_contra hh
  exact (GE.uvSubsOf_loop_ne_target (CutGraph.wellFormed_relabel hwf σV σH) R he hh).1 ht

end DISFact.CtGraphs
