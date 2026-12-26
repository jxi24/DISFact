import DISFact.Assembly.HardKernelVertexRegion
import DISFact.Assembly.UVVertexTreeValue

/-!
# [P4.h13.reg.e10] The region term `T_{T} Γ` of the vertex graph: cut line and momenta

The representative is `vertexLeft` [R.15a.3.p3.h4r], a labelling of the vertex correction left of the cut:
its pre-integrand with the projection on the target lines is known. Loop `o` is the target loop, loop `u`
the gluon loop. With `κ = ±1`, `s = ±1` the coefficients of the lines `7`, `2` and `k̂⁺ = −q̂⁺`, the gluon has
`l = −s ℓ_u`, and the other hard lines carry `k̂ − l`, `k̂ + q̂ − l` and `k̂ + q̂ = (0, q̂⁻, 0)`.
-/

namespace DISFact.HardKernelReal

open MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs

variable {th : QCDTheory}

/-- **[P4.h13.reg.e10.d1]** The routings of the vertex graph in use: loop `o` runs through the target, loop
`u` is the virtual loop, and `q` runs through the lines `5` and `7` only. -/
structure VertexRoute {f : Fin th.nf} (R : MomentumRouting (vertexLeft f))
    (o u : Fin (vertexLeft f).g.loops) : Prop where
  centre : Centre (vertexLeftQFrame false f) R 1 o u
  q2 : R.qCoeff 2 = 0
  q4 : R.qCoeff 4 = 0
  q5 : R.qCoeff 5 = 1
  q7 : R.qCoeff 7 = 1

/-- **[P4.h13.reg.e10.h1]** The routing [GE.7] of every labelling is of this form. -/
theorem exists_vertexRoute (f : Fin th.nf) {σV : Equiv.Perm (Fin (vertexLeft f).g.nV)}
    {σH : Equiv.Perm (Fin (vertexLeft f).g.nH)} {R' : MomentumRouting ((vertexLeft f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexLeft f).relabel σV σH)
      ((vertexLeft f).relabel σV σH).regionUnion = some R') : ∃ o u, VertexRoute R'.unrelabel o u := by
  obtain ⟨⟨o, u, hC⟩, h2, h4, h5, h7⟩ := vertexLeft_routing_facts f hR
  exact ⟨o, u, hC, h2, h4, h5.trans h7, h7⟩

/-- **[P4.h13.reg.e10.d2]** The unapproximated term. -/
noncomputable abbrev vertexBase (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeft f))
    (l : List (UVSub (vertexLeft f))) : Term (vertexLeft f) := { Term.base K R with uvSub := l }

/-- **[P4.h13.reg.e10.d3]** The region term `T_{T} Γ`. -/
noncomputable abbrev vertexTerm (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeft f))
    (l : List (UVSub (vertexLeft f))) : Term (vertexLeft f) := vertexLeftT0 f (vertexBase f K R l)

namespace VertexRoute

variable {f : Fin th.nf} {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}

/-- **[P4.h13.reg.e10.h2]** The coefficients of the two loops. -/
theorem coeffs (h : VertexRoute R o u) :
    (R.loopCoeff 7 o = 1 ∨ R.loopCoeff 7 o = -1) ∧ R.loopCoeff 7 u = 0 ∧
      (R.loopCoeff 2 u = 1 ∨ R.loopCoeff 2 u = -1) ∧ R.loopCoeff 2 o = R.loopCoeff 7 o ∧
      (∀ j, R.loopCoeff 5 j = R.loopCoeff 2 j) ∧
      (∀ j, R.loopCoeff 4 j = R.loopCoeff 7 j - R.loopCoeff 2 j) := by
  refine ⟨h.centre.co, h.centre.cu, h.centre.tu, ?_, fun j => ?_, fun j => ?_⟩
  · have := h.centre.tout; rw [one_mul] at this; exact this
  · have h2 : R.loopCoeff 5 j = 0 * R.loopCoeff 7 j + 1 * R.loopCoeff 2 j :=
      (vertexLeftQFrame false f).eq _ (R.conserved j) 5
    rw [h2]; ring
  · have h2 : R.loopCoeff 4 j = 1 * R.loopCoeff 7 j + -1 * R.loopCoeff 2 j :=
      (vertexLeftQFrame false f).eq _ (R.conserved j) 4
    rw [h2]; ring

/-- **[P4.h13.reg.e10.h3]** The momenta of the hard lines `7`, `4`, `2`, `5` of the region term. -/
theorem moms (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f)))
    (L : FullLoop (vertexLeft f)) :
    (vertexTerm f K R l).propMom 7 L = ⟨R.loopCoeff 7 o * (L o).plus + K.q.plus, K.q.minus, 0⟩ ∧
      (vertexTerm f K R l).propMom 4 L = ⟨-(R.loopCoeff 2 u * (L u).plus), -(R.loopCoeff 2 u * (L u).minus),
        -((R.loopCoeff 2 u : ℝ) • (L u).perp)⟩ ∧
      (vertexTerm f K R l).propMom 2 L = ⟨R.loopCoeff 7 o * (L o).plus + R.loopCoeff 2 u * (L u).plus,
        R.loopCoeff 2 u * (L u).minus, (R.loopCoeff 2 u : ℝ) • (L u).perp⟩ ∧
      (vertexTerm f K R l).propMom 5 L =
        ⟨R.loopCoeff 7 o * (L o).plus + R.loopCoeff 2 u * (L u).plus + K.q.plus,
          R.loopCoeff 2 u * (L u).minus + K.q.minus, (R.loopCoeff 2 u : ℝ) • (L u).perp⟩ := by
  obtain ⟨-, hcu, -, hto, h5, h4⟩ := h.coeffs
  have hs := fun e he => vertexLeft_target_lsub f (vertexBase f K R l) (fun _ => rfl) h.centre e he L
  have hm : ∀ e : Fin 12, (e = 2 ∨ e = 4 ∨ e = 5 ∨ e = 7) → (vertexTerm f K R l).propMom e L =
      ⟨R.loopCoeff e o * (L o).plus + R.loopCoeff e u * (L u).plus + R.qCoeff e * K.q.plus,
        R.loopCoeff e u * (L u).minus + R.qCoeff e * K.q.minus, (R.loopCoeff e u : ℝ) • (L u).perp⟩ := by
    intro e he
    obtain ⟨a, b⟩ := hs e he
    rw [Term.propMom]
    change lineMomentum R K.q e (((vertexTerm f K R l).lsub e).apply L) = _
    rw [lineMomentum_two _ _ _ h.centre.ne h.centre.all, a, b, Kin.q_perp]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm 7 (by simp), hcu, h.q7]; simp
  · rw [hm 4 (by simp), h4, h4, hto, hcu, h.q4]; simp
  · rw [hm 2 (by simp), hto, h.q2]; simp
  · rw [hm 5 (by simp), h5, h5, hto, h.q5]; simp

/-- **[P4.h13.reg.e10.h4]** The regulated coefficients [GE.E21a] of the hard lines. -/
theorem lts (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f))) :
    ltCoeff (vertexTerm f K R l) (Pi.single u 1) 7 = 0 ∧
      ltCoeff (vertexTerm f K R l) (Pi.single u 1) 4 = -(R.loopCoeff 2 u : ℂ) ∧
      ltCoeff (vertexTerm f K R l) (Pi.single u 1) 2 = R.loopCoeff 2 u ∧
      ltCoeff (vertexTerm f K R l) (Pi.single u 1) 5 = R.loopCoeff 2 u := by
  have hm := fun L => h.moms K l L
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ltCoeff <;> dsimp only
  · rw [(hm _).1, (hm _).1]; simp
  · rw [(hm _).2.1, (hm _).2.1]; simp
  · rw [(hm _).2.2.1, (hm _).2.2.1]; simp
  · rw [(hm _).2.2.2, (hm _).2.2.2]; simp

/-- **[P4.h13.reg.e9.v] The one-cut data [P4.h13.reg.e9.d1] of the region term** of the vertex graph. -/
theorem oneCutLoop (h : VertexRoute R o u) (K : Kin th.nf) (l : List (UVSub (vertexLeft f))) :
    OneCutLoop (vertexTerm f K R l) o u 7 (R.loopCoeff 7 o) := by
  have hO := vertexLeftQ_oneCut false f (vertexBase f K R l) h.centre
  obtain ⟨c1, c2, -, -, -, -⟩ := h.coeffs
  refine
    { ne := h.centre.ne
      all := h.centre.all
      reps := vertexLeft_cutReps f
      ha := c1
      qk := rfl
      qj := c2
      ek := hO.eik o
      hard := hO.region_hardPlus _ _
      pq := ?_
      lq := (h.lts K l).1
      mom := fun L => (h.moms (factorKin K) l L).1 }
  unfold plusCoeff
  dsimp only
  rw [(h.moms K l _).1, (h.moms K l _).1]
  simp

end VertexRoute

/-! ### Invariants -/

/-- **[P4.h13.reg.e10.d4]** Invariants of the region kinematics, `VertexKin` [P4.h13.u5] with the collinear
momentum `p` in place of `momentum 1`: `r = p − l`, `s = K − l`, `α = p·l`, `β = K·l`, `lam = l²`. -/
structure VertexKinAt (p : LC) (Q α β lam : ℝ) (l r s K : LC) : Prop where
  ll : LC.dot l l = lam
  pp : LC.dot p p = 0
  KK : LC.dot K K = 0
  pr : LC.dot p r = -α
  ps : LC.dot p s = Q ^ 2 / 2 - α
  pK : LC.dot p K = Q ^ 2 / 2
  rr : LC.dot r r = lam - 2 * α
  ss : LC.dot s s = lam - 2 * β
  rs : LC.dot r s = Q ^ 2 / 2 - α - β + lam
  rK : LC.dot r K = Q ^ 2 / 2 - β
  sK : LC.dot s K = -β

/-- **[P4.h13.reg.e10] The region momenta** `p = (p⁺, 0, 0)`, `K = (0, q⁻, 0)` with `2 p⁺ q⁻ = Q²`, and the
gluon `l = (l⁺, l⁻, l_T)`: with `l⁺ = X p⁺` and `m = p⁺ l⁻`, `p·l = m`, `K·l = X Q²/2`,
`l² = 2 X m − l_T²`. -/
theorem vertexKinAt_of {Q X m pp qm lp lm : ℝ} (v : EuclideanSpace ℝ (Fin 2)) (hQ : 2 * pp * qm = Q ^ 2)
    (h1 : lp = X * pp) (h2 : m = pp * lm) :
    VertexKinAt ⟨pp, 0, 0⟩ Q m (X * Q ^ 2 / 2) (2 * X * m - ‖v‖ ^ 2) ⟨lp, lm, v⟩
      ⟨pp - lp, -lm, -v⟩ ⟨-lp, qm - lm, -v⟩ ⟨0, qm, 0⟩ := by
  have hn : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  subst h1 h2
  constructor <;>
    simp only [LC.dot, inner_neg_left, inner_neg_right, inner_zero_left, inner_zero_right, hn, ← hQ] <;> ring

end DISFact.HardKernelReal
