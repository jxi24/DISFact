import DISFact.Assembly.HardKernelVertexRegionGen
import DISFact.Assembly.UVVertexAntiLeft
import DISFact.Assembly.UVVertexRightConj

/-!
# [P4.h13.reg.e14.c] The vertex form left of the cut

The region term `T_{T} Γ` of `vertexLeftQ a f` has the vertex form [P4.h13.reg.e14.a.d1], for the antiquark
graph through its charge mirror.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex _root_.DISFact.GE _root_.DISFact.CtGraphs
open scoped ComplexConjugate

section Generic

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.e14.c.h1]** The hard loop of a two-loop graph whose loop `u` avoids the target. -/
theorem hardShape_of_target (R : MomentumRouting Γ) {o u : Fin Γ.g.loops} (hL : Γ.g.loops = 2) (hne : o ≠ u)
    (all : ∀ i, i = o ∨ i = u) {e₀ : Fin Γ.g.nH} (h0 : Γ.g.kind (Γ.g.vtx e₀) = .target)
    (ho : R.loopCoeff e₀ o ≠ 0) (hu : ∀ e, Γ.g.kind (Γ.g.vtx e) = .target → R.loopCoeff e u = 0)
    (he : ∀ e, Γ.g.field e ≠ .eikonal) : hardShape R = .one u (Pi.single u 1) := by
  have hsum : ∀ (e : Fin Γ.g.nH) (c : Fin Γ.g.loops → ℤ), (∑ i, R.loopCoeff e i * c i) =
      R.loopCoeff e o * c o + R.loopCoeff e u * c u := fun e c => by
    rw [← Finset.sum_pair (f := fun i => R.loopCoeff e i * c i) hne]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simpa using all i
  have hT : ∀ c, annihTarget R c = true ↔ c o = 0 := by
    intro c
    unfold annihTarget
    rw [List.all_eq_true]
    constructor
    · intro H
      have h1 := H e₀ (List.mem_finRange _)
      rw [h0, bne_self_eq_false, Bool.false_or, beq_iff_eq, hsum, hu e₀ h0, zero_mul, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left ho
    · intro hc e _
      by_cases hk : Γ.g.kind (Γ.g.vtx e) = .target
      · refine Bool.or_eq_true_iff.2 (.inr ?_)
        rw [beq_iff_eq, hsum, hc, hu e hk, mul_zero, zero_mul, add_zero]
      · exact Bool.or_eq_true_iff.2 (.inl (bne_iff_ne.2 hk))
  have hd : hardDirs R = [Pi.single u 1] := OrderTwo.hardDirs_two hL hne _ fun c => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hT c
  have hk : ∀ k, eikCoord R k = false := eikCoord_false R he
  refine hardShape_of_hardDirs R _ u hd (fun k _ => hk k) ?_
  refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
  · simp [hk]
  · by_contra hn
    simp [Pi.single_eq_of_ne hn] at hi

/-- **[P4.h13.reg.e14.c.h2]** One-cut data from the momentum of the cut line, for the external and the factorized
kinematics. -/
theorem oneCutLoop_of_mom {t : Term Γ} {k j : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {a : ℤ} (ne : k ≠ j)
    (all : ∀ i, i = k ∨ i = j) (reps : cutReps (Γ := Γ) = [hq]) (ha : a = 1 ∨ a = -1)
    (qk : t.route.loopCoeff hq k = a) (qj : t.route.loopCoeff hq j = 0) (ek : eikCoord t.route k = false)
    (hard : t.hardPlus = some k)
    (m : ∀ L, t.propMom hq L = ⟨a * (L k).plus + t.kin.q.plus, t.kin.q.minus, 0⟩)
    (m' : ∀ L, t.factorTerm.propMom hq L =
      ⟨a * (L k).plus + t.factorTerm.kin.q.plus, t.factorTerm.kin.q.minus, 0⟩) :
    OneCutLoop t k j hq a where
  ne := ne
  all := all
  reps := reps
  ha := ha
  qk := qk
  qj := qj
  ek := ek
  hard := hard
  pq := by
    unfold plusCoeff
    dsimp only
    rw [m, m]
    simp
  lq := by
    unfold ltCoeff
    dsimp only
    rw [m, m]
    simp
  mom := m'

end Generic

variable {th : QCDTheory}

/-- **[P4.h13.reg.e14.c.d1]** The constant of the region pre-integrand on the side `s` of the cut:
[P4.h13.reg.e11.d1] with `i → −i` right of the cut. -/
noncomputable def vertexSidePre (s : Bool) (K : Kin th.nf) (f : Fin th.nf) (pp : ℝ) (ε : ℂ) : ℂ :=
  sgI s / I * vertexPre (factorKin K) f pp ε

/-- **[P4.h13.reg.e14.c.d2]** The region term `T_{T} Γ` on a vertex graph, UV entries free. -/
noncomputable abbrev leftT0 (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexLeftQ a f))
    (l : List (UVSub (vertexLeftQ a f))) : Term (vertexLeftQ a f) :=
  pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} { Term.base K R with uvSub := l }

/-- **[P4.h13.reg.e14.c.d2]** The region term `T_{T} Γ` on a vertex graph right of the cut. -/
noncomputable abbrev rightT0 (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexRightQ a f))
    (l : List (UVSub (vertexRightQ a f))) : Term (vertexRightQ a f) :=
  pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} { Term.base K R with uvSub := l }

/-- **[P4.h13.reg.e14.c.d3]** Routing facts of the graphs left of the cut, both flows ([P4.h13.reg.e10.d1]). -/
structure LeftRoute (a : Bool) (f : Fin th.nf) (R : MomentumRouting (vertexLeftQ a f))
    (o u : Fin (vertexLeftQ a f).g.loops) : Prop where
  centre : Centre (vertexLeftQFrame a f) R 1 o u
  q2 : R.qCoeff (2 : Fin 12) = 0
  q4 : R.qCoeff (4 : Fin 12) = 0
  q5 : R.qCoeff (5 : Fin 12) = R.qCoeff (7 : Fin 12)
  q7 : R.qCoeff (7 : Fin 12) = 1

/-- **[P4.h13.reg.e14.c.h3]** The vertex form left of the cut, quark flow. -/
theorem leftForm_quark (f : Fin th.nf) {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}
    (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (l : List (UVSub (vertexLeft f))) {Q pp qm Pp : ℝ} (hq : (factorKin K).q = ⟨-pp, qm, 0⟩)
    (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩) (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) :
    VertexForm (vertexTerm f K R l) true o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o)
      (R.loopCoeff (2 : Fin 12) u) Q pp qm (vertexSidePre true K f pp) (K.T.treeQuarkDensity f) where
  one := h.oneCutLoop K l
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := vertexLeftQ_onShellInsertion_any false f _
  shape := by
    obtain ⟨a0, a1, -, -⟩ := vertexLeft_target_coeffs f R
    refine hardShape_of_target R (by simp [FGraph.loops]) h.centre.ne h.centre.all (e₀ := (0 : Fin 12)) rfl ?_ ?_ ?_
    · rw [a0]; rcases h.coeffs.1 with e | e <;> rw [e] <;> decide
    · intro e he
      change Fin 12 at e
      have : e = 0 ∨ e = 1 := by fin_cases e <;> first | exact .inl rfl | exact .inr rfl | cases he
      rcases this with rfl | rfl
      · rw [a0, h.coeffs.2.1]
      · rw [a1, h.coeffs.2.1, neg_zero]
    · intro e
      change Fin 12 at e
      fin_cases e <;> exact fun hk => by cases hk
  q := hq
  hb := h.coeffs.2.2.1
  pre := fun ℓ m ρ η ε hε => by
    refine (h.preIntegrandD_eq K hpdf hG l hq hP hQ hp ℓ m ρ η hε).trans ?_
    rw [vertexSidePre, sgI, ite_eq_left rfl, div_self I_ne_zero, one_mul]

/-- **[P4.h13.reg.e14.c.h4]** The momentum of the cut line left of the cut, both flows. -/
theorem leftT0_mom (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ a f)}
    {o u : Fin (vertexLeftQ a f).g.loops} (h : LeftRoute a f R o u) (K : Kin th.nf)
    (l : List (UVSub (vertexLeftQ a f))) (L : FullLoop (vertexLeftQ a f)) :
    (leftT0 a f K R l).propMom (7 : Fin 12) L =
      ⟨R.loopCoeff (7 : Fin 12) o * (L o).plus + K.q.plus, K.q.minus, 0⟩ := by
  cases a
  · exact (VertexRoute.moms ⟨h.centre, h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K l L).1
  · let b : Term (vertexLeftQ true f) := { Term.base K R with uvSub := l }
    have hC' : Centre (vertexLeftQFrame false f) (antiMirror f b).route 1 o u := centre_antiMirror (t := b) h.centre
    exact (VertexRoute.moms (f := f) (R := (antiMirror f b).route) ⟨hC', h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K [] L).1

/-- **[P4.h13.reg.e14.c.h6]** The hard loop on the antiquark graph left of the cut. -/
theorem antiLeft_hardShape (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ true f)}
    {o u : Fin (vertexLeftQ true f).g.loops} (hC : Centre (vertexLeftQFrame true f) R 1 o u) :
    hardShape R = .one u (Pi.single u 1) := by
  have fr := fun x j => (vertexLeftQFrame true f).eq _ (R.conserved j) x
  have a0 : ∀ j, R.loopCoeff (0 : Fin 12) j = R.loopCoeff (7 : Fin 12) j := fun j => by
    have : R.loopCoeff (0 : Fin 12) j = 1 * R.loopCoeff (7 : Fin 12) j + 0 * R.loopCoeff (2 : Fin 12) j := fr 0 j
    rw [this]; ring
  have a1 : ∀ j, R.loopCoeff (1 : Fin 12) j = -R.loopCoeff (7 : Fin 12) j := fun j => by
    have : R.loopCoeff (1 : Fin 12) j = -1 * R.loopCoeff (7 : Fin 12) j + 0 * R.loopCoeff (2 : Fin 12) j := fr 1 j
    rw [this]; ring
  have co : R.loopCoeff (7 : Fin 12) o = 1 ∨ R.loopCoeff (7 : Fin 12) o = -1 := hC.co
  have cu : R.loopCoeff (7 : Fin 12) u = 0 := hC.cu
  refine hardShape_of_target R (by simp [FGraph.loops]) hC.ne hC.all (e₀ := (0 : Fin 12)) rfl ?_ ?_ ?_
  · rw [a0]; rcases co with e | e <;> rw [e] <;> decide
  · intro e he
    change Fin 12 at e
    have : e = 0 ∨ e = 1 := by fin_cases e <;> first | exact .inl rfl | exact .inr rfl | cases he
    rcases this with rfl | rfl
    · rw [a0, cu]
    · rw [a1, cu, neg_zero]
  · intro e
    change Fin 12 at e
    fin_cases e <;> exact fun hk => by cases hk

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.e14.c] The vertex form left of the cut, both flows.** The density is the quark one for
`a = false`, the antiquark one for `a = true`. -/
theorem leftForm (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexLeftQ a f)}
    {o u : Fin (vertexLeftQ a f).g.loops} (h : LeftRoute a f R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeftQ a f))) {Q pp qm Pp : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hp : pp ≠ 0) :
    VertexForm (leftT0 a f K R l) true o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o)
      (R.loopCoeff (2 : Fin 12) u) Q pp qm (vertexSidePre true K f pp) (flowDensity (!a) K.T f) := by
  cases a
  · exact leftForm_quark f ⟨h.centre, h.q2, h.q4, h.q5.trans h.q7, h.q7⟩ K hpdf hG l hq hP hQ hp
  · let b : Term (vertexLeftQ true f) := { Term.base K R with uvSub := l }
    let K' : Kin th.nf := { K with T := cjTarget K.T }
    have hC' : Centre (vertexLeftQFrame false f) (antiMirror f b).route 1 o u := centre_antiMirror (t := b) h.centre
    have c := vertexLeftQ_oneCut true f b h.centre
    have c' := vertexLeftQ_oneCut false f (antiMirror f b) hC'
    have hR : VertexRoute (f := f) (antiMirror f b).route o u := ⟨hC', h.q2, h.q4, h.q5.trans h.q7, h.q7⟩
    have hm : antiMirror f (leftT0 true f K R l) = vertexTerm f K' (antiMirror f b).route [] :=
      antiMirror_region f b 0 1 {0} c c'
    have F := leftForm_quark f hR K' hpdf hG [] (Q := Q) (pp := pp) (qm := qm) (Pp := Pp) hq hP hQ hp
    have O : OneCutLoop (leftT0 true f K R l) o u (7 : Fin 12) (R.loopCoeff (7 : Fin 12) o) :=
      oneCutLoop_of_mom h.centre.ne h.centre.all (vertexLeftQ_cutReps true f) h.centre.co rfl h.centre.cu
        (c.eik o) (c.region_hardPlus _ _) (leftT0_mom true f h K l) (leftT0_mom true f h (factorKin K) l)
    refine ⟨O, F.loops, hpdf, rfl, vertexLeftQ_onShellInsertion_any true f _, antiLeft_hardShape f h.centre, hq, F.hb, ?_⟩
    intro ℓ m ρ η ε hε
    have hd : (4 - 2 * ε : ℂ) ≠ 4 := fun e => hε (by linear_combination -(1 / 2 : ℂ) * e)
    set H : HardSplit (vertexLeftQ true f) := ⟨Pi.single u 1, oneCutMom o u (R.loopCoeff (7 : Fin 12) o)
      (leftT0 true f K R l).factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ with hH
    obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f (antiMirror f (leftT0 true f K R l)).factorTerm
      (mirrorSplit H) η (by rw [hm]; exact congrFun (vertexLeft_region_marks f (.quark 0 1) (vertexBase f K' (antiMirror f b).route [])).1 4)
      (by rw [hm]; exact congrFun (vertexLeft_region_marks f (.quark 0 1) (vertexBase f K' (antiMirror f b).route [])).1 9) hG
    refine (antiVertexLeft_preIntegrandD_target f (leftT0 true f K R l) rfl hpdf H rfl η (4 - 2 * ε) _
      (Or.inl hd) e e (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ he).trans ?_
    · exact region_lsub_pair _ _ b (5 : Fin 12) rfl
    · exact region_lsub_pair _ _ b (2 : Fin 12) rfl
    · exact O.lq
    · rw [hm]
      refine (F.pre ℓ m ρ η ε hε).trans ?_
      rw [show K'.T.treeQuarkDensity f = K.T.treeAntiquarkDensity f from treeQuarkDensity_cj K.T f]
      rfl

end DISFact.HardKernelReal
