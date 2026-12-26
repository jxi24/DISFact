import DISFact.Assembly.HardKernelVertexRegionForms
import DISFact.Assembly.UVVertexRightInput

/-!
# [P4.h13.reg.e14.d.h] Mirror lemmas for the vertex form right of the cut

The region term `T_{T} Γ` of `vertexRightQ a f` is the complex conjugate of the one of its mirror left of the cut
with the target `γ⁰ T† γ⁰`. This file has the statements on the mirror that the vertex form needs.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex _root_.DISFact.GE _root_.DISFact.CtGraphs
open scoped ComplexConjugate

variable {th : QCDTheory}

/-- **[P4.h13.reg.e14.c.h5]** The constant right of the cut is the conjugate of the one left of it. -/
theorem conj_vertexSidePre (K : Kin th.nf) (f : Fin th.nf) (pp : ℝ) (ε : ℂ) :
    conj (vertexSidePre true K f pp (conj ε)) = vertexSidePre false K f pp ε := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h3 : conj (3 : ℂ) = 3 := map_ofNat _ 3
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  have hd : (4 - 2 * conj ε : ℂ) = conj (4 - 2 * ε) := by rw [map_sub, map_mul, h2, h4]
  have hC : conj FR.CF = FR.CF := by rw [FR.CF_eq, map_div₀, h4, h3]
  unfold vertexSidePre vertexPre
  rw [hd, photonSplit_conj]
  simp only [sgI, ite_true, Bool.false_eq_true, ite_false, map_div₀, map_mul, map_one, map_pow, map_natCast,
    conj_ofReal, conj_I, hC, conj_conj, map_ofNat]
  ring

/-- **[P4.h13.reg.e14.d.h1]** The mirror of the region term is the region term of the mirror graph, with the target
`γ⁰ T† γ⁰`. -/
theorem rightMirror_rightT0 (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    rightMirror a f (rightT0 a f (disKin th ct T i x Q μ) R l) =
      leftT0 a f (disKin th ct (barTarget T) i x Q μ) (rightMirrorRoute a f R) [] :=
  (rightMirror_regions a f { Term.base (disKin th ct T i x Q μ) R with uvSub := l } hC).1.trans
    (congrArg (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0}) (rightMirror_base a f ct T i x Q μ R l))

/-- **[P4.h13.reg.e14.d.h2]** The momentum of the cut line right of the cut, from the mirror. -/
theorem propMom_five_of_mirror (a : Bool) (f : Fin th.nf) {t : Term (vertexRightQ a f)} {K : Kin th.nf}
    {M : MomentumRouting (vertexLeftQ a f)} {o u : Fin (12 / 2 + 1 - 5)} (h : LeftRoute a f M o u)
    (hm : rightMirror a f t = leftT0 a f K M []) (L : Fin (12 / 2 + 1 - 5) → LC) :
    t.propMom (5 : Fin 12) L =
      ⟨((-(M.loopCoeff (7 : Fin 12) o) : ℤ) : ℝ) * (L o).plus + K.q.plus, K.q.minus, 0⟩ := by
  refine (rightMirror_propMom a f t 7 L).symm.trans ?_
  rw [hm]
  refine (leftT0_mom a f h K [] (negL L)).trans ?_
  refine congrArg₂ (fun p m => (⟨p, m, 0⟩ : LC)) ?_ rfl
  have e : (negL L o).plus = -(L o).plus := rfl
  refine (congrArg (fun z : ℝ => ((M.loopCoeff (7 : Fin 12) o : ℤ) : ℝ) * z + K.q.plus) e).trans ?_
  push_cast
  ring

/-- **[P4.h13.reg.e14.d.h3]** The hard loop of the graphs right of the cut. -/
theorem right_hardShape (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u) :
    hardShape R = .one u (Pi.single u 1) := by
  have fr := fun x j => (vertexRightQFrame a f).eq _ (R.conserved j) x
  have a0 : ∀ j, R.loopCoeff (0 : Fin 12) j = R.loopCoeff (5 : Fin 12) j := fun j => by
    have : R.loopCoeff (0 : Fin 12) j = 1 * R.loopCoeff (5 : Fin 12) j + 0 * R.loopCoeff (3 : Fin 12) j := fr 0 j
    rw [this]; ring
  have a1 : ∀ j, R.loopCoeff (1 : Fin 12) j = -R.loopCoeff (5 : Fin 12) j := fun j => by
    have : R.loopCoeff (1 : Fin 12) j = -1 * R.loopCoeff (5 : Fin 12) j + 0 * R.loopCoeff (3 : Fin 12) j := fr 1 j
    rw [this]; ring
  have co : R.loopCoeff (5 : Fin 12) o = 1 ∨ R.loopCoeff (5 : Fin 12) o = -1 := hC.co
  have cu : R.loopCoeff (5 : Fin 12) u = 0 := hC.cu
  have hk : ∀ e : Fin 12, (vertexRightQ a f).g.kind ((vertexRightQ a f).g.vtx e) = .target → e = 0 ∨ e = 1 := by
    intro e he
    cases a <;> fin_cases e <;> first | exact .inl rfl | exact .inr rfl | cases he
  have hf : ∀ e : Fin 12, (vertexRightQ a f).g.field e ≠ .eikonal := by
    intro e
    cases a <;> fin_cases e <;> exact fun hk => by cases hk
  refine hardShape_of_target R (by simp [FGraph.loops]) hC.ne hC.all (e₀ := (0 : Fin 12)) (by cases a <;> rfl)
    ?_ ?_ hf
  · intro e0
    have e1 := (a0 o).symm.trans e0
    rcases co with e | e
    · exact absurd (e.symm.trans e1) (by decide)
    · exact absurd (e.symm.trans e1) (by decide)
  · intro e he
    rcases hk e he with rfl | rfl
    · exact (a0 u).trans cu
    · exact (a1 u).trans (neg_eq_zero.2 cu)

/-- **[P4.h13.reg.e14.d.h4]** The pre-integrand right of the cut is the conjugate of that of the mirror, at `d ≠ 4`. -/
theorem rightT0_preIntegrandD (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (R : MomentumRouting (vertexRightQ a f)) (l : List (UVSub (vertexRightQ a f)))
    (H : HardSplit (vertexRightQ a f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 4)
    (h5 : ltCoeff (rightT0 a f K R l).factorTerm H.dir (5 : Fin 12) = 0) :
    preIntegrandD (rightT0 a f K R l) H η d =
      conj (preIntegrandD (rightMirror a f (rightT0 a f K R l)) (rightSplit H) η (conj d)) := by
  let b : Term (vertexRightQ a f) := { Term.base K R with uvSub := l }
  have D0 : RightData b := ⟨hpdf, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g4, g9, -, -⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (1 : Fin 12)) b
  have D := D0.region (.quark (0 : Fin 12) (1 : Fin 12)) {0} g4
  cases a
  · exact vertexRight_preIntegrandD_target f _ rfl D.pdf H hx η _ (Or.inl hd) D.ins D.res D.l9 h5 D.g4 g9 hG
  · exact antiVertexRight_preIntegrandD_target f _ rfl D.pdf H hx η _ (Or.inl hd) D.ins D.res D.l9 D.l11 D.l3
      h5 D.g4 g9 hG

/-- **[P4.h13.reg.e14.d.h5a]** The cut loop in [P4.h13.reg.e9.d2]. -/
theorem oneCutMom_cut {nf : ℕ} {Γ : CutGraph nf} (k j : Fin Γ.g.loops) (a : ℤ) (qp : ℝ) (ℓ : LoopMomenta Γ)
    (m : ℝ) : oneCutMom k j a qp ℓ m k = ⟨-qp / a, (ℓ k).1, (ℓ k).2⟩ := ite_eq_left rfl

/-- **[P4.h13.reg.e14.d.h5b]** The free loop in [P4.h13.reg.e9.d2]. -/
theorem oneCutMom_free {nf : ℕ} {Γ : CutGraph nf} {k j : Fin Γ.g.loops} (h : j ≠ k) (a : ℤ) (qp : ℝ)
    (ℓ : LoopMomenta Γ) (m : ℝ) : oneCutMom k j a qp ℓ m j = ⟨(ℓ j).1, m, (ℓ j).2⟩ := ite_eq_right h

/-- **[P4.h13.reg.e14.d.h5]** The momenta [P4.h13.reg.e9.d2] at the mirrored split. -/
theorem rightSplit_oneCutMom (a : Bool) (f : Fin th.nf) {o u : Fin (12 / 2 + 1 - 5)} (ne : o ≠ u)
    (all : ∀ k, k = o ∨ k = u) (κ : ℤ) (qp : ℝ) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (m r : ℝ)
    (D : Fin (12 / 2 + 1 - 5) → ℤ) :
    rightSplit (⟨D, oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, r, true⟩ : HardSplit (vertexRightQ a f)) =
      ⟨D, oneCutMom (Γ := vertexLeftQ a f) o u κ qp (fun k => -ℓ k) (-m), r, true⟩ := by
  have key : ∀ k : Fin (12 / 2 + 1 - 5), lcNeg (oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m k) =
      oneCutMom (Γ := vertexLeftQ a f) o u κ qp (fun k => -ℓ k) (-m) k := fun k => by
    rcases all k with rfl | rfl
    · refine (congrArg lcNeg (oneCutMom_cut (Γ := vertexRightQ a f) _ _ _ _ _ _)).trans
        (Eq.trans ?_ (oneCutMom_cut (Γ := vertexLeftQ a f) _ _ _ _ _ _).symm)
      refine congrArg (fun z : ℝ => (⟨z, -(ℓ k).1, -(ℓ k).2⟩ : LC)) ?_
      push_cast
      rw [div_neg, neg_neg]
    · exact (congrArg lcNeg (oneCutMom_free (Γ := vertexRightQ a f) ne.symm _ _ _ _)).trans
        (Eq.trans rfl (oneCutMom_free (Γ := vertexLeftQ a f) ne.symm κ qp (fun k => -ℓ k) (-m)).symm)
  exact congrArg (fun L => (⟨D, L, r, true⟩ : HardSplit (vertexLeftQ a f))) (funext key)

/-- **[P4.h13.reg.e14.d.h6]** The kernel right of the cut from the one left of it, at the reflected variables. -/
theorem conj_vertexM_reflect (Q pp : ℝ) (τ : ℤ) (p : LF.Momentum) (ρ m η : ℝ) (ε : ℂ) :
    conj (vertexM true Q (-(τ * (-p).1) / pp) (‖(-p).2‖ ^ 2 + ρ ^ 2) (conj ε) η (pp * -((τ : ℝ) * -m))) =
      vertexM false Q (-(((-τ : ℤ) : ℝ) * p.1) / pp) (‖p.2‖ ^ 2 + ρ ^ 2) ε η (pp * -(((-τ : ℤ) : ℝ) * m)) := by
  have e2 : -((τ : ℝ) * (-p).1) / pp = -(((-τ : ℤ) : ℝ) * p.1) / pp := by
    rw [Prod.fst_neg]; push_cast; ring
  have e3 : ‖(-p).2‖ = ‖p.2‖ := by rw [Prod.snd_neg, norm_neg]
  have e4 : pp * -((τ : ℝ) * -m) = pp * -(((-τ : ℤ) : ℝ) * m) := by push_cast; ring
  rw [e2, e3, e4]
  simp only [vertexM, ite_true, Bool.false_eq_true, ite_false]

/-- **[P4.h13.reg.e14.d.h7]** The density argument at the reflected variables. -/
theorem density_arg_reflect (pp : ℝ) (κ : ℤ) (p : LF.Momentum) :
    (⟨pp, κ * (-p).1, (κ : ℝ) • (-p).2⟩ : LC) = ⟨pp, ((-κ : ℤ) : ℝ) * p.1, ((-κ : ℤ) : ℝ) • p.2⟩ := by
  rw [Prod.fst_neg, Prod.snd_neg]
  push_cast
  rw [smul_neg, neg_smul, mul_neg, neg_mul]

end DISFact.HardKernelReal
