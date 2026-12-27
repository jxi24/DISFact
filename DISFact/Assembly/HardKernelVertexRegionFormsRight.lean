import DISFact.Assembly.HardKernelVertexRegionMirror

/-!
# [P4.h13.reg.e14.d] The vertex form right of the cut

The region term `T_{T} Γ` of `vertexRightQ a f` has the vertex form [P4.h13.reg.e14.a.d1] with `s = false`, from the
form of its mirror left of the cut.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex _root_.DISFact.GE _root_.DISFact.CtGraphs
open scoped ComplexConjugate

variable {th : QCDTheory}

/-- **[P4.h13.reg.e14.d.h8]** The pre-integrand right of the cut from the vertex form of the mirror. -/
theorem right_pre_of_mirror (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {M : MomentumRouting (vertexLeftQ a f)} {o u : Fin (12 / 2 + 1 - 5)} (ne : o ≠ u) (all : ∀ k, k = o ∨ k = u)
    {K K' : Kin th.nf} (hpdf : K.pdf = none) (hG : K.gaugeParam = 1) {l : List (UVSub (vertexRightQ a f))}
    (hm : rightMirror a f (rightT0 a f K R l) = leftT0 a f K' M [])
    (h5 : ltCoeff (rightT0 a f K R l).factorTerm (Pi.single (M := fun _ => ℤ) u 1) (5 : Fin 12) = 0)
    {κ τ : ℤ} {Q pp qm : ℝ} {C : ℂ → ℂ} {dens dens' : LC → ℂ}
    (F : VertexForm (leftT0 a f K' M []) true o u (7 : Fin 12) κ τ Q pp qm C dens')
    {qp : ℝ} (hqp : (leftT0 a f K' M []).factorTerm.kin.q.plus = qp) (hden : ∀ z, conj (dens' z) = dens z)
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (m ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    preIntegrandD (rightT0 a f K R l)
        ⟨Pi.single (M := fun _ => ℤ) u 1, oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      conj (C (conj ε)) * dens ⟨pp, ((-κ : ℤ) : ℝ) * (ℓ o).1, ((-κ : ℤ) : ℝ) • (ℓ o).2⟩ *
        vertexM false Q (-(((-τ : ℤ) : ℝ) * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) ε η
          (pp * -(((-τ : ℤ) : ℝ) * m)) := by
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := fun e => hε (by linear_combination -(1 / 2 : ℂ) * e)
  have hd' : conj (4 - 2 * ε : ℂ) = 4 - 2 * conj ε := by
    rw [map_sub, map_mul, show conj (2 : ℂ) = 2 from map_ofNat _ 2, show conj (4 : ℂ) = 4 from map_ofNat _ 4]
  have hε' : conj ε ≠ 0 := fun e => hε ((map_eq_zero _).1 e)
  have e1 := F.pre (fun k => -ℓ k) (-m) ρ η (conj ε) hε'
  rw [hqp] at e1
  have e2 := rightT0_preIntegrandD a f K hpdf hG R l ⟨Pi.single (M := fun _ => ℤ) u 1,
    oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, -ρ ^ 2, true⟩ rfl η hd h5
  have e3 := rightSplit_oneCutMom a f ne all κ qp ℓ m (-ρ ^ 2) (Pi.single (M := fun _ => ℤ) u 1)
  rw [hm] at e2
  refine (e2.trans (congrArg conj ((congrArg₂ (fun H d => preIntegrandD (leftT0 a f K' M []) H η d) e3 hd').trans
    e1))).trans ?_
  rw [map_mul, map_mul]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
    ((hden _).trans (congrArg dens (density_arg_reflect pp κ (ℓ o))))) ?_
  exact conj_vertexM_reflect Q pp τ (ℓ u) ρ m η ε

/-- **[P4.h13.reg.e14.d.h9]** The one-cut data right of the cut. -/
theorem right_oneCutLoop (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u)
    (h : LeftRoute a f (rightMirrorRoute a f R) o u) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    OneCutLoop (rightT0 a f (disKin th ct T i x Q μ) R l) o u (5 : Fin 12)
      (-((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o)) := by
  have hm := rightMirror_rightT0 a f hC ct T i x Q μ l
  have hm' : rightMirror a f (rightT0 a f (disKin th ct T i x Q μ) R l).factorTerm =
      leftT0 a f (factorKin (disKin th ct (barTarget T) i x Q μ)) (rightMirrorRoute a f R) [] :=
    (rightMirror_factorTerm a f _).symm.trans (congrArg Term.factorTerm hm)
  have c := vertexRightQ_oneCut a f { Term.base (disKin th ct T i x Q μ) R with uvSub := l } hC
  have hκ1 : -((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o) = 1 ∨
      -((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o) = -1 :=
    h.centre.co.symm.imp (fun e => (congrArg Neg.neg e).trans (neg_neg 1)) (fun e => congrArg Neg.neg e)
  have m1 : ∀ L, (rightT0 a f (disKin th ct T i x Q μ) R l).propMom (5 : Fin 12) L = _ :=
    propMom_five_of_mirror a f h hm
  have m2 : ∀ L, (rightT0 a f (disKin th ct T i x Q μ) R l).factorTerm.propMom (5 : Fin 12) L = _ :=
    propMom_five_of_mirror a f h hm'
  exact oneCutLoop_of_mom hC.ne hC.all (vertexRightQ_cutReps a f) hκ1
    ((neg_neg _).symm.trans (congrArg Neg.neg (rightMirrorRoute_apply a f R 7 5 rfl o).symm)) hC.cu (c.eik o)
    (c.region_hardPlus _ _) m1 m2

/-- **[P4.h13.reg.e14.d.h10]** The constant does not see the target amplitude. -/
theorem vertexSidePre_barTarget (s : Bool) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (f : Fin th.nf) (y : ℝ) (z : ℂ) :
    vertexSidePre s (disKin th ct (barTarget T) i x Q μ) f y z = vertexSidePre s (disKin th ct T i x Q μ) f y z := by
  obtain ⟨h1, h2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨h1', h2'⟩ := factorKin_disKin_q_projectorP ct (barTarget T) i x Q μ
  unfold vertexSidePre vertexPre
  rw [h1, h2, h1', h2']
  rfl

/-- **[P4.h13.reg.e14.d] The vertex form right of the cut, both flows**, by conjugation: `F_V` enters with
`−i0` and the opposite sign of `i`. -/
theorem rightForm (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u)
    (h : LeftRoute a f (rightMirrorRoute a f R) o u) (hG : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    ∃ a' b' : ℤ, VertexForm (rightT0 a f (disKin th ct T i x Q μ) R l) false o u (5 : Fin 12) a' b' Q
      (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus)) (vertexSidePre false (disKin th ct T i x Q μ) f (x * T.Pplus))
      (flowDensity (!a) T f) := by
  have hP := T.Pplus_pos
  obtain ⟨k1, -⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨k1', k2'⟩ := factorKin_disKin_q_projectorP ct (barTarget T) i x Q μ
  have hb : (barTarget T).Pplus = T.Pplus := rfl
  rw [hb] at k1' k2'
  have hm := rightMirror_rightT0 a f hC ct T i x Q μ l
  have O := right_oneCutLoop a f hC h ct T i x Q μ l
  have hden : ∀ z, conj (flowDensity (!a) (barTarget T) f z) = flowDensity (!a) T f z := fun z =>
    (congrArg conj (flowDensity_bar (!a) (disKin th ct T i x Q μ) f z)).trans (conj_conj _)
  have hc : ∀ ε : ℂ, conj (vertexSidePre true (disKin th ct (barTarget T) i x Q μ) f (x * T.Pplus) (conj ε)) =
      vertexSidePre false (disKin th ct T i x Q μ) f (x * T.Pplus) ε := fun ε => by
    rw [vertexSidePre_barTarget, conj_vertexSidePre]
  have hK' : (disKin th ct (barTarget T) i x Q μ).pdf = none ∧
      (disKin th ct (barTarget T) i x Q μ).gaugeParam = 1 ∧ (disKin th ct (barTarget T) i x Q μ).T = barTarget T :=
    ⟨rfl, hG, rfl⟩
  have hK : (disKin th ct T i x Q μ).pdf = none ∧ (disKin th ct T i x Q μ).gaugeParam = 1 := ⟨rfl, hG⟩
  generalize disKin th ct (barTarget T) i x Q μ = K' at *
  generalize disKin th ct T i x Q μ = K at *
  have F := leftForm a f h K' hK'.1 hK'.2.1 [] (Q := Q) k1' k2' (by field_simp) (mul_pos hx hP).ne'
  rw [hK'.2.2] at F
  have hτ : -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) = 1 ∨
      -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) = -1 :=
    F.hb.symm.imp (fun e => (congrArg Neg.neg e).trans (neg_neg 1)) (fun e => congrArg Neg.neg e)
  have hqp : (rightT0 a f K R l).factorTerm.kin.q.plus = -(x * T.Pplus) := congrArg LC.plus k1
  have P : ∀ (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (m ρ η : ℝ) (ε : ℂ), ε ≠ 0 → _ :=
    fun ℓ m ρ η ε hε => right_pre_of_mirror a f hC.ne hC.all (κ := (rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o)
      (τ := (rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) hK.1 hK.2 hm O.lq F
      (qp := -(x * T.Pplus)) (congrArg LC.plus k1') hden ℓ m ρ η hε
  simp only [hc] at P
  rw [← hqp] at P
  exact ⟨-((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o), -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u),
    { one := O
      loops := by simp [FGraph.loops]
      pdf := hK.1
      pct := rfl
      ons := vertexRightQ_onShellInsertion_any a f _
      shape := right_hardShape a f hC
      q := k1
      hb := hτ
      pre := P }⟩

end DISFact.HardKernelReal
