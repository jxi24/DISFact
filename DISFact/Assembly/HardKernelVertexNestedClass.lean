import DISFact.Assembly.HardKernelVertexNestedForms
import DISFact.Assembly.HardKernelVertexRegionSum

/-!
# [P4.h13.reg.g] The full region term of the vertex graphs

The nested term `T_{T} T_{T,3} Γ` is `0` on every labelling, on both sides of the cut and for both flows. So the region
term `C_{T} Γ = T_{T} Γ − T_{T} T_{T,3} Γ` [RG.13.d1] has the value of its first term, and its sum over the labellings is
that of [P4.h13.reg.e14.h].
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs
open scoped ComplexConjugate

variable {th : QCDTheory}

/-! ### Right of the cut -/

/-- **[P4.h13.reg.g3.h1]** The kernel right of the cut from the one left of it, at the reflected variables. -/
theorem conj_nestedM_reflect (Q pp : ℝ) (τ : ℤ) (p : LF.Momentum) (ρ m η : ℝ) :
    conj (nestedM true Q (-(τ * (-p).1) / pp) (‖(-p).2‖ ^ 2 + ρ ^ 2) η (pp * -((τ : ℝ) * -m))) =
      nestedM false Q (-(((-τ : ℤ) : ℝ) * p.1) / pp) (‖p.2‖ ^ 2 + ρ ^ 2) η (pp * -(((-τ : ℤ) : ℝ) * m)) := by
  have e2 : -((τ : ℝ) * (-p).1) / pp = -(((-τ : ℤ) : ℝ) * p.1) / pp := by
    rw [Prod.fst_neg]; push_cast; ring
  have e3 : ‖(-p).2‖ = ‖p.2‖ := by rw [Prod.snd_neg, norm_neg]
  have e4 : pp * -((τ : ℝ) * -m) = pp * -(((-τ : ℤ) : ℝ) * m) := by push_cast; ring
  rw [e2, e3, e4]
  simp only [nestedM, ite_true, Bool.false_eq_true, ite_false]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.g3.h2]** The mirror of the nested term right of the cut is the nested term of the mirror graph. -/
theorem rightMirror_rightT01 (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    rightMirror a f (rightT01 a f (disKin th ct T i x Q μ) R l) =
      leftT01 a f (disKin th ct (barTarget T) i x Q μ) (rightMirrorRoute a f R) [] := by
  have h := (rightMirror_regions a f { Term.base (disKin th ct T i x Q μ) R with uvSub := l } hC).2.2
  rw [rightMirror_base a f ct T i x Q μ R l] at h
  exact h

/-- **[P4.h13.reg.g3.h3]** The lines `5`, `7` of the nested term right of the cut see no transverse momentum. -/
theorem rightT01_lt (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexRightQ a f))
    (l : List (UVSub (vertexRightQ a f))) (D : Fin (vertexRightQ a f).g.loops → ℤ) (e : Fin 12) (he : e = 5 ∨ e = 7) :
    ltCoeff (rightT01 a f K R l).factorTerm D e = 0 := by
  refine ltCoeff_zero_of_apply _ D e fun L j => ?_
  let b₁ : Term (vertexRightQ a f) :=
    pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} { Term.base K R with uvSub := l }
  change (((pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} b₁).lsub e).apply L j).perp = 0
  rw [pairRegionTerm_lsub_apply]
  split_ifs
  · rfl
  · exact rightRegion_perp a f _ _ e he L j

/-- **[P4.h13.reg.g3.h4]** The pre-integrand right of the cut is the conjugate of that of the mirror. -/
theorem rightT01_preIntegrandD (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (hpdf : K.pdf = none)
    (R : MomentumRouting (vertexRightQ a f)) (l : List (UVSub (vertexRightQ a f)))
    (H : HardSplit (vertexRightQ a f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (rightT01 a f K R l) H η d =
      conj (preIntegrandD (rightMirror a f (rightT01 a f K R l)) (rightSplit H) η (conj d)) := by
  let b : Term (vertexRightQ a f) := { Term.base K R with uvSub := l }
  let b₁ : Term (vertexRightQ a f) := pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b
  have D0 : RightData b := ⟨hpdf, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, g4, g9⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (3 : Fin 12)) b
  have D1 := D0.region (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} g4
  obtain ⟨k4, k9, -, -⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (1 : Fin 12)) b₁
  have D := D1.region (.quark (0 : Fin 12) (1 : Fin 12)) {0} k4
  have h5 := rightT01_lt a f K R l H.dir 5 (Or.inl rfl)
  have h7 := rightT01_lt a f K R l H.dir 7 (Or.inr rfl)
  cases a
  · exact vertexRight_preIntegrandD_pair f _ rfl D.pdf H η d D.ins D.res D.l9 h5 h7 D.g4 (k9.trans g9)
  · exact antiVertexRight_preIntegrandD_pair f _ rfl D.pdf H η d D.ins D.res D.l9 D.l11 D.l3 h5 h7 D.g4 (k9.trans g9)

/-- **[P4.h13.reg.g3.h5]** The pre-integrand right of the cut from the nested form of the mirror. -/
theorem rightT01_pre_of_mirror (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {M : MomentumRouting (vertexLeftQ a f)} {o u : Fin (12 / 2 + 1 - 5)} (ne : o ≠ u) (all : ∀ k, k = o ∨ k = u)
    {K K' : Kin th.nf} (hpdf : K.pdf = none) {l : List (UVSub (vertexRightQ a f))}
    (hm : rightMirror a f (rightT01 a f K R l) = leftT01 a f K' M [])
    {κ τ : ℤ} {Q pp qm : ℝ} {C : ℂ → ℂ} {dens dens' : LC → ℂ}
    (F : NestedForm (leftT01 a f K' M []) true o u (7 : Fin 12) κ τ Q pp qm C dens')
    {qp : ℝ} (hqp : (leftT01 a f K' M []).factorTerm.kin.q.plus = qp) (hden : ∀ z, conj (dens' z) = dens z)
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (m ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    (hy : -(((-τ : ℤ) : ℝ) * (ℓ u).1) / pp ≠ 0) :
    preIntegrandD (rightT01 a f K R l)
        ⟨Pi.single (M := fun _ => ℤ) u 1, oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      conj (C (conj ε)) * dens ⟨pp, ((-κ : ℤ) : ℝ) * (ℓ o).1, ((-κ : ℤ) : ℝ) • (ℓ o).2⟩ *
        nestedM false Q (-(((-τ : ℤ) : ℝ) * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) η
          (pp * -(((-τ : ℤ) : ℝ) * m)) := by
  have hd' : conj (4 - 2 * ε : ℂ) = 4 - 2 * conj ε := by
    rw [map_sub, map_mul, show conj (2 : ℂ) = 2 from map_ofNat _ 2, show conj (4 : ℂ) = 4 from map_ofNat _ 4]
  have hε' : conj ε ≠ 0 := fun e => hε ((map_eq_zero _).1 e)
  have hy' : -((τ : ℝ) * (-ℓ u).1) / pp ≠ 0 := by
    rwa [show -((τ : ℝ) * (-ℓ u).1) / pp = -(((-τ : ℤ) : ℝ) * (ℓ u).1) / pp by
      rw [Prod.fst_neg]; push_cast; ring]
  have e1 := F.pre (fun k => -ℓ k) (-m) ρ η (conj ε) hε' hy'
  rw [hqp] at e1
  have e2 := rightT01_preIntegrandD a f K hpdf R l ⟨Pi.single (M := fun _ => ℤ) u 1,
    oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε)
  have e3 := rightSplit_oneCutMom a f ne all κ qp ℓ m (-ρ ^ 2) (Pi.single (M := fun _ => ℤ) u 1)
  rw [hm] at e2
  refine (e2.trans (congrArg conj ((congrArg₂ (fun H d => preIntegrandD (leftT01 a f K' M []) H η d) e3 hd').trans
    e1))).trans ?_
  rw [map_mul, map_mul]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
    ((hden _).trans (congrArg dens (density_arg_reflect pp κ (ℓ o))))) ?_
  exact conj_nestedM_reflect Q pp τ (ℓ u) ρ m η

/-- **[P4.h13.reg.g3.h6]** The momentum of the cut line of the nested term right of the cut, from the mirror. -/
theorem rightT01_mom (a : Bool) (f : Fin th.nf) {t : Term (vertexRightQ a f)} {K : Kin th.nf}
    {M : MomentumRouting (vertexLeftQ a f)} {o u : Fin (12 / 2 + 1 - 5)} (h : LeftRoute a f M o u)
    (hm : rightMirror a f t = leftT01 a f K M []) (L : Fin (12 / 2 + 1 - 5) → LC) :
    t.propMom (5 : Fin 12) L =
      ⟨((-(M.loopCoeff (7 : Fin 12) o) : ℤ) : ℝ) * (L o).plus + K.q.plus, K.q.minus, 0⟩ := by
  refine (rightMirror_propMom a f t 7 L).symm.trans ?_
  rw [hm]
  refine (leftT01_mom a f h K [] (negL L)).trans ?_
  refine congrArg₂ (fun p m => (⟨p, m, 0⟩ : LC)) ?_ rfl
  have e : (negL L o).plus = -(L o).plus := rfl
  refine (congrArg (fun z : ℝ => ((M.loopCoeff (7 : Fin 12) o : ℤ) : ℝ) * z + K.q.plus) e).trans ?_
  push_cast
  ring

/-- **[P4.h13.reg.g3] The nested form right of the cut, both flows**, by conjugation. The constant is not used: the
value is `0`. -/
theorem rightNested (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u)
    (h : LeftRoute a f (rightMirrorRoute a f R) o u) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    ∃ (a' b' : ℤ) (C : ℂ → ℂ), NestedForm (rightT01 a f (disKin th ct T i x Q μ) R l) false o u (5 : Fin 12) a' b' Q
      (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus)) C (flowDensity (!a) T f) := by
  have hP := T.Pplus_pos
  obtain ⟨k1, -⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨k1', -⟩ := factorKin_disKin_q_projectorP ct (barTarget T) i x Q μ
  have hb : (barTarget T).Pplus = T.Pplus := rfl
  rw [hb] at k1'
  have hm := rightMirror_rightT01 a f hC ct T i x Q μ l
  have hm' : rightMirror a f (rightT01 a f (disKin th ct T i x Q μ) R l).factorTerm =
      leftT01 a f (factorKin (disKin th ct (barTarget T) i x Q μ)) (rightMirrorRoute a f R) [] :=
    (rightMirror_factorTerm a f _).symm.trans (congrArg Term.factorTerm hm)
  have O : OneCutLoop (rightT01 a f (disKin th ct T i x Q μ) R l) o u (5 : Fin 12)
      (-((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o)) := by
    have c := (vertexRightQ_oneCut a f { Term.base (disKin th ct T i x Q μ) R with uvSub := l } hC).region
      (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3}
    have hκ1 : -((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o) = 1 ∨
        -((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o) = -1 :=
      h.centre.co.symm.imp (fun e => (congrArg Neg.neg e).trans (neg_neg 1)) (fun e => congrArg Neg.neg e)
    have m1 : ∀ L, (rightT01 a f (disKin th ct T i x Q μ) R l).propMom (5 : Fin 12) L = _ := rightT01_mom a f h hm
    have m2 : ∀ L, (rightT01 a f (disKin th ct T i x Q μ) R l).factorTerm.propMom (5 : Fin 12) L = _ :=
      rightT01_mom a f h hm'
    exact oneCutLoop_of_mom hC.ne hC.all (vertexRightQ_cutReps a f) hκ1
      ((neg_neg _).symm.trans (congrArg Neg.neg (rightMirrorRoute_apply a f R 7 5 rfl o).symm)) hC.cu (c.eik o)
      (c.region_hardPlus _ _) m1 m2
  have hden : ∀ z, conj (flowDensity (!a) (barTarget T) f z) = flowDensity (!a) T f z := fun z =>
    (congrArg conj (flowDensity_bar (!a) (disKin th ct T i x Q μ) f z)).trans (conj_conj _)
  have hK' : (disKin th ct (barTarget T) i x Q μ).pdf = none ∧ (disKin th ct (barTarget T) i x Q μ).T = barTarget T :=
    ⟨rfl, rfl⟩
  have hK : (disKin th ct T i x Q μ).pdf = none := rfl
  generalize disKin th ct (barTarget T) i x Q μ = K' at *
  generalize disKin th ct T i x Q μ = K at *
  have F := leftNested a f h K' hK'.1 [] (Q := Q) k1' (by field_simp) (mul_pos hx hP).ne'
  rw [hK'.2] at F
  have hτ : -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) = 1 ∨
      -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) = -1 :=
    F.hb.symm.imp (fun e => (congrArg Neg.neg e).trans (neg_neg 1)) (fun e => congrArg Neg.neg e)
  have hqp : (rightT01 a f K R l).factorTerm.kin.q.plus = -(x * T.Pplus) := congrArg LC.plus k1
  refine ⟨-((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o), -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u),
    fun ε => conj (nestedPre (factorKin K') f (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus)) (conj ε)),
    { one := O
      loops := by simp [FGraph.loops]
      pdf := hK
      pct := rfl
      ons := vertexRightQ_onShellInsertion_any a f _
      shape := right_hardShape a f hC
      q := k1
      hb := hτ
      pre := fun ℓ m ρ η ε hε hy => ?_ }⟩
  rw [hqp]
  exact rightT01_pre_of_mirror a f hC.ne hC.all hK hm F (congrArg LC.plus k1') hden ℓ m ρ η hε hy

/-! ### One labelling -/

/-- **[P4.h13.reg.g4.h1]** `evalD` of `T_{A₀} T_{A₁}` applied to the DIS expression of a labelling is the bare value of one
term, whose pull-back is the nested term of the representative. As [P4.h13.reg.e14.f.h1]. -/
theorem evalD_nested_relabel (D : DimReg) {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (A₀ A₁ : Finset (Fin Γ.g.nV)) {a b c d : Fin Γ.g.nH}
    (hl₀ : quarkAttach Γ A₀ true = {a}) (hr₀ : quarkAttach Γ A₀ false = {b})
    (hl₁ : quarkAttach Γ A₁ true = {c}) (hr₁ : quarkAttach Γ A₁ false = {d}) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : routing (Γ.relabel σV σH) = some R') :
    ∃ (t : Term (Γ.relabel σV σH)) (l : List (UVSub Γ)), t.pdfCt = none ∧ t.kin = disKin th ct T i x Q μ ∧
      t.unrelabel = pairRegionTerm (.quark a b) A₀ (pairRegionTerm (.quark c d) A₁
        { Term.base (disKin th ct T i x Q μ) R'.unrelabel with uvSub := l }) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A₀.map σV.toEmbedding))
        (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A₁.map σV.toEmbedding))
          (disExpr th ct T (Γ.relabel σV σH) i x Q μ))) = termEvalDBare D t := by
  have q : ∀ (A : Finset (Fin Γ.g.nV)) (s : Bool) (e : Fin Γ.g.nH), quarkAttach Γ A s = {e} →
      quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s = {σH e} := fun A s e h => by
    rw [quarkAttach_relabel, h, Finset.map_singleton]; rfl
  let b₀ : Term (Γ.relabel σV σH) := { Term.base (disKin th ct T i x Q μ) R' with uvSub := uvSubsOf R' }
  let t₁ : Term (Γ.relabel σV σH) := pairRegionTerm (.quark (σH c) (σH d)) (A₁.map σV.toEmbedding) b₀
  let t₂ : Term (Γ.relabel σV σH) := pairRegionTerm (.quark (σH a) (σH b)) (A₀.map σV.toEmbedding) t₁
  have he₁ : approxTerm (Γ := Γ.relabel σV σH) (A₁.map σV.toEmbedding) b₀ = Finsupp.single t₁ 1 :=
    approxTerm_eq_quark (G := Γ.relabel σV σH) (A₁.map σV.toEmbedding) b₀ (q A₁ true c hl₁) (q A₁ false d hr₁)
  have he₀ : approxTerm (Γ := Γ.relabel σV σH) (A₀.map σV.toEmbedding) t₁ = Finsupp.single t₂ 1 :=
    approxTerm_eq_quark (G := Γ.relabel σV σH) (A₀.map σV.toEmbedding) t₁ (q A₀ true a hl₀) (q A₀ false b hr₀)
  have m : ∀ {A : Finset (Fin (Γ.relabel σV σH).g.nV)} {s s' : Term (Γ.relabel σV σH)},
      approxTerm A s = Finsupp.single s' 1 → s' ∈ (approxTerm A s).support := fun h => by
    rw [h]; exact Finsupp.mem_support_iff.2 (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  refine ⟨t₂, b₀.unrelabel.uvSub, rfl, rfl, ?_, ?_⟩
  · have u₁ := unrelabel_of_mem_approxTerm hl₁ hr₁ (t := b₀) (t' := t₁) (m he₁)
    have u₀ := unrelabel_of_mem_approxTerm hl₀ hr₀ (t := t₁) (t' := t₂) (m he₀)
    rw [u₁] at u₀
    exact u₀
  · rw [disExpr_eq_single_of_routing ct T i x Q μ hR, Finsupp.linearCombination_single, one_smul, he₁,
      Finsupp.linearCombination_single, one_smul, he₀, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]

/-- **[P4.h13.reg.g4.h2]** From the nested form of the pull-back to the value `0` on the labelling, if the
pairs of the two regions share a half-edge.

Old → new (B137 (A), project lead 2026-12-27): old: without `hS`. For pairs that share no half-edge the
nested term now carries both projections [RG.11.d7] and is outside the class [R.15a.3.p2.v64]. -/
theorem termEvalDBare_of_nestedForm {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)}
    {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs)
    {A₀ A₁ : Finset (Fin Γ.g.nV)} (hv₀ : vT ∈ A₀) (hv₁ : vT ∈ A₁) (hr₀ : r ∉ hardAttach Γ A₀)
    (hr₁ : r ∉ hardAttach Γ A₁) {y z y' z' : Fin Γ.g.nH}
    (h₀ : (pairOnTargets hs [.quark y z] || (pairCuts hs [.quark y z]).isSome) = true)
    (h₁ : (pairOnTargets hs [.quark y' z'] || (pairCuts hs [.quark y' z']).isSome) = true)
    (hS : sharesEnd (Γ := Γ) (.quark y z) (.quark y' z') = true)
    {K : Kin th.nf} (hK : K.pdf = none)
    {t : Term (Γ.relabel σV σH)} (h1 : t.pdfCt = none) (h2 : t.kin = K)
    {R : MomentumRouting Γ} {l : List (UVSub Γ)}
    (h3 : t.unrelabel = pairRegionTerm (.quark y z) A₀ (pairRegionTerm (.quark y' z') A₁ { Term.base K R with uvSub := l }))
    {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {α β : ℤ} {s : Bool} {Q pp qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ}
    (F : NestedForm (pairRegionTerm (.quark y z) A₀ (pairRegionTerm (.quark y' z') A₁
      { Term.base K R with uvSub := l })) s o u hq α β Q pp qm C dens)
    (hQ : 0 < Q) (hp : 0 < pp) (hqm : 0 < qm) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  let S : Fin Γ.g.nH → Fin Γ.g.nH → Prop := fun a b =>
    (pairOnTargets hs [.quark a b] || (pairCuts hs [.quark a b]).isSome) = true
  have hc : PairClass S vT r t.unrelabel := by
    rw [h3]; exact ((PairClass.base S vT r _ R l).approx hv₁ hr₁ h₁
      (fun _ h => (List.not_mem_nil h).elim)).approx hv₀ hr₀ h₀
      fun q hq => by rw [List.mem_singleton.mp (show q ∈ [PairProj.quark y' z'] from hq)]; exact hS
  rw [← h3] at F
  exact (F.of_unrelabel h1 fun L lsq η d =>
    hc.preIntegrandD hG (fun _ _ h => h) (by rw [h2]; exact hK) ⟨Pi.single u 1, L, lsq, true⟩ rfl η d).termEvalDBare_eq_zero
      hQ hp hqm

/-- **[P4.h13.reg.g4.a] The nested term of the vertex graph left of the cut is `0`** near `ε = 0`, on every labelling,
both flows. -/
theorem evalD_nestedLeft_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q)
    (a : Bool) (f : Fin th.nf) (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (vertexLeftQ a f).relabel σV σH) (({0} : Finset (Fin (vertexLeftQ a f).g.nV)).map σV.toEmbedding))
        (Finsupp.linearCombination ℂ
          (approxTerm (Γ := (vertexLeftQ a f).relabel σV σH)
            (({0, 3} : Finset (Fin (vertexLeftQ a f).g.nV)).map σV.toEmbedding))
          (disExpr th ct T ((vertexLeftQ a f).relabel σV σH) i x Q μ))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hI := vertexLeftQ_isDIS a f
  have hP := T.Pplus_pos
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) σV σH
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexLeftQ_seenQ a f σV σH) hR'
  obtain ⟨o, u, h⟩ : ∃ o u, LeftRoute a f R'.unrelabel o u := by
    cases a
    · obtain ⟨⟨o, u, hC⟩, q2, q4, q5, q7⟩ := vertexLeft_routing_facts f hcan
      exact ⟨o, u, hC, q2, q4, q5, q7⟩
    · obtain ⟨⟨o, u, hC⟩, q2, q4, q5, q7⟩ := antiVertexLeft_routing_facts f hcan
      exact ⟨o, u, hC, q2, q4, q5, q7⟩
  obtain ⟨t1, t2, t3, t4⟩ := vertexLeftQ_quarkAttach a f
  obtain ⟨t, l, h1, h2, h3, h4⟩ :=
    evalD_nested_relabel radialDimReg (σV := σV) (σH := σH) {0} {0, 3} t1 t2 t3 t4 ct T i x Q μ hR'
  obtain ⟨k1, -⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have F := leftNested a f h (disKin th ct T i x Q μ) rfl l (Q := Q) (pp := x * T.Pplus)
    (qm := Q ^ 2 / (2 * x * T.Pplus)) k1 (by field_simp) (mul_pos hx hP).ne'
  rw [h4]
  refine termEvalDBare_of_nestedForm (vertexLeftQ_oneGluonChain a f) (A₀ := {0}) (A₁ := {0, 3})
    (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _) ?_ ?_ ?_ ?_ rfl rfl h1 h2 h3 F hQ (mul_pos hx hP)
    (by positivity)
  · simp [hardAttach]
  · simp [hardAttach]
  · cases a <;> rfl
  · rw [pairCuts_singleton]; cases a <;> rfl

/-- **[P4.h13.reg.g4.b] The nested term of the vertex graph right of the cut is `0`** near `ε = 0`, on every labelling,
both flows. -/
theorem evalD_nestedRight_relabel (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q)
    (a : Bool) (f : Fin th.nf) (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (vertexRightQ a f).relabel σV σH) (({0} : Finset (Fin (vertexRightQ a f).g.nV)).map σV.toEmbedding))
        (Finsupp.linearCombination ℂ
          (approxTerm (Γ := (vertexRightQ a f).relabel σV σH)
            (({0, 3} : Finset (Fin (vertexRightQ a f).g.nV)).map σV.toEmbedding))
          (disExpr th ct T ((vertexRightQ a f).relabel σV σH) i x Q μ))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hI := vertexRightQ_isDIS a f
  have hP := T.Pplus_pos
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) σV σH
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexRightQ_seenQ a f σV σH) hR'
  obtain ⟨r1, r2⟩ := vertexRight_routing_facts a f hcan
  obtain ⟨⟨o, u, hC, hC'⟩, q2, q4, q5, q7⟩ := rightMirror_facts a f _ r1 r2
  obtain ⟨t1, t2, t3, t4⟩ := vertexRightQ_quarkAttach a f
  obtain ⟨t, l, h1, h2, h3, h4⟩ :=
    evalD_nested_relabel radialDimReg (σV := σV) (σH := σH) {0} {0, 3} t1 t2 t3 t4 ct T i x Q μ hR'
  obtain ⟨α, β, C, F⟩ := rightNested a f hC ⟨hC', q2, q4, q5, q7⟩ ct T i (Q := Q) hx μ l
  rw [h4]
  refine termEvalDBare_of_nestedForm (vertexRightQ_oneGluonChain a f) (A₀ := {0}) (A₁ := {0, 3})
    (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _) ?_ ?_ ?_ ?_ rfl rfl h1 h2 h3 F hQ (mul_pos hx hP)
    (by positivity)
  · simp [hardAttach]
  · simp [hardAttach]
  · cases a <;> rfl
  · rw [pairCuts_singleton]; cases a <;> rfl

end DISFact.HardKernelReal
