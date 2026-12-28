import DISFact.Assembly.WilsonOneVertexDis

/-!
# [P4.h12.a3.r] The region term `T_{T,x} Γ` of the vertex right of the cut

By complex conjugation from the graph left of the cut with the target `γ⁰ T† γ⁰`, for both flows, as [P4.h13.reg.g3]. The value on
every labelling is `weight(x) e_f² (1/2 | 1)` times the continued limit of the conjugate common integral, `b = false` in
[P4.h12.a3.k.d8].
-/

namespace DISFact.WilsonOne

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.DR
  _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal
open scoped ComplexConjugate

variable {th : QCDTheory}

/-- **[P4.h12.a3.r.d1]** The region term `T_{T,x} Γ` right of the cut, UV entries free. -/
noncomputable abbrev rightT1 (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexRightQ a f))
    (l : List (UVSub (vertexRightQ a f))) : Term (vertexRightQ a f) :=
  pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} { Term.base K R with uvSub := l }

/-- **[P4.h12.a3.r.h1]** The kernel right of the cut is the conjugate of the one left of it. -/
theorem conj_virKer (X η η' : ℝ) {B B' : LF.Momentum → ℂ} (hB : ∀ k, conj (B' k) = B k) (y m : ℝ)
    (kT : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    conj (virKer true X η η' B' y m kT t v ρ) = virKer false X η η' B y m kT t v ρ := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have he : conj (Model.SM.eikonalProp (!true) (y * X) η') = Model.SM.eikonalProp (!false) (y * X) η' := by
    simp [Model.SM.eikonalProp, Chain.sideConj, Chain.i0Sign]
  unfold virKer
  simp only [map_mul, map_inv₀, conj_feynmanDenom, hB, he, h2, conj_ofReal, map_sub, map_one]

/-- **[P4.h12.a3.r.h2]** The constant of the pre-integrand is real-analytic: its conjugate at `ε̄` is itself. -/
theorem conj_virPre (K : Kin th.nf) (f : Fin th.nf) (qm : ℝ) (ε : ℂ) : conj (virPre K f qm (conj ε)) = virPre K f qm ε := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h3 : conj (3 : ℂ) = 3 := map_ofNat _ 3
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  have hd : (4 - 2 * conj ε : ℂ) = conj (4 - 2 * ε) := by rw [map_sub, map_mul, h2, h4]
  unfold virPre bornX virFac
  rw [hd, photonSplit_conj]
  simp only [map_div₀, map_mul, map_one, map_pow, map_natCast, map_neg, map_sub, conj_ofReal, conj_conj, h2, h3, h4]

/-- **[P4.h12.a3.r.h3]** The mirror of `T_{T,x} Γ` right of the cut is `T_{T,x}` of the mirror graph. -/
theorem rightMirror_rightT1 (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    rightMirror a f (rightT1 a f (disKin th ct T i x Q μ) R l) =
      leftT1 a f (disKin th ct (barTarget T) i x Q μ) (rightMirrorRoute a f R) [] := by
  have h := (rightMirror_regions a f { Term.base (disKin th ct T i x Q μ) R with uvSub := l } hC).2.1
  rw [rightMirror_base a f ct T i x Q μ R l] at h
  exact h

/-- **[P4.h12.a3.r.h4]** The lines `5`, `7` of `T_{T,x} Γ` right of the cut see no transverse momentum. -/
theorem rightT1_lt (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (R : MomentumRouting (vertexRightQ a f))
    (l : List (UVSub (vertexRightQ a f))) (D : Fin (vertexRightQ a f).g.loops → ℤ) (e : Fin 12) (he : e = 5 ∨ e = 7) :
    ltCoeff (rightT1 a f K R l).factorTerm D e = 0 := by
  refine ltCoeff_zero_of_apply _ D e fun L j => ?_
  change (((rightT1 a f K R l).lsub e).apply L j).perp = 0
  exact rightRegion_perp a f (.quark (0 : Fin 12) (3 : Fin 12)) { Term.base K R with uvSub := l } e he L j

/-- **[P4.h12.a3.r.h5]** The pre-integrand right of the cut is the conjugate of that of the mirror. -/
theorem rightT1_preIntegrandD (a : Bool) (f : Fin th.nf) (K : Kin th.nf) (hpdf : K.pdf = none)
    (R : MomentumRouting (vertexRightQ a f)) (l : List (UVSub (vertexRightQ a f)))
    (H : HardSplit (vertexRightQ a f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (rightT1 a f K R l) H η d =
      conj (preIntegrandD (rightMirror a f (rightT1 a f K R l)) (rightSplit H) η (conj d)) := by
  let b : Term (vertexRightQ a f) := { Term.base K R with uvSub := l }
  have D0 : RightData b := ⟨hpdf, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, g4, g9⟩ := rightRegion_marks a f (.quark (0 : Fin 12) (3 : Fin 12)) b
  have D := D0.region (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} g4
  have h5 := rightT1_lt a f K R l H.dir 5 (Or.inl rfl)
  have h7 := rightT1_lt a f K R l H.dir 7 (Or.inr rfl)
  cases a
  · exact vertexRight_preIntegrandD_pair f _ rfl D.pdf H η d D.ins D.res D.l9 h5 h7 D.g4 g9
  · exact antiVertexRight_preIntegrandD_pair f _ rfl D.pdf H η d D.ins D.res D.l9 D.l11 D.l3 h5 h7 D.g4 g9

/-- **[P4.h12.a3.r.h6]** The pre-integrand right of the cut from the form of the mirror. -/
theorem rightT1_pre_of_mirror (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {M : MomentumRouting (vertexLeftQ a f)} {o u : Fin (12 / 2 + 1 - 5)} (ne : o ≠ u) (all : ∀ k, k = o ∨ k = u)
    {K K' : Kin th.nf} (hpdf : K.pdf = none) {l : List (UVSub (vertexRightQ a f))}
    (hm : rightMirror a f (rightT1 a f K R l) = leftT1 a f K' M [])
    {κ τ : ℤ} {X qm : ℝ} {C C' : ℂ → ℂ} {dens dens' : LC → ℂ}
    (F : VirForm (leftT1 a f K' M []) true o u (7 : Fin 12) κ τ X qm C' dens')
    {qp : ℝ} (hqp : (leftT1 a f K' M []).factorTerm.kin.q.plus = qp) (hden : ∀ z, conj (dens' z) = dens z)
    (hC : ∀ ε, conj (C' (conj ε)) = C ε) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (m ρ η : ℝ) (ε : ℂ)
    (hy : -(((-τ : ℤ) : ℝ) * (ℓ u).1) / X ≠ 0) :
    preIntegrandD (rightT1 a f K R l)
        ⟨Pi.single (M := fun _ => ℤ) u 1, oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * virKer false X η ((2 * qm)⁻¹ * η) (legDens dens X) (-(((-τ : ℤ) : ℝ) * (ℓ u).1) / X) (((-κ : ℤ) : ℝ) * (ℓ o).1)
        (((-κ : ℤ) : ℝ) • (ℓ o).2) (X * -(((-τ : ℤ) : ℝ) * m)) ((-((-τ : ℤ) : ℝ)) • (ℓ u).2) ρ := by
  have hd' : conj (4 - 2 * ε : ℂ) = 4 - 2 * conj ε := by
    rw [map_sub, map_mul, show conj (2 : ℂ) = 2 from map_ofNat _ 2, show conj (4 : ℂ) = 4 from map_ofNat _ 4]
  have a1 : -((τ : ℝ) * (-ℓ u).1) / X = -(((-τ : ℤ) : ℝ) * (ℓ u).1) / X := by rw [Prod.fst_neg]; push_cast; ring
  have a2 : (κ : ℝ) * (-ℓ o).1 = ((-κ : ℤ) : ℝ) * (ℓ o).1 := by rw [Prod.fst_neg]; push_cast; ring
  have a3 : (κ : ℝ) • (-ℓ o).2 = ((-κ : ℤ) : ℝ) • (ℓ o).2 := by rw [Prod.snd_neg]; push_cast; rw [smul_neg, neg_smul]
  have a4 : X * -((τ : ℝ) * -m) = X * -(((-τ : ℤ) : ℝ) * m) := by push_cast; ring
  have a5 : (-τ : ℝ) • (-ℓ u).2 = (-((-τ : ℤ) : ℝ)) • (ℓ u).2 := by
    rw [Prod.snd_neg]; push_cast; rw [smul_neg, neg_smul, neg_neg, neg_neg]
  have e1 := F.pre (fun k => -ℓ k) (-m) ρ η (conj ε) (by rw [a1]; exact hy)
  rw [hqp, a1, a2, a3, a4, a5] at e1
  have e2 := rightT1_preIntegrandD a f K hpdf R l ⟨Pi.single (M := fun _ => ℤ) u 1,
    oneCutMom (Γ := vertexRightQ a f) o u (-κ) qp ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε)
  have e3 := rightSplit_oneCutMom a f ne all κ qp ℓ m (-ρ ^ 2) (Pi.single (M := fun _ => ℤ) u 1)
  rw [hm] at e2
  refine (e2.trans (congrArg conj ((congrArg₂ (fun H d => preIntegrandD (leftT1 a f K' M []) H η d) e3 hd').trans
    e1))).trans ?_
  rw [map_mul, hC]
  exact congrArg _ (conj_virKer X η _ (B := legDens dens X) (fun k => hden _) _ _ _ _ _ _)

/-- **[P4.h12.a3.r.h7]** The momentum of the cut line of `T_{T,x} Γ` right of the cut, from the mirror. -/
theorem rightT1_mom (a : Bool) (f : Fin th.nf) {t : Term (vertexRightQ a f)} {K : Kin th.nf}
    {M : MomentumRouting (vertexLeftQ a f)} {o u : Fin (12 / 2 + 1 - 5)} (h : LeftRoute a f M o u)
    (hm : rightMirror a f t = leftT1 a f K M []) (L : Fin (12 / 2 + 1 - 5) → LC) :
    t.propMom (5 : Fin 12) L =
      ⟨((-(M.loopCoeff (7 : Fin 12) o) : ℤ) : ℝ) * (L o).plus + K.q.plus, K.q.minus, 0⟩ := by
  refine (rightMirror_propMom a f t 7 L).symm.trans ?_
  rw [hm]
  refine (leftT1_mom a f h K [] (negL L)).trans ?_
  refine congrArg₂ (fun p m => (⟨p, m, 0⟩ : LC)) ?_ rfl
  have e : (negL L o).plus = -(L o).plus := rfl
  refine (congrArg (fun z : ℝ => ((M.loopCoeff (7 : Fin 12) o : ℤ) : ℝ) * z + K.q.plus) e).trans ?_
  push_cast
  ring

/-- **[P4.h12.a3.r.f] The form of `T_{T,x} Γ` right of the cut, both flows**, by conjugation. -/
theorem rightVir (a : Bool) (f : Fin th.nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) R (-1) o u)
    (h : LeftRoute a f (rightMirrorRoute a f R) o u) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) (μ : ℝ) (l : List (UVSub (vertexRightQ a f))) :
    ∃ a' b' : ℤ, VirForm (rightT1 a f (disKin th ct T i x Q μ) R l) false o u (5 : Fin 12) a' b'
      (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus)) (virPre (factorKin (disKin th ct T i x Q μ)) f (Q ^ 2 / (2 * x * T.Pplus)))
      (flowDensity (!a) T f) := by
  have hP := T.Pplus_pos
  have hqm : Q ^ 2 / (2 * x * T.Pplus) ≠ 0 := (by positivity : 0 < Q ^ 2 / (2 * x * T.Pplus)).ne'
  obtain ⟨k1, -⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨k1', -⟩ := factorKin_disKin_q_projectorP ct (barTarget T) i x Q μ
  have hb : (barTarget T).Pplus = T.Pplus := rfl
  rw [hb] at k1'
  have hm := rightMirror_rightT1 a f hC ct T i x Q μ l
  have hm' : rightMirror a f (rightT1 a f (disKin th ct T i x Q μ) R l).factorTerm =
      leftT1 a f (factorKin (disKin th ct (barTarget T) i x Q μ)) (rightMirrorRoute a f R) [] :=
    (rightMirror_factorTerm a f _).symm.trans (congrArg Term.factorTerm hm)
  have O : OneCutLoop (rightT1 a f (disKin th ct T i x Q μ) R l) o u (5 : Fin 12)
      (-((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o)) := by
    have c := vertexRightQ_oneCut a f { Term.base (disKin th ct T i x Q μ) R with uvSub := l } hC
    have hκ1 : -((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o) = 1 ∨
        -((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o) = -1 :=
      h.centre.co.symm.imp (fun e => (congrArg Neg.neg e).trans (neg_neg 1)) (fun e => congrArg Neg.neg e)
    have m1 : ∀ L, (rightT1 a f (disKin th ct T i x Q μ) R l).propMom (5 : Fin 12) L = _ := rightT1_mom a f h hm
    have m2 : ∀ L, (rightT1 a f (disKin th ct T i x Q μ) R l).factorTerm.propMom (5 : Fin 12) L = _ :=
      rightT1_mom a f h hm'
    exact oneCutLoop_of_mom hC.ne hC.all (vertexRightQ_cutReps a f) hκ1
      ((neg_neg _).symm.trans (congrArg Neg.neg (rightMirrorRoute_apply a f R 7 5 rfl o).symm)) hC.cu (c.eik o)
      (c.region_hardPlus _ _) m1 m2
  have hden : ∀ z, conj (flowDensity (!a) (barTarget T) f z) = flowDensity (!a) T f z := fun z =>
    (congrArg conj (flowDensity_bar (!a) (disKin th ct T i x Q μ) f z)).trans (conj_conj _)
  have hK' : (disKin th ct (barTarget T) i x Q μ).pdf = none ∧ (disKin th ct (barTarget T) i x Q μ).T = barTarget T :=
    ⟨rfl, rfl⟩
  have hK : (disKin th ct T i x Q μ).pdf = none := rfl
  have hCK : ∀ ε, conj (virPre (factorKin (disKin th ct (barTarget T) i x Q μ)) f (Q ^ 2 / (2 * x * T.Pplus)) (conj ε)) =
      virPre (factorKin (disKin th ct T i x Q μ)) f (Q ^ 2 / (2 * x * T.Pplus)) ε := fun ε => (conj_virPre _ f _ ε).trans rfl
  generalize disKin th ct (barTarget T) i x Q μ = K' at *
  generalize disKin th ct T i x Q μ = K at *
  have F := leftVir a f h K' hK'.1 [] (Q := Q) k1' (by field_simp) (mul_pos hx hP).ne' hqm
  rw [hK'.2] at F
  have hτ : -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) = 1 ∨
      -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u) = -1 :=
    F.hb.symm.imp (fun e => (congrArg Neg.neg e).trans (neg_neg 1)) (fun e => congrArg Neg.neg e)
  have hqp : (rightT1 a f K R l).factorTerm.kin.q.plus = -(x * T.Pplus) := congrArg LC.plus k1
  refine ⟨-((rightMirrorRoute a f R).loopCoeff (7 : Fin 12) o), -((rightMirrorRoute a f R).loopCoeff (2 : Fin 12) u),
    { one := O
      loops := by simp [FGraph.loops]
      pdf := hK
      pct := rfl
      ons := vertexRightQ_onShellInsertion_any a f _
      shape := right_hardShape a f hC
      q := k1
      hb := hτ
      pre := fun ℓ m ρ η ε hy => ?_ }⟩
  rw [hqp]
  exact rightT1_pre_of_mirror a f hC.ne hC.all hK hm F (congrArg LC.plus k1') hden hCK ℓ m ρ η ε hy

attribute [local irreducible] CtGraphs.labellings

/-- **[P4.h12.a3.r] The value of `T_{T,x} Γ` of the vertex right of the cut**, every labelling, both flows, `F₁` and `F₂`. -/
theorem evalD_virRight_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (a : Bool) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (vertexRightQ a f).relabel σV σH) (({0, 3} : Finset (Fin (vertexRightQ a f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((vertexRightQ a f).relabel σV σH) i x Q μ)) ε =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        (FR.couplingFactor μ ε 2 *
          limCont (virU false (x * T.Pplus) (legDens (flowDensity (!a) T f) (x * T.Pplus)) virConst) ε) := by
  have hI := vertexRightQ_isDIS a f
  have hP := T.Pplus_pos
  have hX : 0 < x * T.Pplus := mul_pos hx hP
  have hqm : 0 < Q ^ 2 / (2 * x * T.Pplus) := by positivity
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) σV σH
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexRightQ_seenQ a f σV σH) hR'
  obtain ⟨r1, r2⟩ := vertexRight_routing_facts a f hcan
  obtain ⟨⟨o, u, hC, hC'⟩, q2, q4, q5, q7⟩ := rightMirror_facts a f _ r1 r2
  obtain ⟨-, -, t3, t4⟩ := vertexRightQ_quarkAttach a f
  obtain ⟨t, l, h1, h2, h3, h4⟩ := evalD_approx_relabel radialDimReg (σV := σV) (σH := σH) {0, 3} t3 t4 ct T i x Q μ hR'
  obtain ⟨α, β, F⟩ := rightVir a f hC ⟨hC', q2, q4, q5, q7⟩ ct T i hx hQ μ l
  have hG := vertexRightQ_oneGluonChain a f
  have hr : (4 : Fin 12) ∉ hardAttach (vertexRightQ a f) ({(0 : Fin 5), 3} : Finset (Fin 5)) := by
    cases a <;> simp (config := {decide := true}) [hardAttach]
  have hv := termEvalDBare_of_virForm hG (A := {0, 3}) (Finset.mem_insert_self _ _) hr
    (by rw [pairCuts_singleton]; cases a <;> rfl) rfl h1 h2 h3 F hX hqm
    (legAmp_flow hT (!a) f hX (by simpa using mul_lt_mul_of_pos_right hx1 hP)).1
    (legAmp_flow hT (!a) f hX (by simpa using mul_lt_mul_of_pos_right hx1 hP)).2
    (fun ε hre => vertexFormConst_virPre ct T i μ hx hQ f hre) hε
  refine (congrFun h4 ε).trans (hv.trans ?_)
  have c1 : ctCoeff t ε = 1 := by
    rw [ctCoeff_relabel (vertexRightQ a f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    cases a <;> fin_cases v <;> rfl
  have c2 : FR.couplingFactor t.kin.μ ε (((vertexRightQ a f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (vertexRightQ a f).relabel σV σH)) = FR.couplingFactor μ ε 2 := by
    rw [couplingFactor_relabel, h2]
    cases a <;> rfl
  rw [c1, c2, one_mul]
  exact mul_left_comm _ _ _

end DISFact.WilsonOne
