import DISFact.Assembly.WilsonOnePdfRoute
import DISFact.Assembly.WilsonOnePdfInt
import DISFact.Assembly.HardKernelVertexValue

/-!
# [P4.h12.a3.v] The value of the virtual quark–Wilson line PDF graphs

The hard loop of `mixG f a s s` is the gluon; its `l⁺` runs between the breakpoints of the gluon and of the quark line, which are `ξP⁺`
apart. So the value [GE.E29d] is the endpoint integral [P4.h12.a3.e], and the graph has the value [P4.h12.a3.s.d1] of the region term, if its
pre-integrand transports along the labelling.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal CutGraph

variable {nf : ℕ} {f : Fin nf} {a s : Bool}
variable {σV : Equiv.Perm (Fin (vG a f s).g.nV)} {σH : Equiv.Perm (Fin (vG a f s).g.nH)}

/-- **[P4.h12.a3.v.h1]** No cut line besides the Wilson line, on a labelling. -/
theorem vG_cutReps_relabel : cutReps (Γ := (vG a f s).relabel σV σH) = [] := by
  have h := cutReps_relabel_perm (Γ := vG a f s) (σV := σV) (σH := σH)
  rw [vG_cutReps] at h
  exact List.perm_nil.1 h

/-- **[P4.h12.a3.v.d1]** The lower breakpoint of the gluon loop. -/
noncomputable def loBp (b e : ℤ) (X : ℝ) : ℝ := if b = 1 then -(e * X) else -((1 - e) * X)

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.a3.v.h2]** The breakpoints [GE.E29b] of the gluon loop are `X` apart. -/
theorem breakpoints_vG (K : Kin nf) (R' : MomentumRouting ((vG a f s).relabel σV σH)) {w u : Fin (vG a f s).g.loops} {b e : ℤ}
    (h : VRoute R'.unrelabel w u b e) {X : ℝ} (hX : 0 < X) (ℓ : LoopMomenta ((vG a f s).relabel σV σH)) (hw : (ℓ w).1 = X) :
    breakpoints (Term.base K R') u ℓ = [loBp b e X, loBp b e X + X] := by
  have hP : ∀ (x : Fin 12) (L : FullLoop (vG a f s)), ((Term.base K R').propMom (σH x) L).plus =
      wα x * (L w).plus + wβ s x * (e * (L w).plus + b * (L u).plus) := fun x L => by
    rw [propMom_base_unrelabel K R' x L, propMom_base_eq, h.lineMom]
  have hC : ∀ x : Fin 12, plusCoeff (Term.base K R') u (σH x) = wβ s x * b := fun x => by
    unfold plusCoeff
    refine (congrArg₂ (· - ·) (hP x _) (hP x _)).trans ?_
    simp [h.ne]
  have ht : ∀ x : Fin 12, (wα x = 1 ∧ wβ s x = 0) ∨ (wα x = -1 ∧ wβ s x = 0) ∨ (wα x = 0 ∧ wβ s x = 1) ∨
      (wα x = 0 ∧ wβ s x = -1) ∨ (wα x = 1 ∧ wβ s x = -1) ∨ (wα x = -1 ∧ wβ s x = 1) := by cases s <;> decide
  unfold breakpoints
  refine breakpoints_two (by linarith) fun v => ?_
  rw [List.mem_map]
  have hV : ∀ x : Fin 12, -((Term.base K R').factorTerm.propMom (σH x) (fun k => if k = u then ⟨0, 0, 0⟩ else
      ⟨(ℓ k).1, 0, (ℓ k).2⟩)).plus / plusCoeff (Term.base K R') u (σH x) = -((wα x + wβ s x * e) * X) / (wβ s x * b) := fun x => by
    rw [hC, Term.factorTerm_base]
    refine congrArg (fun z : ℝ => -z / _) ((hP x _).trans ?_)
    simp only [h.ne, if_true, if_false, hw]
    ring
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := σH.surjective y
    have h0 := (List.mem_filter.1 hy).2
    rw [bne_iff_ne, hC] at h0
    refine (?_ : _ ∨ _)
    rw [hV x]
    rcases ht x with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at * <;>
      rcases h.hb with hb | hb <;> subst hb <;> simp [loBp] at h0 ⊢ <;>
      first | (left; ring) | (right; ring)
  · intro hv
    have g1 : wα (gl s) = 0 ∧ wβ s (gl s) = 1 := by cases s <;> exact ⟨rfl, rfl⟩
    have g2 : wα (ql s) = 1 ∧ wβ s (ql s) = -1 := by cases s <;> exact ⟨rfl, rfl⟩
    have hb0 : (b : ℝ) ≠ 0 := by rcases h.hb with z | z <;> rw [z] <;> norm_num
    have mem : ∀ x : Fin 12, wβ s x = 1 ∨ wβ s x = -1 → -((wα x + wβ s x * e) * X) / (wβ s x * b) = v →
        ∃ y, y ∈ (List.finRange ((vG a f s).relabel σV σH).g.nH).filter (fun h => plusCoeff (Term.base K R') u h != 0) ∧
          -((Term.base K R').factorTerm.propMom y (fun k => if k = u then ⟨0, 0, 0⟩ else
            ⟨(ℓ k).1, 0, (ℓ k).2⟩)).plus / plusCoeff (Term.base K R') u y = v := fun x hx hxv => by
      refine ⟨σH x, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, (hV x).trans hxv⟩
      rw [bne_iff_ne, hC]
      rcases hx with z | z <;> rw [z] <;> simp [hb0] <;> (rcases h.hb with z | z <;> rw [z] <;> decide)
    rcases h.hb with hb | hb <;> rcases hv with rfl | rfl
    · refine mem (gl s) (.inl g1.2) ?_
      rw [g1.1, g1.2, hb]; simp [loBp]
    · refine mem (ql s) (.inr g2.2) ?_
      rw [g2.1, g2.2, hb]; simp [loBp]; ring
    · refine mem (ql s) (.inr g2.2) ?_
      rw [g2.1, g2.2, hb]; simp [loBp]; ring
    · refine mem (gl s) (.inl g1.2) ?_
      rw [g1.1, g1.2, hb]; simp [loBp]; ring

/-- **[P4.h12.a3.v.d2]** The transport of the pre-integrand along a labelling, for one kinematics. -/
def Transports (K : Kin nf) (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) : Prop :=
  ∀ (R' : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH)), H.extra = true → ∀ (η : ℝ) (d : ℂ),
    preIntegrandD (Term.base K R') H η d = preIntegrandD (Term.base K R'.unrelabel) H.unrelabel η d

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.v.h3]** The reduced integrand [GE.E29e] at `l⁺ = y X`: both minus components of the kernel integrated. -/
theorem hardIntegrand_vG (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f a, ξ)) (hg : K.gaugeParam = 1)
    (hF : PreForm a f s) (htr : Transports K (vG a f s) σV σH)
    (R' : MomentumRouting ((vG a f s).relabel σV σH)) {w u : Fin (vG a f s).g.loops} {b e : ℤ}
    (h : VRoute R'.unrelabel w u b e) {X : ℝ} (hX : 0 < X) (hB : LegAmp (legDens (flowDensity (!a) K.T f) X))
    (bf : {i : Fin (vG a f s).g.loops // i ≠ u} → LF.Momentum) {kT : EuclideanSpace ℝ (Fin 2)} (hbf : bf ⟨w, h.ne⟩ = (X, kT))
    {η : ℝ} (hη : 0 < η) (ε : ℂ) {lp y : ℝ} (hy : e * X + b * lp = y * X) (h0 : y ≠ 0) (h1 : y ≠ 1)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    hardIntegrand (Term.base K R') u (Pi.single u 1) bf η ε lp v ρ =
      ∫ m : ℝ, ∫ t : ℝ, virKer s X η η (fun k => loopNorm ε * virFac * (X : ℂ)⁻¹ * legDens (flowDensity (!a) K.T f) X k) y m kT t
        ((e : ℝ) • kT + (b : ℝ) • v) ρ := by
  have hbb : (b : ℝ) * b = 1 := by rcases h.hb with z | z <;> rw [z] <;> norm_num
  set t := Term.base K R' with ht
  set ℓ : LoopMomenta ((vG a f s).relabel σV σH) := withHard u bf lp v with hℓ
  have lw : ℓ w = (X, kT) := (dite_eq_right h.ne).trans hbf
  have lu : ℓ u = (lp, v) := dite_eq_left rfl
  have hs : solveLoops t = [] := solveLoops_of_noCut t vG_cutReps_relabel
  have hcl : ∀ j, cutLoop t j = false := fun j => by simp [cutLoop, hs]
  set dn := legDens (flowDensity (!a) K.T f) X with hdn
  let G : ℝ × ℝ → ℂ := fun z => virFac * virKer s X η η dn y z.1 kT (X * (e * z.1 + b * z.2)) ((e : ℝ) • kT + (b : ℝ) • v) ρ
  have hG : Integrable G := (integrable_virKer_two (s := s) (η' := η) hB hX hη h0 h1 kT _ ρ hbb e).const_mul virFac
  have hfun : (fun m : FreeLoop t → ℝ => ((hardMap t (Pi.single u 1) (-ρ ^ 2) ℓ m).2 : ℂ) *
      preIntegrandD t ⟨Pi.single u 1, (hardMap t (Pi.single u 1) (-ρ ^ 2) ℓ m).1, -ρ ^ 2, true⟩ η (4 - 2 * ε)) =
      fun m => G (m ⟨w, hcl w⟩, m ⟨u, hcl u⟩) := by
    funext m
    rw [hardMap_of_none t rfl]
    dsimp only
    rw [ofReal_one, one_mul]
    refine (htr R' _ rfl η _).trans ?_
    have Lw : assembleD t (Pi.single u 1) (-ρ ^ 2) ℓ m w = ⟨X, m ⟨w, hcl w⟩, kT⟩ := by
      unfold assembleD
      rw [dif_neg (by rw [hcl w]; exact Bool.false_ne_true), lw]
    have Lu : assembleD t (Pi.single u 1) (-ρ ^ 2) ℓ m u = ⟨lp, m ⟨u, hcl u⟩, v⟩ := by
      unfold assembleD
      rw [dif_neg (by rw [hcl u]; exact Bool.false_ne_true), lu]
    have hp := h.pre hF K hK hg (assembleD t (Pi.single u 1) (-ρ ^ 2) ℓ m) (X := X) (y := y) (congrArg LC.plus Lw)
      ((congrArg (fun z : LC => e * X + b * z.plus) Lu).trans hy) ρ η (4 - 2 * ε)
    refine hp.trans ?_
    rw [Lw, Lu]
  have hint : ∫ m : FreeLoop t → ℝ, G (m ⟨w, hcl w⟩, m ⟨u, hcl u⟩) = ∫ m : ℝ, ∫ τ : ℝ, G (m, τ) ∧
      Integrable fun m : FreeLoop t → ℝ => G (m ⟨w, hcl w⟩, m ⟨u, hcl u⟩) := by
    have := integral_two_coords (ι := FreeLoop t) (w := ⟨w, hcl w⟩) (u := ⟨u, hcl u⟩) (fun x => h.ne (congrArg Subtype.val x))
      (fun i => (h.all i.1).imp (fun x => Subtype.ext x) fun x => Subtype.ext x) hG
    exact ⟨this.2, this.1⟩
  change termEvalDAt t true (Pi.single u 1) (-ρ ^ 2) ℓ η ε = _
  rw [termEvalDAt_of_integrable t true _ _ ℓ η ε (by rw [hfun]; exact hint.2), hfun, hint.1,
    cutJac_orderOneWilson t ℓ vG_cutReps_relabel]
  have hn : ((2 * Real.pi : ℂ) ^ (4 * ((vG a f s).relabel σV σH).g.loops))⁻¹ = ((2 * Real.pi : ℂ) ^ 8)⁻¹ := by
    rw [show ((vG a f s).relabel σV σH).g.loops = 2 from vG_loops]
  rw [hn]
  simp only [if_true, ofReal_one, mul_one, virKer_const_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only [G]
  rw [integral_const_mul, integral_const_mul, integral_minus_shift (fun τ => virKer s X η η dn y m kT τ ((e : ℝ) • kT + (b : ℝ) • v) ρ) hX hbb]
  unfold loopNorm
  ring

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.v.h4] The hard loop's value** [GE.E29n] at the target leg `(X, k_T)`: the endpoint integral. -/
theorem hardValueOne_vG (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (ladderParton f a, ξ)) (hg : K.gaugeParam = 1)
    (hF : PreForm a f s) (htr : Transports K (vG a f s) σV σH)
    (R' : MomentumRouting ((vG a f s).relabel σV σH)) {w u : Fin (vG a f s).g.loops} {b e : ℤ}
    (h : VRoute R'.unrelabel w u b e) {X : ℝ} (hX : 0 < X) (hB : LegAmp (legDens (flowDensity (!a) K.T f) X))
    (bf : {i : Fin (vG a f s).g.loops // i ≠ u} → LF.Momentum) {kT : EuclideanSpace ℝ (Fin 2)} (hbf : bf ⟨w, h.ne⟩ = (X, kT))
    {η : ℝ} (hη : 0 < η) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg (Term.base K R') u (Pi.single u 1) bf η ε =
      X * endpointRegAny (fun y => ∫ m : ℝ, virPhi s X η (1 * η) ε
        (fun k => loopNorm ε * virFac * (X : ℂ)⁻¹ * legDens (flowDensity (!a) K.T f) X k) y (m, kT)) 1 := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hre
  have hbb : (b : ℝ) * b = 1 := by rcases h.hb with z | z <;> rw [z] <;> norm_num
  rw [hardValueOne_of_none _ _ _ _ _ _ _ ((congrFun (pinPlus_unrelabel K R') u).trans (h.pin K hK).2) rfl]
  unfold hardValue
  have hbp := breakpoints_vG K R' h hX (withHard u bf 0 0) (congrArg Prod.fst ((dite_eq_right h.ne).trans hbf))
  rw [hbp]
  simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_sub_cancel_left]
  unfold endpointDR
  let Y : ℝ → ℝ := fun x => (e * X + b * (loBp b e X + x)) / X
  have hY : (∀ x, Y x = x / X) ∨ ∀ x, Y x = 1 - x / X := by
    rcases h.hb with z | z
    · left; intro x
      simp only [Y, z, loBp, if_true]; push_cast; ring
    · right; intro x
      simp only [Y, z, loBp, show ¬ (-1 : ℤ) = 1 by decide, if_false]
      field_simp; push_cast; ring
  rw [← endpoint_virPhi_scale hX hη (hB.const_mul _) one_pos hre hε1 kT hY]
  refine endpointRegAny_congr fun x hx => ?_
  have hy : Y x ∈ Ioo (0 : ℝ) 1 := by
    have h1 : 0 < x / X := div_pos hx.1 hX
    have h2 : x / X < 1 := (div_lt_one hX).2 hx.2
    rcases hY with h | h <;> rw [h] <;> constructor <;> linarith
  rw [one_mul]
  refine Eq.trans ?_ (splitDR_integral_virKer_shift (s := s) (η' := η) (hB.const_mul _) hX hη hε0 hε1 hy kT hbb e)
  refine congrArg (radialDimReg.integral (FR.transverseDim ε) 2) (funext fun v => funext fun ρ => ?_)
  exact hardIntegrand_vG K hK hg hF htr R' h hX hB bf hbf hη ε (by simp only [Y]; field_simp) hy.1.ne' hy.2.ne v ρ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a3.v] The value of the virtual PDF graph on a labelling**, both sides of the cut and both flows, if the pre-integrand has
the form [P4.h12.a3.p.d5] and transports. -/
theorem pdfGraphValue_vG_of_transport {th : QCDTheory} {f : Fin th.nf} {a s : Bool} (ct : CounterTerms th.nf)
    (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hF : PreForm a f s)
    (σV : Equiv.Perm (Fin (vG a f s).g.nV)) (σH : Equiv.Perm (Fin (vG a f s).g.nH)) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) (μ : ℝ)
    (htr : ∀ K : Kin th.nf, K.pdf = some (ladderParton f a, ξ) → K.gaugeParam = 1 → Transports K (vG a f s) σV σH)
    {ε : ℂ} (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (ladderParton f a) ((vG a f s).relabel σV σH) ξ μ ε = virValue s a T f ξ μ ε := by
  have hP : (vG a f s).IsPDF (ladderParton f a) := PdfTwo.mixG_isPDF f a s s
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  have hw0 : Canon.cutWilson (vG a f s) (vl s) = true := by cases s <;> cases a <;> rfl
  obtain ⟨R', hR, ⟨w, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (vl s))
    ((Canon.cutWilson_relabel ..).trans hw0)
    ((side_vtx_relabel (Γ := vG a f s) (σV := σV) (σH := σH) (vl s)).trans (by cases s <;> rfl))
  have hj' : R'.unrelabel.coord w = vl s := (congrArg σH.symm hj).trans (σH.symm_apply_apply _)
  obtain ⟨u, b, e, h⟩ := exists_vRoute hj' fun x => hq (σH x)
  set K := pdfKin th ct T (ladderParton f a) ξ μ with hKd
  have hK : K.pdf = some (ladderParton f a, ξ) := rfl
  have hX : 0 < ξ * T.Pplus := mul_pos hξ T.Pplus_pos
  have hXP : ξ * T.Pplus < T.Pplus := by nlinarith [T.Pplus_pos]
  obtain ⟨hB, hs⟩ := legAmp_flow hT (!a) f hX hXP
  refine (pdfGraphValue_of_one radialDimReg ct T (ladderParton f a) hPR hR ((hardShape_unrelabel R').trans h.hardShape)
    (fun k => (onShellInsertion_unrelabel k R').trans (VRoute.onShell k)) ξ μ ε).trans ?_
  rw [ctCoeff_relabel (vG a f s) σV σH (Term.base K R') (Term.base K R'.unrelabel) rfl, couplingFactor_relabel]
  have c1 : ctCoeff (Term.base K R'.unrelabel) ε = 1 := by
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    cases a <;> fin_cases v <;> rfl
  have c2 : FR.couplingFactor μ ε ((vG a f s).g.gPower - 2 * ctOrderSum (Γ := vG a f s)) = FR.couplingFactor μ ε 2 := rfl
  rw [c1, c2, one_mul]
  unfold virValue
  refine congrArg _ ((limCont_vir s hX hB (κ := 1) one_pos hs (w₀ := 1) (C := virConst) (fun ε' hre hε' η hη _ => ?_) hε).trans
    (one_mul _))
  letI : Unique {i : Fin (vG a f s).g.loops // i ≠ u} :=
    ⟨⟨⟨w, h.ne⟩⟩, fun i => Subtype.ext ((h.all i.1).resolve_right i.2)⟩
  have hun : ∀ bf : {i : Fin (vG a f s).g.loops // i ≠ u} → LF.Momentum, bf = fun _ => bf default := fun bf =>
    funext fun i => by rw [Unique.eq_default i]
  have hp : (fun i : {i : Fin (vG a f s).g.loops // i ≠ u} => pinPlus (Term.base K R') i.1) default = some (ξ * T.Pplus) :=
    (congrFun (pinPlus_unrelabel K R') w).trans (h.pin K hK).1
  refine Eq.trans (integral_congr_ae (.of_forall fun bf => congrArg (fun z => hardValueOne radialDimReg (Term.base K R') u
    (Pi.single u 1) z η ε') (hun bf))) ?_
  refine (integral_pin_one hp fun p => hardValueOne radialDimReg (Term.base K R') u (Pi.single u 1) (fun _ => p) η ε').trans ?_
  refine Eq.trans (integral_congr_ae (.of_forall fun kT => hardValueOne_vG K hK hg hF (htr K hK hg) R' h hX hB _ rfl hη hre hε')) ?_
  rw [integral_const_mul, integral_endpoint_virPhi hX hη (hB.const_mul _) one_pos hre hε', ← integral_const_mul, one_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hXC : ((ξ * T.Pplus : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  unfold virInt virConst
  dsimp only
  by_cases hz : z.1 ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hz]
    unfold virPhi
    field_simp
  · simp only [indicator_of_notMem hz, mul_zero]

end DISFact.WilsonOne
