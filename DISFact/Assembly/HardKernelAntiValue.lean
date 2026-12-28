import DISFact.Assembly.HardKernelAntiKernel
import DISFact.Assembly.HardKernelAntiStruck
import DISFact.Assembly.HardKernelAntiTree

/-!
# The antiquark channel of the hard kernel (P4.h13.p)

The order-two DIS value [G.37.E33] of the reversed graph with an antiquark target equals the value of the graph with a quark target, for
every graph of order two in Feynman gauge. Hence the partonic side of P4 at `k = 2` holds for an antiquark target.
-/

namespace DISFact.GE

open Complex Filter Topology MeasureTheory _root_.DISFact.PartonicEval _root_.DISFact.HardKernelAnti

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.p1]** The external point [G.37.E25] does not change. -/
theorem externalPoint_rev (R : MomentumRouting Γ) (q : LC) :
    externalPoint (Γ := Γ.rev) (revRouting R) q = externalPoint (Γ := Γ) R q := by
  unfold externalPoint
  rfl

/-- **[P4.h13.p2]** The virtual loop [G.37.E31] of the reversed graph. -/
theorem virtualLoop_rev (D : DimReg) (k : Kin nf) (R : MomentumRouting Γ) (ρ : Fin Γ.g.nH → Option (LineRes Γ))
    (ρ' : Fin Γ.rev.g.nH → Option (LineRes Γ.rev)) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (N : HardSplit Γ → ℝ → ℂ → ℂ)
    (N' : HardSplit Γ.rev → ℝ → ℂ → ℂ) (h : ∀ H : HardSplit Γ, H.dir = 0 → ∀ η d, N' (revSplit H) η d = N H η d) (ε : ℂ) :
    virtualLoop D ((Term.base k (revRouting R)).withRes ρ') L c N' ε = virtualLoop D ((Term.base k R).withRes ρ) L c N ε := by
  have e : virtualLoop D ((Term.base k (revRouting R)).withRes ρ') L c N' ε =
      virtualLoop D ((Term.base k R).withRes ρ) L c (fun H => N' (revSplit H)) ε := rfl
  have h' : ∀ (a b r η : ℝ) (d : ℂ), N' (revSplit (hardPoint L c a b r)) η d = N (hardPoint L c a b r) η d :=
    fun a b r η d => h _ rfl η d
  rw [e]
  unfold virtualLoop
  simp only [h']

/-- **[P4.h13.p3]** The endpoint contribution [G.37.E32] of the reversed graph. -/
theorem disEndpoint_rev (D : DimReg) (k : Kin nf) (R : MomentumRouting Γ) (ρ : Fin Γ.g.nH → Option (LineRes Γ))
    (ρ' : Fin Γ.rev.g.nH → Option (LineRes Γ.rev)) (L : FullLoop Γ)
    (h : ∀ H : HardSplit Γ, H.dir = 0 → ∀ η d, quarkDISNumerator ((Term.base k (revRouting R)).withRes ρ') (revSplit H) η d =
      quarkDISNumerator ((Term.base k R).withRes ρ) H η d) (ε : ℂ) :
    disEndpoint D ((Term.base k (revRouting R)).withRes ρ') L ε = disEndpoint D ((Term.base k R).withRes ρ) L ε := by
  have hs := hardShape_rev R
  unfold disEndpoint
  refine congrArg (fun x : ℂ => oneParticleCut k.Q (ctCoeff ((Term.base k R).withRes ρ) ε *
    FR.couplingFactor k.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * x)) ?_
  cases hR : hardShape R with
  | tree =>
    rw [show hardShape ((Term.base k (revRouting R)).withRes ρ').route = .tree from hs.trans hR,
      show hardShape ((Term.base k R).withRes ρ).route = .tree from hR]
    exact h ⟨0, L, 0, false⟩ rfl 0 _
  | one j c =>
    rw [show hardShape ((Term.base k (revRouting R)).withRes ρ').route = .one j c from hs.trans hR,
      show hardShape ((Term.base k R).withRes ρ).route = .one j c from hR]
    exact virtualLoop_rev D k R ρ ρ' L c _ _ h ε
  | other =>
    rw [show hardShape ((Term.base k (revRouting R)).withRes ρ').route = .other from hs.trans hR,
      show hardShape ((Term.base k R).withRes ρ).route = .other from hR]

/-- **[P4.h13.p4]** The two-particle contribution [G.37.E30] of the reversed graph. -/
theorem disTwoBody_rev (k : Kin nf) (R : MomentumRouting Γ) (f : Fin nf) (hL hR h : Fin Γ.g.nH) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (hN : ∀ H : HardSplit Γ, H.dir = 0 → ∀ η d, quarkDISNumerator (Term.base k (revRouting R)) (revSplit H) η d =
      quarkDISNumerator (Term.base k R) H η d) (z : ℝ) (ε : ℂ) :
    disTwoBody (Term.base k (revRouting R)) (.antiquark f) hL hR h L c z ε = disTwoBody (Term.base k R) (.quark f) hL hR h L c z ε := by
  unfold disTwoBody
  exact congrArg (fun F : ℂ → ℝ → ℝ → ℂ => ctCoeff (Term.base k R) ε *
    FR.couplingFactor k.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * hardMeasure ε * twoParticleCut k.Q z F ε)
    (funext fun ε' => funext fun y => funext fun ρ => hN (hardPoint L c _ _ ρ) rfl 0 _)

/-- **[P4.h13.p5]** The cut-line counterterm [G.37.E32r] of the reversed graph. -/
theorem disCutCt_rev (D : DimReg) (k : Kin nf) (R : MomentumRouting Γ) (hD : Γ.IsDIS) (hg : Γ.g.gPower = 2) {f : Fin nf}
    (hl : partonicTreeLegs Γ (.quark f)) (hpdf : k.pdf = none) (ε : ℂ) :
    disCutCt D (revRouting R) (Term.base k (revRouting R)) ε = disCutCt D R (Term.base k R) ε := by
  have hx := externalInsertion_rev R
  unfold disCutCt
  rw [hx]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rcases struckCt_rev hD (t := Term.base k R) (t' := Term.base k (revRouting R)) rfl with ⟨h1, h2⟩ | ⟨c, u, hs, hv, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    obtain ⟨m1, m2, m3, m4⟩ := mem_struckLines (t := Term.base k R) (c := c) (u := u) (by rw [hs]; exact List.mem_singleton_self _)
    obtain ⟨⟨g, q1⟩, q2, q3⟩ := mem_strOuts.1 m1
    obtain ⟨⟨g', r1⟩, r2, r3⟩ := mem_strOuts.1 m3
    have hN := fun (L : FullLoop Γ) => disEndpoint_rev D k R (struckRes Γ c u) (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u)) L
      (fun H hH η d => numerator_rev_res k R H hD hg hl hpdf hH η d q2 q3 r2 r3 q1 r1 m2 m4 hv) ε
    have hc' := cutReps_rev (Γ := Γ)
    rcases hc : cutReps (Γ := Γ) with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [hc'.trans hc]
    · rw [hc'.trans hc]
      have he' := externalPoint_rev R k.q
      cases he : externalPoint R (Term.base k R).kin.q with
      | none =>
        have he2 : externalPoint (revRouting R) (Term.base k (revRouting R)).kin.q = none := he'.trans he
        rw [he2]
      | some x =>
        have he2 : externalPoint (revRouting R) (Term.base k (revRouting R)).kin.q = some x := he'.trans he
        rw [he2]
        exact congrArg (fun v : CoeffFn => (⟨1 / 2 * v.delta, fun z => 1 / 2 * v.plus z, fun z => 1 / 2 * v.reg z⟩ : CoeffFn)) (hN x.2.2)
    · rw [hc'.trans hc]

open Classical in
/-- **[P4.h13.p6] The order-two value [G.37.E33] of the reversed graph** with an antiquark target is the value of the graph with a quark
target, in Feynman gauge. -/
theorem disOneLoop_rev (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf) (hG : th.gaugeParam = 1) (f : Fin th.nf)
    (Γ : CutGraph th.nf) (hg : Γ.g.gPower = 2) (i : StructFn) (Q μ : ℝ) (ε : ℂ) :
    disOneLoop th D ct (.antiquark f) Γ.rev i Q μ ε = disOneLoop th D ct (.quark f) Γ i Q μ ε := by
  unfold disOneLoop
  by_cases hQ : 0 < Q
  swap
  · rw [dif_neg hQ, dif_neg hQ]
  rw [dif_pos hQ, dif_pos hQ]
  refine ite_congr (propext (and_congr CutGraph.isDIS_rev_iff (partonicTreeLegs_rev f))) (fun hc => ?_) fun _ => rfl
  obtain ⟨hD, hl⟩ := hc
  obtain ⟨R, hR, hR'⟩ := exists_routing_rev hD hg.le
  rw [hR, hR']
  dsimp only
  have hN : ∀ (z : ℝ) (hz : 0 < z), (cutReps (Γ := Γ)).length ≤ 2 → ∀ H : HardSplit Γ, H.dir = 0 → ∀ η d,
      quarkDISNumerator (Term.base (disTerm th ct R i Q μ z hQ hz).kin (revRouting R)) (revSplit H) η d =
        quarkDISNumerator (Term.base (disTerm th ct R i Q μ z hQ hz).kin R) H η d :=
    fun z hz hcut H hH η d => numerator_rev _ R H hD hg hl hcut rfl hG hH η d
  have hx := externalInsertion_rev R
  have ho := onShellInsertion_rev (t := disTerm th ct R i Q μ 1 hQ one_pos) (t' := disTerm th ct (revRouting R) i Q μ 1 hQ one_pos) rfl
  rw [hx, ho]
  refine ite_congr rfl (fun _ => disCutCt_rev D (disTerm th ct R i Q μ 1 hQ one_pos).kin R hD hg hl rfl ε) fun _ => ?_
  have hc' := cutReps_rev (Γ := Γ)
  rcases hc : cutReps (Γ := Γ) with _ | ⟨a, _ | ⟨b, _ | ⟨b', l⟩⟩⟩
  · rw [hc'.trans hc]
  · rw [hc'.trans hc]
    dsimp only
    cases he : externalPoint R (disTerm th ct R i Q μ 1 hQ one_pos).kin.q with
    | none =>
      have he2 : externalPoint (revRouting R) (disTerm th ct (revRouting R) i Q μ 1 hQ one_pos).kin.q = none := he
      rw [he2]
    | some x =>
      have he2 : externalPoint (revRouting R) (disTerm th ct (revRouting R) i Q μ 1 hQ one_pos).kin.q = some x := he
      rw [he2]
      exact disEndpoint_rev D (disTerm th ct R i Q μ 1 hQ one_pos).kin R (fun _ => none) (fun _ => none) x.2.2
        (hN 1 one_pos (by rw [hc]; simp)) ε
  · rw [hc'.trans hc]
    dsimp only
    have hs := hardShape_rev R
    cases hh : hardShape R with
    | tree => rw [hs.trans hh]
    | other => rw [hs.trans hh]
    | one j c =>
      rw [hs.trans hh]
      dsimp only
      refine congrArg (fun p : ℂ → ℝ → ℂ => (⟨DR.endpointDR p 1 ε, p ε, 0⟩ : CoeffFn)) (funext fun ε' => funext fun z => ?_)
      by_cases hz : 0 < z ∧ z < 1
      swap
      · rw [dif_neg hz, dif_neg hz]
      rw [dif_pos hz, dif_pos hz]
      cases he : externalPoint R (disTerm th ct R i Q μ z hQ hz.1).kin.q with
      | none =>
        have he2 : externalPoint (revRouting R) (disTerm th ct (revRouting R) i Q μ z hQ hz.1).kin.q = none := he
        rw [he2]
      | some x =>
        have he2 : externalPoint (revRouting R) (disTerm th ct (revRouting R) i Q μ z hQ hz.1).kin.q = some x := he
        rw [he2]
        exact congrArg (· / (i.weight z : ℂ)) (disTwoBody_rev (disTerm th ct R i Q μ z hQ hz.1).kin R f x.1 x.2.1 a x.2.2 c
          (hN z hz.1 (by rw [hc]; simp)) z ε')
  · rw [hc'.trans hc]

end DISFact.GE

namespace DISFact.HardKernelAnti

open _root_.DISFact.PartonicEval _root_.DISFact.GE Complex Set Filter Topology MeasureTheory

/-- **[P4.h13.p7]** The antiquark structure functions at order two equal the quark ones, in Feynman gauge. -/
theorem partonicDISOrderTwo_antiquark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf) (hG : th.gaugeParam = 1) (f : Fin th.nf)
    (i : StructFn) (Q μ : ℝ) (ε : ℂ) :
    partonicDISOrderTwo th D ct (.antiquark f) i Q μ ε = partonicDISOrderTwo th D ct (.quark f) i Q μ ε :=
  partonicDISOrderTwo_of_rev th D ct f i Q μ ε fun Γ hΓ =>
    disOneLoop_rev th D ct hG f Γ ((Set.Finite.mem_toFinset _).1 hΓ).2 i Q μ ε

/-- **[P4.h13.p8] The partonic side of P4 at `k = 2`** [P4.h13.y57] for an antiquark target, with the kernel of the quark target [P4.h14.d]. -/
theorem eventually_pair_antiquarkKernel {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (f : Fin th.nf) (hG : th.gaugeParam = 1) {Q : ℝ} (μr μf : ℝ) (hQ : 0 < Q) {φ : ℝ → ℂ} (hφ : ContinuousOn φ (uIcc 0 1))
    (hφ1 : IntervalIntegrable (fun z => FR.P0qq.plus z * (φ z - φ 1)) volume 0 1) :
    ∀ᶠ ε in 𝓝[{ε : ℂ | ε.re < 0}] 0,
      FR.pair (partonicDISOrderTwo th radialDimReg ren.ct (.antiquark f) .F2 Q μr ε) φ -
          (th.charge f : ℂ) ^ 2 * (((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * FR.pair (FR.expectedZ1qq ε) φ) =
        (th.charge f : ℂ) ^ 2 * FR.pair (HardKernel.quarkKernel μr μf (Q ^ 2) ε) φ :=
  eventually_pair_antiquarkKernel_of_rev ren hren f hG μr μf hQ
    (fun ε Γ hΓ => disOneLoop_rev th radialDimReg ren.ct hG f Γ ((Set.Finite.mem_toFinset _).1 hΓ).2 .F2 Q μr ε) hφ hφ1

end DISFact.HardKernelAnti
