import DISFact.Assembly.HardKernelRelabel
import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.PartnerIdentityRegroup

/-!
# The real-emission values do not depend on the labelling: values (P4.h13)

`pair_relabel_ladder`, `…_outerLeft`, `…_outerRight`, `…_struck`: for `Re ε < 0` every labelling of a representative has
the same pairing as the representative.
-/

namespace DISFact.HardKernelReal

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-- **[P4.h13.n0]** Equal words. -/
theorem Lead.congr_word {V : Type*} {ts : List (Chain.FTerm V)} {a : ℂ} {w w' : List (Chain.Atom V)}
    (h : PartonicEval.Lead ts a w) (e : w' = w) : PartonicEval.Lead ts a w' := e ▸ h

/-- **[P4.h13.n1]** [P4.h13.y2] at `1 − y`. -/
theorem endpointRegAny_yInt_reflect {Q2 z : ℝ} (hQ : 0 < Q2) (hz0 : 0 < z) (hz1 : z < 1) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (c0 c1 c2 : ℂ) {g : ℝ → ℂ}
    (hg : EqOn g (fun y => DR.sphereIntegral (FR.transverseDim ε) (PartonicR.shat Q2 z * (y * (1 - y)))
      (fun _ => 1) * (c0 / (1 - y) + c1 + c2 * (1 - y))) (Ioo 0 1)) :
    DR.endpointRegAny g 1 = yInt Q2 z ε c0 c1 c2 := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hs : (0 : ℝ) < PartonicR.shat Q2 z := div_pos (mul_pos hQ (by linarith)) hz0
  have hdom1 : ε ∈ DR.betaGenDomain 1 (-1) 0 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom2 : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom3 : ε ∈ DR.betaGenDomain 1 (-1) 2 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hq0 : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have hp1 : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hp2 : DR.affExp 2 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW1 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 0 (-1) ε').re :=
    ⟨-1 / 2, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW2 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW3 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 2 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  set b1 := DR.betaGen 1 (-1) 0 (-1) ε
  set b2 := DR.betaGen 1 (-1) 1 (-1) ε
  set b3 := DR.betaGen 1 (-1) 2 (-1) ε
  set A : ℂ := (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((PartonicR.shat Q2 z : ℝ) : ℂ) ^ (-ε)
  have hEq : EqOn g (fun y => (A * c0) * b1 y + ((A * c1) * b2 y + (A * c2) * b3 y)) (Ioo 0 1) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hyne : (1 - (y : ℂ)) ≠ 0 := by
      rw [show (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1y.ne'
    rw [hg hy]
    simp only [PartonicR.sphereIntegral_transverseDim, b1, b2, b3, A, DR.betaGen, DR.affExp]
    rw [ofReal_mul (PartonicR.shat Q2 z), mul_cpow_ofReal_nonneg hs.le (mul_pos hy0 h1y).le, ofReal_mul,
      mul_cpow_ofReal_nonneg hy0.le h1y.le, show ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) by push_cast; ring]
    rw [show (1 : ℂ) + -1 * ε - 1 = -ε by ring, show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring,
      show (2 : ℂ) + -1 * ε - 1 = -ε + 1 by ring, cpow_add _ _ hyne, cpow_add _ _ hyne,
      cpow_neg_one, cpow_one]
    field_simp
    ring
  have D1 := (DR.betaGenData 1 (-1) 0 (-1) hdom1).smul (A * c0)
  have D2 := (DR.betaGenData 1 (-1) 1 (-1) hdom2).smul (A * c1)
  have D3 := (DR.betaGenData 1 (-1) 2 (-1) hdom3).smul (A * c2)
  rw [DR.endpointRegAny_congr hEq, DR.endpointRegAny_add D1 (D2.add D3),
    DR.endpointRegAny_add D2 D3,
    DR.endpointRegAny_smul_betaGen hW1 hdom1 hp1 hq0 (A * c0) (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW2 hdom2 hp1 hp1 (A * c1) (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW3 hdom3 hp1 hp2 (A * c2) (fun _ _ => rfl)]
  simp only [DR.affExp, yInt, A]
  ring_nf

/-- **[P4.h13.n2] The two-particle value at an on-shell cut line `e₁`** with plus fraction `y`, for any graph
without counterterms: only the numerator `N y` on the phase space enters. -/
theorem disTwoBody_point {Γ : CutGraph nf} (kin : Kin nf) (R : MomentumRouting Γ) (f : Fin nf) {Q z : ℝ} {ε : ℂ}
    (hQ : 0 < Q) (hz0 : 0 < z) (hz1 : z < 1) (hq : kin.q = photonMom 1 0 z Q) (hQk : kin.Q = Q)
    (hct : ctCoeff (Term.base kin R) ε = 1) (hcto : ctOrderSum (Γ := Γ) = 0) (hgp : Γ.g.gPower = 2)
    {a b e1 : Fin Γ.g.nH} {L : FullLoop Γ} {c : Fin Γ.g.loops → ℤ}
    (hL0 : lineMomentum R kin.q a L = momentum 1) (hLp : ∀ j, (L j).perp = 0)
    (h00 : (∑ j, R.loopCoeff a j * c j) = 0) {s : ℤ} (hs : (∑ j, R.loopCoeff e1 j * c j) = s)
    (hs' : s = 1 ∨ s = -1) (N : ℝ → ℂ)
    (hN : ∀ (H : HardSplit Γ), H.dir = 0 → ∀ y : ℝ, 0 < y → y < 1 →
      lineMomentum R kin.q a H.loops = momentum 1 →
      (lineMomentum R kin.q e1 H.loops).plus = y * (1 - z) →
      (lineMomentum R kin.q e1 H.loops).minus =
        Q ^ 2 * (1 - z) / z * (y * (1 - y)) / (2 * (y * (1 - z))) →
      ‖(lineMomentum R kin.q e1 H.loops).perp‖ ^ 2 = Q ^ 2 * (1 - z) / z * (y * (1 - y)) →
      quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = N y) :
    disTwoBody (Term.base kin R) (.quark f) a b e1 L c z ε =
      FR.couplingFactor kin.μ ε 2 * hardMeasure ε * (2 * (Real.pi : ℂ) ^ 2 *
        DR.endpointRegAny (fun y => DR.sphereIntegral (FR.transverseDim ε)
          (PartonicR.shat (Q ^ 2) z * (y * (1 - y))) (fun _ => 1) * N y) 1) := by
  subst hQk
  have h1z : 0 < 1 - z := by linarith
  have hsR : (s : ℝ) ≠ 0 := by rcases hs' with rfl | rfl <;> norm_num
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
  have hKp : (lcAdd (momentum 1) kin.q).plus = 1 - z := by
    rw [hq, photonMom_eq]; simp [lcAdd, momentum]; ring
  have hpp : ((lineMomentum R kin.q e1 L)).perp = 0 := by
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hLp, hq, photonMom_eq]
  have hE : ∀ G : ℂ → ℝ → ℂ, DR.endpointDR G 1 ε = DR.endpointRegAny (G ε) 1 := fun _ => rfl
  have hsb : (∑ j, (Term.base kin R).route.loopCoeff e1 j * c j : ℤ) = s := hs
  have hkb : (Term.base kin R).kin = kin := rfl
  unfold disTwoBody
  simp only [hct, hcto, hgp, hsb, hkb, hKp, propMom_base, twoParticleCut]
  rw [ite_eq_left ⟨hQ, hz0, hz1⟩, hE]
  refine (congrArg (fun x : ℂ => 1 * FR.couplingFactor kin.μ ε (2 - 2 * 0) * hardMeasure ε *
    (2 * (Real.pi : ℂ) ^ 2 * x)) (DR.endpointRegAny_congr ?_)).trans (by rw [one_mul])
  intro y hy
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have ha : 0 ≤ kin.Q ^ 2 * (1 - z) / z * (y * (1 - y)) := by
    have := hy.1; positivity
  set ρ := Real.sqrt (kin.Q ^ 2 * (1 - z) / z * (y * (1 - y))) with hρ
  have hρ2 : ρ ^ 2 = kin.Q ^ 2 * (1 - z) / z * (y * (1 - y)) := Real.sq_sqrt ha
  set H := hardPoint L c ((y * (1 - z) - (lineMomentum R kin.q e1 L).plus) / (s : ℝ))
    ((ρ ^ 2 / (2 * (y * (1 - z))) - (lineMomentum R kin.q e1 L).minus) / (s : ℝ)) ρ with hH
  have hke : lineMomentum R kin.q e1 H.loops = ⟨y * (1 - z), ρ ^ 2 / (2 * (y * (1 - z))),
      (s : ℝ) • EuclideanSpace.single 0 ρ⟩ := by
    rw [hH, lineMomentum_hardPoint, hs]
    simp only [lcAdd, lcZsmul, hpp, zero_add, LC.mk.injEq, and_true]
    constructor <;> field_simp <;> ring
  have hk0 : lineMomentum R kin.q a H.loops = momentum 1 := by
    rw [hH, lineMomentum_hardPoint, hL0, h00]
    simp [lcAdd, lcZsmul, momentum]
  have hv := hN H rfl y hy.1 hy.2 hk0 (by rw [hke]) (by rw [hke]; simp only [hρ2]) (by
    rw [hke]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs2, one_mul]
    rw [show ‖(EuclideanSpace.single 0 ρ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ρ ^ 2 by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
    exact hρ2)
  change DR.sphereArea (FR.transverseDim ε) * ((kin.Q ^ 2 * (1 - z) / z * (y * (1 - y)) : ℝ) : ℂ) ^
    ((FR.transverseDim ε - 2) / 2) / 2 * quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = _
  rw [hv]
  simp only [DR.sphereIntegral, PartonicR.shat, mul_one]

/-- **[P4.h13.n3]** Data of a two-cut graph `realG` besides [P4.h13.m2]: cut quark `e`, cut gluon `e'`. -/
structure RealData (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool)
    (e e' : Fin 12) (tab : Fin 12 → ℤ × ℤ) : Prop where
  route : ∀ R : MomentumRouting (realG f p hp sx sy), RealRoute f R e tab
  ins : ∀ (R : MomentumRouting (realG f p hp sx sy)) (t : Term (realG f p hp sx sy)), t.route = R →
    externalInsertion R = false ∧ onShellInsertion t = false
  cut : cutReps (Γ := realG f p hp sx sy) = [e, e']
  s0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true
  s1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false
  dis : (realG f p hp sx sy).IsDIS
  te' : tab e' = (1, -1)
  qe' : ∀ R : MomentumRouting (realG f p hp sx sy), R.qCoeff e' = R.qCoeff (0 : Fin 12) - R.qCoeff e + 1

/-- **[P4.h13.n4]** The gluon has the momentum `p + q − k`. -/
theorem lineMomentum_gluon {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ} (D : RealData f p hp sx sy e e' tab)
    (R : MomentumRouting (realG f p hp sx sy)) (q : LC) (L : FullLoop (realG f p hp sx sy))
    (h0 : lineMomentum R q (0 : Fin 12) L = momentum 1) :
    lineMomentum R q e L = lcAdd (lcAdd (momentum 1) (lcZsmul 1 q)) (lcZsmul (-1) (lineMomentum R q e' L)) := by
  have hl : ∀ j, R.loopCoeff e' j = R.loopCoeff (0 : Fin 12) j - R.loopCoeff e j := fun j => by
    have h := (D.route R).eq e' j
    rw [D.te'] at h
    simpa [sub_eq_add_neg] using h
  rw [← h0]
  simp only [lineMomentum, lcAdd, lcZsmul, zlin, LC.mk.injEq, hl, D.qe' R]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_mul, Finset.sum_sub_distrib]; ring
  · simp only [sub_mul, Finset.sum_sub_distrib]; ring
  · simp only [sub_smul, Finset.sum_sub_distrib]; module

set_option maxHeartbeats 6400000 in
/-- **[P4.h13.n5.all] The value of any labelling:** the plus part [G.37.E33] of `Γ.relabel σ` is that of [P4.h13.v3]. -/
theorem disOneLoop_plus_relabel_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (D : RealData f p hp sx sy e e' tab) {h1' h2' h3' h4' : Fin 12} (E : ChainData f p hp sx sy h1' h2' h3' h4')
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    let C := disOneLoop th radialDimReg ct (.quark f) ((realG f p hp sx sy).relabel σV σH) sf Q μ ε
    (C.delta = DR.endpointRegAny C.plus 1 ∧ C.reg = 0) ∧
    ∀ z : ℝ, 0 < z → z < 1 → ∀ X0 X1 X2 Y0 Y1 Y2 : ℂ,
    (∀ (R : MomentumRouting (realG f p hp sx sy)) (kin : Kin th.nf), kin.pdf = none →
      kin.q = photonMom 1 0 z Q → ∀ (H : HardSplit (realG f p hp sx sy)), H.dir = 0 → ∀ (y : ℝ), 0 < y → y < 1 →
      lineMomentum R kin.q (0 : Fin 12) H.loops = momentum 1 →
      RealKin z y Q (lcAdd (lineMomentum R kin.q e H.loops) (lcZsmul (-1) kin.q))
        (lineMomentum R kin.q e H.loops) (lcAdd (momentum 1) (lcZsmul 1 kin.q)) →
      quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
        ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (X0 / y + X1 + X2 * y) +
          (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (Y0 / y + Y1 + Y2 * y))) →
    C.plus z = realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA sf z ε * X0 + photonB sf Q z ε * Y0)
        (photonA sf z ε * X1 + photonB sf Q z ε * Y1)
        (photonA sf z ε * X2 + photonB sf Q z ε * Y2) / (sf.weight z : ℂ) := by
  classical
  intro C
  have hT : ∀ h : Fin (realG f p hp sx sy).g.nH, (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) =
      .target ↔ h = (0 : Fin 12) ∨ h = (1 : Fin 12) := by
    intro h; fin_cases h <;> simp
  have hlegs : partonicTreeLegs ((realG f p hp sx sy).relabel σV σH) (.quark f) :=
    (partonicTreeLegs_relabel (.quark f) σV σH).2 (legs_real f D.s0 D.s1)
  have hD' := D.dis.relabel σV σH
  obtain ⟨R, hR⟩ := exists_routing_relabel D.dis.wf (Nat.zero_lt_succ 4)
    (by simp [qSource, Fin.sum_univ_succ]) (Canon.hasCutWilson_eq_false_of_isDIS D.dis.1) σV σH
  have hr := D.route R.unrelabel
  obtain ⟨j, c, hshape, hac, hbc⟩ := hr.exists_hardShape
  have hshape' : hardShape R = .one j c := (hardShape_unrelabel R).trans hshape
  have hext : externalInsertion R = false :=
    (externalInsertion_unrelabel R).trans (D.ins R.unrelabel (disTerm th ct R.unrelabel sf Q μ 1 hQ one_pos) rfl).1
  have hon : ∀ t : Term ((realG f p hp sx sy).relabel σV σH), t.route = R → onShellInsertion t = false := by
    rintro t rfl
    have e1 : onShellInsertion t = onShellInsertion (Term.base t.kin t.route) := rfl
    rw [e1, onShellInsertion_unrelabel]
    exact (D.ins t.route.unrelabel (Term.base t.kin t.route.unrelabel) rfl).2
  -- the cut lines, in either order
  obtain ⟨e1, e2, hcut, he1⟩ : ∃ e1 e2 : Fin 12, cutReps (Γ := (realG f p hp sx sy).relabel σV σH) =
      [σH e1, σH e2] ∧ (e1 = e ∨ e1 = e') := by
    have hperm := cutReps_relabel_perm (Γ := realG f p hp sx sy) (σV := σV) (σH := σH)
    rw [D.cut] at hperm
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 hperm.length_eq
    rw [hxy] at hperm ⊢
    obtain ⟨a, ha, hxa⟩ := List.mem_map.1 ((hperm.mem_iff (a := x)).1 (by simp))
    obtain ⟨b, hb, hyb⟩ := List.mem_map.1 ((hperm.mem_iff (a := y)).1 (by simp))
    exact ⟨a, b, by rw [← hxa, ← hyb]; rfl, by simpa using ha⟩
  have hTwo := disOneLoop_two_all sf ct f hR hD' hlegs hext hon hcut hshape' μ hQ ε
  refine ⟨hTwo.1, fun z hz0 hz1 X0 X1 X2 Y0 Y1 Y2 hnum => ?_⟩
  obtain ⟨L, hL, hL0, hLp⟩ := hr.externalPoint D.s0 D.s1 (photonMom 1 0 z Q) (by rw [photonMom_eq])
  have hL' : PartonicEval.externalPoint R (photonMom 1 0 z Q) =
      some ((σH (0 : Fin 12) : Fin ((realG f p hp sx sy).relabel σV σH).g.nH), σH (1 : Fin 12), L) := by
    have hTr : ∀ h, ((realG f p hp sx sy).relabel σV σH).g.kind (((realG f p hp sx sy).relabel σV σH).g.vtx h) =
        .target ↔ h = σH (0 : Fin 12) ∨ h = σH (1 : Fin 12) := by
      intro h
      obtain ⟨h, rfl⟩ := σH.surjective h
      have e : ((realG f p hp sx sy).relabel σV σH).g.kind
          (((realG f p hp sx sy).relabel σV σH).g.vtx (σH h)) =
          (realG f p hp sx sy).g.kind ((realG f p hp sx sy).g.vtx h) := by
        rw [relabel_vtx, relabel_kind]
      rw [e]
      exact (hT h).trans (or_congr σH.injective.eq_iff.symm σH.injective.eq_iff.symm)
    have hfind : ∃ k, (List.finRange (realG f p hp sx sy).g.loops).find? (fun k =>
        R.unrelabel.loopCoeff (0 : Fin 12) k == 1 || R.unrelabel.loopCoeff (0 : Fin 12) k == -1) = some k ∧
        L = pinExternal R.unrelabel (photonMom 1 0 z Q) (momentum 1) (0 : Fin 12) k fun _ => ⟨0, 0, 0⟩ := by
      rcases hf : (List.finRange (realG f p hp sx sy).g.loops).find? (fun k =>
          R.unrelabel.loopCoeff (0 : Fin 12) k == 1 || R.unrelabel.loopCoeff (0 : Fin 12) k == -1) with _ | k
      · exfalso
        obtain ⟨hdet, b0, b1⟩ := hr.det
        rw [List.find?_eq_none] at hf
        have f0 := hf i0 (List.mem_finRange _)
        have f1 := hf i1 (List.mem_finRange _)
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at f0 f1
        have z0 : R.unrelabel.loopCoeff (0 : Fin 12) i0 = 0 := by omega
        have z1 : R.unrelabel.loopCoeff (0 : Fin 12) i1 = 0 := by omega
        rw [z0, z1] at hdet
        omega
      · refine ⟨k, rfl, ?_⟩
        have h := externalPoint_unique R.unrelabel (photonMom 1 0 z Q) hT D.s0 D.s1 hf
        rw [hL] at h
        exact (Prod.ext_iff.1 (Prod.ext_iff.1 (Option.some.inj h)).2).2
    obtain ⟨k, hk, hLk⟩ := hfind
    have h := externalPoint_unique R (photonMom 1 0 z Q) hTr
      (by erw [relabel_pair, relabel_vtx, relabel_side]; exact D.s0)
      (by erw [relabel_pair, relabel_vtx, relabel_side]; exact D.s1) hk
    rw [h, hLk]
    rfl
  rw [hTwo.2 z hz0 hz1 _ _ L hL']
  congr 1
  set kin := (disTerm th ct R sf Q μ z hQ hz0).kin with hkin
  have hq : kin.q = photonMom 1 0 z Q := disTerm_q th ct R sf Q μ z hQ hz0
  have hsp : photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i =
      (photonA sf z ε, photonB sf Q z ε) := by
    rw [hq]; exact photonSplit_all sf hz0 hQ h1
  have hctc : ctCoeff (Term.base kin R) ε = 1 := by
    rw [ctCoeff_relabel _ σV σH (Term.base kin R) (Term.base kin R.unrelabel) rfl]
    simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]
  have hcto : ctOrderSum (Γ := (realG f p hp sx sy).relabel σV σH) = 0 := by
    rw [ctOrderSum_relabel]
    simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]
  have hgp : ((realG f p hp sx sy).relabel σV σH).g.gPower = 2 := by
    rw [CutGraph.gPower_relabel]
    simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have h00 : (∑ j, R.loopCoeff (σH (0 : Fin 12)) j * c j) = 0 :=
    ((two_loops f).2.2.1 fun k => R.unrelabel.loopCoeff (0 : Fin 12) k * c k).trans hac
  have hse : (∑ j, R.unrelabel.loopCoeff e j * c j) = 1 ∨ (∑ j, R.unrelabel.loopCoeff e j * c j) = -1 := by
    have h := (two_loops f).2.2.1 fun k => R.unrelabel.loopCoeff e k * c k
    rw [h]; exact hbc
  have hse' : (∑ j, R.unrelabel.loopCoeff e' j * c j) = -(∑ j, R.unrelabel.loopCoeff e j * c j) := by
    have h := (two_loops f).2.2.1 fun k => R.unrelabel.loopCoeff e k * c k
    have h' := (two_loops f).2.2.1 fun k => R.unrelabel.loopCoeff e' k * c k
    rw [h, h', hr.eq e' i0, hr.eq e' i1, D.te']
    linear_combination hac
  -- the numerator at a quark of plus fraction `y`
  have hnumR : ∀ (H : HardSplit ((realG f p hp sx sy).relabel σV σH)), H.dir = 0 → ∀ y : ℝ, 0 < y → y < 1 →
      lineMomentum R.unrelabel kin.q (0 : Fin 12) H.loops = momentum 1 →
      (lineMomentum R.unrelabel kin.q e H.loops).plus = y * (1 - z) →
      (lineMomentum R.unrelabel kin.q e H.loops).minus =
        Q ^ 2 * (1 - z) / z * (y * (1 - y)) / (2 * (y * (1 - z))) →
      ‖(lineMomentum R.unrelabel kin.q e H.loops).perp‖ ^ 2 = Q ^ 2 * (1 - z) / z * (y * (1 - y)) →
      quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (th.charge f) *
        (photonA sf z ε * (X0 / y + X1 + X2 * y) +
          photonB sf Q z ε * (Y0 / y + Y1 + Y2 * y)) := by
    intro H hH y hy0 hy1 hk0 k1 k2 k3
    rw [numerator_unrelabel E σV σH kin rfl R H hH]
    have h := hnum R.unrelabel kin rfl hq ⟨H.dir, H.loops, H.lsq, H.extra⟩ hH y hy0 hy1 hk0 (by
      have h := realKin_of_point (Q := Q) hz0 hz1 hy0 (lineMomentum R.unrelabel kin.q e H.loops) k1 k2 k3
      rwa [← hq] at h)
    rw [hsp] at h
    exact h
  have hYI : ∀ c0 c1 c2 : ℂ, realPre (th.charge f) * yInt (Q ^ 2) z ε c0 c1 c2 =
      yInt (Q ^ 2) z ε (realPre (th.charge f) * c0) (realPre (th.charge f) * c1) (realPre (th.charge f) * c2) := by
    intro c0 c1 c2; simp only [yInt]; ring
  rcases he1 with rfl | rfl
  · refine (disTwoBody_point kin R f hQ hz0 hz1 hq rfl hctc hcto hgp (by rw [hq]; exact hL0) hLp h00
      (s := ∑ j, R.unrelabel.loopCoeff e1 j * c j) rfl hse _ fun H hH y hy0 hy1 hk0 k1 k2 k3 =>
        hnumR H hH y hy0 hy1 hk0 k1 k2 k3).trans ?_
    rw [endpointRegAny_yInt (pow_pos hQ 2) hz0 hz1 h0 h1 _ _ _ (fun y _ => by
      dsimp only
      rw [show realPre (th.charge f) * (photonA sf z ε * (X0 / y + X1 + X2 * y) +
          photonB sf Q z ε * (Y0 / y + Y1 + Y2 * y)) =
        realPre (th.charge f) * (photonA sf z ε * X0 + photonB sf Q z ε * Y0) / y +
        realPre (th.charge f) * (photonA sf z ε * X1 + photonB sf Q z ε * Y1) +
        realPre (th.charge f) * (photonA sf z ε * X2 + photonB sf Q z ε * Y2) * y
        by ring]), ← hYI]
    simp only [realNorm]
    change FR.couplingFactor μ ε 2 * _ * _ = _
    ring
  · refine (disTwoBody_point kin R f hQ hz0 hz1 hq rfl hctc hcto hgp (by rw [hq]; exact hL0) hLp h00
      (s := ∑ j, R.unrelabel.loopCoeff e1 j * c j) rfl (by rw [hse']; omega)
      (fun y => realPre (th.charge f) *
        (photonA sf z ε * (X0 / (1 - y) + X1 + X2 * (1 - y)) +
          photonB sf Q z ε * (Y0 / (1 - y) + Y1 + Y2 * (1 - y))))
      fun H hH y hy0 hy1 hk0 k1 k2 k3 => ?_).trans ?_
    · have hg := lineMomentum_gluon D R.unrelabel kin.q H.loops hk0
      have g1 : (lineMomentum R.unrelabel kin.q e1 H.loops).plus = y * (1 - z) := k1
      have g2 : (lineMomentum R.unrelabel kin.q e1 H.loops).minus =
        Q ^ 2 * (1 - z) / z * (y * (1 - y)) / (2 * (y * (1 - z))) := k2
      have g3 : ‖(lineMomentum R.unrelabel kin.q e1 H.loops).perp‖ ^ 2 =
        Q ^ 2 * (1 - z) / z * (y * (1 - y)) := k3
      have hz' := hz0.ne'
      have h1z' : (1 - z) ≠ 0 := (sub_pos.2 hz1).ne'
      have hy' := hy0.ne'
      have h1y' : (1 - y) ≠ 0 := (sub_pos.2 hy1).ne'
      have h := hnumR H hH (1 - y) (by linarith) (by linarith) hk0
        (by
          rw [hg]
          generalize lineMomentum R.unrelabel kin.q e1 H.loops = l at g1 ⊢
          simp only [lcAdd, lcZsmul, hq, photonMom_eq, momentum, g1]; push_cast; ring)
        (by
          rw [hg]
          generalize lineMomentum R.unrelabel kin.q e1 H.loops = l at g2 ⊢
          simp only [lcAdd, lcZsmul, hq, photonMom_eq, momentum, g2]; push_cast; field_simp; ring)
        (by
          rw [hg]
          have : (lcAdd (lcAdd (momentum 1) (lcZsmul 1 kin.q))
              (lcZsmul (-1) (lineMomentum R.unrelabel kin.q e1 H.loops))).perp =
              -(lineMomentum R.unrelabel kin.q e1 H.loops).perp := by
            simp [lcAdd, lcZsmul, hq, photonMom_eq, momentum]
          rw [this, norm_neg, g3]; ring)
      rw [h]; push_cast; rfl
    rw [endpointRegAny_yInt_reflect (pow_pos hQ 2) hz0 hz1 h0 h1 _ _ _ (fun y _ => by
      dsimp only
      rw [show realPre (th.charge f) * (photonA sf z ε * (X0 / (1 - y) + X1 + X2 * (1 - y)) +
          photonB sf Q z ε * (Y0 / (1 - y) + Y1 + Y2 * (1 - y))) =
        realPre (th.charge f) * (photonA sf z ε * X0 + photonB sf Q z ε * Y0) /
          (1 - y) +
        realPre (th.charge f) * (photonA sf z ε * X1 + photonB sf Q z ε * Y1) +
        realPre (th.charge f) * (photonA sf z ε * X2 + photonB sf Q z ε * Y2) *
          (1 - y) by ring]), ← hYI]
    simp only [realNorm]
    change FR.couplingFactor μ ε 2 * _ * _ = _
    ring

/-- **[P4.h13.n5] The value of any labelling:** the plus part [G.37.E33] of `Γ.relabel σ` is that of [P4.h13.v3]. -/
theorem disOneLoop_plus_relabel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e e' : Fin 12} {tab : Fin 12 → ℤ × ℤ}
    (D : RealData f p hp sx sy e e' tab) {h1' h2' h3' h4' : Fin 12} (E : ChainData f p hp sx sy h1' h2' h3' h4')
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    let C := disOneLoop th radialDimReg ct (.quark f) ((realG f p hp sx sy).relabel σV σH) .F2 Q μ ε
    (C.delta = DR.endpointRegAny C.plus 1 ∧ C.reg = 0) ∧
    ∀ z : ℝ, 0 < z → z < 1 → ∀ X0 X1 X2 Y0 Y1 Y2 : ℂ,
    (∀ (R : MomentumRouting (realG f p hp sx sy)) (kin : Kin th.nf), kin.pdf = none →
      kin.q = photonMom 1 0 z Q → ∀ (H : HardSplit (realG f p hp sx sy)), H.dir = 0 → ∀ (y : ℝ), 0 < y → y < 1 →
      lineMomentum R kin.q (0 : Fin 12) H.loops = momentum 1 →
      RealKin z y Q (lcAdd (lineMomentum R kin.q e H.loops) (lcZsmul (-1) kin.q))
        (lineMomentum R kin.q e H.loops) (lcAdd (momentum 1) (lcZsmul 1 kin.q)) →
      quarkDISNumerator (Term.base kin R) H 0 (4 - 2 * ε) = realPre (kin.charge f) *
        ((photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 * (X0 / y + X1 + X2 * y) +
          (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).2 * (Y0 / y + Y1 + Y2 * y))) →
    C.plus z = realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * X0 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y0)
        (2 * z / (2 - 2 * ε) * X1 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y1)
        (2 * z / (2 - 2 * ε) * X2 + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y2) / z :=
  disOneLoop_plus_relabel_all .F2 th ct f D E σV σH μ hQ h0 h1

/-! ### The four graphs -/

/-- **[P4.h13.n6]** Data of `ladderG`. -/
theorem data_ladder (f : Fin nf) : RealData f ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] (by decide) true false 2 8
    ![(1, 0), (-1, 0), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] where
  route R := route_ladder R
  ins R t ht := insertions_ladder f R t ht
  cut := by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  s0 := rfl
  s1 := rfl
  dis := (isDIS_real f).1
  te' := rfl
  qe' R := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p4 := pr 4
    have p5 := pr 5
    have p6 := pr 6
    have p8 := pr 8
    have p9 := pr 9
    simp at p0 p1 p2 p4 p5 p6 p8 p9 v0 v1 v2 v3 v4
    omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n7]** Chain data of `ladderG`. -/
theorem chain_ladder (f : Fin nf) : ChainData f ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] (by decide) true false 6 2 4 9 where
  p8 := rfl
  p11 := rfl
  p4 := rfl
  cut8 := by decide
  off := by decide
  oc k hpdf R := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  acyc h := by
    fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
      List.finRange_succ, List.filter]
  fix := by decide
  sym σ h := by
    unfold pairColorFactor
    fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  word k R H hH d := by
    set t := Term.base k R
    have hins : ∀ h, t.ins h = 1 := fun _ => rfl
    have hres : ∀ h, t.res h = none := fun _ => rfl
    have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
      (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
      (lead_prop t hins hres hH 0 (ho := (6 : Fin 12)) rfl rfl)
      (lead_cut t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl rfl)
      (lead_prop t hins hres hH 0 (ho := (4 : Fin 12)) rfl rfl)
      (lead_target t hins H 0 (ho := (9 : Fin 12)) rfl)
      (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
      (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    refine ⟨_, [.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8],
      Lead.congr_word hL (by rfl), fun m hm => ?_⟩
    have e1 : ([.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (setLab m) =
        [.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] := by simp [setLab]
    have e2 : ([.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] := by simp [photonSub, hm]
    have e3 : ([.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] := by simp [photonSub]
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [flatMatD_nested H d _ _ _ _ hm, flatMatD_nested H d _ _ _ _ (by decide)]
    · rw [flatMatD_rung, flatMatD_rung]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8a.all]** The two parts of the value of every labelling of `ladderG`. -/
theorem parts_relabel_ladder_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (ladderG f) sf Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).reg = 0 := by
  obtain ⟨hd, hv⟩ := disOneLoop_plus_relabel_all sf th ct f (data_ladder f) (chain_ladder f) σV σH μ hQ h0 h1
  have hz : ∀ z ∈ Ioo (0 : ℝ) 1,
      (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).plus z =
        (disOneLoop th radialDimReg ct (.quark f) (ladderG f) sf Q μ ε).plus z := by
    rintro z ⟨hz0, hz1⟩
    rw [disOneLoop_ladder_all th ct f hQ hz0 hz1 h0 h1 sf]
    refine hv z hz0 hz1 (8 * (ε - 1) ^ 2 * (1 - z)) (0) (0) (0)
      (4 * (1 - ε) * Q ^ 2 / z) (-(4 * (1 - ε) * Q ^ 2 / z)) ?_
    intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_ladder R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p2 := pr 2
    have p3 := pr 3
    simp at p2 p3 v0 v1 v2 v3 v4
    have m6 := lineMomentum_shift R kin.q H.loops (h := (6 : Fin 12)) (e := (2 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (6 : Fin 12) j; simpa using this) (by omega)
    have m4 := lineMomentum_shift R kin.q H.loops (h := (4 : Fin 12)) (e := (2 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (4 : Fin 12) j; simpa using this) (by omega)
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_ladder f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 6).trans m6) (hpm 2)
      ((hpm 4).trans m4)]
    ring
  have hP := (isPoly_real_all th ct f μ hQ h0 h1 sf).1
  have hP' : IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) sf Q μ ε).plus := by
    obtain ⟨k0, k1, k2, hk⟩ := hP
    exact ⟨k0, k1, k2, fun z hz' => (hz z hz').trans (hk z hz')⟩
  exact ⟨hz, hP', hd.1, hd.2⟩

/-- **[P4.h13.n8a]** The two parts of the value of every labelling of `ladderG`. -/
theorem parts_relabel_ladder (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) .F2 Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) .F2 Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) .F2 Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) .F2 Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) .F2 Q μ ε).reg = 0 :=
  parts_relabel_ladder_all .F2 th ct f σV σH μ hQ h0 h1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8] Every labelling of `ladderG` has the value of `ladderG`**, `δ` part included. -/
theorem pair_relabel_ladder (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (disOneLoop th radialDimReg ct (.quark f) ((ladderG f).relabel σV σH) .F2 Q μ ε) φ =
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) φ := by
  obtain ⟨hz, hP', hd⟩ := parts_relabel_ladder th ct f σV σH μ hQ h0 h1
  have hP := (isPoly_real th ct f μ hQ h0 h1).1
  have d := disOneLoop_two_parts th ct f (data_ladder f).route (data_ladder f).ins (data_ladder f).cut
    (data_ladder f).dis (legs_real f (data_ladder f).s0 (data_ladder f).s1) μ hQ ε
  rw [(pair_of_isPoly h1 hneg hP' hd.1 hd.2).2.2 φ hφ, (pair_of_isPoly h1 hneg hP d.1 d.2).2.2 φ hφ]
  refine intervalIntegral.integral_congr_uIoo fun z hz' => ?_
  rw [uIoo_of_le zero_le_one] at hz'
  rw [hz z hz']

/-- **[P4.h13.n6]** Data of `outerLeftG`. -/
theorem data_outerLeft (f : Fin nf) : RealData f ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide) true false 2 8
    ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] where
  route R := route_outerLeft R
  ins R t ht := insertions_outerLeft f R t ht
  cut := by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  s0 := rfl
  s1 := rfl
  dis := (isDIS_real f).2.1
  te' := rfl
  qe' R := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p4 := pr 4
    have p5 := pr 5
    have p6 := pr 6
    have p8 := pr 8
    have p9 := pr 9
    simp at p0 p1 p2 p4 p5 p6 p8 p9 v0 v1 v2 v3 v4
    omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n7]** Chain data of `outerLeftG`. -/
theorem chain_outerLeft (f : Fin nf) : ChainData f ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide) true false 6 2 9 4 where
  p8 := rfl
  p11 := rfl
  p4 := rfl
  cut8 := by decide
  off := by decide
  oc k hpdf R := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  acyc h := by
    fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
      List.finRange_succ, List.filter]
  fix := by decide
  sym σ h := by
    unfold pairColorFactor
    fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  word k R H hH d := by
    set t := Term.base k R
    have hins : ∀ h, t.ins h = 1 := fun _ => rfl
    have hres : ∀ h, t.res h = none := fun _ => rfl
    have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
      (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
      (lead_prop t hins hres hH 0 (ho := (6 : Fin 12)) rfl rfl)
      (lead_cut t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl rfl)
      (lead_prop t hins hres hH 0 (ho := (9 : Fin 12)) rfl rfl)
      (lead_target t hins H 0 (ho := (4 : Fin 12)) rfl)
      (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
    refine ⟨_, [.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8],
      Lead.congr_word hL (by rfl), fun m hm => ?_⟩
    have e1 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (setLab m) =
        [.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] := by simp [setLab]
    have e2 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m] := by simp [photonSub, hm]
    have e3 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8] := by simp [photonSub]
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [flatMatD_crossed H d _ _ _ _ hm.symm, flatMatD_crossed H d _ _ _ _ (by decide)]
    · exact label_left H d _ _ _ _ _ _ m

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8a.all]** The two parts of the value of every labelling of `outerLeftG`. -/
theorem parts_relabel_outerLeft_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) sf Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).reg = 0 := by
  obtain ⟨hd, hv⟩ := disOneLoop_plus_relabel_all sf th ct f (data_outerLeft f) (chain_outerLeft f) σV σH μ hQ h0 h1
  have hz : ∀ z ∈ Ioo (0 : ℝ) 1,
      (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).plus z =
        (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) sf Q μ ε).plus z := by
    rintro z ⟨hz0, hz1⟩
    rw [disOneLoop_outerLeft_all th ct f hQ hz0 hz1 h0 h1 sf]
    refine hv z hz0 hz1 (8 * (ε - 1) * z / (z - 1)) (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) (0) (0)
      (0) (0) ?_
    have hz1C' : (z - 1 : ℂ) ≠ 0 := by
      rw [show (z - 1 : ℂ) = ((z - 1 : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (sub_neg.2 hz1).ne
    intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_outerLeft R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p1 := pr 1
    have p3 := pr 3
    have p5 := pr 5
    simp at p1 p3 p5 v0 v1 v2 v3 v4
    have m6 := lineMomentum_shift R kin.q H.loops (h := (6 : Fin 12)) (e := (2 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (6 : Fin 12) j; simpa using this) (by omega)
    have m9 := lineMomentum_shift R kin.q H.loops (h := (9 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (9 : Fin 12) j; simpa using this) (by omega)
    rw [hk0] at m9
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_outerLeft f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 6).trans m6) (hpm 2)
      ((hpm 9).trans m9)]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    congr 2
    · congr 1
      field_simp
      ring
    · ring
  have hP := (isPoly_real_all th ct f μ hQ h0 h1 sf).2.1
  have hP' : IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) sf Q μ ε).plus := by
    obtain ⟨k0, k1, k2, hk⟩ := hP
    exact ⟨k0, k1, k2, fun z hz' => (hz z hz').trans (hk z hz')⟩
  exact ⟨hz, hP', hd.1, hd.2⟩

/-- **[P4.h13.n8a]** The two parts of the value of every labelling of `outerLeftG`. -/
theorem parts_relabel_outerLeft (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) .F2 Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) .F2 Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) .F2 Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) .F2 Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) .F2 Q μ ε).reg = 0 :=
  parts_relabel_outerLeft_all .F2 th ct f σV σH μ hQ h0 h1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8] Every labelling of `outerLeftG` has the value of `outerLeftG`**, `δ` part included. -/
theorem pair_relabel_outerLeft (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (disOneLoop th radialDimReg ct (.quark f) ((outerLeftG f).relabel σV σH) .F2 Q μ ε) φ =
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) φ := by
  obtain ⟨hz, hP', hd⟩ := parts_relabel_outerLeft th ct f σV σH μ hQ h0 h1
  have hP := (isPoly_real th ct f μ hQ h0 h1).2.1
  have d := disOneLoop_two_parts th ct f (data_outerLeft f).route (data_outerLeft f).ins (data_outerLeft f).cut
    (data_outerLeft f).dis (legs_real f (data_outerLeft f).s0 (data_outerLeft f).s1) μ hQ ε
  rw [(pair_of_isPoly h1 hneg hP' hd.1 hd.2).2.2 φ hφ, (pair_of_isPoly h1 hneg hP d.1 d.2).2.2 φ hφ]
  refine intervalIntegral.integral_congr_uIoo fun z hz' => ?_
  rw [uIoo_of_le zero_le_one] at hz'
  rw [hz z hz']

/-- **[P4.h13.n6]** Data of `outerRightG`. -/
theorem data_outerRight (f : Fin nf) : RealData f ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide) false true 9 11
    ![(1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (0, -1), (-1, 1), (0, 1),
      (-1, 0), (1, -1)] where
  route R := route_outerRight R
  ins R t ht := insertions_outerRight f R t ht
  cut := by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  s0 := rfl
  s1 := rfl
  dis := (isDIS_real f).2.2.1
  te' := rfl
  qe' R := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p4 := pr 4
    have p5 := pr 5
    have p6 := pr 6
    have p8 := pr 8
    have p9 := pr 9
    simp at p0 p1 p2 p4 p5 p6 p8 p9 v0 v1 v2 v3 v4
    omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n7]** Chain data of `outerRightG`. -/
theorem chain_outerRight (f : Fin nf) : ChainData f ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide) false true 2 9 4 6 where
  p8 := rfl
  p11 := rfl
  p4 := rfl
  cut8 := by decide
  off := by decide
  oc k hpdf R := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  acyc h := by
    fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
      List.finRange_succ, List.filter]
  fix := by decide
  sym σ h := by
    unfold pairColorFactor
    fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  word k R H hH d := by
    set t := Term.base k R
    have hins : ∀ h, t.ins h = 1 := fun _ => rfl
    have hres : ∀ h, t.res h = none := fun _ => rfl
    have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
      (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
      (lead_prop t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl)
      (lead_cut t hins hres hH 0 (ho := (9 : Fin 12)) rfl rfl rfl)
      (lead_prop t hins hres hH 0 (ho := (4 : Fin 12)) rfl rfl)
      (lead_target t hins H 0 (ho := (6 : Fin 12)) rfl)
      (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    refine ⟨_, [.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12],
      Lead.congr_word hL (by rfl), fun m hm => ?_⟩
    have e1 : ([.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (setLab m) =
        [.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] := by simp [setLab]
    have e2 : ([.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.idx m, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1))] := by simp [photonSub, hm]
    have e3 : ([.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.idx 8, .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1))] := by simp [photonSub]
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [flatMatD_crossed H d _ _ _ _ hm, flatMatD_crossed H d _ _ _ _ (by decide)]
    · exact label_right H d _ _ _ _ _ _ m

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8a.all]** The two parts of the value of every labelling of `outerRightG`. -/
theorem parts_relabel_outerRight_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) sf Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).reg = 0 := by
  obtain ⟨hd, hv⟩ := disOneLoop_plus_relabel_all sf th ct f (data_outerRight f) (chain_outerRight f) σV σH μ hQ h0 h1
  have hz : ∀ z ∈ Ioo (0 : ℝ) 1,
      (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).plus z =
        (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) sf Q μ ε).plus z := by
    rintro z ⟨hz0, hz1⟩
    rw [disOneLoop_outerRight_all th ct f hQ hz0 hz1 h0 h1 sf]
    refine hv z hz0 hz1 (8 * (ε - 1) * z / (z - 1)) (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) (0) (0)
      (0) (0) ?_
    have hz1C' : (z - 1 : ℂ) ≠ 0 := by
      rw [show (z - 1 : ℂ) = ((z - 1 : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (sub_neg.2 hz1).ne
    intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_outerRight R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p5 := pr 5
    simp at p0 p5 v0 v1 v2 v3 v4
    have m2 := lineMomentum_shift R kin.q H.loops (h := (2 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (2 : Fin 12) j; simpa using this) (by omega)
    have m4 := lineMomentum_shift R kin.q H.loops (h := (4 : Fin 12)) (e := (9 : Fin 12)) (-1)
      (funext fun j => by have := hr.eq (4 : Fin 12) j; simpa using this) (by omega)
    rw [hk0] at m2
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_outerRight f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 2).trans m2) (hpm 9)
      ((hpm 4).trans m4)]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    congr 2
    · congr 1
      field_simp
      ring
    · ring
  have hP := (isPoly_real_all th ct f μ hQ h0 h1 sf).2.2.1
  have hP' : IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) sf Q μ ε).plus := by
    obtain ⟨k0, k1, k2, hk⟩ := hP
    exact ⟨k0, k1, k2, fun z hz' => (hz z hz').trans (hk z hz')⟩
  exact ⟨hz, hP', hd.1, hd.2⟩

/-- **[P4.h13.n8a]** The two parts of the value of every labelling of `outerRightG`. -/
theorem parts_relabel_outerRight (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) .F2 Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) .F2 Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) .F2 Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) .F2 Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) .F2 Q μ ε).reg = 0 :=
  parts_relabel_outerRight_all .F2 th ct f σV σH μ hQ h0 h1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8] Every labelling of `outerRightG` has the value of `outerRightG`**, `δ` part included. -/
theorem pair_relabel_outerRight (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (disOneLoop th radialDimReg ct (.quark f) ((outerRightG f).relabel σV σH) .F2 Q μ ε) φ =
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) φ := by
  obtain ⟨hz, hP', hd⟩ := parts_relabel_outerRight th ct f σV σH μ hQ h0 h1
  have hP := (isPoly_real th ct f μ hQ h0 h1).2.2.1
  have d := disOneLoop_two_parts th ct f (data_outerRight f).route (data_outerRight f).ins (data_outerRight f).cut
    (data_outerRight f).dis (legs_real f (data_outerRight f).s0 (data_outerRight f).s1) μ hQ ε
  rw [(pair_of_isPoly h1 hneg hP' hd.1 hd.2).2.2 φ hφ, (pair_of_isPoly h1 hneg hP d.1 d.2).2.2 φ hφ]
  refine intervalIntegral.integral_congr_uIoo fun z hz' => ?_
  rw [uIoo_of_le zero_le_one] at hz'
  rw [hz z hz']

/-- **[P4.h13.n6]** Data of `struckG`. -/
theorem data_struck (f : Fin nf) : RealData f ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] (by decide) true false 6 8
    ![(1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] where
  route R := route_struck R
  ins R t ht := insertions_struck f R t ht
  cut := by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  s0 := rfl
  s1 := rfl
  dis := (isDIS_real f).2.2.2
  te' := rfl
  qe' R := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p4 := pr 4
    have p5 := pr 5
    have p6 := pr 6
    have p8 := pr 8
    have p9 := pr 9
    simp at p0 p1 p2 p4 p5 p6 p8 p9 v0 v1 v2 v3 v4
    omega

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n7]** Chain data of `struckG`. -/
theorem chain_struck (f : Fin nf) : ChainData f ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] (by decide) true false 2 6 9 4 where
  p8 := rfl
  p11 := rfl
  p4 := rfl
  cut8 := by decide
  off := by decide
  oc k hpdf R := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  acyc h := by
    fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
      List.finRange_succ, List.filter]
  fix := by decide
  sym σ h := by
    unfold pairColorFactor
    fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  word k R H hH d := by
    set t := Term.base k R
    have hins : ∀ h, t.ins h = 1 := fun _ => rfl
    have hres : ∀ h, t.res h = none := fun _ => rfl
    have hL := lead_chain5 t H 0 (8 : Fin 12) (-1)
      (lead_target t hins H 0 (ho := (0 : Fin 12)) rfl)
      (lead_prop t hins hres hH 0 (ho := (2 : Fin 12)) rfl rfl)
      (lead_cut t hins hres hH 0 (ho := (6 : Fin 12)) rfl rfl rfl)
      (lead_prop t hins hres hH 0 (ho := (9 : Fin 12)) rfl rfl)
      (lead_target t hins H 0 (ho := (4 : Fin 12)) rfl)
      (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
      (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
          (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
      (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
    refine ⟨_, [.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12],
      Lead.congr_word hL (by rfl), fun m hm => ?_⟩
    have e1 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (setLab m) =
        [.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] := by simp [setLab]
    have e2 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx m, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1))] := by simp [photonSub, hm]
    have e3 : ([.idx 12, .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .idx 12] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) =
        [.vec (cvec (momentum 1)), .vec (cvec (t.propMom (9 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .idx 8, .vec (cvec (t.propMom (2 : Fin 12) H.loops)), .vec (cvec (momentum 1))] := by simp [photonSub]
    rw [e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [flatMatD_nested H d _ _ _ _ hm.symm, flatMatD_nested H d _ _ _ _ (by decide)]
    · exact label_struck H d _ _ _ _ 0 _ m

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8a.all]** The two parts of the value of every labelling of `struckG`. -/
theorem parts_relabel_struck_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (struckG f) sf Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).reg = 0 := by
  obtain ⟨hd, hv⟩ := disOneLoop_plus_relabel_all sf th ct f (data_struck f) (chain_struck f) σV σH μ hQ h0 h1
  have hz : ∀ z ∈ Ioo (0 : ℝ) 1,
      (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).plus z =
        (disOneLoop th radialDimReg ct (.quark f) (struckG f) sf Q μ ε).plus z := by
    rintro z ⟨hz0, hz1⟩
    rw [disOneLoop_struck_all th ct f hQ hz0 hz1 h0 h1 sf]
    refine hv z hz0 hz1 (0) (0) (-8 * (ε - 1) ^ 2 / (z - 1)) (0)
      (0) (0) ?_
    intro R kin hpdf hq H hH y hy0 hy1 hk0 hk
    have hr := route_struck R
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p5 := pr 5
    simp at p0 p1 p5 v0 v1 v2 v3 v4
    have m2 := lineMomentum_shift R kin.q H.loops (h := (2 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (2 : Fin 12) j; simpa using this) (by omega)
    have m9 := lineMomentum_shift R kin.q H.loops (h := (9 : Fin 12)) (e := (0 : Fin 12)) 1
      (funext fun j => by have := hr.eq (9 : Fin 12) j; simpa using this) (by omega)
    rw [hk0] at m2 m9
    have hpm : ∀ h : Fin 12, (Term.base kin R).propMom h H.loops = lineMomentum R kin.q h H.loops :=
      fun h => propMom_base kin R h H.loops
    rw [numerator_struck f kin hpdf R H hH ε hz0 hz1 hy0 hQ hk ((hpm 2).trans m2) (hpm 6)
      ((hpm 9).trans m9)]
    ring
  have hP := (isPoly_real_all th ct f μ hQ h0 h1 sf).2.2.2
  have hP' : IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) sf Q μ ε).plus := by
    obtain ⟨k0, k1, k2, hk⟩ := hP
    exact ⟨k0, k1, k2, fun z hz' => (hz z hz').trans (hk z hz')⟩
  exact ⟨hz, hP', hd.1, hd.2⟩

/-- **[P4.h13.n8a]** The two parts of the value of every labelling of `struckG`. -/
theorem parts_relabel_struck (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∀ z ∈ Ioo (0 : ℝ) 1, (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) .F2 Q μ ε).plus z =
      (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε).plus z) ∧
    IsPoly ε (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) .F2 Q μ ε).plus ∧
    (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) .F2 Q μ ε).delta =
      DR.endpointRegAny (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) .F2 Q μ ε).plus 1 ∧
    (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) .F2 Q μ ε).reg = 0 :=
  parts_relabel_struck_all .F2 th ct f σV σH μ hQ h0 h1

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.n8] Every labelling of `struckG` has the value of `struckG`**, `δ` part included. -/
theorem pair_relabel_struck (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (disOneLoop th radialDimReg ct (.quark f) ((struckG f).relabel σV σH) .F2 Q μ ε) φ =
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) φ := by
  obtain ⟨hz, hP', hd⟩ := parts_relabel_struck th ct f σV σH μ hQ h0 h1
  have hP := (isPoly_real th ct f μ hQ h0 h1).2.2.2
  have d := disOneLoop_two_parts th ct f (data_struck f).route (data_struck f).ins (data_struck f).cut
    (data_struck f).dis (legs_real f (data_struck f).s0 (data_struck f).s1) μ hQ ε
  rw [(pair_of_isPoly h1 hneg hP' hd.1 hd.2).2.2 φ hφ, (pair_of_isPoly h1 hneg hP d.1 d.2).2.2 φ hφ]
  refine intervalIntegral.integral_congr_uIoo fun z hz' => ?_
  rw [uIoo_of_le zero_le_one] at hz'
  rw [hz z hz']

end DISFact.HardKernelReal
