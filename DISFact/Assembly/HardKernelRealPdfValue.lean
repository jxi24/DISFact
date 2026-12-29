import DISFact.Assembly.HardKernelRealPdfRoute

/-!
# [P4.h13.reg.c.v] The value of the one-gluon PDF graphs, from the transport of the pre-integrand

The pre-integrand at the line momenta of a routing [P4.h13.reg.c.v.d5], and the value of the graph as the continued limit of
the common integral [P4.h13.reg.c.u.d6], if the pre-integrand transports along the relabelling.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs

variable {nf : ℕ} {f : Fin nf} {b : Bool}

/-- **[P4.h13.reg.c.v.d7]** Left end of the uncut quark line. -/
def ql (b : Bool) : Fin 12 := bif b then 10 else 4

/-- **[P4.h13.reg.c.v.v0]** Momentum of a line of a base term. -/
theorem propMom_base_eq {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base k R).propMom h L = lineMomentum R k.q h L := by simp [Term.propMom, Term.base, MomSub.id_apply]

namespace WRoute

variable {R : MomentumRouting (wG f b)} {w s : Fin (wG f b).g.loops} {a e : ℤ}

/-- **[P4.h13.reg.c.v.v1]** The target legs, the gluon and the uncut quark line. -/
theorem lines (h : WRoute R w s a e) (q : LC) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m : ℝ) :
    lineMomentum R q (0 : Fin 12) (wMom w a e X P v ρ m) = ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩ ∧
      lineMomentum R q (1 : Fin 12) (wMom w a e X P v ρ m) = lcNeg ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩ ∧
      lineMomentum R q (gl b) (wMom w a e X P v ρ m) = ⟨P.1 - X, pdfGluonMinus X P v ρ, P.2 - v⟩ ∧
      lineMomentum R q (ql b) (wMom w a e X P v ρ m) = ⟨X, m, v⟩ := by
  have key : ∀ (x : Fin 12) (α β : ℤ), wα x = α → wβ b x = β → lineMomentum R q x (wMom w a e X P v ρ m) =
      ⟨α * P.1 + β * (P.1 - X), α * (m + pdfGluonMinus X P v ρ) + β * pdfGluonMinus X P v ρ,
        (α : ℝ) • P.2 + (β : ℝ) • (P.2 - v)⟩ := by
    rintro x _ _ rfl rfl
    exact h.lineMom q X P v ρ m x
  refine ⟨(key 0 1 0 rfl (by cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_),
    (key 1 (-1) 0 rfl (by cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_),
    (key (gl b) 0 1 (by cases b <;> rfl) (by cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_),
    (key (ql b) 1 (-1) (by cases b <;> rfl) (by cases b <;> rfl)).trans (lc_ext' ?_ ?_ ?_)⟩ <;>
    simp [lcNeg]

/-- **[P4.h13.reg.c.v.v2]** The propagator of the uncut quark line. -/
theorem propFac_ql (h : WRoute R w s a e) (K : Kin nf) {c : Fin (wG f b).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * e) * c w) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m η : ℝ) :
    propFac (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η (ql b) =
      Chain.sideConj b I / Model.SM.feynmanDenom b
        ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) η := by
  have hs : (wG f b).side ((wG f b).g.vtx (ql b)) = b := by cases b <;> rfl
  have hl : GE.ltCoeff (Term.base K R) c (ql b) ^ 2 = 1 := by
    rw [h.ltCoeff K hcs, show wβ b (ql b) = -1 by cases b <;> rfl]
    rcases hc with z | z <;> rw [z] <;> norm_num
  have hq : sqD (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ (ql b) =
      ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) := by
    unfold sqD
    dsimp only
    rw [propMom_base_eq, (h.lines K.q X P v ρ m).2.2.2, hl]
    unfold ladVirt LC.dot
    simp only [real_inner_self_eq_norm_sq, Prod.mk.eta]
    push_cast
    ring
  unfold propFac
  rw [hs, hq]

/-- **[P4.h13.reg.c.v.v3] The pre-integrand** at the momenta of the routing. -/
theorem pre (h : WRoute R w s a e) (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (.quark f, ξ))
    {c : Fin (wG f b).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1)
    (hcs : c s = -(a * e) * c w) (X : ℝ) (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ m η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * Model.SM.eikonalProp (!b) (P.1 - X) η *
        (-(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj b I / Model.SM.feynmanDenom b
          ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) η) *
            (4 / 3 * K.T.treeQuarkDensity f ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩)) := by
  obtain ⟨l0, l1, l2, l3⟩ := h.lines K.q X P v ρ m
  have pf := h.propFac_ql K hc hcs X P v ρ m η
  have g2 : ((Term.base K R).propMom (gl b) (wMom w a e X P v ρ m)).plus = P.1 - X :=
    congrArg LC.plus ((propMom_base_eq K R _ _).trans l2)
  have g3 : ((Term.base K R).propMom (ql b) (wMom w a e X P v ρ m)).plus = X :=
    congrArg LC.plus ((propMom_base_eq K R _ _).trans l3)
  have fin : ∀ (E : Bool) (u y : Fin 12), E = !b → u = gl b → y = ql b →
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp E ((Term.base K R).factorTerm.propMom u (wMom w a e X P v ρ m)).plus η *
        (wilsonFac (Term.base K R).factorTerm ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η y *
          (4 / 3 * K.T.treeQuarkDensity f ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩)) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * Model.SM.eikonalProp (!b) (P.1 - X) η *
        (-(4 * Real.pi : ℂ) ^ 2 * (2 * X) * (Chain.sideConj b I / Model.SM.feynmanDenom b
          ((ladVirt X P.1 (m + pdfGluonMinus X P v ρ) P.2 v ρ : ℝ) : ℂ) η) *
            (4 / 3 * K.T.treeQuarkDensity f ⟨P.1, m + pdfGluonMinus X P v ρ, P.2⟩)) := by
    rintro _ _ _ rfl rfl rfl
    rw [Term.factorTerm_base]
    unfold wilsonFac
    dsimp only
    rw [g2, g3, pf]
  cases b
  · exact (preIntegrandD_wilsonRight (Term.base K R) hK rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
      ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ rfl η d ((propMom_base_eq K R _ _).trans l0)
      ((propMom_base_eq K R _ _).trans l1)).trans (fin true 8 4 rfl rfl rfl)
  · exact (preIntegrandD_wilsonLeft (Term.base K R) hK rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
      ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ rfl η d ((propMom_base_eq K R _ _).trans l0)
      ((propMom_base_eq K R _ _).trans l1)).trans (fin false 11 10 rfl rfl rfl)

end WRoute

/-- **[P4.h13.reg.c.v.d8]** The integrand of the graph at the target leg `P = (p⁺, p_T)` and the Wilson
transverse momentum `v`; the Wilson `k⁻` is integrated. -/
noncomputable def wInt (K : Kin nf) (X : ℝ) (R : MomentumRouting (wG f b))
    (w : Fin (wG f b).g.loops) (a e : ℤ) (c : Fin (wG f b).g.loops → ℤ) (η : ℝ) (ε : ℂ)
    (P : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * (wG f b).g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
    (LF.cutFactor (P.1 - X) : ℂ) *
    ∫ m : ℝ, preIntegrandD (Term.base K R) ⟨c, wMom w a e X P v ρ m, -ρ ^ 2, true⟩ η (4 - 2 * ε)
/-- **[P4.h13.reg.c.v.v5]** The integrand is the common integrand [P4.h13.reg.c.u.d2]. -/
theorem wInt_eq (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (.quark f, ξ)) (X : ℝ) {R : MomentumRouting (wG f b)}
    {w s : Fin (wG f b).g.loops} {a e : ℤ} (h : WRoute R w s a e) {c : Fin (wG f b).g.loops → ℤ}
    (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * e) * c w) (η : ℝ) (ε : ℂ) (P : LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    wInt K X R w a e c η ε P v ρ = ∫ m : ℝ, wilKer b X η η (fun p y => densW K.T f p y * wilConst b ε) P.1
      (m + pdfGluonMinus X (P.1, P.2) v ρ) P.2 v ρ := by
  unfold wInt
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [h.pre K hK hc hcs, wG_loops]
  unfold wilKer wilConst loopNorm densW
  dsimp only
  rw [show 4 * 2 = 8 from rfl]
  ring

/-- **[P4.h13.reg.c.v.v6]** A weight times a constant is a weight. -/
theorem ladderAmp_mul_const {σ₀ X P : ℝ} {B : ℝ → LF.Momentum → ℂ} (hB : LadderAmp σ₀ X P B) (c : ℂ) :
    LadderAmp σ₀ X P fun p y => B p y * c := by
  have h := LadderAmp.sum (Finset.univ : Finset Unit) (X := X) (P := P) hB.three_lt (fun _ => c) (B := fun _ => B) fun _ _ => hB
  simpa using h

/-- **[P4.h13.reg.c.v.v7] The outer integral**, for `Re ε < 0`: Lemma E and Fubini. -/
theorem integral_wInt (K : Kin nf) {ξ : ℝ} (hK : K.pdf = some (.quark f, ξ)) (hT : K.T.CollinearScaling) {X : ℝ} (hX : 0 < X)
    {R : MomentumRouting (wG f b)} {w s : Fin (wG f b).g.loops} {a e : ℤ} (h : WRoute R w s a e)
    {c : Fin (wG f b).g.loops → ℤ} (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * e) * c w) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    ∫ P : LF.Momentum, radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => wInt K X R w a e c η ε P v ρ) =
      wilConst b ε * ∫ z : ℝ × LF.Momentum, wilPhi b X η η ε (densW K.T f) z.1 z.2 := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hB := ladderAmp_mul_const (ladderAmp_densW hT f hX).1 (wilConst b ε)
  have hae : ∀ᵐ P : LF.Momentum, P.1 ≠ K.T.Pplus :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))))).ae (compl_mem_ae_iff.2 (measure_singleton _))
  have h1 : ∀ᵐ P : LF.Momentum, radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => wInt K X R w a e c η ε P v ρ) =
      ∫ m : ℝ, wilPhi b X η η ε (fun p y => densW K.T f p y * wilConst b ε) P.1 (m, P.2) := by
    filter_upwards [hae] with P hP
    rw [show (fun v ρ => wInt K X R w a e c η ε P v ρ) = _ from funext fun v => funext fun ρ => wInt_eq K hK X h hc hcs η ε P v ρ]
    exact splitDR_integral_wilKer hX hη hB hε0 hε1 hP P.2
  rw [integral_congr_ae h1]
  refine (wilPhi_fubini (integrable_wilPhi hX hη hη1 hB hε hε1)).1.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold wilPhi
  ring

variable {σV : Equiv.Perm (Fin (wG f b).g.nV)} {σH : Equiv.Perm (Fin (wG f b).g.nH)}

/-- **[P4.h13.reg.c.v.h12]** The cut line that is no Wilson line: the gluon. -/
theorem wil_cutReps : cutReps (Γ := wG f b) = [gl b] := by
  have h : ∀ y : Fin 12, (Canon.isCut (wG f b) y && (wG f b).side ((wG f b).g.vtx y) && (wG f b).g.field y != .eikonal) =
      decide (y = gl b) := by
    intro y
    cases b <;> fin_cases y <;> rfl
  change ((List.finRange 12).filter fun y : Fin 12 => _) = _
  rw [List.filter_congr fun y _ => h y]
  cases b <;> decide

/-- **[P4.h13.reg.c.v.v4]** The hard loop's value [GE.E29n] on a labelling. -/
theorem wil_hardValueOne (D : DimReg) (K : Kin nf) {ξ : ℝ}
    (hK : K.pdf = some (.quark f, ξ))
    (R' : MomentumRouting ((wG f b).relabel σV σH))
    (htr : ∀ H : HardSplit ((wG f b).relabel σV σH), H.extra = true → ∀ (η : ℝ) (d : ℂ),
      preIntegrandD (Term.base K R') H η d = preIntegrandD (Term.base K R'.unrelabel) H.unrelabel η d) {w s : Fin (wG f b).g.loops}
    {a e : ℤ} (h : WRoute R'.unrelabel w s a e) {c : Fin (wG f b).g.loops → ℤ}
    (hc : c w = 1 ∨ c w = -1) (hcs : c s = -(a * e) * c w)
    (bf : {i : Fin (wG f b).g.loops // i ≠ w} → LF.Momentum) (η : ℝ) (ε : ℂ) :
    hardValueOne D (Term.base K R') w c bf η ε =
      D.integral (FR.transverseDim ε) 2 fun v ρ =>
        wInt K (ξ * K.T.Pplus) R'.unrelabel w a e c η ε ((a : ℝ) • bf ⟨s, h.ne.symm⟩) v ρ := by
  have haa : (a : ℝ) * a = 1 := by rcases h.ha with z | z <;> rw [z] <;> norm_num
  have hcc : c w * c w = 1 := by rcases hc with z | z <;> rw [z] <;> norm_num
  have hpin : pinPlus (Term.base K R') w = some (ξ * K.T.Pplus) :=
    (congrFun (pinPlus_unrelabel K R') w).trans (h.pin K hK).1
  unfold hardValueOne
  rw [hpin]
  dsimp only
  refine congrArg _ (funext fun v => funext fun ρ => ?_)
  set X := ξ * K.T.Pplus
  set p := bf ⟨s, h.ne.symm⟩
  have hl : (GE.ltCoeff (Term.base K R') c (σH (gl b))).re ^ 2 = 1 := by
    have h1 : GE.ltCoeff (Term.base K R') c (σH (gl b)) = ((-(c w) * 1 : ℤ) : ℂ) := by
      have h2 := h.ltCoeff K hcs (gl b)
      rw [show wβ b (gl b) = 1 by cases b <;> rfl] at h2
      exact h2
    rw [h1, Complex.intCast_re]
    rcases hc with z | z <;> rw [z] <;> norm_num
  have hw : withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v w = (X, v) := dite_eq_left rfl
  have hs : withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v s =
      (p.1 + ((-(a * e) : ℤ) : ℝ) * X, p.2 + ((-(a * e) : ℤ) : ℝ) • v) := by
    refine (dite_eq_right h.ne.symm).trans ?_
    rw [show c w * c s = -(a * e) by rw [hcs]; linear_combination -(a * e) * hcc]
    rfl
  refine (termEvalDAt_pinned (Γ := (wG f b).relabel σV σH) K R' h.ne h.all
    (cutReps_relabel_singleton (σV := σV) (σH := σH) wil_cutReps) h.ha h.gs h.gw (h.q (gl b))
    ((eikCoord_unrelabel R' s).trans h.es) ((eikCoord_unrelabel R' w).trans h.ew) c hl ρ _ η ε).trans ?_
  have hplus : ((e - 1 : ℤ) : ℝ) * X + a * (p.1 + ((-(a * e) : ℤ) : ℝ) * X) = a * p.1 - X := by
    push_cast
    linear_combination -(e * X) * haa
  have hperp : ((e - 1 : ℤ) : ℝ) • v + (a : ℝ) • (p.2 + ((-(a * e) : ℤ) : ℝ) • v) =
      (a : ℝ) • p.2 - v := by
    push_cast
    rw [smul_add, smul_smul, show (a : ℝ) * -(a * e) = -e by linear_combination -e * haa]
    module
  have hL : ∀ m : ℝ, pinnedMom (Γ := (wG f b).relabel σV σH) w s a (e - 1) ρ
      (withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v) m =
        wMom (f := f) (b := b) w a e X ((a : ℝ) • p) v ρ m := by
    intro m
    have e1 : pinnedMom (Γ := (wG f b).relabel σV σH) w s a (e - 1) ρ
        (withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v) m w =
          ⟨(withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v w).1, m,
            (withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v w).2⟩ := ite_eq_left rfl
    have e2 := show pinnedMom (Γ := (wG f b).relabel σV σH) w s a (e - 1) ρ
        (withHardDir (Γ := (wG f b).relabel σV σH) w c bf X v) m s = _ from ite_eq_right h.ne.symm
    have g1 : wMom (f := f) (b := b) w a e X ((a : ℝ) • p) v ρ m w = ⟨X, m, v⟩ := ite_eq_left rfl
    have g2 := show wMom (f := f) (b := b) w a e X ((a : ℝ) • p) v ρ m s = _ from
      ite_eq_right h.ne.symm
    funext i
    rcases h.all i with hi | hi
    · rw [hi]
      exact e1.trans ((congrArg (fun z : LF.Momentum => (⟨z.1, m, z.2⟩ : LC)) hw).trans g1.symm)
    · rw [hi]
      refine e2.trans (Eq.trans ?_ g2.symm)
      rw [hw, hs]
      dsimp only
      rw [hplus, hperp]
      refine lc_ext' ?_ ?_ ?_ <;> dsimp only
      · change p.1 + _ = a * (a * p.1 - e * X)
        push_cast
        linear_combination -p.1 * haa
      · unfold pdfGluonMinus
        push_cast
        rfl
      · change p.2 + _ = (a : ℝ) • ((a : ℝ) • p.2 - (e : ℝ) • v)
        rw [smul_sub, smul_smul, haa, smul_smul]
        push_cast
        module
  unfold wInt
  rw [hw, hs]
  dsimp only
  rw [hplus]
  refine congrArg _ (congrArg _ (funext fun m => ?_))
  refine (htr _ rfl η _).trans ?_
  exact congrArg (fun L : FullLoop (wG f b) => preIntegrandD (Term.base K R'.unrelabel)
    ⟨c, L, -ρ ^ 2, true⟩ η (4 - 2 * ε)) (hL m)
/-- **[P4.h13.reg.c.v.h13]** The two graphs are PDF graphs of the quark. -/
theorem wG_isPDF : (wG f b).IsPDF (.quark f) := by
  cases b
  · exact chainWilsonMirror_isPDF f
  · exact chainWilsonReal_isPDF f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.v.v8] The value of the PDF graph on a labelling**, if the pre-integrand transports. -/
theorem pdfGraphValue_wil_of_transport {th : QCDTheory} {f : Fin th.nf} {b : Bool} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (σV : Equiv.Perm (Fin (wG f b).g.nV)) (σH : Equiv.Perm (Fin (wG f b).g.nH)) {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ)
    (htr : ∀ (K : Kin th.nf), K.pdf = some (.quark f, ξ) → ∀ (R' : MomentumRouting ((wG f b).relabel σV σH))
      (H : HardSplit ((wG f b).relabel σV σH)), H.extra = true → ∀ (η : ℝ) (d : ℂ),
        preIntegrandD (Term.base K R') H η d = preIntegrandD (Term.base K R'.unrelabel) H.unrelabel η d)
    {ε : ℂ} (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (.quark f) ((wG f b).relabel σV σH) ξ μ ε =
      FR.couplingFactor μ ε 2 * limCont (wilU b (ξ * T.Pplus) (densW T f) (wilConst b)) ε := by
  have hP : (wG f b).IsPDF (.quark f) := wG_isPDF
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  have hw0 : Canon.cutWilson (wG f b) (wl b) = true := by cases b <;> rfl
  obtain ⟨R', hR, ⟨w, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (wl b))
    ((Canon.cutWilson_relabel ..).trans hw0)
    ((side_vtx_relabel (Γ := wG f b) (σV := σV) (σH := σH) (wl b)).trans (by cases b <;> rfl))
  have hj' : R'.unrelabel.coord w = wl b := (congrArg σH.symm hj).trans (σH.symm_apply_apply _)
  obtain ⟨s, a, e, h⟩ := exists_wRoute hj' fun x => hq (σH x)
  obtain ⟨c, hS, hc, hcs⟩ := h.hardShape
  set K := pdfKin th ct T (.quark f) ξ μ with hKd
  have hK : K.pdf = some (.quark f, ξ) := rfl
  have hX : 0 < ξ * T.Pplus := mul_pos hξ T.Pplus_pos
  have hB := ladderAmp_densW hT f hX
  refine (pdfGraphValue_of_one radialDimReg ct T (.quark f) hPR hR ((hardShape_unrelabel R').trans hS)
    (fun k => (onShellInsertion_unrelabel k R').trans (h.onShell k)) ξ μ ε).trans ?_
  rw [ctCoeff_relabel (wG f b) σV σH (Term.base K R') (Term.base K R'.unrelabel) rfl, couplingFactor_relabel]
  have c1 : ctCoeff (Term.base K R'.unrelabel) ε = 1 := by
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  have c2 : FR.couplingFactor μ ε ((wG f b).g.gPower - 2 * ctOrderSum (Γ := wG f b)) = FR.couplingFactor μ ε 2 := rfl
  rw [c1, c2, one_mul]
  refine congrArg _ ((limCont_wil b 1 hX hB.1 hB.2 (w₀ := 1) (C := wilConst b) (fun ε' hre hε' η hη hη1 => ?_) hε).trans
    (one_mul _))
  rw [one_mul, one_mul]
  refine (integral_pinned_loop (Γ := (wG f b).relabel σV σH) (Term.base K R') h.ne h.all
    ((congrFun (pinPlus_unrelabel K R') s).trans (h.pin K hK).2) _
    (fun p => radialDimReg.integral (FR.transverseDim ε') 2 fun v ρ =>
      wInt K (ξ * K.T.Pplus) R'.unrelabel w a e c η ε' ((a : ℝ) • p) v ρ)
    fun bf => wil_hardValueOne radialDimReg K hK R' (htr K hK R') h hc hcs bf η ε').trans ?_
  exact (integral_sign_smul h.ha fun P => radialDimReg.integral (FR.transverseDim ε') 2 fun v ρ =>
    wInt K (ξ * K.T.Pplus) R'.unrelabel w a e c η ε' P v ρ).trans
      (integral_wInt K hK hT hX h hc hcs hη hη1 hre hε')

end DISFact.RegionReal
