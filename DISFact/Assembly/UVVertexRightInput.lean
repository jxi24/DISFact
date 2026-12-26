import DISFact.Assembly.UVVertexRightConj
import DISFact.Assembly.UVVertexAntiLeft

/-!
# [R.15a.3.p2.v185] on the Right vertex graphs (B62 V9.5, step r5)

The input of the UV value on `vertexRightQ a f` at `ξ = 1`, both flows: the UV coefficients of the four terms are the conjugates of those of
the mirror at the reflected loop momenta; for the antiquark flow the mirror is passed on to `vertexLeft f` by [R.15a.3.p2.v142c]. The loop
input is that of the Left [R.15a.3.p2.v260] with the target `γ⁰ T† γ⁰` (and `C T C` of it), the Born-level identities are [R.15a.3.p2.v165a]
and [R.15a.3.p2.v153a].
-/

namespace DISFact

open Chain DISFact.GE CtGraphs MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v261]** The partner `m` on `vertexLeft f` of a term `M` on `vertexLeftQ a f`: [R.15a.3.p2.v250] for the four terms, and the
same outer plus momenta. -/
structure LeftPartner {a : Bool} {f : Fin th.nf} (M : Term (vertexLeftQ a f)) (m : Term (vertexLeft f)) (o u : Fin (12 / 2 + 1 - 5)) : Prop where
  s : LeftSame M m u
  s0 : LeftSame (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} M) (vertexLeftT0 f m) u
  s1 : LeftSame (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} M) (vertexLeftT1 f m) u
  s01 : LeftSame (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} M))
    (vertexLeftT01 f m) u
  e : ∀ ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum,
    exactFun (coefL M 7 o) (M.route.qCoeff (7 : Fin 12)) M.kin.q (ℓ o) = exactPlus m (7 : Fin 12) o ℓ
  e0 : hardP (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} M) o = hardP (a := false) (f := f) (vertexLeftT0 f m) o
  e1 : hardP (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} M) o = hardP (a := false) (f := f) (vertexLeftT1 f m) o
  e01 : hardP (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} (pairRegionTerm (.quark (2 : Fin 12) (1 : Fin 12)) {0, 3} M)) o =
    hardP (a := false) (f := f) (vertexLeftT01 f m) o

/-- **[R.15a.3.p2.v261a]** On `vertexLeft f` a term is its own partner. -/
theorem leftPartner_self (f : Fin th.nf) (m : Term (vertexLeft f)) (o u : Fin (12 / 2 + 1 - 5)) :
    LeftPartner (a := false) (f := f) m m o u where
  s := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => h⟩
  s0 := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => h⟩
  s1 := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => h⟩
  s01 := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => h⟩
  e _ := rfl
  e0 := rfl
  e1 := rfl
  e01 := rfl

/-- **[R.15a.3.p2.v261b]** On `vertexLeftQ true f` the partner is the mirror [R.15a.3.p2.v142c]. -/
theorem leftPartner_anti (f : Fin th.nf) (M : Term (vertexLeftQ true f)) (H : LeftBare M) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexLeftQFrame true f) M.route 1 o u) : LeftPartner M (antiMirror f M) o u := by
  obtain ⟨h, h0, h1, h01⟩ := antiVertexLeft_same f M H hC
  exact ⟨h, h0, h1, h01, fun _ => rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v262]** The outer and inner points of V9.2 for `b` and for its region terms. -/
structure LeftPoint {f : Fin th.nf} (m : Term (vertexLeft f)) (o u : Fin (vertexLeft f).g.loops) (ℓ : LoopMomenta (vertexLeft f)) : Prop where
  o0 : VertexLeftOuter f m o u (ℓ o).1
  i0 : VertexLeftInner f m o u (ℓ o).1 (ℓ u).1
  o1 : VertexLeftOuter f (vertexLeftT1 f m) o u (ℓ o).1
  i1 : VertexLeftInner f (vertexLeftT1 f m) o u (ℓ o).1 (ℓ u).1

section Coeff

variable {a : Bool} {f : Fin th.nf} {b : Term (vertexRightQ a f)} (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
  (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) {m : Term (vertexLeft f)} (S : LeftPartner (rightMirror a f b) m o u)
  (h : LeftBare (a := false) (f := f) m) (R : LeftRouted m o u) {ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum} (p : LeftPoint m o u (negLF ℓ))
include H hC S h R p

/-- **[R.15a.3.p2.v263]** `A₀(b)` on the Right graphs. -/
theorem rightCoeff_exact : uvLogCoeff (uvBarInput b u ℓ 0) = conj (uvLogCoeff (uvBarInput (Γ := vertexLeft f) m u (negLF ℓ) 0)) :=
  rightCoeff_of_point S.s (vertexLeft_inputLimits_exact f m h R (negLF ℓ) p.o0 p.i0)
    (vertexLeft_frameLimit_exact f m h R (negLF ℓ) p.o0 p.i0)
    fun v η hl => vertexRight_point_exact a f b H hC ℓ v η (by rw [S.e]; exact hl)

/-- **[R.15a.3.p2.v263a]** `A₀(T_{0} b)` on the Right graphs. -/
theorem rightCoeff_T0 : uvLogCoeff (uvBarInput (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0} b) u ℓ 0) =
    conj (uvLogCoeff (uvBarInput (Γ := vertexLeft f) (vertexLeftT0 f m) u (negLF ℓ) 0)) :=
  rightCoeff_of_point S.s0 (vertexLeft_inputLimits_regions f m h R (negLF ℓ) p.o1 p.i1).1
    (vertexLeft_frameLimit_T0 f m h R (negLF ℓ) p.o1 p.i1)
    fun v η hl => vertexRight_point_T0 a f b H hC ℓ v η (by rw [S.e0]; exact hl)

/-- **[R.15a.3.p2.v263b]** `A₀(T_{0,3} b)` on the Right graphs. -/
theorem rightCoeff_T1 : uvLogCoeff (uvBarInput (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b) u ℓ 0) =
    conj (uvLogCoeff (uvBarInput (Γ := vertexLeft f) (vertexLeftT1 f m) u (negLF ℓ) 0)) :=
  rightCoeff_of_point S.s1 (vertexLeft_inputLimits_regions f m h R (negLF ℓ) p.o1 p.i1).2.1
    (vertexLeft_frameLimit_T1 f m h R (negLF ℓ) p.o1 p.i1)
    fun v η hl => vertexRight_point_T1 a f b H hC ℓ v η (by rw [S.e1]; exact hl)

/-- **[R.15a.3.p2.v263c]** `A₀(T_{0} T_{0,3} b)` on the Right graphs. -/
theorem rightCoeff_T01 : uvLogCoeff (uvBarInput (pairRegionTerm (.quark (0 : Fin 12) (1 : Fin 12)) {0}
      (pairRegionTerm (.quark (0 : Fin 12) (3 : Fin 12)) {0, 3} b)) u ℓ 0) =
    conj (uvLogCoeff (uvBarInput (Γ := vertexLeft f) (vertexLeftT01 f m) u (negLF ℓ) 0)) :=
  rightCoeff_of_point S.s01 (vertexLeft_inputLimits_regions f m h R (negLF ℓ) p.o1 p.i1).2.2
    (vertexLeft_frameLimit_T01 f m h R (negLF ℓ) p.o1 p.i1)
    fun v η hl => vertexRight_point_T01 a f b H hC ℓ v η (by rw [S.e01]; exact hl)

/-- **[R.15a.3.p2.v263d]** `A₀` of the four terms on the Right graphs. -/
theorem rightCoeff (j : Fin 4) :
    uvLogCoeff (uvBarInput (vtxTerms (Γ := vertexRightQ a f) {0} {0, 3} (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12)) b j) u ℓ 0) =
      conj (uvLogCoeff (uvBarInput (vtxTerms (Γ := vertexLeft f) {0} {0, 3} (.quark 0 1) (.quark 2 1) m j) u (negLF ℓ) 0)) :=
  match j with
  | 0 => rightCoeff_exact H hC S h R p
  | 1 => rightCoeff_T0 H hC S h R p
  | 2 => rightCoeff_T1 H hC S h R p
  | 3 => rightCoeff_T01 H hC S h R p

end Coeff

/-! ### Almost every point -/

/-- **[R.15a.3.p2.v264]** Almost every property is reflected in the outer and inner variables. -/
theorem ae_reflect {ι : Type*} [Fintype ι] {p : (ι → LF.Momentum) → ℝ → Prop} (h : ∀ᵐ z, ∀ᵐ l, p z l) : ∀ᵐ z, ∀ᵐ l, p (-z) (-l) := by
  haveI := isNegInvariant_outer (ι := ι)
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure (ι → LF.Momentum))).quasiMeasurePreserving.ae h] with z hz
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hz

/-- **[R.15a.3.p2.v264a]** `withHard` at zero transverse momentum, plain index type. -/
def hardPt (u : Fin (12 / 2 + 1 - 5)) (z : {k // k ≠ u} → LF.Momentum) (l : ℝ) : Fin (12 / 2 + 1 - 5) → LF.Momentum :=
  fun k => if h : k = u then (l, 0) else z ⟨k, h⟩

/-- **[R.15a.3.p2.v264a]** Its reflection. -/
theorem negLF_hardPt (u : Fin (12 / 2 + 1 - 5)) (z : {k // k ≠ u} → LF.Momentum) (l : ℝ) :
    negLF (hardPt u z l) = hardPt u (-z) (-l) := by
  funext k
  by_cases h : k = u
  · simp [negLF, hardPt, h]
  · simp [negLF, hardPt, h]

/-- **[R.15a.3.p2.v264b]** `withHard` on the two graphs. -/
theorem withHard_hardPt (a : Bool) (f : Fin th.nf) (u : Fin (12 / 2 + 1 - 5)) (z : {k // k ≠ u} → LF.Momentum) (l : ℝ) :
    withHard (Γ := vertexRightQ a f) u z l 0 = hardPt u z l ∧ withHard (Γ := vertexLeft f) u z l 0 = hardPt u z l := ⟨rfl, rfl⟩

/-- **[R.15a.3.p2.v264c]** Almost every point is allowed for the bare term with DIS kinematics. -/
theorem ae_leftPoint (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) {R : MomentumRouting (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}
    (hC : Centre (vertexLeftQFrame false f) R 1 o u) (hq7 : R.qCoeff 7 = 1) (lu : List (UVSub (vertexLeft f))) :
    ∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∀ᵐ l : ℝ,
      LeftPoint { Term.base (disKin th ct T i x Q μr) R with uvSub := lu } o u (withHard u z l 0) := by
  generalize hb : ({ Term.base (disKin th ct T i x Q μr) R with uvSub := lu } : Term (vertexLeft f)) = b
  have hr : b.route = R := by rw [← hb]; rfl
  have hC' : Centre (vertexLeftQFrame false f) b.route 1 o u := by rw [hr]; exact hC
  have q7 : b.route.qCoeff 7 = 1 := by rw [hr]; exact hq7
  have hk : ∀ k : Kin th.nf, k.x = x → k.Q = Q → k.q.plus ≠ 0 ∧ k.q.minus ≠ 0 := fun k h1 h2 => by
    have h := (kin_q_plus_ne k (by rw [h1]; exact hx0) (by rw [h1]; exact hx1)).1
    exact ⟨h, kin_q_minus_ne k h (by rw [h2]; exact hQ)⟩
  have k0 := hk b.factorTerm.kin (by rw [← hb]; rfl) (by rw [← hb]; rfl)
  have k1 := hk (vertexLeftT1 f b).factorTerm.kin (by rw [← hb]; rfl) (by rw [← hb]; rfl)
  have a0 := ae_vertexLeftOuter f b hC' q7 k0.1 k0.2
  have a1 := ae_vertexLeftOuter f (vertexLeftT1 f b) hC' q7 k1.1 k1.2
  clear hb
  filter_upwards [ae_outer ⟨o, hC.ne⟩ a0, ae_outer ⟨o, hC.ne⟩ a1] with z h0 h1
  have ho : ∀ l : ℝ, withHard u z l 0 o = z ⟨o, hC.ne⟩ := fun l => by simp [withHard, hC.ne]
  have hu : ∀ l : ℝ, (withHard u z l 0 u).1 = l := fun l => by simp [withHard]
  filter_upwards [ae_vertexLeftInner f b o u (z ⟨o, hC.ne⟩).1, ae_vertexLeftInner f (vertexLeftT1 f b) o u (z ⟨o, hC.ne⟩).1] with l i0 i1
  exact ⟨by rw [ho]; exact h0, by rw [ho, hu]; exact i0, by rw [ho]; exact h1, by rw [ho, hu]; exact i1⟩

/-! ### The bare terms -/

/-- **[R.15a.3.p2.v265]** The bare term on a Left vertex graph. -/
theorem leftBare_base (a : Bool) (f : Fin th.nf) (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μr : ℝ) (R : MomentumRouting (vertexLeftQ a f)) (lu : List (UVSub (vertexLeftQ a f))) :
    LeftBare { Term.base (disKin th ct T i x Q μr) R with uvSub := lu } where
  proj := rfl
  pdf := rfl
  ins _ := rfl
  res _ := rfl
  g4 := by simp [Term.base]
  g9 := by simp [Term.base]
  xi := hξ
  vsub := rfl
  vsub4 := rfl
  lsub _ := rfl
  hard := rfl

/-- **[R.15a.3.p2.v265a]** The bare term on a Right vertex graph. -/
theorem rightBare_base (a : Bool) (f : Fin th.nf) (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μr : ℝ) (R : MomentumRouting (vertexRightQ a f)) (lu : List (UVSub (vertexRightQ a f))) :
    RightBare { Term.base (disKin th ct T i x Q μr) R with uvSub := lu } where
  data := ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, by simp [Term.base]⟩
  proj := rfl
  g9 := by simp [Term.base]
  xi := hξ
  lsub _ := rfl
  hard := rfl

/-- **[R.15a.3.p2.v265b]** No vertex substitution on the mirror of a term without substitutions. -/
theorem rightMirror_vsub_id (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (h : ∀ v, t.vsub v = MomSub.id _) (x : Fin 5) :
    (rightMirror a f t).vsub x = MomSub.id _ := by
  have e : vsubL (rightMirror a f t) x = vsubR t (rightNu x) := rfl
  have r : vsubR t (rightNu x) = idSub (12 / 2 + 1 - 5) := (h (rightNu x)).trans (momSub_id_eq (vertexRightQ a f))
  have l : idSub (12 / 2 + 1 - 5) = MomSub.id (vertexLeftQ a f) := (momSub_id_eq (vertexLeftQ a f)).symm
  exact (e.trans r).trans l

/-- **[R.15a.3.p2.v265c]** The mirror of the bare term is the bare term with target `γ⁰ T† γ⁰` and the mirror routing. -/
theorem rightMirror_base (a : Bool) (f : Fin th.nf) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μr : ℝ) (R : MomentumRouting (vertexRightQ a f)) (lu : List (UVSub (vertexRightQ a f))) :
    rightMirror a f { Term.base (disKin th ct T i x Q μr) R with uvSub := lu } =
      { Term.base (disKin th ct (barTarget T) i x Q μr) (rightMirrorRoute a f R) with uvSub := [] } :=
  term_eq_of_fields rfl rfl (funext fun v => rightMirror_vsub_id a f _ (fun _ => rfl) v)
    (funext fun h => rightMirror_lsub_id a f _ (fun _ => rfl) h) (funext fun h => rightMirror_ins a f _ (fun _ => rfl) h)
    rfl rfl rfl rfl rfl (rightMirror_hard_none a f _ rfl) rfl rfl

/-! ### The input -/

/-- **[R.15a.3.p2.v266a]** `A₀` of the four terms on `vertexLeft f` at a point, plain index types. -/
noncomputable def leftCoeffAt {f : Fin th.nf} (m : Term (vertexLeft f)) (u : Fin (12 / 2 + 1 - 5)) (j : Fin 4)
    (z : {k // k ≠ u} → LF.Momentum) (l : ℝ) : ℂ :=
  uvLogCoeff (uvBarInput (vtxTerms (Γ := vertexLeft f) {0} {0, 3} (.quark 0 1) (.quark 2 1) m j) u (hardPt u z l) 0)

/-- **[R.15a.3.p2.v266b]** `A₀` on the Right graphs at almost every point. -/
theorem rightCoeff_ae {a : Bool} {f : Fin th.nf} {b : Term (vertexRightQ a f)} (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexRightQFrame a f) b.route (-1) o u) {m : Term (vertexLeft f)} (S : LeftPartner (rightMirror a f b) m o u)
    (h : LeftBare (a := false) (f := f) m) (R : LeftRouted m o u)
    (hp : ∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∀ᵐ l : ℝ, LeftPoint m o u (hardPt u z l)) (j : Fin 4) :
    ∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∀ᵐ l : ℝ, uvLogCoeff (uvBarInput (vtxTerms (Γ := vertexRightQ a f) {0} {0, 3}
      (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12)) b j) u (hardPt u z l) 0) = conj (leftCoeffAt m u j (-z) (-l)) := by
  filter_upwards [ae_reflect hp] with z hz
  filter_upwards [hz] with l hl
  rw [← negLF_hardPt] at hl
  have key := rightCoeff H hC S h R hl j
  rw [negLF_hardPt] at key
  exact key

/-- **[R.15a.3.p2.v266c]** The loop input [R.15a.3.p2.v171] on `vertexLeft f`, plain index types. -/
theorem leftCoeffAt_loop {f : Fin th.nf} {m : Term (vertexLeft f)} {u : Fin (12 / 2 + 1 - 5)} {c : ℂ}
    {B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ}
    (hI : LoopInput (vtxTerms (Γ := vertexLeft f) {0} {0, 3} (.quark 0 1) (.quark 2 1) m) u c B B₀) :
    (∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∫ l, leftCoeffAt m u 0 z l = c * B z) ∧
      ∀ j : Fin 4, j ≠ 0 → ∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∫ l, leftCoeffAt m u j z l = vtxCoeff j * c * B₀ z :=
  ⟨hI.exact, hI.region⟩

/-- **[R.15a.3.p2.v266d]** [R.15a.3.p2.v167] on a Right vertex graph, plain index types. -/
theorem rightLoop_of_conj {a : Bool} {f : Fin th.nf} {b : Term (vertexRightQ a f)} {u : Fin (12 / 2 + 1 - 5)} {c w : ℂ}
    {B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ} (G : Fin 4 → ({k // k ≠ u} → LF.Momentum) → ℝ → ℂ)
    (h0 : ∀ᵐ z, ∫ l, G 0 z l = c * B z) (h1 : ∀ j : Fin 4, j ≠ 0 → ∀ᵐ z, ∫ l, G j z l = vtxCoeff j * c * B₀ z)
    (hF : ∀ j, ∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∀ᵐ l : ℝ, uvLogCoeff (uvBarInput (vtxTerms (Γ := vertexRightQ a f) {0} {0, 3}
      (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12)) b j) u (hardPt u z l) 0) = conj (G j (-z) (-l)))
    (hw : c * ((∫ z, B z) - ∫ z, B₀ z) = w) :
    ∃ (c : ℂ) (B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ),
      LoopInput (vtxTerms (Γ := vertexRightQ a f) {0} {0, 3} (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12)) b) u c B B₀ ∧
        c * ((∫ z, B z) - ∫ z, B₀ z) = conj w :=
  ⟨_, _, _, loopInput_of_conj (Γ := vertexRightQ a f) G h0 h1 hF hw⟩

/-- **[R.15a.3.p2.v266e]** [R.15a.3.p2.v264c], plain index types. -/
theorem ae_leftPoint_plain {f : Fin th.nf} {m : Term (vertexLeft f)} {o u : Fin (vertexLeft f).g.loops}
    (hp : ∀ᵐ z : {k // k ≠ u} → LF.Momentum, ∀ᵐ l : ℝ, LeftPoint m o u (withHard u z l 0)) :
    let u' : Fin (12 / 2 + 1 - 5) := u
    ∀ᵐ z : {k // k ≠ u'} → LF.Momentum, ∀ᵐ l : ℝ, LeftPoint m o u (hardPt u' z l) := hp

/-- **[R.15a.3.p2.v266]** The loop input on a Right graph from a partner of the mirror that is a bare term on `vertexLeft f`. -/
theorem vertexRight_loopInput (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T' : TargetSubgraph th.nf) (a : Bool)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ)
    {b : Term (vertexRightQ a f)} (H : RightBare b) {o u : Fin (12 / 2 + 1 - 5)} (hC : Centre (vertexRightQFrame a f) b.route (-1) o u)
    {R : MomentumRouting (vertexLeft f)} (hR : Centre (vertexLeftQFrame false f) R 1 o u)
    (hq : R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ R.qCoeff 5 = R.qCoeff 7 ∧ R.qCoeff 7 = 1) {m : Term (vertexLeft f)}
    (hm : m = { Term.base (disKin th ct T' i x Q μr) R with uvSub := [] }) (S : LeftPartner (rightMirror a f b) m o u) :
    ∃ (c : ℂ) (B B₀ : ({k // k ≠ u} → LF.Momentum) → ℂ),
      LoopInput (vtxTerms (Γ := vertexRightQ a f) {0} {0, 3} (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12)) b) u c B B₀ ∧
        c * ((∫ z, B z) - ∫ z, B₀ z) = conj (vtxResidue ct T' true f i x Q μr) := by
  have hI := vertexLeft_loopInput_uvSub hξ ct T' f i hx0 hx1 hQ μr hR hq [] hm
  have hw := vertexLeftTreeValue_uvSub ct T' i x Q μr f R hR hq.2.2.2 [] hm
  have hB : LeftBare (a := false) (f := f) m := by rw [hm]; exact leftBare_base false f hξ ct T' i x Q μr R []
  have hr : LeftRouted m o u := by rw [hm]; exact ⟨hR, hq.1, hq.2.1, hq.2.2.1⟩
  have hp := ae_leftPoint ct T' f i hx0 hx1 hQ μr hR hq.2.2.2 []
  rw [← hm] at hp
  clear hm
  obtain ⟨h0, h1⟩ := leftCoeffAt_loop hI
  exact rightLoop_of_conj (leftCoeffAt m u) h0 h1 (rightCoeff_ae H hC S hB hr (ae_leftPoint_plain hp)) hw

/-- **[R.15a.3.p2.v267]** The partner of the mirror of the bare term, for both flows, with its target, routing and residue. -/
theorem vertexRight_partner (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool)
    (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) {R : MomentumRouting (vertexRightQ a f)} {o u : Fin (12 / 2 + 1 - 5)}
    (hC : Centre (vertexLeftQFrame a f) (rightMirrorRoute a f R) 1 o u)
    (hq : (rightMirrorRoute a f R).qCoeff 2 = 0 ∧ (rightMirrorRoute a f R).qCoeff 4 = 0 ∧
      (rightMirrorRoute a f R).qCoeff 5 = (rightMirrorRoute a f R).qCoeff 7 ∧ (rightMirrorRoute a f R).qCoeff 7 = 1)
    (lu : List (UVSub (vertexRightQ a f))) :
    ∃ (T' : TargetSubgraph th.nf) (R' : MomentumRouting (vertexLeft f)), Centre (vertexLeftQFrame false f) R' 1 o u ∧
      (R'.qCoeff 2 = 0 ∧ R'.qCoeff 4 = 0 ∧ R'.qCoeff 5 = R'.qCoeff 7 ∧ R'.qCoeff 7 = 1) ∧
      LeftPartner (rightMirror a f { Term.base (disKin th ct T i x Q μr) R with uvSub := lu })
        { Term.base (disKin th ct T' i x Q μr) R' with uvSub := [] } o u ∧
      conj (vtxResidue ct T' true f i x Q μr) = vtxResidue ct T (!a) f i x Q μr := by
  rw [rightMirror_base]
  cases a
  · exact ⟨barTarget T, rightMirrorRoute false f R, hC, hq, leftPartner_self f _ o u, vtxResidue_bar ct T true f i x Q μr⟩
  · have hB := leftBare_base true f hξ ct (barTarget T) i x Q μr (rightMirrorRoute true f R) []
    have P := leftPartner_anti f _ hB (o := o) (u := u) hC
    rw [antiMirror_base] at P
    exact ⟨cjTarget (barTarget T), routingOfFieldMap (vertexLeft f) _ (rightMirrorRoute true f R),
      centre_antiMirror (t := { Term.base (disKin th ct (barTarget T) i x Q μr) (rightMirrorRoute true f R) with uvSub := [] }) hC, hq, P,
      (congrArg conj (vtxResidue_cj ct (barTarget T) f i x Q μr)).trans (vtxResidue_bar ct T false f i x Q μr)⟩

/-- **[R.15a.3.p2.v268]** The input [R.15a.3.p2.v178] on the Right vertex graphs at `ξ = 1`, both flows. -/
theorem vertexRight_graphInput (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    GraphInput (Γ := vertexRightQ a f) ct T i x Q μr {0} {0, 3} (.quark (0 : Fin 12) (1 : Fin 12)) (.quark (0 : Fin 12) (3 : Fin 12))
      (vtxResidue ct T (!a) f i x Q μr) := by
  rintro R ⟨σV, σH, R', hR', rfl⟩
  have hI := vertexRightQ_isDIS a f
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexRightQ_seenQ a f σV σH) hR'
  obtain ⟨h1, h2⟩ := vertexRight_routing_facts a f hcan
  obtain ⟨⟨o, u, hC, hC'⟩, hq⟩ := rightMirror_facts a f _ h1 h2
  obtain ⟨T', R'', hR, hq', S, hw⟩ := vertexRight_partner hξ ct T a f i x Q μr hC' hq (uvSubsOf R'.unrelabel)
  obtain ⟨c, B, B₀, hL, hv⟩ := vertexRight_loopInput hξ ct T' a f i hx0 hx1 hQ μr
    (rightBare_base a f hξ ct T i x Q μr R'.unrelabel (uvSubsOf R'.unrelabel)) hC hR hq' rfl S
  exact ⟨u, c, B, B₀, vertexRightQ_uvSubsOf a f hC, hL, hv.trans hw⟩

/-- **[R.15a.3.p2.v269] The input on `vertexRight`** [R.15a.3.p2.v185] at `ξ = 1`, without a hypothesis on the graph. -/
theorem CtGraphs.vertexInput_vertexRight (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    VertexInput ct T i x Q μr f 2 :=
  vertexRight_graphInput hξ ct T false f i hx0 hx1 hQ μr

/-- **[R.15a.3.p2.v269a] The input on `antiVertexRight`** [R.15a.3.p2.v185] at `ξ = 1`, without a hypothesis on the graph. -/
theorem CtGraphs.vertexInput_antiVertexRight (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    VertexInput ct T i x Q μr f 3 :=
  vertexRight_graphInput hξ ct T true f i hx0 hx1 hQ μr

/-- **[R.15a.3.p2.v269b]** The input [R.15a.3.p2.v185] on the four vertex graphs at `ξ = 1`. -/
theorem CtGraphs.vertexInput_all (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    ∀ c, VertexInput ct T i x Q μr f c
  | 0 => vertexInput_vertexLeft' hξ ct T f i hx0 hx1 hQ μr
  | 1 => vertexInput_antiVertexLeft hξ ct T f i hx0 hx1 hQ μr
  | 2 => vertexInput_vertexRight hξ ct T f i hx0 hx1 hQ μr
  | 3 => vertexInput_antiVertexRight hξ ct T f i hx0 hx1 hQ μr

end DISFact
