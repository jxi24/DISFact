import DISFact.Assembly.UVCancelVertexLeft
import DISFact.Assembly.PartnerIdentityProjected
import DISFact.Graphs.PairFlow
import DISFact.Graphs.PairFlowAnti

/-!
# [R.15a.3.p3] The `T₁V`/`T₀T₁V` cancellation lemma: the two pre-integrands term by term (B62)

Continues `UVCancelVertexLeft.lean` ([R.15a.3.p3.h5t]–[R.15a.3.p3.h5y]): the scalar factors of
[GE.E26d]/[GE.E26e] (colour, target amplitude) agree; the gluon terms [GE.E23a] agree off the
line `3`–`4`; the target-line form of `T₀T₁V` is `tr(M γ⁻/2)` times `(L(10) γ⁺/2 L(0))` and the
nested form of `T₁V` is `tr(E[1..5] γ⁻/2)` times its outer collinear piece.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5z1] Colour and target factors of `T₁V` and `T₀T₁V` agree** on `vertexLeftQ a f`
(base term without projection): [GE.E25] reads only the kinematics, [GE.E11] at the target vertex
`0` only the kinematics, `blobMap` and the vertex momenta at `0` ([R.15a.3.p3.h5v]: only vertex
`3` differs). -/
theorem vertexLeftQ_scalar_factors (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (σ : GE.Assign (CtGraphs.vertexLeftQ a f)) (L : GE.FullLoop (CtGraphs.vertexLeftQ a f)) :
    GE.colorFactorD t₂ σ = GE.colorFactorD t₁ σ ∧
      GE.targetFactor t₂ σ L 0 = GE.targetFactor t₁ σ L 0 := by
  have e := vertexLeftQ_nested_term a f hb h₀ h₁ h₂
  refine ⟨CtGraphs.colorFactorD_congr _ _ σ (by rw [e]),
    CtGraphs.targetFactor_congr _ _ σ L 0 (by rw [e]) (by rw [e]) fun h hv => ?_⟩
  rw [(vertexLeftQ_nested_moms a f hb h₀ h₁ h₂ h L).2, hv]
  simp

/-- **[R.15a.3.p3.h5z1]** [R.15a.3.p3.h5z1] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_scalar_factors (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (σ : GE.Assign (CtGraphs.vertexLeft f)) (L : GE.FullLoop (CtGraphs.vertexLeft f)) :
    GE.colorFactorD t₂ σ = GE.colorFactorD t₁ σ ∧
      GE.targetFactor t₂ σ L 0 = GE.targetFactor t₁ σ L 0 :=
  vertexLeftQ_scalar_factors false f hb h₀ h₁ h₂ σ L

/-- **[R.15a.3.p3.h5z2] Gluon terms [GE.E23a] read only** the kinematics, the gluon marks at both
ends, the propagator momentum of the line and, at a K-marked end, the vertex momentum (B133 (A)). -/
theorem GE.gluonTermsD_congr_vtx {Γ : CutGraph nf} (t t' : GE.Term Γ) (H : GE.HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (hk : t.kin = t'.kin) (hg : t.gnum h = t'.gnum h)
    (hg' : t.gnum (Γ.g.pair h) = t'.gnum (Γ.g.pair h))
    (hp : ∀ ℓ, t.propMom h ℓ = t'.propMom h ℓ)
    (hv : t.gnum h = .kGluon → ∀ ℓ, t.vertexMom h ℓ = t'.vertexMom h ℓ)
    (hv' : t.gnum (Γ.g.pair h) = .kGluon →
      ∀ ℓ, t.vertexMom (Γ.g.pair h) ℓ = t'.vertexMom (Γ.g.pair h) ℓ) :
    GE.gluonTermsD t H η h = GE.gluonTermsD t' H η h := by
  unfold GE.gluonTermsD GE.vtxLine GE.vtxLineRev GE.vtxLtCoeff GE.momLine GE.sqD GE.ltCoeff
  rcases h1 : t.gnum h <;> rcases h2 : t.gnum (Γ.g.pair h) <;> rw [h1] at hg hv <;>
    rw [h2] at hg' hv' <;> simp only [reduceCtorEq, false_implies, true_implies] at hv hv' <;>
    simp only [hk, h1, h2, ← hg, ← hg', hp, hv, hv']

/-- **[R.15a.3.p3.h5z4] Nested amplitude [GE.E24z4] of two pieces** (one projection): the hard
trace `tr(hard · γ⁻/2)` times the outer piece at the target labels. -/
theorem GE.pairNestAmpD_two {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d : ℂ)
    (hard outer : List (Chain.FTerm (Fin 4 → ℂ))) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d [hard, outer] a₀ b₀ =
      Matrix.trace (GE.flatMatD H d hard * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        GE.flatMatD H d outer a₀ b₀ := by
  simp only [GE.pairNestAmpD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_nil, List.prod_nil, mul_one, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- **[R.15a.3.p3.h5z5] The amplitude of `T₁V` per gluon choice** ([GE.E26e] with
[R.15a.3.p3.h5w], [R.15a.3.p3.h5z4]): `tr(E[1..5] γ⁻/2)` times the outer collinear piece
`L(10) γ⁺/2 L(2) V(3) L(0)` at the target labels (antiquark graph: the reversed slices of
[R.15a.3.p3.h5w]). -/
theorem vertexLeftQ_pairNestAmpD (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ a f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (ch : List (Fin (CtGraphs.vertexLeftQ a f).g.nH × (ℂ × GE.GEnd × GE.GEnd))) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d (GE.pairPieceLines t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) [cond a (0, 3) (1, 4)] ch) a₀ b₀ =
      Matrix.trace (GE.flatMatD H d
          ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) (cond a 3 1) (cond a 7 5)).foldr GE.fmul GE.fone) *
          ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) 0 (cond a 2 0)).foldr
            GE.fmul GE.fone)
          (GE.fmul GE.gPlusLine
            ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10]) ch) (cond a 8 6) 8).foldr
              GE.fmul GE.fone))) a₀ b₀ := by
  rw [vertexLeftQ_pairPieceLines, GE.pairNestAmpD_two]

/-- **[R.15a.3.p3.h5z5]** [R.15a.3.p3.h5z5] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_pairNestAmpD (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (ch : List (Fin 12 × (ℂ × GE.GEnd × GE.GEnd))) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d (GE.pairPieceLines t H η pm [0, 2, 5, 7, 10] [(1, 4)] ch) a₀ b₀ =
      Matrix.trace (GE.flatMatD H d
          ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 1 5).foldr GE.fmul GE.fone) *
          ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 0 0).foldr
            GE.fmul GE.fone)
          (GE.fmul GE.gPlusLine
            ((GE.elemSlice (GE.chainElemsD t H η pm [0, 2, 5, 7, 10] ch) 6 8).foldr
              GE.fmul GE.fone))) a₀ b₀ :=
  vertexLeftQ_pairNestAmpD false f t H η d pm ch a₀ b₀

/-- **[R.15a.3.p3.h5z6] `T₀T₁V` as a trace** ([GE.E26d], [GE.15.pf5]) on `vertexLeftQ a f` (base term
without projection, no PDF): for each assignment, `T₁V`'s colour and target factors
([R.15a.3.p3.h5z1]) times `tr(M γ⁻/2)` (`M` the hard matrix [GE.E24x] of `T₀T₁V`, which contains
`L(2) V(3)` at `k̂`, [R.15a.3.p3.h5x]) times `(L(10) γ⁺/2 L(0))` of `T₁V` at the target labels. On the antiquark graph (`a = true`, chain
`1, 11, 8, 6, 3`) the projection is read in fermion-flow orientation `.quark 1 0` ([GE.15.pf8]):
the collinear factor is `(L(3) γ⁺/2 L(1))` at the labels `(0, 1)`. -/
theorem vertexLeftQ_preIntegrandD_trace (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeftQ a f)) (η : ℝ) (d : ℂ) (hres : ∀ e, t₁.res e = none) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeftQ a f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeftQ a f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ a f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ a f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (Matrix.trace
                (((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) •
                    GE.pairHardMatD t₂.factorTerm H η d .metric (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
                      (fun h => GE.spin4 ((CtGraphs.vertexLeftQ a f).g.field h) (σ h).1) +
                  (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 •
                    GE.pairHardMatD t₂.factorTerm H η d .momenta (cond a [1, 11, 8, 6, 3] [0, 2, 5, 7, 10])
                      (fun h => GE.spin4 ((CtGraphs.vertexLeftQ a f).g.field h) (σ h).1)) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
              (GE.quarkLineMat t₁ H.loops η (cond a 3 10) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) * GE.quarkLineMat t₁ H.loops η (cond a 1 0))
                (GE.spin4 ((CtGraphs.vertexLeftQ a f).g.field (cond a 0 1)) (σ (cond a 0 1)).1)
                (GE.spin4 ((CtGraphs.vertexLeftQ a f).g.field (cond a 1 0)) (σ (cond a 1 0)).1)) := by
  have e := vertexLeftQ_nested_term a f hb h₀ h₁ h₂
  obtain ⟨-, p2⟩ := vertexLeftQ_pairProj a f hb h₀ h₁ h₂
  have hk : t₂.kin = t₁.kin := by rw [e]
  have hkf : t₂.factorTerm.kin = t₁.factorTerm.kin := by
    simp only [GE.Term.factorTerm, hk, approxTerm_support_leadingPower {0, 3} t₀ t₂ h₂,
      approxTerm_support_leadingPower {0, 3} b t₁ h₁]
  have C1 := fun σ => (vertexLeftQ_scalar_factors a f hb h₀ h₁ h₂ σ H.loops).1
  have C2 := fun σ => (vertexLeftQ_scalar_factors a f hb h₀ h₁ h₂ σ H.loops).2
  rw [(vertexLeftQ_preIntegrandD a f hb hpdf h₀ h₁ h₂ H η d).2]
  cases a
  · have h10 : (CtGraphs.vertexLeftQ false f).g.pair 1 = 10 := rfl
    have h03 : (CtGraphs.vertexLeftQ false f).g.pair 0 = 3 := rfl
    have hf : (CtGraphs.vertexLeftQ false f).g.field 0 = .quark f := rfl
    rw [GE.preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ 0 1 p2 (fun _ h => by rw [hf] at h; cases h)]
    have hS : ∀ (μT : Fin (CtGraphs.vertexLeftQ false f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
        ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t₂ H.loops η
          (Function.update (Function.update μT 10 u) 3 v) (.quark 0 1) =
        Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
          (GE.quarkLineMat t₁ H.loops η 10 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
            GE.quarkLineMat t₁ H.loops η 0) (μT 1) (μT 0) := fun μT M => by
      have hs := GE.sum_pairSpinFactor_update t₂ H.loops η μT M 0 1
        (by rw [h10, h03]; simp) (by rw [h10]; simp) (by rw [h03]; simp) (by rw [h10]; simp)
        (by rw [h03]; simp)
      rw [h10, h03] at hs
      have q10 : GE.quarkLineMat t₂ H.loops η 10 = GE.quarkLineMat t₁ H.loops η 10 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      have q0 : GE.quarkLineMat t₂ H.loops η 0 = GE.quarkLineMat t₁ H.loops η 0 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      rw [hs, q10, q0]
    simp only [Bool.cond_false, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, hkf,
      CtGraphs.colorFactorD_factorTerm, Matrix.cons_val_zero, C1, C2, hS]
    rfl
  · have h10 : (CtGraphs.vertexLeftQ true f).g.pair 1 = 10 := rfl
    have h03 : (CtGraphs.vertexLeftQ true f).g.pair 0 = 3 := rfl
    rw [GE.preIntegrandPPT_of_antiquark _ _ _ _ _ _ 0 1 f p2 rfl]
    have hS : ∀ (μT : Fin (CtGraphs.vertexLeftQ true f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
        ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t₂ H.loops η
          (Function.update (Function.update μT 3 u) 10 v) (.quark 1 0) =
        Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
          (GE.quarkLineMat t₁ H.loops η 3 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
            GE.quarkLineMat t₁ H.loops η 1) (μT 0) (μT 1) := fun μT M => by
      have hs := GE.sum_pairSpinFactor_update t₂ H.loops η μT M 1 0
        (by rw [h10, h03]; simp) (by rw [h03]; simp) (by rw [h10]; simp) (by rw [h03]; simp)
        (by rw [h10]; simp)
      rw [h10, h03] at hs
      have q3 : GE.quarkLineMat t₂ H.loops η 3 = GE.quarkLineMat t₁ H.loops η 3 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      have q1 : GE.quarkLineMat t₂ H.loops η 1 = GE.quarkLineMat t₁ H.loops η 1 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      rw [hs, q3, q1]
    simp only [Bool.cond_true, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, hkf,
      CtGraphs.colorFactorD_factorTerm, Matrix.cons_val_one, Matrix.cons_val_zero, C1, C2, hS]
    rfl

/-- **[R.15a.3.p3.h5z6]** [R.15a.3.p3.h5z6] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_preIntegrandD_trace (f : Fin th.nf) {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (hres : ∀ e, t₁.res e = none) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (Matrix.trace
                (((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) •
                    GE.pairHardMatD t₂.factorTerm H η d .metric [0, 2, 5, 7, 10]
                      (fun h => GE.spin4 ((CtGraphs.vertexLeft f).g.field h) (σ h).1) +
                  (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 •
                    GE.pairHardMatD t₂.factorTerm H η d .momenta [0, 2, 5, 7, 10]
                      (fun h => GE.spin4 ((CtGraphs.vertexLeft f).g.field h) (σ h).1)) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
              (GE.quarkLineMat t₁ H.loops η 10 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
                  GE.quarkLineMat t₁ H.loops η 0)
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
                (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) :=
  vertexLeftQ_preIntegrandD_trace (hres := hres) false f hb hpdf h₀ h₁ h₂ H η d

/-- **[R.15a.3.p3.h5z7] Gluon terms of an uncut K-gluon line marked at `pair h`** ([GE.E23a] after
B133 (A)): the single term `s/(n·(−k)) · (n^μ, −k̸)`, where `−k` is the momentum that the marked end
sees [GE.12b]; the regulated part has the coefficient [GE.E21e] of that end. -/
theorem GE.gluonTermsD_kGluon_pair_vtx {Γ : CutGraph nf} (t : GE.Term Γ) (H : GE.HardSplit Γ)
    (η : ℝ) (h : Fin Γ.g.nH) (hc : Canon.isCut Γ h = false) (hg : t.gnum h ≠ .kGluon)
    (hg' : t.gnum (Γ.g.pair h) = .kGluon) (k : LC)
    (hk : t.vertexMom (Γ.g.pair h) H.loops = GE.lcNeg k) :
    GE.gluonTermsD t H η h =
      [(Chain.sideConj (Γ.side (Γ.g.vtx h)) (-Complex.I) /
          Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (GE.sqD t H h) η *
          (1 / (LC.dot wilsonDir (GE.lcNeg k) : ℂ)),
        .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]),
          (-GE.vtxLtCoeff t H.dir (Γ.g.pair h), [Chain.Atom.lT])]))] := by
  have hn : GE.lcNeg (GE.lcNeg k) = k := by cases k; simp [GE.lcNeg]
  unfold GE.gluonTermsD
  simp only [hc, hg', GE.vtxLineRev, hk, hn]
  split <;> simp_all

/-- **[R.15a.3.p3.h5z8] Gluon marks of `T₁V` on the line `3`–`4`** ([RG.11.d7]): the hard end `9`
(vertex `4`) of the gluon `3`–`4` attaches to `A₁ = {0, 3}`, so it is K-marked; the end `4` keeps
the base mark. -/
theorem vertexLeftQ_gnum (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    t₁.gnum 9 = .kGluon ∧ t₁.gnum 4 = b.gnum 4 := by
  rw [(vertexLeftQ_approxTerm a f b).2, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at h₁
  subst h₁
  cases a <;> constructor <;>
    simp (config := {decide := true}) [addPair, kGluonsExcept, hardAttach, onShellHard, momProj,
      FieldKind.dual]

/-- **[R.15a.3.p3.h5z8]** [R.15a.3.p3.h5z8] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_gnum (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeft f)}
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    t₁.gnum 9 = .kGluon ∧ t₁.gnum 4 = b.gnum 4 :=
  vertexLeftQ_gnum false f h₁

end DISFact
