import DISFact.Assembly.UVCancelVertexRight
import DISFact.Assembly.UVCancelVertexLeftFactors

/-!
# [R.15a.3.p3] `T₁V`/`T₀T₁V` on `vertexRightQ a f`: the two pre-integrands term by term (B62)

Mirror copy (route (R3), B62 "Stretch 14") of the `vertexLeftQ` items of
`UVCancelVertexLeftFactors.lean` ([R.15a.3.p3.h5z1]–[R.15a.3.p3.h5z9]); the generic lemmas
(`GE.gluonTermsD_congr`, `GE.pairNestAmpD_two`, `GE.gluonTermsD_kGluon_pair`) are reused.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.h5zz85] Colour and target factors of `T₁V` and `T₀T₁V` agree** on `vertexRightQ a f`
(mirror of [R.15a.3.p3.h5z1]; only vertex `3` differs, [R.15a.3.p3.h5zz82]). -/
theorem vertexRightQ_scalar_factors (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (σ : GE.Assign (CtGraphs.vertexRightQ a f)) (L : GE.FullLoop (CtGraphs.vertexRightQ a f)) :
    GE.colorFactorD t₂ σ = GE.colorFactorD t₁ σ ∧
      GE.targetFactor t₂ σ L 0 = GE.targetFactor t₁ σ L 0 := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  refine ⟨CtGraphs.colorFactorD_congr _ _ σ (by rw [e]),
    CtGraphs.targetFactor_congr _ _ σ L 0 (by rw [e]) (by rw [e]) fun h hv => ?_⟩
  rw [(vertexRightQ_nested_moms a f hb h₀ h₁ h₂ h L).2, hv]
  simp

/-- **[R.15a.3.p3.h5zz85] Gluon terms of `T₁V` and `T₀T₁V`** on `vertexRightQ a f` (mirror of
[R.15a.3.p3.h5z3]): equal on every half-edge outside `3, 4, 9, 10` ([R.15a.3.p3.h5zz82]). -/
theorem vertexRightQ_gluonTermsD (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (h : Fin (CtGraphs.vertexRightQ a f).g.nH)
    (hh : h ∉ ({3, 4, 9, 10} : Finset (Fin (CtGraphs.vertexRightQ a f).g.nH))) :
    GE.gluonTermsD t₂ H η h = GE.gluonTermsD t₁ H η h := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  refine GE.gluonTermsD_congr _ _ H η h (by rw [e]) (by rw [e]) (by rw [e]) fun ℓ => ?_
  rw [(vertexRightQ_nested_moms a f hb h₀ h₁ h₂ h ℓ).1]
  simp only [hh, ↓reduceIte]

/-- **[R.15a.3.p3.h5zz86] The amplitude of `T₁V` per gluon choice** on `vertexRightQ a f` (mirror
of [R.15a.3.p3.h5z5] with the slices of [R.15a.3.p3.h5zz83]): on `vertexRight`
`tr(E[3..7] γ⁻/2)` times `E[0..2] γ⁺/2 E[8..8]` (`E[0..2] = L(2) V(3) L(10)`, `E[8..8] = L(0)`). -/
theorem vertexRightQ_pairNestAmpD (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d : ℂ) (pm : GE.PhotonMode)
    (ch : List (Fin (CtGraphs.vertexRightQ a f).g.nH × (ℂ × GE.GEnd × GE.GEnd))) (a₀ b₀ : Fin 4) :
    GE.pairNestAmpD H d (GE.pairPieceLines t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) [cond a (1, 4) (0, 3)] ch) a₀ b₀ =
      Matrix.trace (GE.flatMatD H d
          ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) (cond a 1 3) (cond a 5 7)).foldr GE.fmul GE.fone) *
          ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        GE.flatMatD H d (GE.fmul ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) 0 (cond a 0 2)).foldr
            GE.fmul GE.fone)
          (GE.fmul GE.gPlusLine
            ((GE.elemSlice (GE.chainElemsD t H η pm (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2]) ch) (cond a 6 8) 8).foldr
              GE.fmul GE.fone))) a₀ b₀ := by
  rw [vertexRightQ_pairPieceLines, GE.pairNestAmpD_two]

/-- **[R.15a.3.p3.h5zz86] `T₀T₁V` as a trace** on `vertexRightQ a f` (mirror of [R.15a.3.p3.h5z6]):
`T₁V`'s colour and target factors times `tr(M γ⁻/2)` times the target-line collinear factor
`(L(2) γ⁺/2 L(0))` at the labels `(1, 0)` (antiquark graph, fermion-flow orientation `.quark 1 0`:
`(L(6) γ⁺/2 L(1))` at `(0, 1)`). -/
theorem vertexRightQ_preIntegrandD_trace (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (d : ℂ)
    (hres : ∀ e, t₁.res e = none) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexRightQ a f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexRightQ a f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexRightQ a f) *
        ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexRightQ a f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            (Matrix.trace
                (((-(GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).1) •
                    GE.pairHardMatD t₂.factorTerm H η d .metric (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
                      (fun h => GE.spin4 ((CtGraphs.vertexRightQ a f).g.field h) (σ h).1) +
                  (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i).2 •
                    GE.pairHardMatD t₂.factorTerm H η d .momenta (cond a [1, 3, 11, 8, 6] [0, 5, 7, 10, 2])
                      (fun h => GE.spin4 ((CtGraphs.vertexRightQ a f).g.field h) (σ h).1)) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
              (GE.quarkLineMat t₁ H.loops η (cond a 6 2) *
                  ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) * GE.quarkLineMat t₁ H.loops η (cond a 1 0))
                (GE.spin4 ((CtGraphs.vertexRightQ a f).g.field (cond a 0 1)) (σ (cond a 0 1)).1)
                (GE.spin4 ((CtGraphs.vertexRightQ a f).g.field (cond a 1 0)) (σ (cond a 1 0)).1)) := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  obtain ⟨-, p2⟩ := vertexRightQ_pairProj a f hb h₀ h₁ h₂
  have hk : t₂.kin = t₁.kin := by rw [e]
  have hkf : t₂.factorTerm.kin = t₁.factorTerm.kin := by
    simp only [GE.Term.factorTerm, hk, approxTerm_support_leadingPower {0, 3} t₀ t₂ h₂,
      approxTerm_support_leadingPower {0, 3} b t₁ h₁]
  have C1 := fun σ => (vertexRightQ_scalar_factors a f hb h₀ h₁ h₂ σ H.loops).1
  have C2 := fun σ => (vertexRightQ_scalar_factors a f hb h₀ h₁ h₂ σ H.loops).2
  rw [(vertexRightQ_preIntegrandD a f hb hpdf h₀ h₁ h₂ H η d).2]
  cases a
  · have h12 : (CtGraphs.vertexRightQ false f).g.pair 1 = 2 := rfl
    have h06 : (CtGraphs.vertexRightQ false f).g.pair 0 = 6 := rfl
    have hf : (CtGraphs.vertexRightQ false f).g.field 0 = .quark f := rfl
    rw [GE.preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ 0 1 p2 (fun _ h => by rw [hf] at h; cases h)]
    have hS : ∀ (μT : Fin (CtGraphs.vertexRightQ false f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
        ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t₂ H.loops η
          (Function.update (Function.update μT 2 u) 6 v) (.quark 0 1) =
        Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
          (GE.quarkLineMat t₁ H.loops η 2 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
            GE.quarkLineMat t₁ H.loops η 0) (μT 1) (μT 0) := fun μT M => by
      have hs := GE.sum_pairSpinFactor_update t₂ H.loops η μT M 0 1
        (by rw [h12, h06]; simp) (by rw [h12]; simp) (by rw [h06]; simp) (by rw [h12]; simp)
        (by rw [h06]; simp)
      rw [h12, h06] at hs
      have q2 : GE.quarkLineMat t₂ H.loops η 2 = GE.quarkLineMat t₁ H.loops η 2 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      have q0 : GE.quarkLineMat t₂ H.loops η 0 = GE.quarkLineMat t₁ H.loops η 0 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      rw [hs, q2, q0]
    simp only [Bool.cond_false, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, hkf,
      CtGraphs.colorFactorD_factorTerm, Matrix.cons_val_zero, C1, C2, hS]
    rfl
  · have h12 : (CtGraphs.vertexRightQ true f).g.pair 1 = 2 := rfl
    have h06 : (CtGraphs.vertexRightQ true f).g.pair 0 = 6 := rfl
    rw [GE.preIntegrandPPT_of_antiquark _ _ _ _ _ _ 0 1 f p2 rfl]
    have hS : ∀ (μT : Fin (CtGraphs.vertexRightQ true f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
        ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t₂ H.loops η
          (Function.update (Function.update μT 6 u) 2 v) (.quark 1 0) =
        Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
          (GE.quarkLineMat t₁ H.loops η 6 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
            GE.quarkLineMat t₁ H.loops η 1) (μT 0) (μT 1) := fun μT M => by
      have hs := GE.sum_pairSpinFactor_update t₂ H.loops η μT M 1 0
        (by rw [h12, h06]; simp) (by rw [h06]; simp) (by rw [h12]; simp) (by rw [h06]; simp)
        (by rw [h12]; simp)
      rw [h12, h06] at hs
      have q6 : GE.quarkLineMat t₂ H.loops η 6 = GE.quarkLineMat t₁ H.loops η 6 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      have q1 : GE.quarkLineMat t₂ H.loops η 1 = GE.quarkLineMat t₁ H.loops η 1 := by
        rw [e]; simp only [GE.quarkLineMat, hres] <;> rfl
      rw [hs, q6, q1]
    simp only [Bool.cond_true, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, hkf,
      CtGraphs.colorFactorD_factorTerm, Matrix.cons_val_one, Matrix.cons_val_zero, C1, C2, hS]
    rfl

/-- **[R.15a.3.p3.h5zz87] Gluon marks of `T₁V` on the line `3`–`4`** on `vertexRightQ a f` (mirror
of [R.15a.3.p3.h5z8]): `hardAttach {0, 3} = {6, 9, 10}`, so the end `9` is K-marked and `4` keeps
the base mark. -/
theorem vertexRightQ_gnum (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexRightQ a f)}
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) :
    t₁.gnum 9 = .kGluon ∧ t₁.gnum 4 = b.gnum 4 := by
  rw [(vertexRightQ_approxTerm a f b).2, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at h₁
  subst h₁
  cases a <;> constructor <;>
    simp (config := {decide := true}) [addPair, kGluonsExcept, hardAttach, onShellHard, momProj,
      FieldKind.dual]

/-- **[R.15a.3.p3.h5zz87] The gluon `3`–`4` in `T₁V` and `T₀T₁V`** on `vertexRightQ a f` (mirror of
[R.15a.3.p3.h5z9]): the single K-gluon term of [R.15a.3.p3.h5z7] at `4`, now on the right of the
cut (`sideConj false`, `feynmanDenom false`). -/
theorem vertexRightQ_gluonTermsD_line34 (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexRightQ a f)}
    (hb : b.pairProj = []) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (hg : b.gnum 4 ≠ .kGluon)
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) :
    (GE.gluonTermsD t₁ H η 4 =
      [(Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t₁ H 4) η *
          (1 / (LC.dot wilsonDir (GE.lcNeg (t₁.propMom 4 H.loops)) : ℂ)),
        .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) (GE.momLine t₁ H 4 (t₁.propMom 4 H.loops))))]) ∧
    GE.gluonTermsD t₂ H η 4 =
      [(Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t₂ H 4) η *
          (1 / (LC.dot wilsonDir (GE.lcNeg (t₂.propMom 4 H.loops)) : ℂ)),
        .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) (GE.momLine t₂ H 4 (t₂.propMom 4 H.loops))))] := by
  have e := vertexRightQ_nested_term a f hb h₀ h₁ h₂
  obtain ⟨g9, g4⟩ := vertexRightQ_gnum a f h₁
  have hg1 : t₁.gnum 4 ≠ .kGluon := g4 ▸ hg
  have hp : (CtGraphs.vertexRightQ a f).g.pair 4 = 9 := rfl
  have hc : GE.Canon.isCut (CtGraphs.vertexRightQ a f) 4 = false := rfl
  have hs : (CtGraphs.vertexRightQ a f).side ((CtGraphs.vertexRightQ a f).g.vtx 4) = false := rfl
  have k1 := GE.gluonTermsD_kGluon_pair t₁ H η 4 hc hg1 (hp ▸ g9)
  have k2 := GE.gluonTermsD_kGluon_pair t₂ H η 4 hc (by rw [e]; exact hg1)
    (by rw [e, hp]; exact g9)
  rw [hs] at k1 k2
  exact ⟨k1, k2⟩

end DISFact
