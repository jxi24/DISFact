import DISFact.Graphs.PairChainNest

/-!
# Pair projections along the quark flow (Q-B61-antiq (a), project lead 2026-12-11)

The quark pair projection [GE.E10c] and its `d`-dimensional versions [GE.E26d], [GE.E24y1] /
[GE.E26e] read a projection `.quark hL hR` in its fermion-flow orientation [GE.E10c.h1]: the first
half-edge is the `A` end where the quark leaves `A`, whichever side of the cut. For antiquark
targets (`hL` an antiquark half-edge, Q-G8) this swaps `hL` and `hR`. This file has:
* [GE.15.pf1]–[GE.15.pf4]: the values for quark targets are unchanged (old form = new form), for
  antiquark targets they are the old form with `hL`, `hR` swapped;
* [GE.15.pf5], [GE.15.pf7]: the hard contraction of [GE.E26d] is `tr(M γ⁻/2)` along the quark flow
  for both targets;
* [GE.15.pf6]: [GE.E26d] is unchanged for quark targets.
The antiquark-target example off the target lines is [GE.15.pf8] (`PairFlowExamples.lean`).
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.pf0]** [GE.E10c.h1] on a quark projection, as a match on the field of `hL`. -/
theorem pairFlow_quark (hL hR : Fin Γ.g.nH) :
    pairFlow (.quark hL hR) =
      match Γ.g.field hL with
      | .antiquark _ => .quark hR hL
      | _ => .quark hL hR := rfl

/-- **[GE.15.pf0a]** [GE.E10c] on a quark projection, as a match on the field of `hL`. -/
theorem pairFactor_quark (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (hL hR : Fin Γ.g.nH) :
    pairFactor t σ ℓ η (.quark hL hR) =
      match Γ.g.field hL with
      | .antiquark _ => quarkPairFactor t σ ℓ η hR hL
      | _ => quarkPairFactor t σ ℓ η hL hR := rfl

/-- **[GE.15.pf3]** For a quark target (`hL` not an antiquark half-edge) the fermion-flow
orientation [GE.E10c.h1] is the projection itself. -/
theorem pairFlow_quark_of_not_antiquark (hL hR : Fin Γ.g.nH)
    (h : ∀ f, Γ.g.field hL ≠ .antiquark f) : pairFlow (.quark hL hR) = .quark hL hR := by
  rw [pairFlow_quark]
  split
  · simp_all
  · rfl

/-- **[GE.15.pf3a]** For an antiquark target (`hL` an antiquark half-edge) the fermion-flow
orientation [GE.E10c.h1] swaps the two `A` ends. -/
theorem pairFlow_quark_of_antiquark (hL hR : Fin Γ.g.nH) (f : Fin nf)
    (h : Γ.g.field hL = .antiquark f) : pairFlow (.quark hL hR) = .quark hR hL := by
  rw [pairFlow_quark, h]

/-- **[GE.15.pf1] Quark targets: [GE.E10c] is unchanged** by Q-B61-antiq (a): for `hL` not an
antiquark half-edge, the quark pair-projection factor is the old form
`(γ⁻/2)[pair hL, pair hR] · (L(pair hR) · γ⁺/2 · L(hL))[hR, hL]` times the colour `δ`s. -/
theorem pairFactor_quark_of_not_antiquark (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (hL hR : Fin Γ.g.nH) (h : ∀ f, Γ.g.field hL ≠ .antiquark f) :
    pairFactor t σ ℓ η (.quark hL hR) =
      let sp : Fin Γ.g.nH → Fin 4 := fun k => spin4 (Γ.g.field k) (σ k).1
      let cl : Fin Γ.g.nH → Fin 3 := fun k => col3 (Γ.g.field k) (σ k).2
      let gm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
      let gp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
      gm (sp (Γ.g.pair hL)) (sp (Γ.g.pair hR)) *
        (quarkLineMat t ℓ η (Γ.g.pair hR) * gp * quarkLineMat t ℓ η hL) (sp hR) (sp hL) *
        (if cl (Γ.g.pair hL) = cl hL then 1 else 0) *
          (if cl (Γ.g.pair hR) = cl hR then 1 else 0) := by
  have e : pairFactor t σ ℓ η (.quark hL hR) = quarkPairFactor t σ ℓ η hL hR := by
    rw [pairFactor_quark]
    split
    · simp_all
    · rfl
  rw [e]
  simp only [quarkPairFactor]

/-- **[GE.15.pf2] Antiquark targets: [GE.E10c] along the quark flow.** For `hL` an antiquark
half-edge (the quark enters `A` at `hL` and leaves `A` at `hR`), the quark pair-projection factor
is the fermion-flow trace form `(γ⁻/2)[pair hR, pair hL] · (L(pair hL) · γ⁺/2 · L(hR))[hL, hR]`
times the colour `δ`s: both line matrices [GE.E10a] are taken at outgoing quark half-edges. -/
theorem pairFactor_quark_of_antiquark (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (hL hR : Fin Γ.g.nH) (f : Fin nf) (h : Γ.g.field hL = .antiquark f) :
    pairFactor t σ ℓ η (.quark hL hR) =
      let sp : Fin Γ.g.nH → Fin 4 := fun k => spin4 (Γ.g.field k) (σ k).1
      let cl : Fin Γ.g.nH → Fin 3 := fun k => col3 (Γ.g.field k) (σ k).2
      let gm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
      let gp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
      gm (sp (Γ.g.pair hR)) (sp (Γ.g.pair hL)) *
        (quarkLineMat t ℓ η (Γ.g.pair hL) * gp * quarkLineMat t ℓ η hR) (sp hL) (sp hR) *
        (if cl (Γ.g.pair hR) = cl hR then 1 else 0) *
          (if cl (Γ.g.pair hL) = cl hL then 1 else 0) := by
  have e : pairFactor t σ ℓ η (.quark hL hR) = quarkPairFactor t σ ℓ η hR hL := by
    rw [pairFactor_quark, h]
  rw [e]
  simp only [quarkPairFactor]

/-- **[GE.15.pf4] Quark targets: [GE.E24y1] is unchanged** by Q-B61-antiq (a): for `hL` not an
antiquark half-edge, the chain positions of `.quark hL hR` are the old ones (`hL` at `h_a`,
`pair hR` at `h_b`, `a < b`). -/
theorem pairPos_quark_of_not_antiquark (hs : List (Fin Γ.g.nH)) (hL hR : Fin Γ.g.nH)
    (h : ∀ f, Γ.g.field hL ≠ .antiquark f) :
    pairPos hs (.quark hL hR) =
      if hs.contains hL && hs.contains (Γ.g.pair hR) &&
          decide (hs.idxOf hL < hs.idxOf (Γ.g.pair hR))
      then some (hs.idxOf hL, hs.idxOf (Γ.g.pair hR)) else none := by
  have e : pairPos hs (.quark hL hR) = pairPosAt hs hL hR := by
    show (match pairFlow (.quark hL hR) with
      | .quark hO hI => pairPosAt hs hO hI
      | .gluon _ _ => none) = _
    rw [pairFlow_quark_of_not_antiquark hL hR h]
  rw [e]
  rfl

/-- **[GE.15.pf4a] Antiquark targets: [GE.E24y1] along the quark flow**: for `hL` an antiquark
half-edge, the chain positions of `.quark hL hR` are those of `hR` (where the quark leaves `A`)
and `pair hL` (old: `none` whenever `hL` is not on the chain before `pair hR`). -/
theorem pairPos_quark_of_antiquark (hs : List (Fin Γ.g.nH)) (hL hR : Fin Γ.g.nH) (f : Fin nf)
    (h : Γ.g.field hL = .antiquark f) :
    pairPos hs (.quark hL hR) =
      if hs.contains hR && hs.contains (Γ.g.pair hL) &&
          decide (hs.idxOf hR < hs.idxOf (Γ.g.pair hL))
      then some (hs.idxOf hR, hs.idxOf (Γ.g.pair hL)) else none := by
  have e : pairPos hs (.quark hL hR) = pairPosAt hs hR hL := by
    show (match pairFlow (.quark hL hR) with
      | .quark hO hI => pairPosAt hs hO hI
      | .gluon _ _ => none) = _
    rw [pairFlow_quark_of_antiquark hL hR f h]
  rw [e]
  rfl

/-- **[GE.15.pf5] The hard contraction of [GE.E26d] is a trace along the quark flow**: for a
projection `.quark hO hI` in fermion-flow orientation (`hO` where the quark leaves `A`, `hI` where
it enters `A`), with the hard labels `u` at `pair hI` (the end of the hard flow, `h_k`) and `v` at
`pair hO` (`pair h₀`), the double sum of [GE.E26d] is `tr(M γ⁻/2)` times the collinear factor
`(L(pair hI) · γ⁺/2 · L(hO))[hI, hO]` at the remaining labels (the four half-edges distinct). -/
theorem sum_pairSpinFactor_update (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ) (μT : Fin Γ.g.nH → Fin 4)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hO hI : Fin Γ.g.nH)
    (h1 : Γ.g.pair hI ≠ Γ.g.pair hO) (h2 : hI ≠ Γ.g.pair hI) (h3 : hI ≠ Γ.g.pair hO)
    (h4 : hO ≠ Γ.g.pair hI) (h5 : hO ≠ Γ.g.pair hO) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t ℓ η
        (Function.update (Function.update μT (Γ.g.pair hI) u) (Γ.g.pair hO) v) (.quark hO hI) =
      Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (quarkLineMat t ℓ η (Γ.g.pair hI) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) *
          quarkLineMat t ℓ η hO) (μT hI) (μT hO) := by
  simp only [pairSpinFactor, Function.update_apply, h1, h2, h3, h4, h5, ite_true, ite_false,
    eq_self_iff_true]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **[GE.15.pf7] Antiquark targets: the hard contraction of [GE.E26d] is `tr(M γ⁻/2)`** (old:
the transposed contraction `Σ M[u,v] (γ⁻/2)[u,v]`). For `hL` an antiquark half-edge the chain
starts at `h₀ = hR` and ends at `h_k = pair hL`; with the labels of [GE.E26d] the contraction with
the fermion-flow orientation of `.quark hL hR` is [GE.15.pf5] for `(hO, hI) = (hR, hL)`. -/
theorem sum_pairSpinFactor_pairFlow_of_antiquark (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (μT : Fin Γ.g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ) (hL hR : Fin Γ.g.nH) (f : Fin nf)
    (h : Γ.g.field hL = .antiquark f)
    (h1 : Γ.g.pair hL ≠ Γ.g.pair hR) (h2 : hL ≠ Γ.g.pair hL) (h3 : hL ≠ Γ.g.pair hR)
    (h4 : hR ≠ Γ.g.pair hL) (h5 : hR ≠ Γ.g.pair hR) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t ℓ η
        (Function.update (Function.update μT (Γ.g.pair hL) u) (Γ.g.pair hR) v)
          (pairFlow (.quark hL hR)) =
      Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (quarkLineMat t ℓ η (Γ.g.pair hL) * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) *
          quarkLineMat t ℓ η hR) (μT hL) (μT hR) := by
  rw [pairFlow_quark_of_antiquark hL hR f h]
  exact sum_pairSpinFactor_update t ℓ η μT M hR hL h1 h2 h3 h4 h5

/-- **[GE.15.pf6] Quark targets: [GE.E26d] is unchanged** by Q-B61-antiq (a): for a single
projection `.quark hL hR` with `hL` not an antiquark half-edge, the target-line pre-integrand is
the old body, with [GE.E24v] of the projection as stored. -/
theorem preIntegrandPPT_of_not_antiquark (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) (hL hR : Fin Γ.g.nH)
    (hp : t.pairProj = [.quark hL hR]) (h : ∀ f, Γ.g.field hL ≠ .antiquark f) :
    preIntegrandPPT t H η d hs vT =
      match hs.head?, hs.getLast? with
      | some h0, some hk =>
        let tE := t
        let t := t.factorTerm
        let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
        let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
        label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
            let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
            let M : Matrix (Fin 4) (Fin 4) ℂ :=
              (-ab.1) • pairHardMatD t H η d .metric hs μT +
                ab.2 • pairHardMatD t H η d .momenta hs μT
            colorFactorD t σ * targetFactor tE σ H.loops vT *
              ∑ u : Fin 4, ∑ v : Fin 4, M u v *
                pairSpinFactor tE H.loops η
                  (Function.update (Function.update μT hk u) (Γ.g.pair h0) v) (.quark hL hR)
      | _, _ => 0 := by
  unfold preIntegrandPPT
  rw [hp]
  cases hs.head? <;> cases hs.getLast? <;>
    simp only [pairFlow_quark_of_not_antiquark hL hR h]

end GE

end DISFact
