import DISFact.Graphs.GraphExpr

/-!
# Pair-projected DIS terms in the `d`-dimensional evaluator (B61 option (a))

The project lead decided on 2026-12-09 (B61 option (a)) to extend [GE.15] to DIS terms with a quark
pair projection, the region terms `C_R Γ` of [RG.11.d8], so that their `d`-dimensional value
matches the four-dimensional [GE.14]. The definitions [GE.E24u]–[GE.E24x], [GE.E26c] live in
`GraphExpr.lean` (they precede [GE.E26b], whose fallback is now [GE.E26c]). This file has their
lemmas:
* [GE.15.pp1]: the spin part [GE.E24v] is the four-dimensional [GE.E10c] without its colour `δ`s;
* [GE.15.pp2]–[GE.15.pp5]: scope of [GE.E24u] (no projection, ghost vertices, dependence on the
  term only through `pairProj` and `kin.pdf`);
* [GE.15.pp6]–[GE.15.pp8]: on a DIS term with a pair projection, [GE.E26] is [GE.E26c], which is
  `0` outside the scope of [GE.E24u].
The check on the handbag region term is in `PairChainDExamples.lean`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.pp1]** The four-dimensional quark pair-projection factor [GE.E10c] is the spin part
[GE.E24v] of its fermion-flow orientation [GE.E10c.h1] at the assignment's spin labels times the
colour `δ`s of the two lines.

Old → new (Q-B61-antiq (a), project lead 2026-12-11; helper statement adjusted): old right side
`pairSpinFactor … (.quark hL hR) * …` (false for antiquark targets after the change of [GE.E10c])
→ `pairSpinFactor … (pairFlow (.quark hL hR)) * …`; the same for quark targets. -/
theorem pairFactor_quark_eq (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (hL hR : Fin Γ.g.nH) :
    pairFactor t σ ℓ η (.quark hL hR) =
      pairSpinFactor t ℓ η (fun k => spin4 (Γ.g.field k) (σ k).1) (pairFlow (.quark hL hR)) *
        ((if col3 (Γ.g.field (Γ.g.pair hL)) (σ (Γ.g.pair hL)).2 = col3 (Γ.g.field hL) (σ hL).2
            then 1 else 0) *
          (if col3 (Γ.g.field (Γ.g.pair hR)) (σ (Γ.g.pair hR)).2 = col3 (Γ.g.field hR) (σ hR).2
            then 1 else 0)) := by
  simp only [pairFactor, pairFlow]
  split <;> simp only [quarkPairFactor, pairSpinFactor] <;> ring

/-- **[GE.15.pp2]** A term without pair projection is outside the scope of [GE.E24u]. -/
theorem pairChain_of_pairProj_nil (t : Term Γ) (h : t.pairProj = []) : pairChain t = none := by
  simp [pairChain, h]

/-- **[GE.15.pp3]** [GE.E24] reads a term only through its pair projections and its PDF
kinematics. -/
theorem openChain_congr (t u : Term Γ) (hp : t.pairProj = u.pairProj)
    (hk : t.kin.pdf = u.kin.pdf) : openChain t = openChain u := by
  unfold openChain
  rw [hp, hk]

/-- **[GE.15.pp4]** A term with a pair projection is outside the scope of [GE.E24] (the copy of
[R.15a.3.p2a] below `Assembly`). -/
theorem openChain_eq_none_of_pairProj (t : Term Γ) (h : t.pairProj ≠ []) :
    openChain t = none := by
  have he : t.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
  unfold openChain
  split
  · rfl
  · split
    · rfl
    · simp [he]

/-- **[GE.15.pp5]** A term whose graph has a ghost vertex is outside the scope of [GE.E24u]. -/
theorem pairChain_eq_none_of_ghost (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost) : pairChain t = none := by
  have hc : openChain { t with pairProj := [] } = none := by
    unfold openChain
    split
    · rfl
    · split
      · rfl
      · rw [ite_eq_right_iff]
        intro h
        exfalso
        have hall := (Bool.and_eq_true _ _ ▸ h).2
        rw [List.all_eq_true] at hall
        have := hall v (List.mem_finRange v)
        simp [hv] at this
  unfold pairChain
  split
  · rfl
  · rw [hc]

/-- **[GE.15.g1]** A vertex that is not a `ggg` vertex is not target-fed [GE.E24g1]. -/
theorem gggTargetFed_of_ne (onChain : Fin Γ.g.nV → Bool) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v ≠ .ggg) : gggTargetFed onChain v = false := by
  simp [gggTargetFed, hv]

/-- **[GE.15.g1]** Without a gluon half-edge paired with the target, no vertex is target-fed
[GE.E24g1]. -/
theorem gggTargetFed_of_noFed
    (hfed : ∀ h, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target → Γ.g.field h ≠ .gluon)
    (onChain : Fin Γ.g.nV → Bool) (v : Fin Γ.g.nV) : gggTargetFed onChain v = false := by
  unfold gggTargetFed
  by_contra hc
  simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
  obtain ⟨⟨-, hlen⟩, hall⟩ := hc
  have hpos : 0 < ((hList Γ v).filter fun h =>
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target).length := by
    have := beq_iff_eq.mp hlen
    omega
  obtain ⟨h, hh⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter] at hh
  have hg := List.all_eq_true.mp hall h hh.1
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  exact hfed h (beq_iff_eq.mp hh.2) hg.1

/-- **[GE.15.g2]** A term with a pair projection is outside the scope of [GE.E24g1]. -/
theorem openChainG_eq_none_of_pairProj (t : Term Γ) (h : t.pairProj ≠ []) :
    openChainG t = none := by
  have he : t.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
  unfold openChainG
  split
  · rfl
  · split
    · rfl
    · simp [he]

/-- **[GE.15.g2]** A term whose graph has a vertex that is neither the target, nor of a chain
kind, nor `ggg` (e.g. a ghost vertex) is outside the scope of [GE.E24g1]. -/
theorem openChainG_eq_none_of_kind (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost ∨ Γ.g.kind v = .gggg) : openChainG t = none := by
  unfold openChainG
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right_iff]
      intro h
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ h).2
      rw [List.all_eq_true] at hall
      have := hall v (List.mem_finRange v)
      rcases hv with hv | hv <;> simp [hv, gggTargetFed] at this

/-- **[GE.15.g2]** A term without a gluon half-edge paired with the target (e.g. a quark-like
target) is outside the scope of [GE.E24g1]. -/
theorem openChainG_eq_none_of_noFed (t : Term Γ)
    (hfed : ∀ h, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target → Γ.g.field h ≠ .gluon) :
    openChainG t = none := by
  unfold openChainG
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right_iff]
      intro h
      exfalso
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨-, hany⟩, hall⟩ := h
      obtain ⟨v, -, hv⟩ := List.any_eq_true.mp hany
      have hv' : Γ.g.kind v = .ggg := beq_iff_eq.mp hv
      have := List.all_eq_true.mp hall v (List.mem_finRange v)
      simp [hv', gggTargetFed_of_noFed hfed] at this

/-- **[GE.15.pp6]** Outside the scopes of [GE.E24u] and [GE.E24g1] the pair-projected
pre-integrand [GE.E26c] is `0` (old: outside [GE.E24u]; B85 (A) added the fallback [GE.E26g]). -/
theorem preIntegrandPPD_of_pairChain_none (t : Term Γ) (h : pairChain t = none)
    (hg : openChainG t = none) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandPPD t H η d = 0 := by
  simp [preIntegrandPPD, h, preIntegrandGD, hg]

/-- **[GE.15.pp7]** On a DIS term with a pair projection, [GE.E26] is the pair-projected
pre-integrand [GE.E26c] (replaces [R.15a.3.p2b], whose value `0` held only before B61 (a)). -/
theorem preIntegrandD_of_pairProj (t : Term Γ) (hpdf : t.kin.pdf = none)
    (h : t.pairProj ≠ []) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandPPD t H η d := by
  have he : t.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
  have hcs : openChains t = none := by
    unfold openChains
    split
    · rfl
    · simp [he]
  simp [preIntegrandD, preIntegrandMCD, hpdf, openChain_eq_none_of_pairProj t h, hcs]

/-- **[GE.15.pp8]** A DIS term with a pair projection outside the scope of [GE.E24u] (a gluon
projection, projections off the chain or not strictly nested, the reversed flow of an antiquark
target off the target lines, or an unprojected term outside [GE.E24]) has `d`-dimensional
pre-integrand `0`. -/
theorem preIntegrandD_of_pairProj_of_pairChain_none (t : Term Γ) (hpdf : t.kin.pdf = none)
    (h : t.pairProj ≠ []) (hc : pairChain t = none) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = 0 := by
  rw [preIntegrandD_of_pairProj t hpdf h, preIntegrandPPD_of_pairChain_none t hc
    (openChainG_eq_none_of_pairProj t h)]

end GE

end DISFact
