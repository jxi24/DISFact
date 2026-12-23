-- superseded by Q-TLEG (#211), not built
-- Lemmas moved verbatim out of `DISFact.Assembly.UVCatEarsCtFGScale`: `η`-scaling of the four `ctQuark` FG skeletons,
-- which violate `no_target_leg`. To rebuild, pass `Term.res = none` to [h2w33] (hypothesis `hres`, added 2026-12-23).
import DISFact.Assembly.UVCatEarsCtFGScale

namespace DISFact

namespace CtGraphs

open DISFact.GE Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2w34] `η`-scaling for `catEarsCtQuarkLeftFG`** (skeleton routing): the open
chains are `[[0, 8, 4], [2, 6]]`; the one uncut line has the chain half-edge `8` (left of the cut). -/
theorem preIntegrandD_catEarsCtQuarkLeftFG_eta_base (f g : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (R : MomentumRouting (catEarsCtQuarkLeftFG f g))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (η : ℝ) (d : ℂ)
    (hs : sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 / Model.SM.feynmanDenom true
        (sqD (Term.base k R) ⟨0, L, 0, true⟩ 8) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeftFG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 8, 4], [2, 6]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  exact preIntegrandD_eta_of_one_uncut _ _ rfl η _ 0 8 (by simpa [Term.base] using hk) (hR R).1
    hch hT (Term.factorTerm_base k R) hg (by simp) (by simp) (by simp [Canon.isCut])
    (by
      intro hs hh h hm hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> simp_all [Canon.isCut])
    (fun c => by simp) hs d

/-- **[R.15a.3.E.h2w34] `η`-scaling for `catEarsCtQuarkLeft'FG`** (skeleton routing): the open
chains are `[[0, 4, 8], [2, 6]]`; the one uncut line has the chain half-edge `4` (left of the cut). -/
theorem preIntegrandD_catEarsCtQuarkLeft'FG_eta_base (f g : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (R : MomentumRouting (catEarsCtQuarkLeft'FG f g))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (η : ℝ) (d : ℂ)
    (hs : sqD (Term.base k R) ⟨0, L, 0, true⟩ 4 ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 4 / Model.SM.feynmanDenom true
        (sqD (Term.base k R) ⟨0, L, 0, true⟩ 4) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeft'FG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4, 8], [2, 6]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  exact preIntegrandD_eta_of_one_uncut _ _ rfl η _ 0 4 (by simpa [Term.base] using hk) (hR R).1
    hch hT (Term.factorTerm_base k R) hg (by simp) (by simp) (by simp [Canon.isCut])
    (by
      intro hs hh h hm hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> simp_all [Canon.isCut])
    (fun c => by simp) hs d

/-- **[R.15a.3.E.h2w34] `η`-scaling for `catEarsCtQuarkRightFG`** (skeleton routing): the open
chains are `[[0, 4], [2, 8, 6]]`; the one uncut line has the chain half-edge `8` (right of the cut). -/
theorem preIntegrandD_catEarsCtQuarkRightFG_eta_base (f g : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (R : MomentumRouting (catEarsCtQuarkRightFG f g))
    (L : FullLoop (catEarsCtQuarkRightFG f g)) (η : ℝ) (d : ℂ)
    (hs : sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 8 / Model.SM.feynmanDenom false
        (sqD (Term.base k R) ⟨0, L, 0, true⟩ 8) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRightFG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 8, 6]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  exact preIntegrandD_eta_of_one_uncut _ _ rfl η _ 0 8 (by simpa [Term.base] using hk) (hR R).1
    hch hT (Term.factorTerm_base k R) hg (by simp) (by simp) (by simp [Canon.isCut])
    (by
      intro hs hh h hm hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> simp_all [Canon.isCut])
    (fun c => by simp) hs d

/-- **[R.15a.3.E.h2w34] `η`-scaling for `catEarsCtQuarkRight'FG`** (skeleton routing): the open
chains are `[[0, 4], [2, 6, 8]]`; the one uncut line has the chain half-edge `6` (right of the cut). -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_eta_base (f g : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (R : MomentumRouting (catEarsCtQuarkRight'FG f g))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (η : ℝ) (d : ℂ)
    (hs : sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      sqD (Term.base k R) ⟨0, L, 0, true⟩ 6 / Model.SM.feynmanDenom false
        (sqD (Term.base k R) ⟨0, L, 0, true⟩ 6) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRight'FG_ctInputs f g k hk
  have hch : openChains (Term.base k R) = some [[0, 4], [2, 6, 8]] := by
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
        findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  exact preIntegrandD_eta_of_one_uncut _ _ rfl η _ 0 6 (by simpa [Term.base] using hk) (hR R).1
    hch hT (Term.factorTerm_base k R) hg (by simp) (by simp) (by simp [Canon.isCut])
    (by
      intro hs hh h hm hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> simp_all [Canon.isCut])
    (fun c => by simp) hs d


/-- **[R.15a.3.E.h2w35]** At `lsq = 0` the squared momentum of a line is real. -/
theorem sqD_lsq_zero_re {Γ₀ : CutGraph nf} (u : Term Γ₀) (dir : Fin Γ₀.g.loops → ℤ)
    (L : FullLoop Γ₀) (x : Bool) (h : Fin Γ₀.g.nH) :
    ((sqD u ⟨dir, L, 0, x⟩ h).re : ℂ) = sqD u ⟨dir, L, 0, x⟩ h := by
  simp [sqD]

/-- **[R.15a.3.E.h2w36] `hscale` of [R.15a.3.E.h2w22] for `catEarsCtQuarkLeftFG`, any labelling**:
with `s = p²` of the uncut line `8` of the unrelabelled term (real at `lsq = 0`), off `s = 0` the
pre-integrand at `η` is `s/(s ± iη)` times the one at `η = 0`. -/
theorem preIntegrandD_catEarsCtQuarkLeftFG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (η : ℝ) (d : ℂ)
    (hs : (sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8).re ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8).re : ℂ) / Model.SM.feynmanDenom true
        ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8).re : ℂ) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  have hs' : sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8 ≠ 0 := by
    rw [← sqD_lsq_zero_re]; exact_mod_cast hs
  rw [preIntegrandD_catEarsCtQuarkLeftFG_unrelabel f g σV σH k hk R L η d,
    preIntegrandD_catEarsCtQuarkLeftFG_unrelabel f g σV σH k hk R L 0 d, sqD_lsq_zero_re]
  exact preIntegrandD_catEarsCtQuarkLeftFG_eta_base f g k hk R.unrelabel L η d hs'

/-- **[R.15a.3.E.h2w36] `hscale` of [R.15a.3.E.h2w22] for `catEarsCtQuarkLeft'FG`, any labelling**:
with `s = p²` of the uncut line `4` of the unrelabelled term (real at `lsq = 0`), off `s = 0` the
pre-integrand at `η` is `s/(s ± iη)` times the one at `η = 0`. -/
theorem preIntegrandD_catEarsCtQuarkLeft'FG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (η : ℝ) (d : ℂ)
    (hs : (sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 4).re ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 4).re : ℂ) / Model.SM.feynmanDenom true
        ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 4).re : ℂ) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  have hs' : sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 4 ≠ 0 := by
    rw [← sqD_lsq_zero_re]; exact_mod_cast hs
  rw [preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel f g σV σH k hk R L η d,
    preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel f g σV σH k hk R L 0 d, sqD_lsq_zero_re]
  exact preIntegrandD_catEarsCtQuarkLeft'FG_eta_base f g k hk R.unrelabel L η d hs'

/-- **[R.15a.3.E.h2w36] `hscale` of [R.15a.3.E.h2w22] for `catEarsCtQuarkRightFG`, any labelling**:
with `s = p²` of the uncut line `8` of the unrelabelled term (real at `lsq = 0`), off `s = 0` the
pre-integrand at `η` is `s/(s ± iη)` times the one at `η = 0`. -/
theorem preIntegrandD_catEarsCtQuarkRightFG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRightFG f g)) (η : ℝ) (d : ℂ)
    (hs : (sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8).re ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8).re : ℂ) / Model.SM.feynmanDenom false
        ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8).re : ℂ) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  have hs' : sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 8 ≠ 0 := by
    rw [← sqD_lsq_zero_re]; exact_mod_cast hs
  rw [preIntegrandD_catEarsCtQuarkRightFG_unrelabel f g σV σH k hk R L η d,
    preIntegrandD_catEarsCtQuarkRightFG_unrelabel f g σV σH k hk R L 0 d, sqD_lsq_zero_re]
  exact preIntegrandD_catEarsCtQuarkRightFG_eta_base f g k hk R.unrelabel L η d hs'

/-- **[R.15a.3.E.h2w36] `hscale` of [R.15a.3.E.h2w22] for `catEarsCtQuarkRight'FG`, any labelling**:
with `s = p²` of the uncut line `6` of the unrelabelled term (real at `lsq = 0`), off `s = 0` the
pre-integrand at `η` is `s/(s ± iη)` times the one at `η = 0`. -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (η : ℝ) (d : ℂ)
    (hs : (sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 6).re ≠ 0) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 6).re : ℂ) / Model.SM.feynmanDenom false
        ((sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 6).re : ℂ) η *
        preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 d := by
  have hs' : sqD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ 6 ≠ 0 := by
    rw [← sqD_lsq_zero_re]; exact_mod_cast hs
  rw [preIntegrandD_catEarsCtQuarkRight'FG_unrelabel f g σV σH k hk R L η d,
    preIntegrandD_catEarsCtQuarkRight'FG_unrelabel f g σV σH k hk R L 0 d, sqD_lsq_zero_re]
  exact preIntegrandD_catEarsCtQuarkRight'FG_eta_base f g k hk R.unrelabel L η d hs'

/-- **[R.15a.3.E.h2w37] `hex0` for `catEarsCtQuarkLeftFG` up to measurability and integrability** ([R.15a.3.E.h2w22]
with `hscale` from [R.15a.3.E.h2w36]): if `s = p²` of the uncut line `8` at the hard map is
measurable with null zero set and the `η = 0` integrand is integrable, the `η → 0⁺` limit of the
`ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkLeftFG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH))) [MeasureTheory.SFinite μ]
    (hsm : Measurable fun z : LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 8).re)
    (hnull : ∀ᵐ z ∂(μ.prod MeasureTheory.volume), (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 8).re ≠ 0)
    (hint : MeasureTheory.Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      (μ.prod MeasureTheory.volume)) :
    Filter.Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂μ)) :=
  tendsto_integral_termEvalDAt_of_one_denom (Term.base k R)
    (virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsCtQuarkLeftFG f g) σV σH) k R) μ true
    (fun ℓ m => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 ℓ m).1, 0, true⟩ 8).re) hsm hnull
    (fun ℓ m η _ hs => preIntegrandD_catEarsCtQuarkLeftFG_eta f g σV σH k hk R _ η 4 hs) hint

/-- **[R.15a.3.E.h2w37] `hex0` for `catEarsCtQuarkLeft'FG` up to measurability and integrability** ([R.15a.3.E.h2w22]
with `hscale` from [R.15a.3.E.h2w36]): if `s = p²` of the uncut line `4` at the hard map is
measurable with null zero set and the `η = 0` integrand is integrable, the `η → 0⁺` limit of the
`ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkLeft'FG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH))) [MeasureTheory.SFinite μ]
    (hsm : Measurable fun z : LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 4).re)
    (hnull : ∀ᵐ z ∂(μ.prod MeasureTheory.volume), (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 4).re ≠ 0)
    (hint : MeasureTheory.Integrable (fun z : LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      (μ.prod MeasureTheory.volume)) :
    Filter.Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂μ)) :=
  tendsto_integral_termEvalDAt_of_one_denom (Term.base k R)
    (virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsCtQuarkLeft'FG f g) σV σH) k R) μ true
    (fun ℓ m => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 ℓ m).1, 0, true⟩ 4).re) hsm hnull
    (fun ℓ m η _ hs => preIntegrandD_catEarsCtQuarkLeft'FG_eta f g σV σH k hk R _ η 4 hs) hint

/-- **[R.15a.3.E.h2w37] `hex0` for `catEarsCtQuarkRightFG` up to measurability and integrability** ([R.15a.3.E.h2w22]
with `hscale` from [R.15a.3.E.h2w36]): if `s = p²` of the uncut line `8` at the hard map is
measurable with null zero set and the `η = 0` integrand is integrable, the `η → 0⁺` limit of the
`ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkRightFG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH))) [MeasureTheory.SFinite μ]
    (hsm : Measurable fun z : LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 8).re)
    (hnull : ∀ᵐ z ∂(μ.prod MeasureTheory.volume), (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 8).re ≠ 0)
    (hint : MeasureTheory.Integrable (fun z : LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      (μ.prod MeasureTheory.volume)) :
    Filter.Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂μ)) :=
  tendsto_integral_termEvalDAt_of_one_denom (Term.base k R)
    (virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsCtQuarkRightFG f g) σV σH) k R) μ false
    (fun ℓ m => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 ℓ m).1, 0, true⟩ 8).re) hsm hnull
    (fun ℓ m η _ hs => preIntegrandD_catEarsCtQuarkRightFG_eta f g σV σH k hk R _ η 4 hs) hint

/-- **[R.15a.3.E.h2w37] `hex0` for `catEarsCtQuarkRight'FG` up to measurability and integrability** ([R.15a.3.E.h2w22]
with `hscale` from [R.15a.3.E.h2w36]): if `s = p²` of the uncut line `6` at the hard map is
measurable with null zero set and the `η = 0` integrand is integrable, the `η → 0⁺` limit of the
`ε = 0` tree integral is the `η = 0` integral. -/
theorem tendsto_integral_catEarsCtQuarkRight'FG_eta (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH))) [MeasureTheory.SFinite μ]
    (hsm : Measurable fun z : LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 6).re)
    (hnull : ∀ᵐ z ∂(μ.prod MeasureTheory.volume), (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 6).re ≠ 0)
    (hint : MeasureTheory.Integrable (fun z : LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH) ×
      (FreeLoop (Term.base k R) → ℝ) => (cutJac (Term.base k R) z.1 : ℂ) *
      (((hardMap (Term.base k R) 0 0 z.1 z.2).2 : ℂ) * preIntegrandD (Term.base k R)
        ⟨0, (hardMap (Term.base k R) 0 0 z.1 z.2).1, 0, true⟩ 0 4))
      (μ.prod MeasureTheory.volume)) :
    Filter.Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 ∂μ)) :=
  tendsto_integral_termEvalDAt_of_one_denom (Term.base k R)
    (virtFree_base_of_tgtCover (tgtCover_relabel (tgtCover_catEarsCtQuarkRight'FG f g) σV σH) k R) μ false
    (fun ℓ m => (sqD (Term.base k R.unrelabel)
        ⟨0, (hardMap (Term.base k R) 0 0 ℓ m).1, 0, true⟩ 6).re) hsm hnull
    (fun ℓ m η _ hs => preIntegrandD_catEarsCtQuarkRight'FG_eta f g σV σH k hk R _ η 4 hs) hint

end CtGraphs

end DISFact
