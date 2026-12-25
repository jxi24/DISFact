import DISFact.Assembly.UVCatEarsCtFGDCT
import DISFact.Graphs.BoostScaling

/-!
# [R.15a.3.E.h2w23]–[R.15a.3.E.h2w33] `η`-scaling of one uncut propagator

The `η`-dependence of a line of the `d`-dimensional pre-integrand is the scalar
`sideConj(i)/feynmanDenom(η)` of `quarkLineD` on uncut, non-target lines. This file shows that
the pipeline `flatMatD` (scheme `r = 2`) is linear in a scalar factor of its flat line, propagates
line scalars through `chainMatMD`, `multiChainAmpD` and `preIntegrandMCD`. The `ctQuark` FG instances
[R.15a.3.E.h2w34]–[R.15a.3.E.h2w37] are in `Archive/UVCatEarsCtFGScaleQTLEG.lean` (Q-TLEG).
-/

namespace DISFact

namespace Chain

variable {V : Type*}

/-- **[R.15a.3.E.h2w23]** The extra-dimension CDR step commutes with scaling the coefficient. -/
theorem cdrTermEps_fscale (n nb e₁ e₂ : V) (d μ : ℂ) (t : FTerm V) :
    cdrTermEps n nb e₁ e₂ d (fscale μ t) =
      (cdrTermEps n nb e₁ e₂ d t).map fun p => (p.1.map (fscale μ), p.2.map (fscale μ)) := by
  unfold cdrTermEps
  simp only [fscale_snd, fscale_fst]
  by_cases h0 : ltCount t.2 = 0
  · simp [h0]
  by_cases h1 : ltCount t.2 % 2 = 1
  · simp [h0, h1]
  by_cases h2 : ltCount t.2 = 2
  · simp only [h0, h1, h2, ite_false, ite_true]
    rcases splitLT2 t.2 with _ | ⟨L, M, R⟩
    · rfl
    · simp [fscale, mul_div_assoc]
  · simp [h0, h1, h2]

/-- **[R.15a.3.E.h2w23]** The `r = 2` pipeline commutes with scaling every coefficient. -/
theorem uncrossSplitEps_fscale (n nb e₁ e₂ : V) (d μ : ℂ) (ts : List (FTerm V)) :
    uncrossSplitEps n nb e₁ e₂ d (ts.map (fscale μ)) =
      (uncrossSplitEps n nb e₁ e₂ d ts).map
        fun p => (p.1.map (fscale μ), p.2.map (fscale μ)) := by
  have he : ∀ t : FTerm V, elimN d (fscale μ t).2.length (fscale μ t) =
      (elimN d t.2.length t).map (fscale μ) := fun t => by rw [fscale_snd, elimN_fscale]
  have hm : ∀ ts : List (FTerm V), (ts.map (fscale μ)).mapM (cdrTermEps n nb e₁ e₂ d) =
      (ts.mapM (cdrTermEps n nb e₁ e₂ d)).map
        (List.map fun p => (p.1.map (fscale μ), p.2.map (fscale μ))) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.mapM_cons, cdrTermEps_fscale, ih]
      rcases cdrTermEps n nb e₁ e₂ d t with _ | p <;>
        rcases ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | ps <;> rfl
  unfold uncrossSplitEps
  rw [hm]
  rcases ts.mapM (cdrTermEps n nb e₁ e₂ d) with _ | parts
  · rfl
  · have hl : ∀ l : List (FTerm V),
        (l.map (fscale μ)).flatMap (fun t => elimN d t.2.length t) =
        (l.flatMap fun t => elimN d t.2.length t).map (fscale μ) := by
      intro l
      simp only [List.flatMap_map, List.map_flatMap, he]
    have hf : ∀ g : List (FTerm V) × List (FTerm V) → List (FTerm V),
        (parts.map fun x => (g x).map (fscale μ)).flatten =
          (parts.map g).flatten.map (fscale μ) := by
      intro g
      rw [List.map_flatten, List.map_map]
      rfl
    simp only [Option.map_some, List.map_map, Function.comp_def]
    rw [hf (fun x => x.1), hf (fun x => x.2), hl, hl, ← List.map_append, List.all_map]
    simp only [Function.comp_def, fscale_snd]
    rw [apply_ite (Option.map _)]
    rfl

/-- **[R.15a.3.E.h2w23]** The value of a flat line is linear in a common scalar. -/
theorem eval_toWord_map_fscale [AddCommGroup V] [Module ℂ V] {d : ℂ} {A : Type*} [Ring A]
    [Algebra ℂ A] (D : DiracTraceRules d V A) (μ : ℂ) (ts : List (FTerm V)) :
    (toWord (ts.map (fscale μ))).eval D = μ • (toWord ts).eval D := by
  simp only [toWord, eval_wsum, List.map_map, Function.comp_def, DiracWord.eval_smul, fscale_fst,
    fscale_snd, mul_smul, List.smul_sum]

end Chain

namespace CtGraphs

open DISFact.GE Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2w24]** `fsmul` is the map of `fscale`. -/
theorem fsmul_eq_map {V : Type*} (c : ℂ) (ts : List (FTerm V)) :
    fsmul c ts = ts.map (fscale c) := rfl

/-- **[R.15a.3.E.h2w24]** A scalar on the left factor of a product of flat lines. -/
theorem fmul_fsmul_left {V : Type*} (c : ℂ) (ts us : List (FTerm V)) :
    fmul (fsmul c ts) us = fsmul c (fmul ts us) := by
  simp [fmul, fsmul, List.flatMap_map, List.map_flatMap, Function.comp_def, mul_assoc]

/-- **[R.15a.3.E.h2w24]** A scalar on the right factor of a product of flat lines. -/
theorem fmul_fsmul_right {V : Type*} (c : ℂ) (ts us : List (FTerm V)) :
    fmul ts (fsmul c us) = fsmul c (fmul ts us) := by
  simp [fmul, fsmul, List.map_flatMap, Function.comp_def, mul_left_comm]

/-- **[R.15a.3.E.h2w24]** Two scalars combine. -/
theorem fsmul_fsmul {V : Type*} (a b : ℂ) (ts : List (FTerm V)) :
    fsmul a (fsmul b ts) = fsmul (a * b) ts := by
  simp [fsmul, Function.comp_def, mul_assoc]

/-- **[R.15a.3.E.h2w24]** The scalar `1`. -/
theorem fsmul_one' {V : Type*} (ts : List (FTerm V)) : fsmul 1 ts = ts := by
  simp [fsmul]

/-- **[R.15a.3.E.h2w25] `flatMatD` is linear in a scalar factor** (scheme `r = 2`): zero
coefficients are filtered, and the CDR step and the pair elimination commute with the scalar. -/
theorem flatMatD_fsmul (H : HardSplit Γ) (hx : H.extra = true) (d c : ℂ)
    (ts : List (FTerm (Fin 4 → ℂ))) :
    flatMatD H d (fsmul c ts) = c • flatMatD H d ts := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fsmul 0 ts).filter (fun t => decide (t.1 ≠ 0)) = [] := by
      refine List.filter_eq_nil_iff.2 fun t ht => ?_
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
      simp
    simp only [flatMatD, h0, hx, ↓reduceIte, zero_smul]
    simp [uncrossSplitEps, toWord, eval_wsum]
  · have hf : (fsmul c ts).filter (fun t => decide (t.1 ≠ 0)) =
        (ts.filter fun t => decide (t.1 ≠ 0)).map (fscale c) := by
      simp [fsmul, List.filter_map, Function.comp_def, fscale, hc]
    simp only [flatMatD, hf, hx, ↓reduceIte]
    rw [uncrossSplitEps_fscale]
    rcases uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d
      (ts.filter fun t => decide (t.1 ≠ 0)) with _ | ⟨w₀, w₁⟩
    · simp
    · simp only [Option.map_some, eval_toWord_map_fscale, smul_add]
      rw [smul_comm]

/-- **[R.15a.3.E.h2w26]** The photon-slot substitution commutes with a scalar. -/
theorem photonSubst_fsmul (n : ℕ) (ρ : Fin 4) (c : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    photonSubst n ρ (fsmul c ts) = fsmul c (photonSubst n ρ ts) := by
  simp [photonSubst, fsmul, Function.comp_def]

/-- **[R.15a.3.E.h2w26]** A chain entry is linear in the chain matrix's scalar. -/
theorem chainEntryD_smul (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) (σ : Assign Γ)
    (hs : List (Fin Γ.g.nH)) : chainEntryD (c • M) σ hs = c * chainEntryD M σ hs := by
  unfold chainEntryD
  split <;> simp

/-- **[R.15a.3.E.h2w27]** A line ending on the target does not depend on `η`. -/
theorem quarkLineD_eta_of_tgt (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH)
    (h : Γ.g.kind (Γ.g.vtx ho) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) = .target) :
    quarkLineD t H η ho = fsmul 1 (quarkLineD t H 0 ho) := by
  rw [fsmul_one']
  rcases h with hh | hh <;> simp [quarkLineD, hh]

/-- **[R.15a.3.E.h2w27]** A cut line does not depend on `η`. -/
theorem quarkLineD_eta_of_cut (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH)
    (hcut : Canon.isCut Γ ho = true) :
    quarkLineD t H η ho = fsmul 1 (quarkLineD t H 0 ho) := by
  rw [fsmul_one']
  simp [quarkLineD, hcut]

/-- **[R.15a.3.E.h2w28] `η`-scaling of an uncut line:** off `p² = 0`, the line at `η` is
`p²/(p² ± iη)` times the line at `η = 0`. `hres`: the line is not a residue or numerator line of
[GE.E27s] (a `.prop` line has no `η`); it holds for every base term. -/
theorem quarkLineD_eta_of_uncut (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH)
    (h1 : Γ.g.kind (Γ.g.vtx ho) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hs : sqD t H ho ≠ 0)
    (hres : t.res ho = none) :
    quarkLineD t H η ho = fsmul (sqD t H ho /
      Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD t H ho) η) (quarkLineD t H 0 ho) := by
  have htgt : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target)
      = false := by simp [h1, h2]
  have hD0 : Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD t H ho) 0 = sqD t H ho := by
    simp [Model.SM.feynmanDenom]
  simp only [quarkLineD, htgt, hcut, hres, Bool.false_eq_true, ↓reduceIte, fmul_fsmul_left,
    fmul_fsmul_right, fsmul_fsmul, hD0]
  congr 1
  rw [div_mul_div_comm, mul_comm (sqD t H ho), mul_div_mul_right _ _ hs]

/-- **[R.15a.3.E.h2w29]** Line scalars through the product of a chain's factors. -/
theorem foldr_fmul_chainElemsD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (r : Fin Γ.g.nH → ℂ)
    (hq : ∀ h ∈ hs, quarkLineD t H η h = fsmul (r h) (quarkLineD t H 0 h)) :
    (chainElemsD t H η pm hs ch).foldr fmul fone =
      fsmul (hs.map r).prod ((chainElemsD t H 0 pm hs ch).foldr fmul fone) := by
  have aux : ∀ (l : List (Fin Γ.g.nH)) (c : ℂ) (acc : List (FTerm (Fin 4 → ℂ))),
      (∀ h ∈ l, quarkLineD t H η h = fsmul (r h) (quarkLineD t H 0 h)) →
      (l.flatMap fun ho => [quarkLineD t H η ho,
          vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho]).foldr fmul
        (fsmul c acc) =
      fsmul (c * (l.map r).prod) ((l.flatMap fun ho => [quarkLineD t H 0 ho,
          vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho]).foldr fmul acc) := by
    intro l c acc hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
        List.map_cons, List.prod_cons]
      rw [ih fun h hh => hl h (List.mem_cons_of_mem _ hh), hl a List.mem_cons_self]
      simp only [fmul_fsmul_right, fmul_fsmul_left, fsmul_fsmul]
      congr 1
      ring
  cases hs with
  | nil => simp [chainElemsD, fsmul_one']
  | cons h0 rest =>
    simp only [chainElemsD, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [hq h0 List.mem_cons_self, fmul_fsmul_left,
      aux _ _ _ fun h hh => hq h (List.mem_cons_of_mem _ (List.mem_reverse.1 hh))]
    congr 1
    rw [List.map_cons, List.prod_cons, List.map_reverse, List.prod_reverse, mul_comm]

/-- **[R.15a.3.E.h2w30] Line scalars through a chain matrix** (scheme `r = 2`): if every line
of the chain at `η` is `r h` times the line at `η = 0` and the chain's gluon terms do not depend
on `η`, the chain matrix at `η` is `∏ r h` times the one at `η = 0`. -/
theorem chainMatMD_eta (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (r : Fin Γ.g.nH → ℂ)
    (hq : ∀ h ∈ hs, quarkLineD t H η h = fsmul (r h) (quarkLineD t H 0 h))
    (hgl : ∀ h ∈ chainGluonReps (Γ := Γ) hs, gluonTermsD t H η h = gluonTermsD t H 0 h) :
    chainMatMD t H η d pm hs μT ρ = (hs.map r).prod • chainMatMD t H 0 d pm hs μT ρ := by
  have hsec : ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)) = ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H 0 h).map fun x => (h, x)) :=
    List.map_congr_left fun h hh => by rw [hgl h hh]
  have hl : ∀ ch, chainLineD t H η pm hs ch = fsmul (hs.map r).prod (chainLineD t H 0 pm hs ch) := by
    intro ch
    simp only [chainLineD, foldr_fmul_chainElemsD t H η pm hs ch r hq, fsmul_fsmul]
    rw [mul_comm]
  unfold chainMatMD
  rw [hsec, ← flatMatD_fsmul H hx]
  congr 1
  rw [fsmul_eq_map, List.map_flatMap]
  refine List.flatMap_congr fun ch _ => ?_
  rw [← fsmul_eq_map]
  cases ρ with
  | none => exact hl _
  | some r' => exact (congrArg _ (hl _)).trans (photonSubst_fsmul _ _ _ _)

/-- **[R.15a.3.E.h2w31] Chain scalars through the several-chain amplitude.** -/
theorem multiChainAmpD_eta (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (σ : Assign Γ) (c : List (Fin Γ.g.nH) → ℂ)
    (hc : ∀ hs ∈ hss, ∀ pm μT ρ,
      chainMatMD t H η d pm hs μT ρ = c hs • chainMatMD t H 0 d pm hs μT ρ) :
    multiChainAmpD t H η d hss σ = (hss.map c).prod * multiChainAmpD t H 0 d hss σ := by
  have hp : ∀ pm ρ (μT : Fin Γ.g.nH → Fin 4),
      (hss.map fun hs => chainEntryD (chainMatMD t H η d pm hs μT ρ) σ hs).prod =
        (hss.map c).prod * (hss.map fun hs => chainEntryD (chainMatMD t H 0 d pm hs μT ρ) σ hs).prod := by
    intro pm ρ μT
    rw [← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun hs hh => ?_
    rw [hc hs hh, chainEntryD_smul]
  have hsum : ∀ (P : ℂ) (f : Fin 4 → ℂ),
      ∑ ρ, DiracModel4.η ρ * (P * f ρ) = P * ∑ ρ, DiracModel4.η ρ * f ρ := fun P f => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [multiChainAmpD, hp]
  split_ifs
  · ring
  · rw [hsum]
    ring

/-- **[R.15a.3.E.h2w32] An amplitude scalar through the several-chain pre-integrand.** -/
theorem preIntegrandMCD_eta (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (vT : Fin Γ.g.nV) (hch : openChains t = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT) (K : ℂ)
    (hm : ∀ σ, multiChainAmpD t.factorTerm H η d hss σ =
      K * multiChainAmpD t.factorTerm H 0 d hss σ) :
    preIntegrandMCD t H η d = K * preIntegrandMCD t H 0 d := by
  unfold preIntegrandMCD
  rw [hch, hT]
  simp only [hm]
  rw [show ∀ (A : ℂ) (F G : Assign Γ → ℂ), A * ∑ σ ∈ Finset.univ.filter
      (fun σ : Assign Γ => tgtSpinOnly σ), F σ * (K * G σ) =
      K * (A * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), F σ * G σ) from
    fun A F G => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]

/-- **[R.15a.3.E.h2w33] `η`-scaling of a several-chain term with one uncut line** (scheme
`r = 2`, no gluon line): if exactly one half-edge `h₀` of the open chains carries an uncut,
non-target line (counted by `hcount`) and every other chain half-edge is a target or cut line, then
off `p²(h₀) = 0` the pre-integrand at `η` is `p²/(p² ± iη)` times the one at `η = 0`. -/
theorem preIntegrandD_eta_of_one_uncut {Γ₀ : CutGraph nf} (u : Term Γ₀) (H : HardSplit Γ₀)
    (hx : H.extra = true) (η : ℝ) (hss : List (List (Fin Γ₀.g.nH))) (vT : Fin Γ₀.g.nV)
    (h₀ : Fin Γ₀.g.nH) (hpdf : u.kin.pdf = none) (hoc : openChain u = none)
    (hch : openChains u = some hss)
    (hT : (List.finRange Γ₀.g.nV).find? (fun v => Γ₀.g.kind v == .target) = some vT)
    (hf : u.factorTerm = u) (hg : ∀ h, Γ₀.g.field h ≠ .gluon)
    (h1 : Γ₀.g.kind (Γ₀.g.vtx h₀) ≠ .target) (h2 : Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair h₀)) ≠ .target)
    (hcut : Canon.isCut Γ₀ h₀ = false)
    (hrest : ∀ hs ∈ hss, ∀ h ∈ hs, h ≠ h₀ → (Γ₀.g.kind (Γ₀.g.vtx h) = .target ∨
      Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair h)) = .target) ∨ Canon.isCut Γ₀ h = true)
    (hcount : ∀ c : ℂ, (hss.map fun hs => (hs.map fun h => if h = h₀ then c else 1).prod).prod = c)
    (hs : sqD u H h₀ ≠ 0) (hres : u.res h₀ = none) (d : ℂ) :
    preIntegrandD u H η d = sqD u H h₀ / Model.SM.feynmanDenom (Γ₀.side (Γ₀.g.vtx h₀))
      (sqD u H h₀) η * preIntegrandD u H 0 d := by
  have hgr : gluonReps (Γ := Γ₀) = [] := List.filter_eq_nil_iff.2 fun h _ => by simp [hg h]
  rw [preIntegrandD_eq_MCD u H η d hpdf hoc, preIntegrandD_eq_MCD u H 0 d hpdf hoc]
  refine preIntegrandMCD_eta u H η d hss vT hch hT _ fun σ => ?_
  rw [hf, ← hcount (sqD u H h₀ / Model.SM.feynmanDenom (Γ₀.side (Γ₀.g.vtx h₀)) (sqD u H h₀) η)]
  refine multiChainAmpD_eta u H η d hss σ _ fun hs hh pm μT ρ => ?_
  refine chainMatMD_eta u H hx η d pm hs μT ρ _ (fun h hm => ?_)
    (by simp [chainGluonReps, innerGluonReps, hgr])
  by_cases he : h = h₀
  · subst he
    simp only [ite_true]
    exact quarkLineD_eta_of_uncut u H η h h1 h2 hcut hs hres
  · simp only [he, ite_false]
    rcases hrest hs hh h hm he with ht | hc
    · exact quarkLineD_eta_of_tgt u H η h ht
    · exact quarkLineD_eta_of_cut u H η h hc

end DISFact.CtGraphs
