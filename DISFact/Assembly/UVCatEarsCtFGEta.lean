import DISFact.Assembly.UVCatEarsCtFG

/-!
# [R.15a.3.E.h2w14]–[R.15a.3.E.h2w18] `η`-independence of target-only counterterm trees

On a graph where every line ends on the target (no propagator, no cut line) and with no `ggg`
vertex, the `d`-dimensional pre-integrand does not depend on `η`, so the `η → 0⁺` limit `hex0` of
[R.15a.3.E.h2w4d] / [R.15a.3.E.h2w5d] exists trivially. This discharges `hex0` for the two
`ctCurrent` FG skeletons (B67, "E.h2 S9/hex0"). The four `ctQuark` skeletons have one uncut
propagator and need dominated convergence (B67).
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w14] Target-only pre-integrand is `η`-independent:** if every line ends on the
target and no vertex is `ggg`, the `d`-dimensional pre-integrand of a DIS term does not depend on
`η` (the line factors are `1`; as [P5.V.d1] without the order-zero assumption). -/
theorem preIntegrandD_eta_indep_of_tgtAdj {Γ : CutGraph nf} (t : Term Γ)
    (hpdf : t.kin.pdf = none)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hggg : ∀ v, Γ.g.kind v ≠ .ggg) (H : HardSplit Γ) (η η' : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t H η' d := by
  have hinner : innerGluonReps (Γ := Γ) = [] := by
    rw [innerGluonReps, List.filter_eq_nil_iff]
    intro h _
    rcases htgt h with hh | hh <;> simp [hh]
  have hline (u : Term Γ) (h : Fin Γ.g.nH) : quarkLineD u H η h = quarkLineD u H η' h := by
    rcases htgt h with hh | hh <;> simp [quarkLineD, hh]
  have helems (u : Term Γ) (pm : PhotonMode) (hs ch) :
      chainElemsD u H η pm hs ch = chainElemsD u H η' pm hs ch := by
    cases hs <;> simp only [chainElemsD, hline]
  have hpair (u : Term Γ) (sp : Fin Γ.g.nH → Fin 4) (p : PairProj Γ) :
      pairSpinFactor u H.loops η sp p = pairSpinFactor u H.loops η' sp p := by
    have hq (h : Fin Γ.g.nH) : quarkLineMat u H.loops η h = quarkLineMat u H.loops η' h := by
      rcases htgt h with hh | hh <;> simp [quarkLineMat, hh]
    cases p <;> simp only [pairSpinFactor, hq]
  have hG : openChainG t = none := by
    unfold openChainG
    split
    · rfl
    · split
      · rfl
      · rw [ite_eq_right_iff]
        intro h
        exfalso
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨-, hany⟩, -⟩ := h
        obtain ⟨v, -, hv⟩ := List.any_eq_true.mp hany
        exact hggg v (beq_iff_eq.mp hv)
  simp only [preIntegrandD, hpdf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    preIntegrandMCD, preIntegrandPPD, preIntegrandGD, hG, preIntegrandPPT, preIntegrandPPN,
    multiChainAmpD, chainMatTD, chainMatMD, chainGluonReps, pairHardMatD, hinner, List.filter_nil,
    List.map_nil, chainLineD, pairHardLineD, pairPieceLines, helems, hpair]

/-- **[R.15a.3.E.h2w15] The `η → 0⁺` limit of a target-only tree exists** (it is constant in `η`):
under the hypotheses of [R.15a.3.E.h2w14], at every `ε`. -/
theorem tendsto_integral_termEvalDAt_of_tgtAdj {Γ : CutGraph nf} (t : Term Γ)
    (hpdf : t.kin.pdf = none)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hggg : ∀ v, Γ.g.kind v ≠ .ggg) (μ : MeasureTheory.Measure (LoopMomenta Γ)) (ε : ℂ) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt t false 0 0 ℓ η ε ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt t false 0 0 ℓ 0 ε ∂μ)) := by
  have he : (fun η : ℝ => ∫ ℓ, termEvalDAt t false 0 0 ℓ η ε ∂μ) =
      fun _ => ∫ ℓ, termEvalDAt t false 0 0 ℓ 0 ε ∂μ := by
    funext η
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_)
    simp only [termEvalDAt, preIntegrandD_eta_indep_of_tgtAdj t hpdf htgt hggg _ η 0]
  rw [he]
  exact tendsto_const_nhds

/-- **[R.15a.3.E.h2w16]** Relabelling preserves "every line ends on the target" and "no `ggg`
vertex". -/
theorem tgtAdj_relabel {Γ : CutGraph nf}
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hggg : ∀ v, Γ.g.kind v ≠ .ggg) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (∀ h, (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx h) = .target ∨
      (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair h)) =
        .target) ∧ ∀ v, (Γ.relabel σV σH).g.kind v ≠ .ggg := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · rcases htgt (σH.symm h) with h1 | h1
    · exact .inl (by simpa [CutGraph.relabel] using h1)
    · exact .inr (by simpa [CutGraph.relabel] using h1)
  · simpa [CutGraph.relabel] using hggg (σV.symm v)

/-- **[R.15a.3.E.h2w17] `hex0` for `catEarsCtCurrentLeftFG`, any labelling:** the `η → 0⁺` limit
of the `ε = 0` tree value exists, so [R.15a.3.E.h2w4d] holds unconditionally. -/
theorem treeValue_catEarsCtCurrentLeftFG_F1' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtCurrentLeftFG f g).relabel σV σH)))
    (ε : ℂ) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          := by
  have hadj := tgtAdj_relabel (Γ := catEarsCtCurrentLeftFG f g)
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) σV σH
  exact treeValue_catEarsCtCurrentLeftFG_F1 f g σV σH k hk hi R μ ε
    ⟨_, tendsto_integral_termEvalDAt_of_tgtAdj (Term.base k R) hk hadj.1 hadj.2 μ 0⟩

/-- **[R.15a.3.E.h2w18] `hex0` for `catEarsCtCurrentRightFG`, any labelling:** as
[R.15a.3.E.h2w17], so [R.15a.3.E.h2w5d] holds unconditionally. -/
theorem treeValue_catEarsCtCurrentRightFG_F1' (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtCurrentRightFG f g).relabel σV σH)))
    (ε : ℂ) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          := by
  have hadj := tgtAdj_relabel (Γ := catEarsCtCurrentRightFG f g)
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) σV σH
  exact treeValue_catEarsCtCurrentRightFG_F1 f g σV σH k hk hi R μ ε
    ⟨_, tendsto_integral_termEvalDAt_of_tgtAdj (Term.base k R) hk hadj.1 hadj.2 μ 0⟩

end DISFact.CtGraphs
