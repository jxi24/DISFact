import DISFact.Assembly.UVCancelVertexFrameLine

/-!
# [R.15a.3.p2] The pointwise UV input of `b` on `vertexLeft` as a residue sum (B62 V9.2, items 1–3)

The pre-integrands of `b` and `T_{0} b` at the frame momenta as numerator over denominators, and
[GE.E30b] of `b`
for `η > 0` and `η → 0⁺`. Feynman gauge, `d ≠ 4` or `l_reg² = 0`.
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v98d]** The plus momentum `ℓ_o⁺` fixed by the exact cut line `c` in
[R.15a.3.p2.v91]. -/
noncomputable def GE.exactPlus {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (c : Fin Γ.g.nH)
    (o : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) : ℝ :=
  t.route.loopCoeff c o *
    (LF.onShellMinus (t.route.loopCoeff c o * (ℓ o).1 + t.route.qCoeff c * t.kin.q.minus)
      ((t.route.loopCoeff c o : ℝ) • (ℓ o).2) - t.route.qCoeff c * t.kin.q.plus)

/-- **[R.15a.3.p2.v98d]** The measure and cut factor in front of the `y` integral in
[R.15a.3.p2.v91]. -/
noncomputable def GE.exactFactor {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (c : Fin Γ.g.nH)
    (o : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (LF.cutFactor (t.route.loopCoeff c o * (ℓ o).1 + t.route.qCoeff c * t.kin.q.minus) : ℂ)

/-- **[R.15a.3.p2.v98a]** The target factor of `vertexLeft` does not depend on `y = ℓ_u⁺`, if the
target vertex is not
substituted and the target lines do not carry loop `u`. -/
theorem vertexLeft_targetFactor_frame (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hv : t.vsub 0 = GE.MomSub.id _) {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (h0 : t.route.loopCoeff 0 u = 0) (h1 : t.route.loopCoeff 1 u = 0) (hall : ∀ j, j = o ∨ j = u)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ)
    (σ : GE.Assign (CtGraphs.vertexLeft f)) :
    GE.targetFactor t σ (GE.frameLoops o u ℓ v P y) 0 =
      GE.targetFactor t σ (GE.frameLoops o u ℓ v P 0) 0 := by
  refine GE.targetFactor_congr_vertexMom t σ 0 fun x hx => ?_
  have hx' : x = 0 ∨ x = 1 := by
    revert hx
    fin_cases x <;> simp
  have hu : t.route.loopCoeff x u = 0 := by rcases hx' with rfl | rfl <;> assumption
  have key : ∀ j, (t.route.loopCoeff x j : ℝ) * (GE.frameLoops o u ℓ v P y j).plus =
      (t.route.loopCoeff x j : ℝ) * (GE.frameLoops o u ℓ v P 0 j).plus := by
    intro j
    by_cases hj : j = o
    · simp [GE.frameLoops, hj]
    · rw [(hall j).resolve_left hj, hu]; simp
  have k2 : ∀ j, (GE.frameLoops o u ℓ v P y j).minus = (GE.frameLoops o u ℓ v P 0 j).minus ∧
      (GE.frameLoops o u ℓ v P y j).perp = (GE.frameLoops o u ℓ v P 0 j).perp := by
    intro j
    by_cases hj : j = o <;> simp [GE.frameLoops, hj]
  have hvx : t.vsub ((CtGraphs.vertexLeft f).g.vtx x) = GE.MomSub.id _ := by rw [hx, hv]
  rw [GE.Term.vertexMom, GE.Term.vertexMom, hvx]
  simp only [GE.MomSub.id_apply, GE.lineMomentum, GE.zlin, key,
    fun j => (k2 j).1, fun j => (k2 j).2]

/-- **[R.15a.3.p2.v98b1]** A weighted sum of matrix entries is a linear functional. -/
theorem exists_entry_functional {ι : Type*} (c : ℂ) (S : Finset ι) (w : ι → ℂ) (i j : ι → Fin 4) :
    ∃ φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ, ∀ M, φ M = c * ∑ σ ∈ S, w σ * M (i σ) (j σ) :=
  ⟨c • ∑ σ ∈ S, w σ • Matrix.entryLinearMap ℂ ℂ (i σ) (j σ), fun M => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.entryLinearMap_apply, smul_eq_mul]⟩

/-- **[R.15a.3.p2.v98b2]** The projected form: the trace with `γ⁻/2` times entries of `γ⁺/2`. -/
theorem exists_trace_functional {ι : Type*} (c : ℂ) (S : Finset ι) (w : ι → ℂ) (i j : ι → Fin 4) :
    ∃ φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ, ∀ (z : ℂ) M, φ (z • M) = c * ∑ σ ∈ S, w σ * (z *
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (i σ) (j σ)) := by
  generalize (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩) = A
  generalize (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) = B
  refine ⟨c • ∑ σ ∈ S, (w σ * B (i σ) (j σ)) • (Matrix.traceLinearMap (Fin 4) ℂ ℂ ∘ₗ
    LinearMap.mulRight ℂ A), fun z M => ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, Matrix.traceLinearMap_apply, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  ring

/-- **[R.15a.3.p2.v98b] The pre-integrand of `b` in the frame:** a polynomial of degree at most two in
`y = ℓ_u⁺` over the three linear denominators of the lines `4`, `5`, `2`. The polynomial does not
depend on `η`. -/
theorem vertexLeft_preIntegrandD_line (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h4 : t.gnum 4 = .feynman)
    (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) (hv : t.vsub 0 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (h0 : t.route.loopCoeff 0 u = 0) (h1 : t.route.loopCoeff 1 u = 0)
    (h7 : GE.plusSlope t u 7 = 0) (h7' : GE.ltCoeff t.factorTerm (Pi.single u 1) 7 = 0)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2)) (P lsq : ℝ) (d : ℂ)
    (hd : d ≠ 4 ∨ lsq = 0) :
    ∃ N : ℂ[X], N.natDegree ≤ 2 ∧ ∀ η y : ℝ,
      GE.preIntegrandD t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η d =
        N.eval (y : ℂ) / ∏ j, ((GE.lineA t.factorTerm o u ℓ v P (vertexLeftLines j) : ℂ) * y +
          GE.lineB t.factorTerm o u ℓ v P lsq (vertexLeftLines j) +
            ((1 : ℝ) * η : ℝ) * Complex.I) := by
  obtain ⟨φ, hφ⟩ := exists_entry_functional (vertexLeftPref f)
    (Finset.univ.filter fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ)
    (fun σ => GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u ℓ v P 0) 0)
    (fun σ => GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
    (fun σ => GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)
  obtain ⟨N, hN, hE⟩ := vertexLeft_cross_line f t.factorTerm hne hall h7 ℓ v P lsq d φ
  refine ⟨N, hN, fun η y => ?_⟩
  obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f t.factorTerm
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η h4 h9 hξ
  have hpre := vertexLeft_preIntegrandD_none f t hp hpdf
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ rfl η d _ hd e e hins hres h7' he
  rw [← hE, hpre, hφ]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [vertexLeft_targetFactor_frame f t hv h0 h1 hall ℓ v P y σ]

/-- **[R.15a.3.p2.v98b] The pre-integrand of `T_{0} b` in the frame**, in the same form. -/
theorem vertexLeft_preIntegrandD_target_line (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeft f)) (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h4 : t.gnum 4 = .feynman)
    (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) (hv : t.vsub 0 = GE.MomSub.id _)
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (h0 : t.route.loopCoeff 0 u = 0) (h1 : t.route.loopCoeff 1 u = 0)
    (h7 : GE.plusSlope t u 7 = 0) (h7' : GE.ltCoeff t.factorTerm (Pi.single u 1) 7 = 0)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2)) (P lsq : ℝ) (d : ℂ)
    (hd : d ≠ 4 ∨ lsq = 0) :
    ∃ N : ℂ[X], N.natDegree ≤ 2 ∧ ∀ η y : ℝ,
      GE.preIntegrandD t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η d =
        N.eval (y : ℂ) / ∏ j, ((GE.lineA t.factorTerm o u ℓ v P (vertexLeftLines j) : ℂ) * y +
          GE.lineB t.factorTerm o u ℓ v P lsq (vertexLeftLines j) +
            ((1 : ℝ) * η : ℝ) * Complex.I) := by
  obtain ⟨φ, hφ⟩ := exists_trace_functional (vertexLeftPref f)
    (Finset.univ.filter fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ)
    (fun σ => GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ (GE.frameLoops o u ℓ v P 0) 0)
    (fun σ => GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
    (fun σ => GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)
  obtain ⟨N, hN, hE⟩ := vertexLeft_cross_line f t.factorTerm hne hall h7 ℓ v P lsq d φ
  refine ⟨N, hN, fun η y => ?_⟩
  obtain ⟨e, he⟩ := vertexLeft_gluonTermsD_feynman f t.factorTerm
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η h4 h9 hξ
  have hpre := vertexLeft_preIntegrandD_target f t hp hpdf
    ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ rfl η d _ hd e e hins hres h7' he
  rw [← hE, hpre, hφ]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [vertexLeft_targetFactor_frame f t hv h0 h1 hall ℓ v P y σ]

/-- **[R.15a.3.p2.v98c] V9.2, items 2 and 3 for the term `b` on `vertexLeft`:** outside the set
where a slope vanishes or two
poles meet, [GE.E30b] is the prefactor of [R.15a.3.p2.v91] times the residue sum [R.15a.3.p2.v93b]
for `η > 0`, and
converges to its value at `η = 0`. `b` is the exact term: no projection, no substitution, Feynman
gluon at `ξ = 1`. -/
theorem vertexLeft_uvBarPoint_exact (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1)
    (hres : ∀ e, t.res e = none) (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hv : t.vsub 0 = GE.MomSub.id _) (hl : t.lsub 7 = GE.MomSub.id _)
    (hP : t.hardPlus = none) {κ : ℤ} {o u : Fin (CtGraphs.vertexLeft f).g.loops}
    (hC : GE.Centre (CtGraphs.vertexLeftQFrame false f) t.route κ o u)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (v : EuclideanSpace ℝ (Fin 2)) (lsq : ℝ) (ε : ℂ)
    (hε : ε ≠ 0 ∨ lsq = 0) :
    ∃ N : ℂ[X], N.natDegree ≤ 2 ∧
      ((∀ j, GE.lineA t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) (vertexLeftLines j) ≠ 0) →
        (∀ i j, i ≠ j → GE.lineA t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) (vertexLeftLines i) *
            GE.lineB t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) lsq (vertexLeftLines j) ≠
          GE.lineA t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) (vertexLeftLines j) *
            GE.lineB t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) lsq (vertexLeftLines i)) →
        (∀ η, 0 < η → GE.uvBarPoint t u ℓ ε lsq v η =
          GE.exactFactor t 7 o ℓ * LF.lineSum 1 (fun j => GE.lineA t.factorTerm o u ℓ v
            (GE.exactPlus t 7 o ℓ) (vertexLeftLines j))
            (fun j => GE.lineB t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) lsq (vertexLeftLines
              j)) N η) ∧
        Tendsto (GE.uvBarPoint t u ℓ ε lsq v) (𝓝[>] 0)
          (𝓝 (GE.exactFactor t 7 o ℓ * LF.lineSum 1 (fun j => GE.lineA t.factorTerm o u ℓ v
            (GE.exactPlus t 7 o ℓ) (vertexLeftLines j))
            (fun j => GE.lineB t.factorTerm o u ℓ v (GE.exactPlus t 7 o ℓ) lsq (vertexLeftLines
              j)) N 0))) := by
  have hcu : t.route.loopCoeff 7 u = 0 := hC.cu
  have hF : ∀ x, (CtGraphs.vertexLeftQFrame false f).β x = 0 → t.route.loopCoeff x u = 0 := by
    intro x hx
    have := (CtGraphs.vertexLeftQFrame false f).eq _ (t.route.conserved u) x
    simpa [hC.cu, hx] using this
  have h7 : GE.plusSlope t u 7 = 0 := by
    simp only [GE.plusSlope, hl, GE.MomSub.id]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = u
    · rw [hj, hcu]; simp
    · simp [hj]
  have h7' : GE.ltCoeff t.factorTerm (Pi.single u 1) 7 = 0 := by
    rw [GE.ltCoeff_eq_sum t.factorTerm _ 7 hl,
      Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp),
      show t.factorTerm.route.loopCoeff 7 u = 0 from hcu]
    simp
  have hex := GE.uvBarPoint_exact (vertexLeftQ_oneCut false f t hC) hP hl ℓ ε lsq v
  obtain ⟨N, hN, hE⟩ := vertexLeft_preIntegrandD_line f t hp hpdf hins hres h4 h9 hξ hv
    hC.ne
    hC.all (hF 0 rfl) (hF 1 rfl) h7 h7' ℓ v (GE.exactPlus t 7 o ℓ) lsq (4 - 2 * ε)
    (hε.imp_left fun h0 h => h0 (by linear_combination (-1 / 2 : ℂ) * h))
  refine ⟨N, hN, fun ha hab => ?_⟩
  obtain ⟨l1, l2⟩ := limUnder_of_line ha hab (by omega) (fun η _ => ae_of_all _ (hE η))
  refine ⟨fun η hη => ?_, ?_⟩
  · rw [← l1 η hη]
    exact hex η
  · exact (l2.const_mul (GE.exactFactor t 7 o ℓ)).congr fun η => (hex η).symm

end DISFact
