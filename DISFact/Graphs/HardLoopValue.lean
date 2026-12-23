import DISFact.Graphs.GraphExpr

/-!
# Values of terms with one hard loop (B102, B104)

* [GE.15d1] how a proof establishes a `.one` value: exhibit a function that is meromorphic at `ε = 0` and
  equals the `η → 0⁺` limit for `Re ε < 0`;
* [GE.15d2] the new value is the old one where the old limit exists on both sides of `ε = 0`;
* [GE.E29p], [GE.E29q] the target legs do not depend on the hard momentum in the variables [GE.E29m].

Design: `NOTES/design-dimreg-limit.md`.
-/

namespace DISFact

open Filter Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15d1] The value of a term with one hard loop**, from its limit at `Re ε < 0`: if `G` is
meromorphic at `0` and equals `lim_{η→0⁺}` of the integrated hard value [GE.E29n] for `Re ε < 0` near `0`,
then [GE.15d] is `G` times the prefactors on a punctured neighbourhood of `ε = 0`. -/
theorem termEvalDBare_one_eventuallyEq (D : DimReg) (t : Term Γ) {j : Fin Γ.g.loops}
    {c : Fin Γ.g.loops → ℤ} (h0 : (t.pdfCt.isSome || onShellInsertion t) = false)
    (hs : hardShape t.route = .one j c) {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (hv : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0, Tendsto (fun η : ℝ =>
      ∫ b : {k // k ≠ j} → LF.Momentum, hardValueOne D t j c b η z
        ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1) (𝓝[>] (0 : ℝ)) (𝓝 (G z))) :
    termEvalDBare D t =ᶠ[𝓝[≠] 0] fun ε => ctCoeff t ε *
      FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * G ε := by
  filter_upwards [DR.limCont_eventuallyEq hG hv] with ε h
  unfold termEvalDBare
  rw [if_neg (by simp [h0]), hs]
  dsimp only
  rw [h]

/-- **[GE.15d2] Old value = new value where the old limit exists:** for a term without `hardPlus` whose
hard loop is not pinned, if the `η → 0⁺` limit of the old [GE.E29d] integral exists on a punctured
neighbourhood of `0` and is meromorphic at `0`, [GE.15d] is there the prefactors times that limit. -/
theorem termEvalDBare_one_eventuallyEq_limUnder (D : DimReg) (t : Term Γ) {j : Fin Γ.g.loops}
    {c : Fin Γ.g.loops → ℤ} (h0 : (t.pdfCt.isSome || onShellInsertion t) = false)
    (hs : hardShape t.route = .one j c) (hp : pinPlus t j = none) (hh : t.hardPlus = none)
    {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (hv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Tendsto (fun η : ℝ =>
      ∫ b : {k // k ≠ j} → LF.Momentum, hardValue D t j c b η z
        ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1) (𝓝[>] (0 : ℝ)) (𝓝 (G z))) :
    termEvalDBare D t =ᶠ[𝓝[≠] 0] fun ε => ctCoeff t ε *
      FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
      limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
        ∫ b : {k // k ≠ j} → LF.Momentum, hardValue D t j c b η ε
          ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1 := by
  filter_upwards [DR.limCont_eventuallyEq_limUnder hG hv] with ε h
  unfold termEvalDBare
  rw [if_neg (by simp [h0]), hs]
  simp only [hardValueOne_of_none D t j c _ _ _ hp hh]
  rw [h]

/-- **[GE.E29p]** In the variables [GE.E29m] a loop's momentum is its value at zero hard momentum plus
`c_j c_k` times the hard momentum. -/
theorem withHardDir_eq_add (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ) (hc : c j * c j = 1)
    (b : {k // k ≠ j} → LF.Momentum) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (k : Fin Γ.g.loops) :
    withHardDir (Γ := Γ) j c b lp v k = withHardDir (Γ := Γ) j c b 0 0 k +
      (((c j * c k : ℤ) : ℝ) * lp, ((c j * c k : ℤ) : ℝ) • v) := by
  unfold withHardDir
  by_cases h : k = j
  · subst h
    simp [hc]
  · simp [h]

/-- **[GE.E29q] The target legs are fixed** (B102, project lead 2026-12-22): for a direction `c` that avoids
the target [GE.E27c], the plus and transverse momentum of every target leg do not depend on the hard
momentum `(lp, v)` in the variables [GE.E29m]. So the hard integral is done at fixed `(k⁺, k_T)`. -/
theorem withHardDir_target (R : MomentumRouting Γ) (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ)
    (hc : c j * c j = 1) (hann : annihTarget R c = true) (b : {k // k ≠ j} → LF.Momentum)
    (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (h : Fin Γ.g.nH)
    (hh : Γ.g.kind (Γ.g.vtx h) = .target) :
    ∑ k, (R.loopCoeff h k : ℝ) • withHardDir (Γ := Γ) j c b lp v k =
      ∑ k, (R.loopCoeff h k : ℝ) • withHardDir (Γ := Γ) j c b 0 0 k := by
  have h0 : ∑ k, R.loopCoeff h k * c k = 0 := by
    have := List.all_eq_true.1 hann h (List.mem_finRange h)
    simpa [hh] using this
  have h1 : ∑ k, (R.loopCoeff h k : ℝ) * ((c j * c k : ℤ) : ℝ) = 0 := by
    have : (c j) * ∑ k, R.loopCoeff h k * c k = 0 := by rw [h0, mul_zero]
    rw [Finset.mul_sum] at this
    have h2 : ∑ k, R.loopCoeff h k * (c j * c k) = 0 := by
      rw [← this]; exact Finset.sum_congr rfl fun k _ => by ring
    exact_mod_cast h2
  have h3 : ∑ k, (R.loopCoeff h k : ℝ) •
      ((((c j * c k : ℤ) : ℝ) * lp, ((c j * c k : ℤ) : ℝ) • v) : LF.Momentum) = 0 := by
    have : ∀ k, (R.loopCoeff h k : ℝ) •
        ((((c j * c k : ℤ) : ℝ) * lp, ((c j * c k : ℤ) : ℝ) • v) : LF.Momentum) =
        ((R.loopCoeff h k : ℝ) * ((c j * c k : ℤ) : ℝ)) • ((lp, v) : LF.Momentum) := by
      intro k
      ext <;> simp [mul_assoc]
    simp only [this, ← Finset.sum_smul, h1, zero_smul]
  simp only [withHardDir_eq_add j c hc b lp v, smul_add, Finset.sum_add_distrib, h3, add_zero]

end GE

end DISFact
