import DISFact.Graphs.GluonPDFMixed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace DISFact.GluonPDF

open Complex

/-- **[G.38]** Differentiate the absorbed wave of B76 and its conjugate
at the insertion. The real momentum is analytically extended in x. -/
theorem endpoint_derivatives (k : ℝ) :
    HasDerivAt (fun x : ℂ => exp (-I * k * x)) (-I * k) 0 ∧
    HasDerivAt (fun x : ℂ => exp (I * k * x)) (I * k) 0 := by
  constructor
  · simpa using (hasDerivAt_const_mul (x := (0 : ℂ)) (-I * k)).cexp
  · simpa using (hasDerivAt_const_mul (x := (0 : ℂ)) (I * k)).cexp

/-- **[G.21]** Reflection exchanges the operator sides, keeping the target
on the left as required by Q-D1b. -/
abbrev reflected : CutGraph 0 := { mixed with side := ![true, false, true, true] }

/-- **[G.21]** The Wilson segment still runs outwards from 6 to 9.
Reflection preserves the physical cut and the Wilson cut. -/
theorem reflected_route : reflected.WilsonStep 6 9 ∧ reflected.IsCutEikonal 9 ∧
    reflected.IsCut 7 ∧ reflected.side (reflected.g.vtx 7) = true := by
  unfold CutGraph.WilsonStep CutGraph.IsCutEikonal CutGraph.IsCut
  decide

/-- **[G.21]** Reflection does not change the cut predicates because the
target legs are excluded from the cut on both sides. -/
theorem reflected_valid : reflected.IsGluonPDF := by
  have cut : ∀ h, reflected.IsCut h ↔ mixed.IsCut h := by
    unfold CutGraph.IsCut
    decide
  have ce : reflected.IsCutEikonal = mixed.IsCutEikonal := by
    funext h
    unfold CutGraph.IsCutEikonal
    rw [cut]
  have step : reflected.WilsonStep = mixed.WilsonStep := by
    funext h k
    unfold CutGraph.WilsonStep
    rw [cut]
  refine ⟨mixed_valid.wf, mixed_valid.one_target, ?_, mixed_valid.no_current,
    mixed_valid.op_orient, fun h hh => mixed_valid.cut_ok h ((cut h).mp hh),
    by decide, ?_, ?_,
    CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK, reflected, mixed] at hv⟩
  · exact ⟨2, 1, by decide, rfl, rfl, rfl, rfl, by decide⟩
  · intro v t ht
    rw [ce]
    exact mixed_valid.wilson_reach v t ht
  · intro h hh
    unfold CutGraph.OnWilsonPath
    rw [step, ce]
    exact mixed_valid.wilson_paths h hh

/-- **[G.26]** Both placements occur at order two with distinct labels. -/
theorem reflected_order_two : reflected ∈ gluonPDFGraphs 0 2 ∧ reflected ≠ mixed := by
  have h := mixed_order_two
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  refine ⟨⟨reflected_valid, h.2⟩, fun e => ?_⟩
  have ht : ∃ v, reflected.g.kind v = .eikonalG ∧ reflected.side v = true :=
    ⟨3, rfl, rfl⟩
  rw [e] at ht
  have hn : ¬∃ v, mixed.g.kind v = .eikonalG ∧ mixed.side v = true := by decide
  exact hn ht

/-- **[G.38]** Outgoing plus components for the left-contact graph.
Reflection reverses these components. The uncut line carries the target
flow in the graph, while the Wilson integral uses the emitted wave. -/
noncomputable def mixedPlus (p z : ℝ) : Fin 10 → ℝ :=
  ![p, -p, -p, (1-z)*p, z*p, p, -p, -(1-z)*p, p, -(z*p)]

/-- **[G.38]** All paired ends cancel, all four vertex sums vanish, and
the physical and Wilson cuts carry complementary fractions. -/
theorem mixedPlus_route (p z : ℝ) :
    let k := mixedPlus p z
    (∀ h, k (mixed.g.pair h) = -k h) ∧
    k 0 + k 1 = 0 ∧ k 2 + k 3 + k 4 = 0 ∧ k 5 + k 6 = 0 ∧
    k 7 + k 8 + k 9 = 0 ∧ k 3 = (1-z)*p ∧ k 4 = z*p := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro h
    change Fin 10 at h
    fin_cases h <;> norm_num [mixedPlus, mixed] <;> ring
  · change p + -p = 0
    ring
  · change -p + (1-z)*p + z*p = 0
    ring
  · change p + -p = 0
    ring
  · change -(1-z)*p + p + -(z*p) = 0
    ring

/-- **[G.38]** Q4 unmarked cut tensor for one transverse index j in
coordinates (+,−,j). Arguments are the two plus and transverse pairs.
The minus basis vector has both exposed components zero. Other transverse
indices give zero for a bilinear form supported on these components. -/
noncomputable def unmarkedCut (F : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  -F 1 0 0 0 - F 0 0 1 0 + F 0 1 0 1

/-- **[G.38]** Open the two ends of cut 3–7 in the color average.
The right derivative contributes +i. The incoming target is collinear.
The Wilson wave uses the emitted plus momentum, not the measured fraction. -/
noncomputable def mixedOpen (g p z δ : ℝ) (P T : Fin 10 → ℂ)
    (x y u v : ℂ) : ℂ :=
  let L := Function.update (Function.update P 3 x) 7 u
  let R := Function.update (Function.update T 3 y) 7 v
  (∑ b, ∑ a, ∑ c, mixedFactor g (mixedPlus p z 3) δ I p 0 L R
    (mixedColors a c b b)) / 8

/-- **[G.38]** The Wilson end selects only plus. Neither of the contact
components (+,j) pairs with it in the Q4 cut metric. -/
theorem mixed_unmarked_zero (g p z δ : ℝ) (P T : Fin 10 → ℂ) :
    unmarkedCut (mixedOpen g p z δ P T) = 0 := by
  unfold unmarkedCut mixedOpen
  simp only [mixedFactor_average]
  simp [Function.update, show (3 : Fin 10) ≠ 7 by decide]

/-- **[G.38]** Under reflection Q4 conjugates the amplitudes and reverses
the ends of the physical gluon. The cut metric is real and symmetric. -/
theorem reflected_unmarked_zero (g p z δ : ℝ) (P T : Fin 10 → ℂ) :
    unmarkedCut (fun x y u v => star (mixedOpen g p z δ P T u v x y)) = 0 := by
  have h := congrArg star (mixed_unmarked_zero g p z δ P T)
  simp only [unmarkedCut, star_add, star_sub, star_neg, star_zero] at h ⊢
  linear_combination h

/-- **[G.38]** The physical cut fixes the minus component at transverse
radius ρ. The two plus slopes are opposite unit slopes in emitted momentum. -/
theorem mixed_mass_shell {p z : ℝ} (hp : 0 < p) (hz : z < 1) (ρ : ℝ) :
    let q := mixedPlus p z 3
    0 < q ∧ p - q = mixedPlus p z 4 ∧ 2 * q * (ρ ^ 2 / (2 * q)) - ρ ^ 2 = 0 := by
  change 0 < (1-z)*p ∧ p - (1-z)*p = z*p ∧
    2 * ((1-z)*p) * (ρ ^ 2 / (2 * ((1-z)*p))) - ρ ^ 2 = 0
  have hq : 0 < (1-z)*p := mul_pos (sub_pos.mpr hz) hp
  refine ⟨hq, by ring, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), sub_self]

/-- **[G.38]** Real-cut profile before transverse integration for the two
unmarked mixed placements. The finite index can include both transverse
components and target density terms. With emitted plus as loop coordinate,
the measurement and physical cut have slopes −1 and +1 in [G.38.E5].
The target spin average is 1/(d−2), with color already averaged.
The two weights may differ, including any remaining scalar factors. -/
theorem mixed_real_profile_zero {ι : Type*} (s : Finset ι)
    (g p z δ : ℝ) (d : ℂ) (P T : ι → Fin 10 → ℂ) (L R : ι → ℂ) :
    ((Real.pi / (mixedPlus p z 3 * |(-1 : ℝ)| * |(1 : ℝ)|) : ℝ) : ℂ) *
      ((∑ i ∈ s,
        (L i * unmarkedCut (mixedOpen g p z δ (P i) (T i)) +
         R i * unmarkedCut (fun x y u v => star (mixedOpen g p z δ (P i) (T i) u v x y)))) /
        (d - 2)) = 0 := by
  simp only [mixed_unmarked_zero, reflected_unmarked_zero]
  simp

end DISFact.GluonPDF
