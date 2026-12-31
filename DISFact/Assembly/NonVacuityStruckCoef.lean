import DISFact.Assembly.NonVacuityStruckGraph

/-!
# [P5.V.1.S4] Kinematics and densities of the struck line for the witness

The coefficients of the two photon modes, the closed form of the region density, and the value `struckLim` of the limit.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.OrderTwo

/-! ### Kinematics of the witness (`P⁺ = m = 1`) -/

/-- **[P5.V.1.S4.d1]** The Nachtmann variable of the witness. -/
noncomputable def nx (x Q : ℝ) : ℝ := xNachtmann 1 x Q

/-- **[P5.V.1.S4.d2]** The minus component `Q²/(2 x_N)` of the photon. -/
noncomputable def nq (x Q : ℝ) : ℝ := Q ^ 2 / (2 * nx x Q)

/-- **[P5.V.1.S4.d3]** `P·q`. -/
noncomputable def npq (x Q : ℝ) : ℝ := nq x Q - nx x Q / 2

/-- **[P5.V.1.S4.d4]** The norm `P² + (P·q)²/Q²` of the projected target momentum. -/
noncomputable def npt (x Q : ℝ) : ℝ := 1 + npq x Q ^ 2 / Q ^ 2

/-- **[P5.V.1.S4.d5]** The metric coefficient of the exact cut: `1/2` for `F₁`, `P·q/(2 P̃²)` for `F₂`. -/
noncomputable def cA (i : StructFn) (x Q : ℝ) : ℂ :=
  match i with
  | .F1 => 1 / 2
  | .F2 => npq x Q / (2 * npt x Q)

/-- **[P5.V.1.S4.d6]** The momenta coefficient of the exact cut. -/
noncomputable def cB (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  match i with
  | .F1 => 1 / (2 * (1 - ε)) * (1 / (4 * npt x Q))
  | .F2 => (3 - 2 * ε) / (2 * (1 - ε)) * (npq x Q / (4 * npt x Q ^ 2))

/-- **[P5.V.1.S4.b1]** `0 < x_N ≤ x`. -/
theorem nx_pos_le {x Q : ℝ} (hx : 0 < x) : 0 < nx x Q ∧ nx x Q ≤ x := by
  have h1 : 1 ≤ Real.sqrt (1 + 4 * x ^ 2 * 1 ^ 2 / Q ^ 2) := Real.one_le_sqrt.2 (by
    have : 0 ≤ 4 * x ^ 2 * 1 ^ 2 / Q ^ 2 := by positivity
    linarith)
  unfold nx xNachtmann
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

section Coef

variable {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P5.V.1.S4.b2]** The photon components. -/
theorem kin_edge : -(disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q.plus = nx x Q ∧
    (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q.minus = nq x Q := by
  have hP : (edgeQuarkTarget th.nf f).Pplus = 1 := rfl
  have hm : (edgeQuarkTarget th.nf f).m = 1 := rfl
  constructor <;> simp [disKin, Kin.q, photonMom, hP, hm, nx, nq]

/-- **[P5.V.1.S4.b3]** The coefficients of the exact cut near `ε = 0`. -/
theorem coef_edge {ε : ℂ} (hε : ε ≠ 1) : struckA (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) ε = cA i x Q ∧
    struckB (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) ε = cB i x Q ε := by
  obtain ⟨k1, k2⟩ := kin_edge ct f i x Q μ
  have hP : (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).projectorP = ⟨1, 1 / 2, 0⟩ := by
    have hP1 : (edgeQuarkTarget th.nf f).Pplus = 1 := rfl
    have hm : (edgeQuarkTarget th.nf f).m = 1 := rfl
    simp [disKin, Kin.projectorP, TargetSubgraph.P, hP1, hm]
  have d1 : LC.dot (⟨1, 1 / 2, 0⟩ : LC) ⟨1, 1 / 2, 0⟩ = 1 := by simp [LC.dot]; norm_num
  have d2 : LC.dot (⟨1, 1 / 2, 0⟩ : LC) (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q = npq x Q := by
    simp only [LC.dot, k2, npq, ← k1, inner_zero_left]; ring
  have h1 : (1 - ε : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have hpt : ((npt x Q : ℝ) : ℂ) = 1 + (npq x Q : ℂ) ^ 2 / (Q : ℂ) ^ 2 := by unfold npt; push_cast; ring
  have hpt0 : ((npt x Q : ℝ) : ℂ) ≠ 0 := by
    have : 0 < npt x Q := by unfold npt; positivity
    exact_mod_cast this.ne'
  have hd : (4 - 2 * ε - 2 : ℂ) = 2 * (1 - ε) := by ring
  have hd' : (4 - 2 * ε - 1 : ℂ) = 3 - 2 * ε := by ring
  unfold struckA struckB
  rw [hP, show (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).Q = Q from rfl,
    show (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).i = i from rfl]
  cases i <;> simp only [photonSplit, d1, d2, cA, cB, hd, hd', ofReal_one, ← hpt] <;> constructor <;> push_cast <;>
    field_simp <;> (try norm_num) <;> (try ring)

/-- **[P5.V.1.S4.b11]** `ε`-dependence of the momenta coefficient. -/
theorem analyticAt_cB : AnalyticAt ℂ (cB i x Q) 0 := by
  have h : ∀ c : ℂ, AnalyticAt ℂ (fun ε : ℂ => (3 - 2 * ε) / (2 * (1 - ε)) * c) 0 ∧
      AnalyticAt ℂ (fun ε : ℂ => 1 / (2 * (1 - ε)) * c) 0 := fun c =>
    ⟨AnalyticAt.fun_mul (AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by norm_num)) analyticAt_const,
      AnalyticAt.fun_mul (AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by norm_num)) analyticAt_const⟩
  cases i
  · exact (h _).2
  · exact (h _).1

end Coef

/-! ### The density of the region term -/

/-- **[P5.V.1.S4.d7]** The `k⁺` profile. -/
noncomputable def gk (t : ℝ) : ℝ := if 0 < t ∧ t ≤ 1 then 6 * (1 - t) ^ 2 else 0

/-- **[P5.V.1.S4.b4]** Bounds and Lipschitz property of the `k⁺` profile. -/
theorem gk_props : (∀ t, 0 ≤ gk t ∧ gk t ≤ 6) ∧ (∀ t t', 0 < t → 0 < t' → |gk t - gk t'| ≤ 12 * |t - t'|) ∧ Measurable gk := by
  have e : ∀ t, 0 < t → gk t = 6 * (max (1 - t) 0) ^ 2 := fun t ht => by
    unfold gk
    rcases le_or_gt t 1 with h | h
    · rw [ite_eq_left ⟨ht, h⟩, max_eq_left (by linarith)]
    · rw [ite_eq_right fun h' => absurd h'.2 (not_le.2 h), max_eq_right (by linarith)]; simp
  refine ⟨fun t => ?_, fun t t' ht ht' => ?_, ?_⟩
  · unfold gk
    split_ifs with h
    · exact ⟨by positivity, by nlinarith [h.1, h.2]⟩
    · exact ⟨le_rfl, by norm_num⟩
  · rw [e t ht, e t' ht']
    have h1 := abs_max_sub_max_le_abs (1 - t) (1 - t') 0
    rw [show 1 - t - (1 - t') = -(t - t') by ring, abs_neg] at h1
    have a0 : 0 ≤ max (1 - t) 0 := le_max_right _ _
    have b0 : 0 ≤ max (1 - t') 0 := le_max_right _ _
    have a1 : max (1 - t) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have b1 : max (1 - t') 0 ≤ 1 := max_le (by linarith) zero_le_one
    rw [show 6 * max (1 - t) 0 ^ 2 - 6 * max (1 - t') 0 ^ 2 =
      6 * (max (1 - t) 0 + max (1 - t') 0) * (max (1 - t) 0 - max (1 - t') 0) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 6 * (1 + 1) * |t - t'| := by gcongr
      _ = _ := by ring
  · exact Measurable.ite (show MeasurableSet {t : ℝ | 0 < t ∧ t ≤ 1} from measurableSet_Ioc) (by fun_prop) measurable_const

/-- **[P5.V.1.S4.b5]** The witness density with separated variables. -/
theorem edgeDens_gk (nf : ℕ) (f : Fin nf) (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    edgeDens nf f kp u v = ((gk kp * (Real.exp (-2 * ‖v‖ ^ 2) * edgeProf u) : ℝ) : ℂ) := by
  rw [edgeDens_eq, gk, mul_assoc]

/-- **[P5.V.1.S4.d8]** The integral of the density over `(k⁻, k_T)` without the `k⁺` profile. -/
noncomputable def edgeNorm : ℝ := ∫ v : EuclideanSpace ℝ (Fin 2), ∫ u : ℝ, Real.exp (-2 * ‖v‖ ^ 2) * edgeProf u

/-- **[P5.V.1.S4.b6]** The region density in closed form. -/
theorem regPsi_eq (nf : ℕ) (f : Fin nf) (x Q K : ℝ) :
    regPsi nf f x Q K = ((gk (x + x * K / Q ^ 2) * edgeNorm : ℝ) : ℂ) := by
  unfold regPsi edgeNorm
  simp only [edgeDens_gk, integral_complex_ofReal, integral_const_mul]

/-- **[P5.V.1.S4.b7]** From two bounds to the geometric mean. -/
theorem le_rpow_half {a u v : ℝ} (ha : 0 ≤ a) (h1 : a ≤ u) (h2 : a ≤ v) : a ≤ (u * v) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **[P5.V.1.S4.b8]** Properties of the region density. -/
theorem regPsi_props (nf : ℕ) (f : Fin nf) {x Q : ℝ} (hx : 0 < x) : AEStronglyMeasurable (regPsi nf f x Q) ∧
    (∃ C, ∀ K, 0 ≤ K → ‖regPsi nf f x Q K‖ ≤ C) ∧
      ∃ C, 0 ≤ C ∧ ∀ K, 0 < K → ‖regPsi nf f x Q K - regPsi nf f x Q 0‖ ≤ C * K ^ (1 / 2 : ℝ) := by
  obtain ⟨g1, g2, g3⟩ := gk_props
  refine ⟨?_, ⟨6 * |edgeNorm|, fun K _ => ?_⟩, (6 * (12 * (x / Q ^ 2))) ^ (1 / 2 : ℝ) * |edgeNorm|, by positivity, fun K hK => ?_⟩
  · simp only [funext (regPsi_eq nf f x Q)]
    exact (measurable_ofReal.comp ((g3.comp (by fun_prop)).mul_const _)).aestronglyMeasurable
  · rw [regPsi_eq, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (g1 _).1]
    exact mul_le_mul_of_nonneg_right (g1 _).2 (abs_nonneg _)
  · rw [regPsi_eq, regPsi_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hp : 0 ≤ x * K / Q ^ 2 := by positivity
    have h1 := g2 (x + x * K / Q ^ 2) (x + x * 0 / Q ^ 2) (by linarith) (by simpa using hx)
    have h2 : |gk (x + x * K / Q ^ 2) - gk (x + x * 0 / Q ^ 2)| ≤ 6 :=
      abs_le.2 ⟨by linarith [(g1 (x + x * K / Q ^ 2)).1, (g1 (x + x * 0 / Q ^ 2)).2],
        by linarith [(g1 (x + x * K / Q ^ 2)).2, (g1 (x + x * 0 / Q ^ 2)).1]⟩
    rw [show x + x * K / Q ^ 2 - (x + x * 0 / Q ^ 2) = x * K / Q ^ 2 by ring, abs_of_nonneg hp] at h1
    rw [← Real.mul_rpow (by positivity) hK.le]
    refine (le_rpow_half (abs_nonneg _) h2 h1).trans (le_of_eq ?_)
    congr 1; ring

/-! ### The value of the limit -/

/-- **[P5.V.1.S4.d9]** The combined density: exact metric mode minus region term. -/
noncomputable def struckF (nf : ℕ) (f : Fin nf) (i : StructFn) (x Q K : ℝ) : ℂ :=
  cA i x Q * outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 K - regCoef i x * regPsi nf f x Q K

/-- **[P5.V.1.S4.d10]** The momenta mode. -/
noncomputable def struckS (nf : ℕ) (f : Fin nf) (x Q K : ℝ) : ℂ := outPsi (edgeDens nf f) (nx x Q) (nq x Q) 0 1 K

/-- **[P5.V.1.S4.d11]** The constant term of the Mellin integral with cutoff `B`. -/
noncomputable def mellinConst (F : ℝ → ℂ) (B : ℝ) : ℂ := mellin (fun K => F K - (Ioo 0 B).indicator (fun _ => F 0) K) 0

/-- **[P5.V.1.S4.d12] The limit of the cut sum of a struck-line forward graph.** -/
noncomputable def struckLim (e : ℝ) (nf : ℕ) (f : Fin nf) (i : StructFn) (x Q μ : ℝ) : ℂ :=
  struckN (struckC e) 0 * (mellinConst (struckF nf f i x Q) (2 * nq x Q) +
      cB i x Q 0 * mellinConst (struckS nf f x Q) (2 * nq x Q)) +
    (deriv CatEarsResidue.poleFactor 0 * ((Real.pi : ℂ)⁻¹ * (struckN (struckC e) 0 *
        (struckF nf f i x Q 0 + cB i x Q 0 * struckS nf f x Q 0))) -
      (deriv (fun ε => FR.couplingFactor μ ε 2 * struckN (struckC e) ε) 0 - struckN (struckC e) 0 * Real.log (2 * nq x Q)) *
        (struckF nf f i x Q 0 + cB i x Q 0 * struckS nf f x Q 0) -
        struckN (struckC e) 0 * (deriv (cB i x Q) 0 * struckS nf f x Q 0))

/-- **[P5.V.1.S4.b9]** Two meromorphic functions that agree for `Re ε < 0` agree near `0`. -/
theorem eventuallyEq_of_re_neg {F G : ℂ → ℂ} (hF : MeromorphicAt F 0) (hG : MeromorphicAt G 0)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, F ε = G ε) : F =ᶠ[𝓝[≠] 0] G := by
  rcases (hF.sub hG).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact h0.mono fun ε h => sub_eq_zero.1 h
  · have := DR.neBot_nhdsWithin_re_neg
    obtain ⟨ε, h1, h2⟩ := (h.and (h0.filter_mono DR.nhdsWithin_re_neg_le)).exists
    exact absurd (sub_eq_zero.2 h1) h2

/-- **[P5.V.1.S4.b10]** The densities vanish beyond the cutoff `2 q⁻`. -/
theorem struck_dens_props (nf : ℕ) (f : Fin nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    0 < nq x Q ∧ (∀ K, 2 * nq x Q ≤ K → outPsi (edgeDens nf f) (nx x Q) (nq x Q) 1 0 K = 0 ∧ struckS nf f x Q K = 0 ∧
      regPsi nf f x Q K = 0 ∧ struckF nf f i x Q K = 0) := by
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  have hq : 0 < nq x Q := by unfold nq; positivity
  refine ⟨hq, fun K hK => ?_⟩
  have h1 : 2 * |1 - nx x Q| * nq x Q ≤ K := by
    have : |1 - nx x Q| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hr : Q ^ 2 * (1 - x) / x ≤ K := by
    refine le_trans ?_ hK
    have e : 2 * nq x Q = Q ^ 2 / nx x Q := by unfold nq; field_simp
    rw [e, div_le_div_iff₀ hx n0]
    have hQ2 : 0 < Q ^ 2 := by positivity
    have : (1 - x) * nx x Q ≤ x := by nlinarith
    nlinarith
  have a := (outPsi_props (α := 1) (β := 0) (struckDens_edge nf f) (by norm_num) hq).2.2.1 K h1
  have b := (outPsi_props (α := 0) (β := 1) (struckDens_edge nf f) (by norm_num) hq).2.2.1 K h1
  have c := regPsi_zero nf f hx hQ hr
  exact ⟨a, b, c, by rw [struckF, a, c]; simp⟩

end DISFact.NonVac
