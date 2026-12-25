import DISFact.Assembly.HardKernelVertexLoop

/-!
# The virtual vertex right of the cut: numerator, loop integral, form factor (P4.h13, towards [G.37.V6.check])

`vertexRG` is the vertex correction right of the cut, `T c | y c' x T` with the gluon `x y` ([P4.h10.a.d6] `outer false false`).
* `numerator_vertexR`: its numerator at finite `i0 = η` is the one of `vertexG` [P4.h13.u6] with `i → −i` (the bracket is the same).
* `vertexM s`: the integrand of the `l⁻` integral left (`s = true`) or right of the cut, the latter `conj (vertexMinus … (conj ε))`.
* `conj_vertexFormFactor`: `conj (F_V (conj ε)) = F_V ε` for `Q² > 0`: the form factor is real-analytic at spacelike `q`.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-- **[P4.h13.u22]** The vertex correction right of the cut, `T c | y c' x T`. -/
abbrev vertexRG (f : Fin nf) : CutGraph nf :=
  realG f ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide) false false

/-- **[P4.h13.u23]** The factor `i` left of the cut, `−i` right of it. -/
noncomputable def sgI (s : Bool) : ℂ := if s then I else -I

/-- **[P4.h13.u23]** -/
theorem sgI_sq (s : Bool) : sgI s ^ 2 = -1 := by cases s <;> simp [sgI]

/-- **[P4.h13.u24]** The integrand of the `l⁻` integral on either side of the cut. -/
noncomputable def vertexM (s : Bool) (Q x R : ℝ) (ε : ℂ) (η lm : ℝ) : ℂ :=
  if s then vertexMinus Q x R ε η lm
  else (starRingEnd ℂ) (vertexMinus Q x R ((starRingEnd ℂ) ε) η lm)

/-- **[P4.h13.u25]** The boundary prescription is conjugated. -/
theorem conj_feynmanDenom (x η : ℝ) : (starRingEnd ℂ) (Model.SM.feynmanDenom true (x : ℂ) η) =
    Model.SM.feynmanDenom false (x : ℂ) η := by
  simp [Model.SM.feynmanDenom, Chain.i0Sign]

/-- **[P4.h13.u26]** The numerator [P4.h13.u27] in the variables of [P4.h13.u24]. -/
theorem numerator_eq_vertexMR (Q X m ρ η : ℝ) (ε p a : ℂ) :
    p * (-I * a * (8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * m + 2 * Q ^ 2 * (X * Q ^ 2 / 2 : ℝ) +
        ε * Q ^ 2 * (2 * X * m - ρ ^ 2 : ℝ) - 4 * m * (X * Q ^ 2 / 2 : ℝ))) /
      (Model.SM.feynmanDenom false ((2 * X * m - ρ ^ 2 : ℝ) : ℂ) η *
        Model.SM.feynmanDenom false ((2 * X * m - ρ ^ 2 - 2 * m : ℝ) : ℂ) η *
        Model.SM.feynmanDenom false ((2 * X * m - ρ ^ 2 - 2 * (X * Q ^ 2 / 2) : ℝ) : ℂ) η)) =
      p * (sgI false * a) * vertexM false Q X (ρ ^ 2) ε η m := by
  rw [show 2 * X * m - ρ ^ 2 - 2 * (X * Q ^ 2 / 2) = 2 * X * m - ρ ^ 2 - X * Q ^ 2 by ring]
  simp only [vertexM, vertexMinus, Bool.false_eq_true, if_false, sgI, map_div₀, map_mul, conj_feynmanDenom]
  generalize Model.SM.feynmanDenom false ((2 * X * m - ρ ^ 2 : ℝ) : ℂ) η = D1
  generalize Model.SM.feynmanDenom false ((2 * X * m - ρ ^ 2 - 2 * m : ℝ) : ℂ) η = D2
  generalize Model.SM.feynmanDenom false ((2 * X * m - ρ ^ 2 - X * Q ^ 2 : ℝ) : ℂ) η = D3
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, conj_ofReal, conj_conj, map_one, map_ofNat]
  push_cast
  ring

/-- **[P4.h13.u28]** The limit `η → 0⁺` [P4.h13.u10] on either side of the cut. -/
theorem tendsto_vertexM (s : Bool) {Q x R : ℝ} (hQ : 0 < Q) (hx0 : 0 < x) (hx1 : x < 1) (hR : 0 < R) (ε : ℂ) :
    Tendsto (fun η : ℝ => ∫ lm : ℝ, vertexM s Q x R ε η lm) (𝓝[>] 0)
      (𝓝 (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
        (-(1 - x + ε) / (R + x * (1 - x) * Q ^ 2) -
          Q ^ 2 * (1 - x) ^ 2 / (R * (R + x * (1 - x) * Q ^ 2))))) := by
  cases s
  · have h := (continuous_conj.tendsto _).comp (tendsto_vertex_minus hQ hx0 hx1 hR ((starRingEnd ℂ) ε))
    have e : (-8 * Real.pi * sgI false * Q ^ 2 * (1 - ε) *
        (-(1 - x + ε) / (R + x * (1 - x) * Q ^ 2) -
          Q ^ 2 * (1 - x) ^ 2 / (R * (R + x * (1 - x) * Q ^ 2))) : ℂ) =
        (starRingEnd ℂ) (-8 * Real.pi * I * Q ^ 2 * (1 - (starRingEnd ℂ) ε) *
        (-(1 - x + (starRingEnd ℂ) ε) / (R + x * (1 - x) * Q ^ 2) -
          Q ^ 2 * (1 - x) ^ 2 / (R * (R + x * (1 - x) * Q ^ 2)))) := by
      have h8 : (starRingEnd ℂ) (8 : ℂ) = 8 := map_ofNat _ 8
      simp [sgI, h8]
    rw [e]
    refine h.congr fun η => ?_
    simp only [vertexM, Bool.false_eq_true, if_false]
    exact integral_conj.symm
  · simpa only [vertexM, sgI, if_true] using tendsto_vertex_minus hQ hx0 hx1 hR ε

/-- **[P4.h13.u29]** The transverse integral [P4.h13.u15] on either side of the cut. -/
theorem radialDimReg_vertexM (s : Bool) {Q x : ℝ} (hQ : 0 < Q) (hx0 : 0 < x) (hx1 : x < 1) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (N : ℂ) {F : DRIntegrand 0}
    (hF : EqOn (F 0) (fun ρ => N * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
      ∫ lm : ℝ, vertexM s Q x (ρ ^ 2) ε η lm) (Ioi 0)) :
    radialDimReg.integral (FR.transverseDim ε) 0 F =
      N * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε)) * PartonicV.vertexXIntegrand radialDimReg (Q ^ 2) ε x := by
  have hJ : sgI s ^ 2 = -1 := sgI_sq s
  have h := radialDimReg_vertexMinus (F := F) hQ hx0 hx1 h0 h1 (N * (-I * sgI s)) fun ρ hρ => by
    rw [hF hρ]
    dsimp only
    rw [(tendsto_vertexM s hQ hx0 hx1 (pow_pos hρ 2) ε).limUnder_eq,
      (tendsto_vertex_minus hQ hx0 hx1 (pow_pos hρ 2) ε).limUnder_eq]
    linear_combination (N * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
        (-(1 - x + ε) / (((ρ ^ 2 : ℝ) : ℂ) + x * (1 - x) * Q ^ 2) -
          Q ^ 2 * (1 - x) ^ 2 / (((ρ ^ 2 : ℝ) : ℂ) * (((ρ ^ 2 : ℝ) : ℂ) + x * (1 - x) * Q ^ 2))))) * I_sq
  rw [h]
  linear_combination (-(N * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε)) *
    PartonicV.vertexXIntegrand radialDimReg (Q ^ 2) ε x)) * I_sq

/-- **[P4.h13.u30]** Powers of positive numbers commute with conjugation. -/
theorem ofReal_cpow_conj {a : ℝ} (ha : 0 < a) (z : ℂ) :
    (a : ℂ) ^ ((starRingEnd ℂ) z) = (starRingEnd ℂ) ((a : ℂ) ^ z) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne), conj_ofReal]

/-- **[P4.h13.u31]** The form factor [G.37.V6] is real-analytic for `Q² > 0`. -/
theorem conj_vertexFormFactor {μ Q2 : ℝ} (hμ : 0 < μ) (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) :
    (starRingEnd ℂ) (PartonicV.vertexFormFactor radialDimReg μ Q2 ((starRingEnd ℂ) ε)) =
      PartonicV.vertexFormFactor radialDimReg μ Q2 ε := by
  have h0' : (starRingEnd ℂ) ε ≠ 0 := (map_ne_zero _).2 h0
  have h1' : ‖(starRingEnd ℂ) ε‖ < 1 / 2 := by rwa [RCLike.norm_conj]
  rw [PartonicV.vertexFormFactor_radialDimReg μ hQ h0' h1', PartonicV.vertexFormFactor_radialDimReg μ hQ h0 h1]
  have p1 : (4 * Real.pi : ℂ) ^ ((starRingEnd ℂ) ε) = (starRingEnd ℂ) ((4 * Real.pi : ℂ) ^ ε) := by
    have h := ofReal_cpow_conj (a := 4 * Real.pi) (by positivity) ε
    push_cast at h
    exact h
  have p2 : (μ : ℂ) ^ (2 * (starRingEnd ℂ) ε) = (starRingEnd ℂ) ((μ : ℂ) ^ (2 * ε)) := by
    rw [← ofReal_cpow_conj hμ, map_mul, map_ofNat]
  have p3 : (Q2 : ℂ) ^ (-(starRingEnd ℂ) ε) = (starRingEnd ℂ) ((Q2 : ℂ) ^ (-ε)) := by
    rw [← ofReal_cpow_conj hQ, map_neg]
  have g1 : Gamma (1 - (starRingEnd ℂ) ε) = (starRingEnd ℂ) (Gamma (1 - ε)) := by
    rw [← Gamma_conj, map_sub, map_one]
  have g2 : Gamma (1 + (starRingEnd ℂ) ε) = (starRingEnd ℂ) (Gamma (1 + ε)) := by
    rw [← Gamma_conj, map_add, map_one]
  have g3 : Gamma (1 - 2 * (starRingEnd ℂ) ε) = (starRingEnd ℂ) (Gamma (1 - 2 * ε)) := by
    rw [← Gamma_conj, map_sub, map_mul, map_one, map_ofNat]
  rw [p1, p2, p3, g1, g2, g3, FR.CF_eq]
  simp only [map_neg, map_mul, map_div₀, map_pow, map_add, map_sub, conj_conj, map_one, map_ofNat]

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.u27] The numerator of the vertex correction right of the cut** at finite `i0 = η`. -/
theorem numerator_vertexR (f : Fin nf) (kin : Kin nf) (hpdf : kin.pdf = none) (hG : kin.gaugeParam = 1)
    (R : MomentumRouting (vertexRG f)) (H : HardSplit (vertexRG f)) (hH : H.dir = 0) (η : ℝ) (ε : ℂ)
    {Q α β lam : ℝ} {l r s K : LC} (hk : VertexKin Q α β lam l r s K)
    (m8 : LC.dot ((Term.base kin R).propMom (8 : Fin 12) H.loops)
      ((Term.base kin R).propMom (8 : Fin 12) H.loops) = lam)
    (m4 : (Term.base kin R).propMom (4 : Fin 12) H.loops = r)
    (m9 : (Term.base kin R).propMom (9 : Fin 12) H.loops = s)
    (m2 : (Term.base kin R).propMom (2 : Fin 12) H.loops = K) :
    quarkDISNumerator (Term.base kin R) H η (4 - 2 * ε) = realPre (kin.charge f) *
      (-I * (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 *
        (8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * α + 2 * Q ^ 2 * β + ε * Q ^ 2 * lam - 4 * α * β)) /
        (Model.SM.feynmanDenom false (lam : ℝ) η * Model.SM.feynmanDenom false ((lam - 2 * α : ℝ) : ℂ) η *
          Model.SM.feynmanDenom false ((lam - 2 * β : ℝ) : ℂ) η)) := by
  set t := Term.base kin R with ht
  have hkin : t.kin = kin := rfl
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12), (6 : Fin 12)] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  have hgr : gluonReps (Γ := vertexRG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := vertexRG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  obtain ⟨e1, e2, hgt⟩ := gluonTermsD_uncut t H η (h := (8 : Fin 12)) rfl (fun _ => rfl) hG
  have hsq : sqD t H (8 : Fin 12) = (lam : ℝ) := by
    rw [← m8]
    simp [sqD, ltCoeff_dir_zero t hH]
  rw [hsq] at hgt
  have hL := lead_chain5 t H η (8 : Fin 12)
    (Chain.sideConj ((vertexRG f).side ((vertexRG f).g.vtx (8 : Fin 12))) (-I) /
      Model.SM.feynmanDenom ((vertexRG f).side ((vertexRG f).g.vtx (8 : Fin 12))) (lam : ℝ) η)
    (lead_target t hins H η (ho := (0 : Fin 12)) rfl)
    (lead_cut t hins hres hH η (ho := (2 : Fin 12)) rfl rfl rfl)
    (lead_prop t hins hres hH η (ho := (9 : Fin 12)) rfl rfl)
    (lead_prop t hins hres hH η (ho := (4 : Fin 12)) rfl rfl)
    (lead_target t hins H η (ho := (6 : Fin 12)) rfl)
    (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) _ rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) _ rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
  rw [m4, m2, m9, hk.rr, hk.ss] at hL
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = I * ((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2) /
      (Model.SM.feynmanDenom false (lam : ℝ) η * Model.SM.feynmanDenom false ((lam - 2 * α : ℝ) : ℂ) η *
        Model.SM.feynmanDenom false ((lam - 2 * β : ℝ) : ℂ) η) := ⟨_, rfl⟩
  have hCe : (Chain.sideConj ((vertexRG f).side ((vertexRG f).g.vtx (8 : Fin 12))) (-I) /
      Model.SM.feynmanDenom ((vertexRG f).side ((vertexRG f).g.vtx (8 : Fin 12))) (lam : ℝ) η) *
      (star (I * (4 * Real.pi : ℝ)) * (star I / Model.SM.feynmanDenom false ((lam - 2 * α : ℝ) : ℂ) η) *
        star (I * (kin.charge f : ℂ)) * (star I / Model.SM.feynmanDenom false ((lam - 2 * β : ℝ) : ℂ) η) *
        star (I * (4 * Real.pi : ℝ)) * 1 * (I * (kin.charge f : ℂ))) = C := by
    rw [hC]
    change (star (-I) / Model.SM.feynmanDenom false (lam : ℝ) η) * _ = _
    generalize Model.SM.feynmanDenom false (lam : ℝ) η = D1
    generalize Model.SM.feynmanDenom false ((lam - 2 * α : ℝ) : ℂ) η = D2
    generalize Model.SM.feynmanDenom false ((lam - 2 * β : ℝ) : ℂ) η = D3
    have h6 : I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring
    have h7 : I ^ 7 = -I := by rw [show 7 = 6 + 1 from rfl, pow_succ, h6]; ring
    simp
    linear_combination (-((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹)) * h7
  have hLw : Lead (chainLineD t H η .metric [(0 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12), (6 : Fin 12)]
      [((8 : Fin 12), (Chain.sideConj ((vertexRG f).side ((vertexRG f).g.vtx (8 : Fin 12))) (-I) /
        Model.SM.feynmanDenom ((vertexRG f).side ((vertexRG f).g.vtx (8 : Fin 12))) (lam : ℝ) η,
        .label, .label))]) C
      [.idx 8, .vec (cvec r), .idx 12, .vec (cvec s), .idx 8, .vec (cvec K), .idx 12] := by
    rw [← hCe]
    exact hL
  rw [quarkDISNumerator_eq_uncut t H η _ hoc hgr hgt hLw, hcl, pow_zero, mul_one]
  have hw : ([.idx 8, .vec (cvec r), .idx 12, .vec (cvec s), .idx 8, .vec (cvec K), .idx 12] :
      List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) = [.idx 8, .vec (cvec r), .vec (cvec (momentum 1)),
        .vec (cvec s), .idx 8, .vec (cvec K), .vec (cvec (momentum 1))] := rfl
  change _ * quarkContraction t (0 : Fin 12) (1 : Fin 12) (_ + _ • flatMatD H _ [(C,
    ([.idx 8, .vec (cvec r), .idx 12, .vec (cvec s), .idx 8, .vec (cvec K), .idx 12] :
      List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12))]) = _
  rw [hw, quarkContraction_real f t ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
    rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)]
  have hpp : DiracModel4.g (cvec (momentum 1)) (cvec (momentum 1)) = 0 := by
    rw [g_cvec, momentum_sq]; simp
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hY : (DiracModel4.γ (cvec (momentum 1)) * flatMatD H (4 - 2 * ε) [(C, [.idx 8, .vec (cvec r),
      .vec (cvec (momentum 1)), .vec (cvec s), .idx 8, .vec (cvec K), .vec (cvec (momentum 1))])]).trace = 0 := by
    obtain ⟨X, hX⟩ := flatMatD_right H (4 - 2 * ε) C (cvec (momentum 1)) (cvec K) (cvec s)
      (cvec (momentum 1)) (cvec r) 8
    rw [hX, trace_right_zero]
  rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    hY, flatMatD_crossed H _ _ _ _ _ (by decide)]
  simp only [mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    smul_eq_mul, trace4, g_cvec, momentum_sq, dot_symm s r, dot_symm K r, dot_symm K s,
    dot_symm r (momentum 1), dot_symm s (momentum 1), dot_symm K (momentum 1), hk.pr, hk.ps,
    hk.pK, hk.rs, hk.rK, hk.sK]
  rw [hC, hkin]
  simp only [realPre]
  generalize Model.SM.feynmanDenom false (lam : ℝ) η = D1
  generalize Model.SM.feynmanDenom false ((lam - 2 * α : ℝ) : ℂ) η = D2
  generalize Model.SM.feynmanDenom false ((lam - 2 * β : ℝ) : ℂ) η = D3
  generalize (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 = a
  generalize ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = F
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  have hpi1 : (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ 2 = Real.pi := by field_simp
  linear_combination (-(64 / 3 * F⁻¹ * (kin.charge f : ℂ) ^ 2 * I * a * D1⁻¹ * D2⁻¹ * D3⁻¹ *
    (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * α + 2 * Q ^ 2 * β + ε * Q ^ 2 * lam - 4 * α * β))) * hpi1

end DISFact.HardKernelReal
