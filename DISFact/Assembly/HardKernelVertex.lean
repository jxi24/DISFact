import DISFact.Assembly.HardKernelRealNum

/-!
# The numerator of the virtual vertex of a quark target (P4.h13, towards [G.37.V6.check])

`vertexG` is the vertex correction left of the cut, `T x c y | c' T` with the gluon `x y` ([P4.h10.a.d6] `outer true true`).
`numerator_vertex`: [G.37.E28] at `z = 1`, finite `i0 = η` and any loop momentum `l`, with `α = p·l`, `β = K·l`, `λ = l²`,
`K = p + q`, `K² = p² = 0`, `2 p·K = Q²`:
`8 (1−ε) (−Q⁴ + 2Q²α + 2Q²β + ε Q² λ − 4αβ) / ((l² + iη) ((p−l)² + iη) ((K−l)² + iη))`, times `i (4π)² e²` (the `−i` of
the rules times the `−g` of the projector), for the photon weight `a`; the weight `b` gives `0`.

Script check: at `l⁺ = x`, `l² = 2 x l⁻ − ρ²` the bracket is linear in `l⁻`, and its residue at `(p−l)² = 0` is `8Q²(1−ε)(1−x)`
times `A/(ρ² + Δ) + B/(ρ²(ρ² + Δ))` of [G.37.V2].
Open: the `l⁻` integral at finite `η`, the limit `η → 0⁺` at `ρ > 0`, and the comparison with `vertexXIntegrand`.
-/

namespace DISFact.HardKernelReal

open Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.u1]** Further words with coefficient `0`. -/
theorem lead_append_zero {V : Type*} {ts us : List (Chain.FTerm V)} {a : ℂ} {w : List (Chain.Atom V)}
    (h : Lead ts a w) (hu : ∀ u ∈ us, u.1 = 0) : Lead (ts ++ us) a w := by
  obtain ⟨r, rfl, hr⟩ := h
  refine ⟨r ++ us, by simp, fun u hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  exacts [hr u hm, hu u hm]

/-- **[P4.h13.u2]** An uncut gluon line in Feynman gauge: the metric term, and the longitudinal term with
coefficient `0`. -/
theorem gluonTermsD_uncut (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hc : Canon.isCut Γ h = false) (hg : ∀ h, t.gnum h = .feynman) (hG : t.kin.gaugeParam = 1) :
    ∃ e1 e2 : GEnd, gluonTermsD t H η h =
      [(Chain.sideConj (Γ.side (Γ.g.vtx h)) (-I) / Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD t H h) η,
        .label, .label), (0, e1, e2)] := by
  refine ⟨.lin (momLine t H h (t.propMom h H.loops)), .lin (momLine t H h (t.propMom h H.loops)), ?_⟩
  simp [gluonTermsD, hc, hg, hG]

/-- **[P4.h13.u3]** [G.37.E28] for a chain with one uncut gluon line in Feynman gauge. -/
theorem quarkDISNumerator_eq_uncut (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {h0 h1 h2 h3 h4 r : Fin Γ.g.nH} {c C : ℂ} {e1 e2 : GEnd} {w : List (Chain.Atom (Fin 4 → ℂ))}
    (hoc : openChain t = some [h0, h1, h2, h3, h4]) (hgr : gluonReps (Γ := Γ) = [r])
    (hgt : gluonTermsD t H η r = [(c, .label, .label), (0, e1, e2)])
    (hL : Lead (chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (c, .label, .label))]) C w) :
    quarkDISNumerator t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * quarkContraction t h0 (Γ.g.pair h4)
          ((-(photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).1) • flatMatD H d [(C, w)] +
            (photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).2 •
              flatMatD H d [(C, w.map (photonSub Γ.g.nH))]) := by
  have hz : ∀ u ∈ chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (0, e1, e2))], u.1 = 0 := by
    intro u hu
    simp only [chainLineD, List.map_cons, List.map_nil, List.prod_cons, zero_mul, GE.fsmul,
      List.mem_map] at hu
    obtain ⟨x, -, rfl⟩ := hu
    rfl
  have hL' := lead_append_zero hL hz
  have hch : (((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
      (chainLineD t H η .metric [h0, h1, h2, h3, h4])) =
      chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (c, .label, .label))] ++
        chainLineD t H η .metric [h0, h1, h2, h3, h4] [(r, (0, e1, e2))] := by
    simp only [hgr, List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  rw [← hL'.flatMatD H d, ← (hL'.map (List.map (photonSub Γ.g.nH))).flatMatD H d, ← hch]
  unfold quarkDISNumerator
  rw [hoc]
  rfl

/-- **[P4.h13.u4]** The vertex correction left of the cut, `T x c y | c' T`. -/
abbrev vertexG (f : Fin nf) : CutGraph nf :=
  realG f ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide) true true

/-- **[P4.h13.u5]** Invariants at `z = 1`: `r = p − l`, `s = K − l`, `α = p·l`, `β = K·l`, `lam = l²`. -/
structure VertexKin (Q α β lam : ℝ) (l r s K : LC) : Prop where
  ll : LC.dot l l = lam
  pr : LC.dot (momentum 1) r = -α
  ps : LC.dot (momentum 1) s = Q ^ 2 / 2 - α
  pK : LC.dot (momentum 1) K = Q ^ 2 / 2
  rr : LC.dot r r = lam - 2 * α
  ss : LC.dot s s = lam - 2 * β
  rs : LC.dot r s = Q ^ 2 / 2 - α - β + lam
  rK : LC.dot r K = Q ^ 2 / 2 - β
  sK : LC.dot s K = -β

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.u6] The numerator of the vertex correction** at finite `i0 = η`. -/
theorem numerator_vertex (f : Fin nf) (kin : Kin nf) (hpdf : kin.pdf = none) (hG : kin.gaugeParam = 1)
    (R : MomentumRouting (vertexG f)) (H : HardSplit (vertexG f)) (hH : H.dir = 0) (η : ℝ) (ε : ℂ)
    {Q α β lam : ℝ} {l r s K : LC} (hk : VertexKin Q α β lam l r s K)
    (m8 : (Term.base kin R).propMom (8 : Fin 12) H.loops = l)
    (m6 : (Term.base kin R).propMom (6 : Fin 12) H.loops = r)
    (m2 : (Term.base kin R).propMom (2 : Fin 12) H.loops = s)
    (m9 : (Term.base kin R).propMom (9 : Fin 12) H.loops = K) :
    quarkDISNumerator (Term.base kin R) H η (4 - 2 * ε) = realPre (kin.charge f) *
      (I * (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 *
        (8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * α + 2 * Q ^ 2 * β + ε * Q ^ 2 * lam - 4 * α * β)) /
        (Model.SM.feynmanDenom true (lam : ℝ) η * Model.SM.feynmanDenom true ((lam - 2 * α : ℝ) : ℂ) η *
          Model.SM.feynmanDenom true ((lam - 2 * β : ℝ) : ℂ) η)) := by
  set t := Term.base kin R with ht
  have hkin : t.kin = kin := rfl
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), (6 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12)] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hpdf]
  have hgr : gluonReps (Γ := vertexG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := vertexG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ]
  obtain ⟨e1, e2, hgt⟩ := gluonTermsD_uncut t H η (h := (8 : Fin 12)) rfl (fun _ => rfl) hG
  have hsq : sqD t H (8 : Fin 12) = (lam : ℝ) := by
    rw [← hk.ll, ← m8]
    simp [sqD, ltCoeff_dir_zero t hH]
  rw [hsq] at hgt
  have hL := lead_chain5 t H η (8 : Fin 12)
    (Chain.sideConj ((vertexG f).side ((vertexG f).g.vtx (8 : Fin 12))) (-I) /
      Model.SM.feynmanDenom ((vertexG f).side ((vertexG f).g.vtx (8 : Fin 12))) (lam : ℝ) η)
    (lead_target t hins H η (ho := (0 : Fin 12)) rfl)
    (lead_prop t hins hres hH η (ho := (6 : Fin 12)) rfl rfl)
    (lead_prop t hins hres hH η (ho := (2 : Fin 12)) rfl rfl)
    (lead_cut t hins hres hH η (ho := (9 : Fin 12)) rfl rfl rfl)
    (lead_target t hins H η (ho := (4 : Fin 12)) rfl)
    (lead_qqg t H (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) _ rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (2 : Fin 12)) (f := f) rfl)
    (lead_qqg t H (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) _ rfl
        (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp))
    (lead_current t H _ (ho := (4 : Fin 12)) (f := f) rfl)
  rw [m6, m2, m9, hk.rr, hk.ss] at hL
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = -I * ((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2) /
      (Model.SM.feynmanDenom true (lam : ℝ) η * Model.SM.feynmanDenom true ((lam - 2 * α : ℝ) : ℂ) η *
        Model.SM.feynmanDenom true ((lam - 2 * β : ℝ) : ℂ) η) := ⟨_, rfl⟩
  have hCe : (Chain.sideConj ((vertexG f).side ((vertexG f).g.vtx (8 : Fin 12))) (-I) /
      Model.SM.feynmanDenom ((vertexG f).side ((vertexG f).g.vtx (8 : Fin 12))) (lam : ℝ) η) *
      (star (I * (kin.charge f : ℂ)) * 1 * (I * (4 * Real.pi : ℝ)) *
        (I / Model.SM.feynmanDenom true ((lam - 2 * β : ℝ) : ℂ) η) * (I * (kin.charge f : ℂ)) *
        (I / Model.SM.feynmanDenom true ((lam - 2 * α : ℝ) : ℂ) η) * (I * (4 * Real.pi : ℝ))) = C := by
    rw [hC]
    change (-I / Model.SM.feynmanDenom true (lam : ℝ) η) * _ = _
    generalize Model.SM.feynmanDenom true (lam : ℝ) η = D1
    generalize Model.SM.feynmanDenom true ((lam - 2 * α : ℝ) : ℂ) η = D2
    generalize Model.SM.feynmanDenom true ((lam - 2 * β : ℝ) : ℂ) η = D3
    have h6 : I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring
    have h7 : I ^ 7 = -I := by rw [show 7 = 6 + 1 from rfl, pow_succ, h6]; ring
    simp
    linear_combination ((4 * Real.pi) ^ 2 * (kin.charge f : ℂ) ^ 2 * D1⁻¹ * D2⁻¹ * D3⁻¹) * h7
  have hLw : Lead (chainLineD t H η .metric [(0 : Fin 12), (6 : Fin 12), (2 : Fin 12), (9 : Fin 12), (4 : Fin 12)]
      [((8 : Fin 12), (Chain.sideConj ((vertexG f).side ((vertexG f).g.vtx (8 : Fin 12))) (-I) /
        Model.SM.feynmanDenom ((vertexG f).side ((vertexG f).g.vtx (8 : Fin 12))) (lam : ℝ) η,
        .label, .label))]) C
      [.idx 12, .vec (cvec K), .idx 8, .vec (cvec s), .idx 12, .vec (cvec r), .idx 8] := by
    rw [← hCe]
    exact hL
  rw [quarkDISNumerator_eq_uncut t H η _ hoc hgr hgt hLw, hcl, pow_zero, mul_one]
  have hw : ([.idx 12, .vec (cvec K), .idx 8, .vec (cvec s), .idx 12, .vec (cvec r), .idx 8] :
      List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12) = [.vec (cvec (momentum 1)), .vec (cvec K), .idx 8,
        .vec (cvec s), .vec (cvec (momentum 1)), .vec (cvec r), .idx 8] := rfl
  change _ * quarkContraction t (0 : Fin 12) (1 : Fin 12) (_ + _ • flatMatD H _ [(C,
    ([.idx 12, .vec (cvec K), .idx 8, .vec (cvec s), .idx 12, .vec (cvec r), .idx 8] :
      List (Chain.Atom (Fin 4 → ℂ))).map (photonSub 12))]) = _
  rw [hw, quarkContraction_real f t ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
  have hY : (DiracModel4.γ (cvec (momentum 1)) * flatMatD H (4 - 2 * ε) [(C, [.vec (cvec (momentum 1)),
      .vec (cvec K), .idx 8, .vec (cvec s), .vec (cvec (momentum 1)), .vec (cvec r), .idx 8])]).trace = 0 := by
    obtain ⟨X, hX⟩ := flatMatD_left H (4 - 2 * ε) C (cvec (momentum 1)) (cvec K) (cvec s)
      (cvec (momentum 1)) (cvec r) 8
    rw [hX, trace_left_zero]
  rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    hY, flatMatD_crossed H _ _ _ _ _ (by decide)]
  simp only [mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    smul_eq_mul, trace4, g_cvec, momentum_sq, dot_symm s r, dot_symm K r, dot_symm K s,
    dot_symm r (momentum 1), dot_symm s (momentum 1), dot_symm K (momentum 1), hk.pr, hk.ps,
    hk.pK, hk.rs, hk.rK, hk.sK]
  rw [hC, hkin]
  simp only [realPre]
  generalize Model.SM.feynmanDenom true (lam : ℝ) η = D1
  generalize Model.SM.feynmanDenom true ((lam - 2 * α : ℝ) : ℂ) η = D2
  generalize Model.SM.feynmanDenom true ((lam - 2 * β : ℝ) : ℂ) η = D3
  generalize (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1 = a
  generalize ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = F
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  have hpi1 : (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ 2 = Real.pi := by field_simp
  linear_combination (64 / 3 * F⁻¹ * (kin.charge f : ℂ) ^ 2 * I * a * D1⁻¹ * D2⁻¹ * D3⁻¹ *
    (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * α + 2 * Q ^ 2 * β + ε * Q ^ 2 * lam - 4 * α * β)) * hpi1

end DISFact.HardKernelReal
