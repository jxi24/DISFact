import DISFact.Assembly.NonVacuityVertexVirtTrace

/-!
# [P5.V.1.X5] The pre-integrand of the exact virtual vertex cut: constants, momenta, target

Representative labelling, any routing of the class [P4.h13.reg.c3.d1] with the cut line `9` and the gluon `8`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.X5.h3]** The two target legs of the exact term. -/
theorem leg_exact_virt {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (vertexG f))) (L : FullLoop (vertexG f)) :
    (exactT K R l).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (exactT K R l).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have q1 : R.qCoeff (1 : Fin 12) = 0 := by
    have := (flow_q f R).v0
    have := h.q0
    omega
  have hv : ∀ e, (exactT K R l).vertexMom e L = lineMomentum R K.q e L := fun e => by
    unfold Term.vertexMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply])
  constructor
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.pj, h.q0]; simp
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.one, h.one, h.pj, q1]; simp [lcNeg]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X5.h4]** The pre-integrand of the exact virtual vertex cut in terms of the matrices [P5.V.1.X5.d4]. -/
theorem preIntegrandD_exact_virt {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (hT : GammaTarget K.T f) (l : List (UVSub (vertexG f))) (H : HardSplit (vertexG f)) (η : ℝ) (d : ℂ)
    {c : ℂ} (hc : c = -I / Model.SM.feynmanDenom true (sqD (exactT K R l) H (8 : Fin 12)) η) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • virtMat (exactT K R l) H η d c .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • virtMat (exactT K R l) H η d c .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  set t := exactT K R l with ht
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hoc : openChain t = some [(0 : Fin 12), 6, 2, 9, 4] := by
    simp (config := {decide := true}) [ht, openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  have hin : innerGluonReps (Γ := vertexG f) = [(8 : Fin 12)] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have htg : tgtGluonReps (Γ := vertexG f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hcl : closedFermionLoops (Γ := vertexG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  obtain ⟨e1, e2, hgt⟩ := gluonTermsD_uncut t H η (h := (8 : Fin 12)) rfl (fun _ => rfl) hG
  have hgt : gluonTermsD t H η (8 : Fin 12) = [(c, .label, .label), (0, e1, e2)] := by rw [hc]; exact hgt
  have L0 : quarkLineD t H η (0 : Fin 12) = fone := line_target t hins H η (by simp)
  have L4 : quarkLineD t H η (4 : Fin 12) = fone := line_target t hins H η (by simp)
  have hM : ∀ pm μT, chainMatTD t H η d pm [(0 : Fin 12), 6, 2, 9, 4] μT = virtMat t H η d c pm := by
    intro pm μT
    unfold chainMatTD
    rw [hin, htg]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [chainLineD_eq_hard t H η pm _ L0 L4]
    refine flatMatD_append_zero H d _ _ fun u hu => ?_
    simp only [chainLineD, List.map_cons, List.map_nil, List.prod_cons, zero_mul, GE.fsmul, List.mem_map] at hu
    obtain ⟨x, -, rfl⟩ := hu
    rfl
  have hv : (List.finRange (vertexG f).g.nV).find? (fun v => (vertexG f).g.kind v == .target) =
      some (0 : Fin 5) := by simp (config := {decide := true}) [List.finRange_succ]
  have hcol := colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (hp := by decide) (sx := true) (sy := true) f t
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind)
  obtain ⟨m0, m1⟩ := leg_exact_virt h K l H.loops
  unfold preIntegrandD
  rw [hoc, hv, show t.kin.pdf = none from hpdf]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  rw [factorTerm_exactT K R l, hcl]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (sum_exact_target (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (hp := by decide) (sx := true) (sy := true)
      rfl rfl t t rfl hT H.loops m0 m1 hcol _)
  rw [hM, hM]
  rfl

/-- **[P5.V.1.X5.d5]** The constant of the pre-integrand: labelling, `1/(4π)`, couplings, `C_F`, trace. -/
noncomputable def virtC (e : ℝ) : ℂ :=
  1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) * ((4 * Real.pi) ^ 2 * (e : ℂ) ^ 2) *
    8 * (4 / 3)

/-- **[P5.V.1.X5.d6]** The numerator with the weights of the two photon modes. -/
noncomputable def virtNum (K : Kin nf) (ε : ℂ) (rs : ℝ) (k r s : LC) : ℂ :=
  (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) * virtN1 ε rs k r s -
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 * virtN2 ε rs K.projectorP k r s

/-- **[P5.V.1.X5.h4a]** The algebra of the two photon modes. -/
theorem virt_pre_algebra (M₁ M₂ N : Matrix (Fin 4) (Fin 4) ℂ) {c₀ c₁ A B e D ε dn n₁ n₂ : ℂ}
    (T1 : Matrix.trace (M₁ * N) = -I * e / D * (8 * (1 - ε) * n₁))
    (T2 : Matrix.trace (M₂ * N) = -I * e / D * (8 * n₂)) :
    c₀ * c₁ * (Matrix.trace ((-A • M₁ + B • M₂) * N) * (4 / 3 * dn)) =
      I * (c₀ * c₁ * e * 8 * (4 / 3)) / D * (A * (1 - ε) * n₁ - B * n₂) * dn := by
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, T1, T2]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X5.b] The pre-integrand of the exact virtual vertex cut**, representative labelling, at `ε ≠ 0`. The lines
carry `l` (gluon), `r`, `s` (uncut quarks) and `K` (cut quark); all three uncut lines get the extra momentum `ρ`. It is
`i C / (D(l²) D(r²) D(s²))` times [P5.V.1.X5.d6] times the target density at `k`. -/
theorem virt_pre {R : MomentumRouting (vertexG f)} {k j : Fin (vertexG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hG : K.gaugeParam = 1)
    (hT : GammaTarget K.T f) (u : List (UVSub (vertexG f))) (L : FullLoop (vertexG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0)
    {l r s K' : LC} (hl : lineMomentum R K.q (8 : Fin 12) L = l) (hr : lineMomentum R K.q (6 : Fin 12) L = r)
    (hs : lineMomentum R K.q (2 : Fin 12) L = s) (hK : lineMomentum R K.q (9 : Fin 12) L = K') :
    preIntegrandD (exactT K R u) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      I * virtC (K.charge f) / virtDen (LC.dot l l - ρ ^ 2) (LC.dot r r - ρ ^ 2) (LC.dot s s - ρ ^ 2) η *
        virtNum K ε (LC.dot r s - ρ ^ 2) K' r s *
        K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  set H : HardSplit (vertexG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R u).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R u) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have ht := route_vertex R
  have a6 : R.loopCoeff (6 : Fin 12) j = R.loopCoeff (2 : Fin 12) j := by have := ht.eq (6 : Fin 12) j; simpa using this
  have a9 : R.loopCoeff (9 : Fin 12) j = 0 := by have := ht.eq (9 : Fin 12) j; simpa [h.pj] using this
  have a8 : R.loopCoeff (8 : Fin 12) j = -R.loopCoeff (2 : Fin 12) j := by
    have := ht.eq (8 : Fin 12) j; simpa [h.pj] using this
  have hσ : (R.loopCoeff (2 : Fin 12) j : ℂ) * (R.loopCoeff (2 : Fin 12) j : ℂ) = 1 := by
    have : R.loopCoeff (2 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j := by rw [a8, neg_neg]
    rw [this]
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  have s8 : sqD (exactT K R u) H (8 : Fin 12) = ((LC.dot l l - ρ ^ 2 : ℝ) : ℂ) := by
    unfold sqD
    rw [(hprop 8).trans hl, show H.dir = Pi.single j 1 from rfl, hlc, a8, show H.lsq = -ρ ^ 2 from rfl]
    push_cast
    linear_combination (-(ρ : ℂ) ^ 2) * hσ
  obtain ⟨T1, T2⟩ := trace_virt_exact (exactT K R u) (fun _ => rfl) (fun _ => rfl) H rfl η hε
    (ll := LC.dot l l - ρ ^ 2) (rr := LC.dot r r - ρ ^ 2) (ss := LC.dot s s - ρ ^ 2) (rs := LC.dot r s - ρ ^ 2) hσ
    ((hprop 6).trans hr) ((hprop 2).trans hs) ((hprop 9).trans hK) ((hlc 6).trans (by rw [a6])) (hlc 2)
    ((hlc 9).trans (by rw [a9]; simp)) (by rw [hH]; ring) (by rw [hH]; ring) (by rw [hH]; ring) (P := K.projectorP) rfl
  refine (preIntegrandD_exact_virt h K hpdf hG hT u H η (4 - 2 * ε)
    (c := -I / Model.SM.feynmanDenom true ((LC.dot l l - ρ ^ 2 : ℝ) : ℂ) η) (by rw [s8])).trans ?_
  exact virt_pre_algebra _ _ _ T1 T2

/-- **[P5.V.1.X5.h5a]** `vertexG` is the representative of its shape. -/
theorem graph_outer_vertex (f : Fin nf) : (OrderTwoShape.outer true true).graph f f false = vertexG f := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) false =
      ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] := by
    funext h; fin_cases h <;> rfl
  exact congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]
          pair_invol := by decide
          field := F }
      side := ![true, true, false, true, true] } : CutGraph nf)) hF

/-- **[P5.V.1.X5.h5] Every routing [GE.7] of a labelling of `vertexG`** has the gluon as loop coordinate. -/
theorem exists_loopRoute_vertex (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH))
    {R' : MomentumRouting ((vertexG f).relabel σV σH)} (hR : routing ((vertexG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (9 : Fin 12) (8 : Fin 12) k j := by
  have e2 : (OrderTwoShape.outer true true).graph f f false = vertexG f := graph_outer_vertex f
  have h : UnionIn ((OrderTwoShape.outer true true).graph f f false) True False :=
    ⟨(unionIn_shape (S := .outer true true) (V := (id : Fin 5 → Fin 5))
        (repGraph_hasSkel (nf := nf) _ _ ![.quark f, .antiquark f] (fun _ => f) false _ _ _ _ (by decide) (by decide) rfl rfl)
        (fun _ => rfl) (by decide)).1, fun v hv =>
      ((unionIn_shape (S := .outer true true) (V := (id : Fin 5 → Fin 5))
        (repGraph_hasSkel (nf := nf) _ _ ![.quark f, .antiquark f] (fun _ => f) false _ _ _ _ (by decide) (by decide) rfl rfl)
        (fun _ => rfl) (by decide)).2 v hv).imp_right (Or.imp (And.imp_right fun _ => trivial) (And.imp_right (by decide)))⟩
  have hU : UnionIn (vertexG f) True False := e2 ▸ h
  refine exists_loopRoute (E := [2, 10, 3, 6, 9, 5]) (EQ := [2, 10, 9, 5]) (vertexG_isDIS f) (.inl rfl) rfl
    (by decide) (by decide) ?_ (by decide) (hU.1 (0 : Fin 5) rfl) (by decide) (by decide) (by decide) σV σH hR
  have hx : ∀ e ∈ [(2 : Fin 12), 10, 9, 5], ((OrderTwo.repVtx e).1 ≠ 0 ∧ (OrderTwo.repVtx e).1 ≠ 3) ∧
    (OrderTwo.repVtx ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 0 ∧
      (OrderTwo.repVtx ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) e)).1 ≠ 3 := by decide
  exact fun e he => ⟨not_mem_union hU _ (hx e he).1.1 (fun h => absurd h (hx e he).1.2) (fun _ => id),
    not_mem_union hU _ (hx e he).2.1 (fun h => absurd h (hx e he).2.2) (fun _ => id)⟩

end DISFact.NonVac
