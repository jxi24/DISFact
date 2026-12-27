import DISFact.Assembly.WitnessStruckTargetCancel
import DISFact.Regions.SpacelikeWitness

/-!
# The witness amplitude does not depend on `k⁺` inside the support [P5.V.d2]

For the spacelike witness target the input `hL` of `norm_struck_three_cuts_le` and `norm_struck_target_cuts_le` holds with
`M = 0` as soon as the target leg has `0 < k⁺ ≤ P⁺` on the real and on the virtual cuts.
-/

namespace DISFact

/-- **[P5.V.d2]** On one leg on each side at equal momenta the spacelike witness amplitude [H3.1.d4] depends on `k⁺` only
through the support `0 < k⁺ ≤ 1`. -/
theorem spacelikeQuarkTarget_amp_plus (nf : ℕ) (f : Fin nf) (φ φ' : FieldKind nf) {u v : LC}
    (hm : u.minus = v.minus) (hp : u.perp = v.perp) (hu : 0 < u.plus ∧ u.plus ≤ 1) (hv : 0 < v.plus ∧ v.plus ≤ 1)
    (spins : (j : Fin [(φ, true), (φ', false)].length) → ([(φ, true), (φ', false)].get j).1.spinIdx)
    (colors : (j : Fin [(φ, true), (φ', false)].length) → ([(φ, true), (φ', false)].get j).1.colorIdx) :
    (spacelikeQuarkTarget nf f).amp [(φ, true), (φ', false)] ![u, u] spins colors =
      (spacelikeQuarkTarget nf f).amp [(φ, true), (φ', false)] ![v, v] spins colors := by
  have h0 : ∀ j : Fin 2, ((![u, u] : Fin 2 → LC) j).minus = ((![v, v] : Fin 2 → LC) j).minus := by
    intro j; fin_cases j <;> exact hm
  have h1 : ∀ j : Fin 2, ((![u, u] : Fin 2 → LC) j).perp = ((![v, v] : Fin 2 → LC) j).perp := by
    intro j; fin_cases j <;> exact hp
  simp only [spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, spacelikeWeight, gaussQuarkTarget,
    TargetSubgraph.mulWeight, gaussTarget]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) rfl ?_)
  · refine congrArg Complex.ofReal (Finset.prod_congr rfl fun j _ => ?_)
    exact congrArg spacelikeCutoff (h0 j)
  · have hw : ∀ w : LC, 0 < w.plus ∧ w.plus ≤ 1 →
        ((0 < ∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = true,
            ((![w, w] : Fin 2 → LC) j).plus ∧
          ∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = true,
            ((![w, w] : Fin 2 → LC) j).plus ≤ 1 ∧ (∀ j : Fin 2, |((![w, w] : Fin 2 → LC) j).plus| ≤ 1) ∧
          ((∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = true,
              ((![w, w] : Fin 2 → LC) j).plus) =
            ∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = false,
              ((![w, w] : Fin 2 → LC) j).plus ∧
          (∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = true,
              ((![w, w] : Fin 2 → LC) j).minus) =
            ∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = false,
              ((![w, w] : Fin 2 → LC) j).minus ∧
          (∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = true,
              ((![w, w] : Fin 2 → LC) j).perp) =
            ∑ j : Fin 2 with (([(φ, true), (φ', false)] : List (FieldKind nf × Bool)).get j).2 = false,
              ((![w, w] : Fin 2 → LC) j).perp))) := by
      intro w hw
      have ha : |w.plus| ≤ 1 := by rw [abs_of_pos hw.1]; exact hw.2
      simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, hw.1, hw.2, ha]
    have hE : ((∏ j : Fin 2, Real.exp (-((|((![u, u] : Fin 2 → LC) j).minus| * 1 +
          ‖((![u, u] : Fin 2 → LC) j).perp‖ ^ 2) / 1 ^ 2)) : ℝ) : ℂ) =
        ((∏ j : Fin 2, Real.exp (-((|((![v, v] : Fin 2 → LC) j).minus| * 1 +
          ‖((![v, v] : Fin 2 → LC) j).perp‖ ^ 2) / 1 ^ 2)) : ℝ) : ℂ) := by
      refine congrArg Complex.ofReal (Finset.prod_congr rfl fun j _ => ?_)
      rw [h0 j, h1 j]
    have gen : ∀ (A B C : Prop) {_ : Decidable (A ∧ B)} {_ : Decidable (A ∧ C)} (e e' : ℂ), B → C → e = e' →
        (if A ∧ B then e else 0) = (if A ∧ C then e' else 0) := by
      intro A B C _ _ e e' hB hC he
      subst he
      by_cases hA : A <;> simp [hA, hB, hC]
    exact gen _ _ _ _ _ (hw u hu) (hw v hv) hE

namespace GE

variable {nf : ℕ}

section OneCut

variable {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** What leaves the target through `l` returns through `r`: the exact leg momenta. -/
theorem StruckGraph.leg_momentum (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (hv : t.vsub T = MomSub.id Γ) (L : FullLoop Γ) : lcNeg (t.vertexMom (Γ.g.pair r) L) = t.vertexMom l L := by
  classical
  have hne : l ≠ Γ.g.pair r := by
    intro e
    have h := S.fl
    rw [e, S.legs.wf.dual, S.fr] at h
    cases h
  have hset : Γ.g.halfEdgesAt T = {l, Γ.g.pair r} := by
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact S.at_target
    · rintro (rfl | rfl)
      exacts [S.lT, S.rT]
  have hq : t.route.qCoeff l = t.route.qCoeff r := by
    have h := t.route.cons_q T
    rw [hset, Finset.sum_pair hne, t.route.pair_q] at h
    simp only [qSource, S.kT, VertexKind.photonFlavor] at h
    simp at h
    linarith
  have hc : t.route.loopCoeff l = t.route.loopCoeff r := by
    have h := t.route.cons_loop T
    rw [hset, Finset.sum_pair hne, t.route.pair_loop] at h
    exact add_neg_eq_zero.mp h
  have e1 : t.vertexMom l L = lineMomentum t.route t.kin.q l L := by
    rw [Term.vertexMom, S.lT, hv, MomSub.id_apply]
  have e2 : t.vertexMom (Γ.g.pair r) L = lineMomentum t.route t.kin.q (Γ.g.pair r) L := by
    rw [Term.vertexMom, S.rT, hv, MomSub.id_apply]
  rw [e1, e2, lineMomentum_pair_neg]
  have e3 : lineMomentum t.route t.kin.q r L = lineMomentum t.route t.kin.q l L := by
    unfold lineMomentum
    rw [hc, hq]
  rw [e3]
  simp [lcNeg]

/-- **[P5.V.d2]** The target factor of the struck-line graph at the leg momentum `k`. -/
theorem StruckGraph.targetFactor_eq (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sy : Γ.side y = false) (t : Term Γ) (hb : t.blobMap = none) (hv : t.vsub T = MomSub.id Γ) (L : FullLoop Γ)
    (σ : Assign Γ) : targetFactor t σ L T = t.kin.T.amp [(Γ.g.field l, true), (Γ.g.field (Γ.g.pair r), false)]
      ![t.vertexMom l L, t.vertexMom l L] (Fin.cons (σ l).1 (Fin.cons (σ (Γ.g.pair r)).1 finZeroElim))
      (Fin.cons (toColorIdx _ (σ l).2) (Fin.cons (toColorIdx _ (σ (Γ.g.pair r)).2) finZeroElim)) := by
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_struck S t sx sy) (by simp), targetFactorOn_pair_of t hb]
  have e1 : Γ.side (Γ.g.vtx (Γ.g.pair l)) = true := by rw [S.lx, sx]
  have e2 : Γ.side (Γ.g.vtx (Γ.g.pair (Γ.g.pair r))) = false := by rw [Γ.g.pair_invol, S.ry, sy]
  have key : ∀ (b0 b1 : Bool) (m : Fin 2 → LC), b0 = true → b1 = false → m = ![t.vertexMom l L, t.vertexMom l L] →
      t.kin.T.amp [(Γ.g.field l, b0), (Γ.g.field (Γ.g.pair r), b1)] m
        (Fin.cons (σ l).1 (Fin.cons (σ (Γ.g.pair r)).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ l).2) (Fin.cons (toColorIdx _ (σ (Γ.g.pair r)).2) finZeroElim)) =
      t.kin.T.amp [(Γ.g.field l, true), (Γ.g.field (Γ.g.pair r), false)] ![t.vertexMom l L, t.vertexMom l L]
        (Fin.cons (σ l).1 (Fin.cons (σ (Γ.g.pair r)).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ l).2) (Fin.cons (toColorIdx _ (σ (Γ.g.pair r)).2) finZeroElim)) := by
    rintro _ _ _ rfl rfl rfl
    rfl
  refine key _ _ _ e1 e2 ?_
  simp [e1, e2, S.leg_momentum t hv L]

end OneCut

variable {G : FGraph nf} {s s' : Fin G.nV → Bool} {f f₀ : Fin nf} {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}

/-- **[P5.V.d2]** The witness target factor on two cuts whose leg momenta differ only in `k⁺`, inside the support. -/
theorem targetFactor_witness_congr (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hT : t.kin.T = spacelikeQuarkTarget nf f₀)
    (hT' : t'.kin.T = spacelikeQuarkTarget nf f₀) (hb : t.blobMap = none) (hb' : t'.blobMap = none)
    (hv : t.vsub T = MomSub.id _) (hv' : t'.vsub T = MomSub.id _) (L : FullLoop (⟨G, s⟩ : CutGraph nf))
    (L' : FullLoop (⟨G, s'⟩ : CutGraph nf)) (hm : (t.vertexMom l L).minus = (t'.vertexMom l L').minus)
    (hp : (t.vertexMom l L).perp = (t'.vertexMom l L').perp)
    (h1 : 0 < (t.vertexMom l L).plus ∧ (t.vertexMom l L).plus ≤ 1)
    (h2 : 0 < (t'.vertexMom l L').plus ∧ (t'.vertexMom l L').plus ≤ 1) (σ : Assign (⟨G, s⟩ : CutGraph nf)) :
    targetFactor t σ L T = targetFactor (Γ := ⟨G, s'⟩) t' σ L' T := by
  rw [S.targetFactor_eq sx sy t hb hv L σ, hT]
  refine Eq.trans ?_ (S'.targetFactor_eq sx' sy' t' hb' hv' L' σ).symm
  rw [hT']
  exact spacelikeQuarkTarget_amp_plus nf f₀ _ _ hm hp h1 h2 _ _

/-- **[P5.V.d2]** `struckPhi_congr` from the equality of the target factors.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhi_congr_of_target (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hkin : t.kin = t'.kin)
    (hlp : t.leadingPower = t'.leadingPower) (hi : ∀ h, t.ins h = 1) (hi' : ∀ h, t'.ins h = 1)
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf)) (η η' : ℝ)
    (ht : ∀ σ : Assign (⟨G, s⟩ : CutGraph nf), targetFactor t σ L T = targetFactor (Γ := ⟨G, s'⟩) t' σ L' T)
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L η T x y a c l r N = struckPhi t' L' η' T x y a c l r N ∧
      struckPhiP t L η T x y a c l r N = struckPhiP t' L' η' T x y a c l r N := by
  have hfk : t.factorTerm.kin = t'.factorTerm.kin := by simp only [Term.factorTerm, hkin, hlp]
  have hch : t.factorTerm.kin.charge = t'.factorTerm.kin.charge := by rw [hfk]
  have kl : G.kind (G.vtx l) = .target := (congrArg G.kind S.lT).trans S.kT
  have kr : G.kind (G.vtx (G.pair r)) = .target := (congrArg G.kind S.rT).trans S.kT
  have q1 := quarkLineMat_target (Γ := ⟨G, s⟩) t.factorTerm L η hi (.inl kl)
  have q2 := quarkLineMat_target (Γ := ⟨G, s⟩) t.factorTerm L η hi (.inr kr)
  have q3 := quarkLineMat_target (Γ := ⟨G, s'⟩) t'.factorTerm L' η' hi' (.inl kl)
  have q4 := quarkLineMat_target (Γ := ⟨G, s'⟩) t'.factorTerm L' η' hi' (.inr kr)
  have q2' := quarkLineMat_target (Γ := ⟨G, s⟩) t.factorTerm L η (h := G.pair (G.pair r)) hi
    (.inr (by rw [G.pair_invol]; exact kr))
  have q4' := quarkLineMat_target (Γ := ⟨G, s'⟩) t'.factorTerm L' η' (h := G.pair (G.pair r)) hi'
    (.inr (by rw [G.pair_invol]; exact kr))
  have v1 := fun (σ : Assign (⟨G, s⟩ : CutGraph nf)) (ρL ρR : Fin 4) =>
    vertexFactor_current_congr S.kx (sx.trans sx'.symm) t.factorTerm t'.factorTerm hch σ L L' ρL ρR
  have v2 := fun (σ : Assign (⟨G, s⟩ : CutGraph nf)) (ρL ρR : Fin 4) =>
    vertexFactor_current_congr S.ky (sy.trans sy'.symm) t.factorTerm t'.factorTerm hch σ L L' ρL ρR
  have v4 : ∀ σ, pairFactor t.factorTerm σ L η (.quark l (G.pair r)) =
      pairFactor (Γ := ⟨G, s'⟩) t'.factorTerm σ L' η' (.quark l (G.pair r)) := by
    intro σ
    have fl : G.field l = .quark f := S.fl
    simp only [pairFactor, fl, quarkPairFactor, q1, q2', q3, q4']
  constructor
  · unfold struckPhi
    rw [hfk, hpre]
    refine congrArg (disPrefactor (⟨G, s'⟩ : CutGraph nf) * ·) ?_
    refine Finset.sum_congr rfl fun ρL _ => Finset.sum_congr rfl fun ρR _ => ?_
    refine congrArg (photonWeight 4 t'.factorTerm.kin.projectorP t'.factorTerm.kin.q
      t'.factorTerm.kin.Q t'.factorTerm.kin.i ρL ρR * ·) ?_
    refine Finset.sum_congr rfl fun σ _ => congrArg (· * (N (spinOf (Γ := ⟨G, s⟩) σ (G.pair c))
      (spinOf (Γ := ⟨G, s⟩) σ a) * struckCol (colOf (Γ := ⟨G, s⟩) σ (G.pair c))
        (colOf (Γ := ⟨G, s⟩) σ a))) ?_
    unfold struckOuter
    rw [q1, q2, q3, q4, v1 σ ρL ρR, v2 σ ρL ρR, ht σ]
    rfl
  · unfold struckPhiP
    rw [hfk, hpre]
    refine congrArg (disPrefactor (⟨G, s'⟩ : CutGraph nf) * ·) ?_
    refine Finset.sum_congr rfl fun ρL _ => Finset.sum_congr rfl fun ρR _ => ?_
    refine congrArg (photonWeight 4 t'.factorTerm.kin.projectorP t'.factorTerm.kin.q
      t'.factorTerm.kin.Q t'.factorTerm.kin.i ρL ρR * ·) ?_
    refine Finset.sum_congr rfl fun σ _ => congrArg (· * (N (spinOf (Γ := ⟨G, s⟩) σ (G.pair c))
      (spinOf (Γ := ⟨G, s⟩) σ a) * struckCol (colOf (Γ := ⟨G, s⟩) σ (G.pair c))
        (colOf (Γ := ⟨G, s⟩) σ a))) ?_
    unfold struckOuterP
    rw [v1 σ ρL ρR, v2 σ ρL ρR, ht σ, v4 σ]

/-- **[P5.V.d2] The input `hL` for the witness, `M = 0`:** the functional takes the same value on the real and on the
virtual cuts, for `Γ` (first part) and for `T_{T}Γ` (second part), if both leg momenta are inside the support. At the edges
`k⁺ = 0` and `k⁺ = P⁺` the amplitude jumps, so no bounded `M` exists there.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhi_witness (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hkin : t'.kin = t.kin)
    (hT : t.kin.T = spacelikeQuarkTarget nf f₀) (hlp : t'.leadingPower = t.leadingPower)
    (hi : ∀ h, t.ins h = 1) (hi' : ∀ h, t'.ins h = 1) (hb : t.blobMap = none) (hb' : t'.blobMap = none)
    (hv : t.vsub T = MomSub.id _) (hv' : t'.vsub T = MomSub.id _)
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf))
    (hm : (t.vertexMom l L).minus = (t'.vertexMom l L').minus)
    (hp : (t.vertexMom l L).perp = (t'.vertexMom l L').perp)
    (h1 : 0 < (t.vertexMom l L).plus ∧ (t.vertexMom l L).plus ≤ 1)
    (h2 : 0 < (t'.vertexMom l L').plus ∧ (t'.vertexMom l L').plus ≤ 1) (N : Matrix (Fin 4) (Fin 4) ℂ) (d : ℝ) :
    ‖struckPhi t L 0 T x y a c l r N - struckPhi t' L' 0 T x y a c l r N‖ ≤ 0 * d ∧
      ‖struckPhiP t L 0 T x y a c l r N - struckPhiP t' L' 0 T x y a c l r N‖ ≤ 0 * d := by
  obtain ⟨e1, e2⟩ := struckPhi_congr_of_target S S' hpre sx sy sx' sy' t t' hkin.symm hlp.symm hi hi' L L' 0 0
    (targetFactor_witness_congr S S' sx sy sx' sy' t t' hT (by rw [hkin]; exact hT) hb hb' hv hv' L L' hm hp h1 h2) N
  rw [e1, e2, sub_self, sub_self, norm_zero, zero_mul]
  exact ⟨le_rfl, le_rfl⟩

end GE

end DISFact
