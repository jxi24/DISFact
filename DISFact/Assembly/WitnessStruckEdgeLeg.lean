import DISFact.Assembly.WitnessStruckEdge
import DISFact.Assembly.WitnessStruckPhoton

/-!
# The target leg and the edge of the support [P5.V.d2]

The target leg of the exact struck-line graph is `k = P − q`. With `q⁺ < 0` the support `0 < k⁺ ≤ 1` of the witness has only
the edge `P⁺ = 1 + q⁺`, so the functional of `Γ` jumps between the cuts only on `LF.struckEdge (1 + q⁺)`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ}

section OneCut

variable {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The photon enters at `x`: the target leg carries one `q` less than the struck line. -/
theorem StruckGraph.leg_qCoeff (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (R : MomentumRouting Γ) : R.qCoeff l = R.qCoeff a - 1 := by
  classical
  have hne : a ≠ Γ.g.pair l := by
    intro e
    have h := S.legs.fa
    rw [e, S.legs.wf.dual, S.fl] at h
    cases h
  have hset : Γ.g.halfEdgesAt x = {a, Γ.g.pair l} := by
    ext h
    simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact S.at_x
    · rintro (rfl | rfl)
      exacts [S.ax, S.lx]
  have h := R.cons_q x
  rw [hset, Finset.sum_pair hne, R.pair_q] at h
  have hs : qSource Γ x = 1 := by
    unfold qSource
    rw [S.kx, sx]
    simp [VertexKind.photonFlavor]
  rw [hs] at h
  linarith

/-- **[P5.V.d2]** The exact target leg is `k = P − q`. -/
theorem StruckGraph.leg_eq (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true) (t : Term Γ)
    (hv : t.vsub T = MomSub.id Γ) (L : FullLoop Γ) :
    (t.vertexMom l L).plus = (lineMomentum t.route t.kin.q a L).plus - t.kin.q.plus ∧
      (t.vertexMom l L).minus = (lineMomentum t.route t.kin.q a L).minus - t.kin.q.minus ∧
      (t.vertexMom l L).perp = (lineMomentum t.route t.kin.q a L).perp - t.kin.q.perp := by
  have e1 : t.vertexMom l L = lineMomentum t.route t.kin.q l L := by
    rw [Term.vertexMom, S.lT, hv, MomSub.id_apply]
  rw [e1]
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, (S.leg_coeffs t.route).1, S.leg_qCoeff sx t.route]
  push_cast
  refine ⟨by ring, by ring, ?_⟩
  rw [sub_smul, one_smul]
  abel

/-- **[P5.V.d2]** In `T_{T}Γ` the plus component of the (exact) target leg is `P̂⁺ − q̂⁺`, if `q` stays off the target
([GE.7u]): then only the factor photon enters. -/
theorem StruckGraph.target_leg_plus (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true) (t : Term Γ)
    {jg jt : Fin Γ.g.loops} (E : TargetTerm t T a b c g l r jt) (B : StruckBasis t.route a g jg jt)
    (hq0 : t.route.qCoeff l = 0) (L : FullLoop Γ) :
    (t.vertexMom l L).plus = (t.factorTerm.propMom a L).plus - t.factorTerm.kin.q.plus := by
  classical
  have e1 : t.vertexMom l L = lineMomentum t.route t.kin.q l L := by
    rw [Term.vertexMom, S.lT, E.vT, MomSub.id_apply]
  have hu : (Finset.univ : Finset (Fin Γ.g.loops)) = {jg, jt} := by
    ext j; simpa using B.two j
  have qa : t.route.qCoeff a = 1 := by
    have h := S.leg_qCoeff sx t.route
    rw [hq0] at h
    linarith
  have p1 : (t.factorTerm.propMom a L).plus = t.route.loopCoeff a jg * (L jg).plus +
      t.route.loopCoeff a jt * (L jt).plus + t.route.qCoeff a * t.factorTerm.kin.q.plus :=
    (propMom_tgtSub t.factorTerm B.two B.ne (h := a) E.la L).1
  rw [e1, lineMomentum_plus_eq, hu, Finset.sum_pair B.ne, hq0, (S.leg_coeffs t.route).1, p1, qa]
  push_cast
  ring

end OneCut

/-- **[P5.V.d2]** With `q⁺ < 0` and `0 ≤ P₁⁺ ≤ P⁺` the support test changes only if the edge `1 + q⁺` lies in between. -/
theorem support_iff_of_off_edge {P P₁ qp : ℝ} (h1 : 0 ≤ P₁) (h2 : P₁ ≤ P) (hq : qp < 0)
    (h : ¬ (P₁ ≤ 1 + qp ∧ 1 + qp < P)) : (0 < P - qp ∧ P - qp ≤ 1) ↔ (0 < P₁ - qp ∧ P₁ - qp ≤ 1) := by
  constructor
  · rintro ⟨-, h4⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨-, h4⟩
    refine ⟨by linarith, ?_⟩
    by_contra h5
    exact h ⟨by linarith, by linarith [not_le.mp h5]⟩

variable {G : FGraph nf} {s s' : Fin G.nV → Bool} {f f₀ : Fin nf} {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}

/-- **[P5.V.d2] The hypothesis `hj0` of `LF.integrableOn_struck_bound` for `Γ`:** off the edge `E = 1 + q⁺` the functional
has the same value on the real cut (`P⁺`) and on a virtual one (`P₁⁺ ≤ P⁺`).
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhi_off_edge (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (E : ExactTerm t) (E' : ExactTerm t')
    (hkin : t'.kin = t.kin) (hT : t.kin.T = spacelikeQuarkTarget nf f₀)
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf))
    (hm : (lineMomentum t'.route t'.kin.q a L').minus = (lineMomentum t.route t.kin.q a L).minus)
    (hp : (lineMomentum t'.route t'.kin.q a L').perp = (lineMomentum t.route t.kin.q a L).perp)
    (h1 : 0 ≤ (lineMomentum t'.route t'.kin.q a L').plus)
    (h2 : (lineMomentum t'.route t'.kin.q a L').plus ≤ (lineMomentum t.route t.kin.q a L).plus)
    (hq : t.kin.q.plus < 0)
    (h : ¬ ((lineMomentum t'.route t'.kin.q a L').plus ≤ 1 + t.kin.q.plus ∧
      1 + t.kin.q.plus < (lineMomentum t.route t.kin.q a L).plus)) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L 0 T x y a c l r N = struckPhi t' L' 0 T x y a c l r N := by
  obtain ⟨a1, a2, a3⟩ := S.leg_eq sx t (E.vsub T) L
  obtain ⟨b1, b2, b3⟩ := S'.leg_eq sx' t' (E'.vsub T) L'
  refine (struckPhi_witness_edge S S' hpre sx sy sx' sy' t t' hkin hT (E'.lead.trans E.lead.symm) E.ins E'.ins
    E.blob E'.blob (E.vsub T) (E'.vsub T) L L' ?_ ?_ ?_ N).1
  · rw [a2, b2, hm, hkin]
  · rw [a3, b3, hp, hkin]
  · rw [a1, b1]
    have hq' : t'.kin.q.plus = t.kin.q.plus := by rw [hkin]
    rw [hq']
    exact support_iff_of_off_edge h1 h2 hq h

set_option maxHeartbeats 800000 in
/-- **[P5.V.d2]** The same for `T_{T}Γ`, with the edge at `1 + q̂⁺`. There `P̂⁺ = 0` on the virtual cuts, so by
`LF.struck_edge_zero` there is no jump on the collinear region `P̂⁺_real ≤ e` for `e ≤ 1 + q̂⁺`.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhiP_off_edge (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) {jg jt : Fin G.loops}
    (E : TargetTerm t T a b c g l r jt) (E' : TargetTerm t' T a b c g l r jt)
    (B : StruckBasis t.route a g jg jt) (B' : StruckBasis t'.route a g jg jt) (hk : t'.kin = t.kin)
    (hlp : t'.leadingPower = t.leadingPower) (hc : t'.route.loopCoeff = t.route.loopCoeff)
    (hq : t'.route.qCoeff = t.route.qCoeff) (hq0 : t.route.qCoeff l = 0)
    (hT : t.kin.T = spacelikeQuarkTarget nf f₀) (ℓ : LoopMomenta (⟨G, s⟩ : CutGraph nf))
    (h1 : 0 ≤ (t'.factorTerm.propMom a (hardMapMinus t' 0 0 ℓ 0).1).plus)
    (h2 : (t'.factorTerm.propMom a (hardMapMinus t' 0 0 ℓ 0).1).plus ≤
      (t.factorTerm.propMom a (hardMapMinus t 0 0 ℓ 0).1).plus)
    (hqp : t.factorTerm.kin.q.plus < 0)
    (h : ¬ ((t'.factorTerm.propMom a (hardMapMinus t' 0 0 ℓ 0).1).plus ≤ 1 + t.factorTerm.kin.q.plus ∧
      1 + t.factorTerm.kin.q.plus < (t.factorTerm.propMom a (hardMapMinus t 0 0 ℓ 0).1).plus))
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhiP t (hardMapMinus t 0 0 ℓ 0).1 0 T x y a c l r N =
      struckPhiP t' (hardMapMinus t' 0 0 ℓ 0).1 0 T x y a c l r N := by
  have hfk : t'.factorTerm.kin = t.factorTerm.kin := by simp only [Term.factorTerm, hk, hlp]
  have hcc : ∀ j, t'.route.loopCoeff l j = t.route.loopCoeff l j := fun j => congrFun (congrFun hc l) j
  have hqq : t'.route.qCoeff l = t.route.qCoeff l := congrFun hq l
  have u1 := S.target_leg_plus sx t E B hq0 (hardMapMinus t 0 0 ℓ 0).1
  have u2 := S'.target_leg_plus sx' t' E' B' (hqq.trans hq0) (hardMapMinus t' 0 0 ℓ 0).1
  have e1 : t.vertexMom l (hardMapMinus t 0 0 ℓ 0).1 = lineMomentum t.route t.kin.q l (hardMapMinus t 0 0 ℓ 0).1 := by
    have v1 : t.vsub (G.vtx l) = MomSub.id _ := (congrArg t.vsub S.lT).trans E.vT
    change lineMomentum t.route t.kin.q l ((t.vsub (G.vtx l)).apply _) = _
    rw [v1, MomSub.id_apply]
  have e2 : t'.vertexMom l (hardMapMinus t' 0 0 ℓ 0).1 =
      lineMomentum t'.route t'.kin.q l (hardMapMinus t' 0 0 ℓ 0).1 := by
    have v2 : t'.vsub (G.vtx l) = MomSub.id _ := (congrArg t'.vsub S.lT).trans E'.vT
    change lineMomentum t'.route t'.kin.q l ((t'.vsub (G.vtx l)).apply _) = _
    rw [v2, MomSub.id_apply]
  refine (struckPhi_witness_edge S S' hpre sx sy sx' sy' t t' hk hT hlp E.ins E'.ins E.blob E'.blob E.vT E'.vT _ _
    ?_ ?_ ?_ N).2
  · rw [e1, e2]
    unfold lineMomentum lcAdd zlin lcZsmul
    dsimp only
    rw [hk, hqq]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [hcc j, (hardMapMinus_minus_perp t ℓ 0 j).1]
    exact congrArg _ (hardMapMinus_minus_perp t' ℓ 0 j).1.symm
  · rw [e1, e2]
    unfold lineMomentum lcAdd zlin lcZsmul
    dsimp only
    rw [hk, hqq]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [hcc j, (hardMapMinus_minus_perp t ℓ 0 j).2]
    exact congrArg _ (hardMapMinus_minus_perp t' ℓ 0 j).2.symm
  · rw [u1, u2, hfk]
    exact support_iff_of_off_edge h1 h2 hqp h

end GE

end DISFact
