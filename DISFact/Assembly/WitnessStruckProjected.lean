import DISFact.Assembly.WitnessStruckLink

/-!
# The struck line of the target region `T_{T}Γ`: pair projection [P5.V.d2] (B99 (A))

`preIntegrand_eq_struckPhiP`: with the quark pair projection [GE.E10c] at the two target legs, `preIntegrand` is the
functional `struckPhiP` at the insertion, as for the exact graph (`preIntegrand_eq_struckPhi`). `struckPhiP_congr`:
it is the same on two cuts with equal prefactors ([P5.V.d2c]) at equal momenta of the target legs.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2] Everything outside the insertion, with the pair projection:** the photon vertices, the pair factor
[GE.E10c] in place of the two target lines, and the target amplitude. -/
noncomputable def struckOuterP (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (l r : Fin Γ.g.nH) (ρL ρR : Fin 4) (σ : Assign Γ) : ℂ :=
  vertexFactor t.factorTerm σ L ρL ρR x * vertexFactor t.factorTerm σ L ρL ρR y *
    pairFactor t.factorTerm σ L η (.quark l (Γ.g.pair r)) * targetFactor t σ L T

/-- **[P5.V.d2]** `struckOuterP` does not read the labels at `p` and `q`. -/
theorem struckOuterP_update {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}
    (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ρL ρR : Fin 4) (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = p ∨ Γ.g.vtx h = q) (σ : Assign Γ)
    (i : HIdx Γ h) :
    struckOuterP t L η T x y l r ρL ρR (Function.update σ h i) =
      struckOuterP t L η T x y l r ρL ρR σ := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, -, -⟩, ⟨-, npx, npy⟩, ⟨nqx, nqy⟩, -⟩ := hn
  have hx : Γ.g.vtx h ≠ x := by
    rcases hh with e | e <;> rw [e]
    exacts [npx, nqx]
  have hy : Γ.g.vtx h ≠ y := by
    rcases hh with e | e <;> rw [e]
    exacts [npy, nqy]
  have hT : Γ.g.vtx h ≠ T := by
    rcases hh with e | e <;> rw [e]
    exacts [Ne.symm nTp, Ne.symm nTq]
  have ne : ∀ {k v}, Γ.g.vtx k = v → Γ.g.vtx h ≠ v → k ≠ h := by
    rintro k v h1 h2 rfl; exact h2 h1
  have n1 := ne S.lT hT
  have n2 := ne S.lx hx
  have n3 := ne S.ry hy
  have n4 := ne S.rT hT
  have n5 : Γ.g.pair (Γ.g.pair r) ≠ h := by rw [Γ.g.pair_invol]; exact n3
  have hp : pairFactor t.factorTerm (Function.update σ h i) L η (.quark l (Γ.g.pair r)) =
      pairFactor t.factorTerm σ L η (.quark l (Γ.g.pair r)) := by
    simp only [pairFactor, S.fl, quarkPairFactor, Function.update_of_ne n1, Function.update_of_ne n2,
      Function.update_of_ne n4, Function.update_of_ne n5]
  unfold struckOuterP
  rw [vertexFactor_current_update S.kx _ _ _ _ _ hx, vertexFactor_current_update S.ky _ _ _ _ _ hy, hp,
    targetFactor_congr_assign t L T fun e he => Function.update_of_ne (ne he hT) _ _]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] `preIntegrand` of a struck-line graph with the quark pair projection** [GE.E10c] at the target legs, for
any cut, labelling, routing and residue rules: `preIntegrand_struck` with `struckOuterP`. -/
theorem preIntegrand_struck_proj {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}
    (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (t : Term Γ)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = [.quark l (Γ.g.pair r)]) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (L : FullLoop Γ) (η : ℝ)
    (hgs : gluonScalar t.factorTerm L η (Γ.g.pair g) = gluonScalar t.factorTerm L η g) :
    (12 ^ 4 * 32 ^ 2) * preIntegrand t L η = disPrefactor Γ *
      ∑ ρL : Fin 4, ∑ ρR : Fin 4,
        photonWeight 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i ρL ρR *
          ∑ σ : Assign Γ, struckOuterP t L η T x y l r ρL ρR σ *
            (gluonScalar t.factorTerm L η g *
              Chain.sideConj (Γ.side p) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
              Chain.sideConj (Γ.side q) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
              struckMat (quarkLineMat t.factorTerm L η a) (quarkLineMat t.factorTerm L η b)
                (quarkLineMat t.factorTerm L η c) (spinOf σ (Γ.g.pair c)) (spinOf σ a) *
              struckCol (colOf σ (Γ.g.pair c)) (colOf σ a)) := by
  set u := t.factorTerm with hu
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, ⟨npq, npx, npy⟩, ⟨nqx, nqy⟩, nxy⟩ := hn
  have hS := S.legs
  have dual : ∀ {h : Fin Γ.g.nH}, Γ.g.field h = .quark f →
      Γ.g.field (Γ.g.pair h) = .antiquark f := by
    intro h hh
    rw [hS.wf.dual, hh]; rfl
  have hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some T := by
    cases h : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
    | none =>
      have := List.find?_eq_none.mp h T (List.mem_finRange _)
      simp [S.kT] at this
    | some v =>
      have hv := List.find?_some h
      simp only [beq_iff_eq] at hv
      rcases S.cover v with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [hS.Vp.kind] at hv; cases hv
      · rw [hS.Vq.kind] at hv; cases hv
      · rw [S.kx] at hv; cases hv
      · rw [S.ky] at hv; cases hv
  have huniv : (univ : Finset (Fin Γ.g.nV)) = {T, p, q, x, y} := by
    ext w
    have := S.cover w
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact this
  have hverts : ∀ F : Fin Γ.g.nV → ℂ, ∏ v, F v = F T * (F p * (F q * (F x * F y))) := by
    intro F
    rw [huniv, prod_insert (by simp [nTp, nTq, nTx, nTy]), prod_insert (by simp [npq, npx, npy]),
      prod_insert (by simp [nqx, nqy]), prod_pair nxy]
  -- the six lines
  have hrep : ∀ {h k : Fin Γ.g.nH}, h ≠ k → h ≠ Γ.g.pair k → lineRep h ≠ lineRep k := by
    intro h k h1 h2 e
    rcases lineRep_cases h with e1 | e1 <;> rcases lineRep_cases k with e2 | e2 <;>
      rw [e1, e2] at e
    · exact h1 e
    · exact h2 e
    · exact h2 (by rw [← e, Γ.g.pair_invol])
    · exact h1 (by rw [← Γ.g.pair_invol h, e, Γ.g.pair_invol])
  have hqq : ∀ {h k : Fin Γ.g.nH}, Γ.g.field h = .quark f → Γ.g.field k = .quark f →
      Γ.g.vtx h ≠ Γ.g.vtx k → lineRep h ≠ lineRep k := by
    intro h k h1 h2 h3
    refine hrep (fun e => h3 (by rw [e])) fun e => ?_
    rw [e, dual h2] at h1
    cases h1
  have hqg : ∀ {h : Fin Γ.g.nH}, Γ.g.field h = .quark f → lineRep h ≠ lineRep g := by
    intro h h1
    refine hrep (fun e => ?_) fun e => ?_
    · rw [e, hS.Vp.fg] at h1; cases h1
    · rw [e, hS.Vq.fg] at h1; cases h1
  have fb := hS.Vp.fo
  have fc := hS.Vq.fo
  have vb := hS.Vp.vo
  have vc := hS.Vq.vo
  have hlines : (univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges u) =
      {lineRep a, lineRep b, lineRep c, lineRep g} := by
    have hpe : pairEdges u = [l, Γ.g.pair l, Γ.g.pair r, r] := by
      have : u.pairProj = [.quark l (Γ.g.pair r)] := hpp
      simp [pairEdges, this, Γ.g.pair_invol]
    have hnt : ∀ {h k : Fin Γ.g.nH}, h ≠ k → h ≠ Γ.g.pair k → lineRep h ≠ k ∧ lineRep h ≠ Γ.g.pair k := by
      intro h k h1 h2
      have h3 : Γ.g.pair h ≠ Γ.g.pair k := fun e => h1 (by
        rw [← Γ.g.pair_invol h, e, Γ.g.pair_invol])
      have h4 : Γ.g.pair h ≠ k := fun e => h2 (by rw [← e, Γ.g.pair_invol])
      rcases lineRep_cases h with e | e <;> rw [e]
      · exact ⟨h1, h2⟩
      · exact ⟨h4, h3⟩
    have hq : ∀ {h k : Fin Γ.g.nH}, Γ.g.field h = .quark f → Γ.g.field k = .quark f →
        Γ.g.vtx h ≠ Γ.g.vtx k → h ≠ k ∧ h ≠ Γ.g.pair k := by
      intro h k h1 h2 h3
      refine ⟨fun e => h3 (by rw [e]), fun e => ?_⟩
      rw [e, dual h2] at h1
      cases h1
    have hgq : ∀ {k : Fin Γ.g.nH}, Γ.g.field k = .quark f → g ≠ k ∧ g ≠ Γ.g.pair k := by
      intro k h2
      constructor <;> intro e
      · have h1 := hS.Vp.fg
        rw [e, h2] at h1; cases h1
      · have h1 := hS.Vp.fg
        rw [e, dual h2] at h1; cases h1
    have ok : ∀ {h : Fin Γ.g.nH}, (h ≠ l ∧ h ≠ Γ.g.pair l) → (h ≠ r ∧ h ≠ Γ.g.pair r) →
        lineRep h ∉ [l, Γ.g.pair l, Γ.g.pair r, r] := by
      intro h h1 h2
      obtain ⟨e1, e2⟩ := hnt h1.1 h1.2
      obtain ⟨e3, e4⟩ := hnt h2.1 h2.2
      simp [e1, e2, e3, e4]
    have oa := ok (hq S.legs.fa S.fl (by rw [S.ax, S.lT]; exact Ne.symm nTx))
      (hq S.legs.fa S.fr (by rw [S.ax, S.ry]; exact nxy))
    have ob := ok (hq fb S.fl (by rw [vb, S.lT]; exact Ne.symm nTp))
      (hq fb S.fr (by rw [vb, S.ry]; exact npy))
    have oc := ok (hq fc S.fl (by rw [vc, S.lT]; exact Ne.symm nTq))
      (hq fc S.fr (by rw [vc, S.ry]; exact nqy))
    have og := ok (hgq S.fl) (hgq S.fr)
    ext h
    rw [mem_filter, hpe]
    simp only [mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hlt, hm⟩
      have e1 : lineRep h = h := by simp [lineRep, hlt]
      have e2 : lineRep (Γ.g.pair h) = h := by
        simp [lineRep, Γ.g.pair_invol, not_lt.mpr hlt.le]
      have hp : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → h = Γ.g.pair k := by
        rintro k rfl; rw [Γ.g.pair_invol]
      rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
      · exact .inl (by rw [← e, e1])
      · exact .inr (.inl (by rw [← e, e1]))
      · exact .inr (.inr (.inl (by rw [← e, e1])))
      · exact .inr (.inr (.inr (by rw [← e, e1])))
      · exact absurd (by simp [e]) hm
      · exact absurd (by simp [e]) hm
      · exact .inl (by rw [← e, e2])
      · exact .inr (.inl (by rw [← e, e2]))
      · exact .inr (.inr (.inl (by rw [← e, e2])))
      · exact .inr (.inr (.inr (by rw [← e, e2])))
      · exact absurd (by simp [hp e]) hm
      · exact absurd (by simp [hp e]) hm
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨lineRep_lt hS.wf _, oa⟩, ⟨lineRep_lt hS.wf _, ob⟩, ⟨lineRep_lt hS.wf _, oc⟩,
        ⟨lineRep_lt hS.wf _, og⟩]
  have hprod : ∀ F : Fin Γ.g.nH → ℂ, ∏ h ∈ univ.filter (fun h : Fin Γ.g.nH =>
      h < Γ.g.pair h ∧ h ∉ pairEdges u), F h = F (lineRep a) * (F (lineRep b) * (F (lineRep c) *
        F (lineRep g))) := by
    intro F
    have w1 := hqq S.legs.fa fb (by rw [S.ax, vb]; exact Ne.symm npx)
    have w2 := hqq S.legs.fa fc (by rw [S.ax, vc]; exact Ne.symm nqx)
    have w5 := hqq fb fc (by rw [vb, vc]; exact npq)
    rw [hlines, prod_insert (by simp [w1, w2, hqg S.legs.fa]),
      prod_insert (by simp [w5, hqg fb]), prod_pair (hqg fc)]
  have hgl : ∀ σ : Assign Γ, lineFactor u σ L η (lineRep g) = gluonScalar u L η g *
      ((if spinOf σ g = spinOf σ (Γ.g.pair g) then DiracModel4.η (spinOf σ g) else 0) *
        if adjLab σ g = adjLab σ (Γ.g.pair g) then 1 else 0) :=
    lineFactor_gluonRep (t := u) hS.Vp.fg hS.Vq.fg (by rw [hS.Vp.vg, hS.Vp.kind]; simp)
      (by rw [hS.Vq.vg, hS.Vq.kind]; simp) hgn hξ L η hgs
  have hO := struckOuterP_update S t L η
  have hbody : ∀ (ρL ρR : Fin 4) (σ : Assign Γ),
      (∏ v, vertexFactor u σ L ρL ρR v) *
        (∏ h ∈ univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges u),
          lineFactor u σ L η h) * (u.pairProj.map (pairFactor u σ L η)).prod *
        targetFactor t σ L T =
      struckOuterP t L η T x y l r ρL ρR σ *
        struckBody a b c g (quarkLineMat u L η a) (quarkLineMat u L η b) (quarkLineMat u L η c)
          (Chain.sideConj (Γ.side p) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)))
          (Chain.sideConj (Γ.side q) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)))
          (gluonScalar u L η g) σ := by
    intro ρL ρR σ
    have hpp' : u.pairProj = [.quark l (Γ.g.pair r)] := hpp
    have hT1 : vertexFactor u σ L ρL ρR T = 1 := by simp [vertexFactor, S.kT]
    rw [hverts, hprod, hpp', hT1, vertexFactor_qqg hS.Vp, vertexFactor_qqg hS.Vq,
      lineFactor_quarkRep hD u σ L η hS.fa, lineFactor_quarkRep hD u σ L η fb,
      lineFactor_quarkRep hD u σ L η fc, hgl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, struckOuterP, struckBody, ← hu]
    ring
  have hpre := preIntegrand_dis t hpdf hvT L η
  rw [hpre, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρR _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_congr rfl fun σ _ => hbody ρL ρR σ]
  exact sum_struck_core hS _ (hO ρL ρR) _ _ _ _ _ _

/-- **[P5.V.d2] The functional outside the insertion.** -/
noncomputable def struckPhiP (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (N : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  disPrefactor Γ * ∑ ρL : Fin 4, ∑ ρR : Fin 4,
    photonWeight 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i ρL ρR *
      ∑ σ : Assign Γ, struckOuterP t L η T x y l r ρL ρR σ *
        (N (spinOf σ (Γ.g.pair c)) (spinOf σ a) * struckCol (colOf σ (Γ.g.pair c)) (colOf σ a))

/-- **[P5.V.d2]** `struckPhiP` is additive. -/
theorem struckPhiP_add (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (N N' : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhiP t L η T x y a c l r (N + N') =
      struckPhiP t L η T x y a c l r N + struckPhiP t L η T x y a c l r N' := by
  simp only [struckPhiP, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- **[P5.V.d2]** `struckPhiP` is homogeneous. -/
theorem struckPhiP_smul (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (z : ℂ) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhiP t L η T x y a c l r (z • N) = z * struckPhiP t L η T x y a c l r N := by
  simp only [struckPhiP, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρL _ => Finset.sum_congr rfl fun ρR _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **[P5.V.d2]** The functional at a slashed momentum is affine in its plus component. -/
theorem struckPhiP_slash (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (k : LC) :
    struckPhiP t L η T x y a c l r (DiracModel4.γ (cvec k)) =
      struckPhiP t L η T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) +
        struckPhiP t L η T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) * k.plus := by
  rw [slash_affine_plus, struckPhiP_add, struckPhiP_smul, mul_comm]

variable {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2] `preIntegrand` as the common functional at the insertion.** -/
theorem preIntegrand_eq_struckPhiP
    (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (t : Term Γ)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = [.quark l (Γ.g.pair r)]) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (L : FullLoop Γ) (η : ℝ)
    (hgs : gluonScalar t.factorTerm L η (Γ.g.pair g) = gluonScalar t.factorTerm L η g) :
    (12 ^ 4 * 32 ^ 2) * preIntegrand t L η =
      struckPhiP t L η T x y a c l r (struckInsertion t.factorTerm L η p q a b c g) := by
  rw [preIntegrand_struck_proj S hD t hpdf hpp hgn hξ L η hgs, struckPhiP]
  simp only [struckInsertion, Matrix.smul_apply, smul_eq_mul]

/-- **[P5.V.d2]** `struckOuterP` on two cuts. -/
theorem struckOuterP_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf}
    {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}
    (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hkin : t.kin = t'.kin)
    (hi : ∀ h, t.ins h = 1) (hi' : ∀ h, t'.ins h = 1) (hb : t.blobMap = none)
    (hb' : t'.blobMap = none) (L : FullLoop (⟨G, s⟩ : CutGraph nf))
    (L' : FullLoop (⟨G, s'⟩ : CutGraph nf)) (η η' : ℝ)
    (hl : t.vertexMom l L = t'.vertexMom l L')
    (hr : t.vertexMom (G.pair r) L = t'.vertexMom (G.pair r) L') (ρL ρR : Fin 4)
    (σ : Assign (⟨G, s⟩ : CutGraph nf)) :
    struckOuterP t L η T x y l r ρL ρR σ =
      struckOuterP (Γ := ⟨G, s'⟩) t' L' η' T x y l r ρL ρR σ := by
  have hch : t.factorTerm.kin.charge = t'.factorTerm.kin.charge := by
    simp only [Term.factorTerm, hkin]
  have kl : G.kind (G.vtx l) = .target := (congrArg G.kind S.lT).trans S.kT
  have kr : G.kind (G.vtx (G.pair r)) = .target := (congrArg G.kind S.rT).trans S.kT
  have q1 := quarkLineMat_target (Γ := ⟨G, s⟩) t.factorTerm L η hi (.inl kl)
  have q2 := quarkLineMat_target (Γ := ⟨G, s⟩) t.factorTerm L η hi (.inr kr)
  have q3 := quarkLineMat_target (Γ := ⟨G, s'⟩) t'.factorTerm L' η' hi' (.inl kl)
  have q4 := quarkLineMat_target (Γ := ⟨G, s'⟩) t'.factorTerm L' η' hi' (.inr kr)
  have v1 := vertexFactor_current_congr S.kx (sx.trans sx'.symm) t.factorTerm t'.factorTerm hch σ L L'
    ρL ρR
  have v2 := vertexFactor_current_congr S.ky (sy.trans sy'.symm) t.factorTerm t'.factorTerm hch σ L L'
    ρL ρR
  have v3 := targetFactor_struck_congr S S' sx sy sx' sy' t t' (by rw [hkin]) hb hb' L L' hl hr σ
  have q2' := quarkLineMat_target (Γ := ⟨G, s⟩) t.factorTerm L η (h := G.pair (G.pair r)) hi
    (.inr (by rw [G.pair_invol]; exact kr))
  have q4' := quarkLineMat_target (Γ := ⟨G, s'⟩) t'.factorTerm L' η' (h := G.pair (G.pair r)) hi'
    (.inr (by rw [G.pair_invol]; exact kr))
  have v4 : pairFactor t.factorTerm σ L η (.quark l (G.pair r)) =
      pairFactor (Γ := ⟨G, s'⟩) t'.factorTerm σ L' η' (.quark l (G.pair r)) := by
    have fl : G.field l = .quark f := S.fl
    simp only [pairFactor, fl, quarkPairFactor, q1, q2', q3, q4']
  unfold struckOuterP
  rw [v1, v2, v3, v4]

/-- **[P5.V.d2] The functional is the same on two cuts** `s`, `s'` with `x` left, `y` right and equal prefactors ([P5.V.d2c]), for terms with the
same kinematic data, no insertions, no mapped leg, and the same momenta of the two target legs.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhiP_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf} {T p q x y : Fin G.nV}
    {a b c g l r : Fin G.nH} (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (hpre : disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf))
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf)) (hkin : t.kin = t'.kin)
    (hlp : t.leadingPower = t'.leadingPower)
    (hi : ∀ h, t.ins h = 1) (hi' : ∀ h, t'.ins h = 1) (hb : t.blobMap = none)
    (hb' : t'.blobMap = none) (L : FullLoop (⟨G, s⟩ : CutGraph nf))
    (L' : FullLoop (⟨G, s'⟩ : CutGraph nf)) (η η' : ℝ)
    (hl : t.vertexMom l L = t'.vertexMom l L')
    (hr : t.vertexMom (G.pair r) L = t'.vertexMom (G.pair r) L') (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhiP t L η T x y a c l r N = struckPhiP t' L' η' T x y a c l r N := by
  have hfk : t.factorTerm.kin = t'.factorTerm.kin := by simp only [Term.factorTerm, hkin, hlp]
  unfold struckPhiP
  rw [hfk, hpre]
  refine congrArg (disPrefactor (⟨G, s'⟩ : CutGraph nf) * ·) ?_
  refine Finset.sum_congr rfl fun ρL _ => Finset.sum_congr rfl fun ρR _ => ?_
  refine congrArg (photonWeight 4 t'.factorTerm.kin.projectorP t'.factorTerm.kin.q
    t'.factorTerm.kin.Q t'.factorTerm.kin.i ρL ρR * ·) ?_
  exact Finset.sum_congr rfl fun σ _ => congrArg (· * (N (spinOf (Γ := ⟨G, s⟩) σ (G.pair c))
    (spinOf (Γ := ⟨G, s⟩) σ a) * struckCol (colOf (Γ := ⟨G, s⟩) σ (G.pair c))
      (colOf (Γ := ⟨G, s⟩) σ a)))
    (struckOuterP_congr S S' sx sy sx' sy' t t' hkin hi hi' hb hb' L L' η η' hl hr ρL ρR σ)

end GE

end DISFact
