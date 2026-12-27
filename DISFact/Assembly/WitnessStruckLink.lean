import DISFact.Assembly.WitnessStruckRules
import DISFact.Assembly.CtHandbagRelabelPair

/-!
# The common functional of the three struck-line cuts [P5.V.d2] (B99 (A))

`struckPhi` is everything in `preIntegrand` outside the insertion, as a linear functional of the matrix between the
two photon vertices. `preIntegrand_eq_struckPhi`: `12⁴ · 32² · preIntegrand = struckPhi (struckInsertion)`.
`struckPhi_congr`: it is the same on two cuts with equal prefactors (all cuts without a return of the
quark line, [P5.V.d2c]), at equal momenta of the target legs. With `struckInsertion_real`,
`struckInsertion_left`, `struckInsertion_right` and `struckPhi_slash` (affine in `l⁺`), this is the function `Φ` of
the kernels `LF.struckRealK`, `LF.struckLeftK`, `LF.struckRightK`.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2] The functional outside the insertion.** -/
noncomputable def struckPhi (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (N : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  disPrefactor Γ * ∑ ρL : Fin 4, ∑ ρR : Fin 4,
    photonWeight 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i ρL ρR *
      ∑ σ : Assign Γ, struckOuter t L η T x y l r ρL ρR σ *
        (N (spinOf σ (Γ.g.pair c)) (spinOf σ a) * struckCol (colOf σ (Γ.g.pair c)) (colOf σ a))

/-- **[P5.V.d2]** `struckPhi` is additive. -/
theorem struckPhi_add (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (N N' : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L η T x y a c l r (N + N') =
      struckPhi t L η T x y a c l r N + struckPhi t L η T x y a c l r N' := by
  simp only [struckPhi, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- **[P5.V.d2]** `struckPhi` is homogeneous. -/
theorem struckPhi_smul (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (z : ℂ) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    struckPhi t L η T x y a c l r (z • N) = z * struckPhi t L η T x y a c l r N := by
  simp only [struckPhi, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρL _ => Finset.sum_congr rfl fun ρR _ =>
    Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **[P5.V.d2]** `l̸` is affine in `l⁺`. -/
theorem slash_affine_plus (k : LC) : DiracModel4.γ (cvec k) =
    DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩) + (k.plus : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) := by
  rw [← map_smul, ← map_add]
  congr 1
  funext μ
  simp only [cvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LC.toMink]
  fin_cases μ <;> simp <;> ring

/-- **[P5.V.d2]** The functional at a slashed momentum is affine in its plus component. -/
theorem struckPhi_slash (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (a c l r : Fin Γ.g.nH) (k : LC) :
    struckPhi t L η T x y a c l r (DiracModel4.γ (cvec k)) =
      struckPhi t L η T x y a c l r (DiracModel4.γ (cvec ⟨0, k.minus, k.perp⟩)) +
        struckPhi t L η T x y a c l r (DiracModel4.γ (cvec ⟨1, 0, 0⟩)) * k.plus := by
  rw [slash_affine_plus, struckPhi_add, struckPhi_smul, mul_comm]

variable {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2] `preIntegrand` as the common functional at the insertion.** -/
theorem preIntegrand_eq_struckPhi
    (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (t : Term Γ)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (L : FullLoop Γ) (η : ℝ)
    (hgs : gluonScalar t.factorTerm L η (Γ.g.pair g) = gluonScalar t.factorTerm L η g) :
    (12 ^ 4 * 32 ^ 2) * preIntegrand t L η =
      struckPhi t L η T x y a c l r (struckInsertion t.factorTerm L η p q a b c g) := by
  rw [preIntegrand_struck S hD t hpdf hpp hgn hξ L η hgs, struckPhi]
  simp only [struckInsertion, Matrix.smul_apply, smul_eq_mul]

/-- **[P5.V.d2]** The gluon scalar does not depend on the end at which it is read, if both ends see opposite
momenta. -/
theorem gluonScalar_pair (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ) (L : FullLoop Γ)
    (η : ℝ) (hm : LC.dot (t.propMom (Γ.g.pair g) L) (t.propMom (Γ.g.pair g) L) =
      LC.dot (t.propMom g L) (t.propMom g L)) :
    gluonScalar t L η (Γ.g.pair g) = gluonScalar t L η g := by
  have h1 : Canon.isCut Γ (Γ.g.pair g) = (Γ.side p != Γ.side q) := by
    simp only [Canon.isCut, Γ.g.pair_invol, S.legs.Vp.vg, S.legs.Vq.vg, S.legs.Vq.kind,
      S.legs.Vp.kind]
    cases Γ.side p <;> cases Γ.side q <;> rfl
  rw [gluonScalar, gluonScalar, h1, S.isCut_g, hm, S.legs.Vq.vg, S.legs.Vp.vg]
  cases Γ.side p <;> cases Γ.side q <;> rfl

/-! ### The same functional on every cut -/

/-- **[P5.V.d2a]** The quark half-edges of a struck-line graph. -/
theorem StruckGraph.quarks (S : StruckGraph Γ f T p q x y a b c g l r) {h : Fin Γ.g.nH} {f' : Fin nf}
    (hh : Γ.g.field h = .quark f') : h = a ∨ h = b ∨ h = c ∨ h = l ∨ h = r := by
  have hd : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → Γ.g.field k = .antiquark f' := by
    rintro k rfl; rw [S.legs.wf.dual, hh]; rfl
  rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · rw [e, S.legs.Vp.fg] at hh; cases hh
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr e)))
  · have := hd e; rw [S.legs.fa] at this; cases this
  · have := hd e; rw [S.legs.Vp.fo] at this; cases this
  · have := hd e; rw [S.legs.Vq.fo] at this; cases this
  · have := hd e; rw [S.legs.Vp.fg] at this; cases this
  · have := hd e; rw [S.fl] at this; cases this
  · have := hd e; rw [S.fr] at this; cases this

/-- **[P5.V.d2]** The struck-line graph has no uncut closed fermion loop [GE.E12b1]: along the quark line the vertices come in the
order `T, x, p, q, y`. -/
theorem StruckGraph.uncutFermionLoops_eq_zero (S : StruckGraph Γ f T p q x y a b c g l r) :
    uncutFermionLoops (Γ := Γ) = 0 := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, ⟨npq, npx, npy⟩, ⟨nqx, nqy⟩, nxy⟩ := hn
  let ρ : Fin Γ.g.nV → ℕ := fun v => if v = x then 1 else if v = p then 2 else if v = q then 3
    else if v = y then 4 else 0
  have rx : ρ x = 1 := by simp [ρ]
  have rp : ρ p = 2 := by simp [ρ, npx]
  have rq : ρ q = 3 := by simp [ρ, nqx, Ne.symm npq]
  have ry : ρ y = 4 := by simp [ρ, Ne.symm nxy, Ne.symm npy, Ne.symm nqy]
  have rT : ρ T = 0 := by simp [ρ, nTx, nTp, nTq, nTy]
  have step : ∀ {h k : Fin Γ.g.nH}, nextQuark h = some k →
      ρ (Γ.g.vtx h) < ρ (Γ.g.vtx k) := by
    intro h k hk
    have hnt : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by
      intro e; simp [nextQuark, e] at hk
    have hfq : ∃ f', Γ.g.field h = .quark f' := by
      unfold nextQuark at hk
      dsimp only at hk
      rw [ite_eq_right hnt] at hk
      split at hk
      · exact ⟨_, by assumption⟩
      · cases hk
    obtain ⟨f', hf'⟩ := hfq
    have hv : Γ.g.vtx k = Γ.g.vtx (Γ.g.pair h) := by
      unfold nextQuark at hk
      dsimp only at hk
      rw [ite_eq_right hnt, hf'] at hk
      dsimp only at hk
      unfold findField at hk
      have hm := List.mem_of_getElem? hk
      simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
      exact hm.1
    rw [hv]
    rcases S.quarks hf' with e | e | e | e | e <;> rw [e]
    · rw [S.ax, S.legs.Vp.vi, rx, rp]; norm_num
    · rw [S.legs.Vp.vo, S.legs.Vq.vi, rp, rq]; norm_num
    · rw [S.legs.Vq.vo, S.cy, rq, ry]; norm_num
    · rw [S.lT, S.lx, rT, rx]; norm_num
    · exact absurd (by rw [e, S.rT, S.kT]) hnt
  have walk : ∀ n h k, k ∈ walkQuark n h → ρ (Γ.g.vtx h) < ρ (Γ.g.vtx k) := by
    intro n
    induction n with
    | zero => intro h k hk; simp [walkQuark] at hk
    | succ n ih =>
      intro h k hk
      unfold walkQuark at hk
      split at hk
      · rename_i h' e
        rcases List.mem_cons.mp hk with rfl | hk
        · exact step e
        · exact (step e).trans (ih h' k hk)
      · simp at hk
  unfold uncutFermionLoops
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro h _ hh
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hh
  exact lt_irrefl _ (walk _ _ _ hh.2.1)

/-- **[P5.V.d2b]** The exponent [GE.E12b] of the struck-line graph is `0` on every cut with `x` left and `y` right,
except on the one with `p` right and `q` left: there the quark line `T, x, p, q, y, T` returns across the cut.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): any cut → `x` left, `y` right and no return of the quark line. -/
theorem StruckGraph.closedFermionLoops_eq_zero (S : StruckGraph Γ f T p q x y a b c g l r)
    (sx : Γ.side x = true) (sy : Γ.side y = false) (hpq : Γ.side q = true → Γ.side p = true) :
    closedFermionLoops (Γ := Γ) = 0 := by
  refine closedFermionLoops_of_uncut (a := false) (List.all_eq_true.mpr fun h _ => ?_)
    S.uncutFermionLoops_eq_zero
  have hop : ∀ v, isPdfOp (Γ := Γ) v = false := by
    intro v
    unfold isPdfOp
    rcases S.cover v with e | e | e | e | e <;> rw [e]
    · rw [S.kT]
    · rw [S.legs.Vp.kind]
    · rw [S.legs.Vq.kind]
    · rw [S.kx]
    · rw [S.ky]
  cases hh : Γ.g.field h with
  | quark f' =>
    simp only [hop, Bool.not_false, Bool.true_or, Bool.and_true]
    rcases S.quarks hh with e | e | e | e | e <;> rw [e]
    · rw [S.ax, sx]; simp
    · rw [S.legs.Vp.vo, S.legs.Vq.vi]
      revert hpq
      cases Γ.side p <;> cases Γ.side q <;> simp
    · rw [S.cy, sy]; simp
    · rw [S.lT, S.kT]; simp
    · rw [S.rT, S.kT]; simp
  | _ => rfl

/-- **[P5.V.d2]** Target lines without Dirac insertions carry the identity. -/
theorem quarkLineMat_target (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hi : ∀ h, t.ins h = 1) (k : Γ.g.kind (Γ.g.vtx h) = .target ∨
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) :
    quarkLineMat t L η h = 1 := by
  rcases k with k | k <;> simp [quarkLineMat, hi, k]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2]** The legs of the target amplitude: quark leg left, antiquark leg right. -/
theorem targetFactorEdges_struck (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ)
    (sx : Γ.side x = true) (sy : Γ.side y = false) :
    targetFactorEdges t T = [l, Γ.g.pair r] := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, -, -, -⟩ := hn
  have hat : ∀ h, Γ.g.vtx h = T → h = l ∨ h = Γ.g.pair r := by
    intro h hh
    have hd : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → Γ.g.vtx (Γ.g.pair k) = T := by
      rintro k rfl; rw [Γ.g.pair_invol]; exact hh
    rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
    · rw [e, S.ax] at hh; exact absurd hh.symm nTx
    · rw [e, S.legs.Vp.vo] at hh; exact absurd hh.symm nTp
    · rw [e, S.legs.Vq.vo] at hh; exact absurd hh.symm nTq
    · rw [e, S.legs.Vp.vg] at hh; exact absurd hh.symm nTp
    · exact .inl e
    · rw [e, S.ry] at hh; exact absurd hh.symm nTy
    · exact absurd (S.legs.Vp.vi.symm.trans (hd e)).symm nTp
    · exact absurd (S.legs.Vq.vi.symm.trans (hd e)).symm nTq
    · exact absurd (S.cy.symm.trans (hd e)).symm nTy
    · exact absurd (S.legs.Vq.vg.symm.trans (hd e)).symm nTq
    · exact absurd (S.lx.symm.trans (hd e)).symm nTx
    · exact .inr (by rw [← e, Γ.g.pair_invol])
  have hne : l ≠ Γ.g.pair r := by
    intro e
    have := congrArg Γ.g.field e
    rw [S.fl, S.legs.wf.dual, S.fr] at this
    cases this
  have hs1 : Γ.side (Γ.g.vtx (Γ.g.pair l)) = true := by rw [S.lx, sx]
  have hs2 : Γ.side (Γ.g.vtx (Γ.g.pair (Γ.g.pair r))) = false := by rw [Γ.g.pair_invol, S.ry, sy]
  have hperm : (hList Γ T).Perm [l, Γ.g.pair r] := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp [hne])).mpr
      fun h => ?_
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨hat h, ?_⟩
    rintro (rfl | rfl)
    exacts [S.lT, S.rT]
  have hlen : (hList Γ T).length = 2 := hperm.length_eq
  have f1 : (hList Γ T).filter (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h))) = [l] := by
    rw [hList, List.filter_filter]
    refine filter_finRange_eq_singleton _ l (by simp [S.lT, hs1]) fun h hh => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases hat h hh.2 with e | e
    · exact e
    · rw [e, hs2] at hh; cases hh.1
  have f2 : (hList Γ T).filter (fun h => !Γ.side (Γ.g.vtx (Γ.g.pair h))) = [Γ.g.pair r] := by
    rw [hList, List.filter_filter]
    refine filter_finRange_eq_singleton _ _ (by simp [S.rT, hs2]) fun h hh => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
    rcases hat h hh.2 with e | e
    · rw [e, hs1] at hh; cases hh.1
    · exact e
  unfold targetFactorEdges
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by simp [hlen]), f1, f2]
  rfl

/-- **[P5.V.d2c]** The prefactor is the same on every cut with `x` left, `y` right and no return of the quark line.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): any cut → `x` left, `y` right and no return of the quark line. -/
theorem disPrefactor_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf}
    {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}
    (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (sx : s x = true) (sy : s y = false) (hpq : s q = true → s p = true)
    (sx' : s' x = true) (sy' : s' y = false) (hpq' : s' q = true → s' p = true) :
    disPrefactor (⟨G, s⟩ : CutGraph nf) = disPrefactor (⟨G, s'⟩ : CutGraph nf) := by
  unfold disPrefactor
  rw [S.closedFermionLoops_eq_zero sx sy hpq, S'.closedFermionLoops_eq_zero sx' sy' hpq']

/-- **[P5.V.d2]** The factor of a photon vertex on two cuts with the vertex on the same side. -/
theorem vertexFactor_current_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf}
    {v : Fin G.nV} (hk : G.kind v = .current f) (hs : s v = s' v)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf))
    (hch : t.kin.charge = t'.kin.charge) (σ : Assign (⟨G, s⟩ : CutGraph nf))
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf)) (ρL ρR : Fin 4) :
    vertexFactor t σ L ρL ρR v = vertexFactor (Γ := ⟨G, s'⟩) t' σ L' ρL ρR v := by
  rcases e1 : slotHE (⟨G, s⟩ : CutGraph nf) v [FieldKind.antiquark f, FieldKind.quark f] 1 with
    _ | h1
  · exact (vertexFactor_current_none (Γ := ⟨G, s⟩) hk t σ L ρL ρR (.inl e1)).trans
      (vertexFactor_current_none (Γ := ⟨G, s'⟩) hk t' σ L' ρL ρR (.inl e1)).symm
  rcases e0 : slotHE (⟨G, s⟩ : CutGraph nf) v [FieldKind.antiquark f, FieldKind.quark f] 0 with
    _ | h0
  · exact (vertexFactor_current_none (Γ := ⟨G, s⟩) hk t σ L ρL ρR (.inr e0)).trans
      (vertexFactor_current_none (Γ := ⟨G, s'⟩) hk t' σ L' ρL ρR (.inr e0)).symm
  have h2 := vertexFactor_current (Γ := ⟨G, s'⟩) hk t' σ L' ρL ρR e1 e0
  rw [← hch] at h2
  change _ = ((Chain.LineElem.vertex (s' v) _ (Chain.basisSlot (if s' v then ρL else ρR))).toWord.eval
    D4) _ _ * _ at h2
  rw [← hs] at h2
  exact (vertexFactor_current (Γ := ⟨G, s⟩) hk t σ L ρL ρR e1 e0).trans h2.symm

/-- **[P5.V.d2]** The target factor on two cuts at equal leg momenta. -/
theorem targetFactor_struck_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf}
    {T p q x y : Fin G.nV} {a b c g l r : Fin G.nH}
    (S : StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r)
    (S' : StruckGraph (⟨G, s'⟩ : CutGraph nf) f T p q x y a b c g l r)
    (sx : s x = true) (sy : s y = false) (sx' : s' x = true) (sy' : s' y = false)
    (t : Term (⟨G, s⟩ : CutGraph nf)) (t' : Term (⟨G, s'⟩ : CutGraph nf))
    (hT : t.kin.T = t'.kin.T) (hb : t.blobMap = none) (hb' : t'.blobMap = none)
    (L : FullLoop (⟨G, s⟩ : CutGraph nf)) (L' : FullLoop (⟨G, s'⟩ : CutGraph nf))
    (hl : t.vertexMom l L = t'.vertexMom l L')
    (hr : t.vertexMom (G.pair r) L = t'.vertexMom (G.pair r) L')
    (σ : Assign (⟨G, s⟩ : CutGraph nf)) :
    targetFactor t σ L T = targetFactor (Γ := ⟨G, s'⟩) t' σ L' T := by
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_struck S t sx sy) (by simp),
    targetFactor_eq_on_of_edges (targetFactorEdges_struck S' t' sx' sy') (by simp),
    targetFactorOn_pair_of t hb, targetFactorOn_pair_of t' hb', ← hT]
  have e1 : s (G.vtx (G.pair l)) = s' (G.vtx (G.pair l)) := by
    have : G.vtx (G.pair l) = x := S.lx
    rw [this, sx, sx']
  have e2 : s (G.vtx (G.pair (G.pair r))) = s' (G.vtx (G.pair (G.pair r))) := by
    have : G.vtx r = y := S.ry
    rw [G.pair_invol, this, sy, sy']
  have key : ∀ (b0 b1 b0' b1' : Bool) (m m' : Fin 2 → LC), b0 = b0' → b1 = b1' → m = m' →
      t.kin.T.amp [(G.field l, b0), (G.field (G.pair r), b1)] m
        (Fin.cons (σ l).1 (Fin.cons (σ (G.pair r)).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ l).2) (Fin.cons (toColorIdx _ (σ (G.pair r)).2) finZeroElim)) =
      t.kin.T.amp [(G.field l, b0'), (G.field (G.pair r), b1')] m'
        (Fin.cons (σ l).1 (Fin.cons (σ (G.pair r)).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ l).2)
          (Fin.cons (toColorIdx _ (σ (G.pair r)).2) finZeroElim)) := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  refine key _ _ _ _ _ _ e1 e2 ?_
  simp only [hl, hr, e1, e2]

/-- **[P5.V.d2]** `struckOuter` on two cuts. -/
theorem struckOuter_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf}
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
    struckOuter t L η T x y l r ρL ρR σ =
      struckOuter (Γ := ⟨G, s'⟩) t' L' η' T x y l r ρL ρR σ := by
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
  unfold struckOuter
  rw [q1, q2, q3, q4, v1, v2, v3]
  rfl

/-- **[P5.V.d2] The functional is the same on two cuts** `s`, `s'` with `x` left, `y` right and equal prefactors ([P5.V.d2c]), for terms with the
same kinematic data, no insertions, no mapped leg, and the same momenta of the two target legs.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): new hypothesis `hpre`, equal prefactors ([P5.V.d2c]). -/
theorem struckPhi_congr {G : FGraph nf} {s s' : Fin G.nV → Bool} {f : Fin nf} {T p q x y : Fin G.nV}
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
    struckPhi t L η T x y a c l r N = struckPhi t' L' η' T x y a c l r N := by
  have hfk : t.factorTerm.kin = t'.factorTerm.kin := by simp only [Term.factorTerm, hkin, hlp]
  unfold struckPhi
  rw [hfk, hpre]
  refine congrArg (disPrefactor (⟨G, s'⟩ : CutGraph nf) * ·) ?_
  refine Finset.sum_congr rfl fun ρL _ => Finset.sum_congr rfl fun ρR _ => ?_
  refine congrArg (photonWeight 4 t'.factorTerm.kin.projectorP t'.factorTerm.kin.q
    t'.factorTerm.kin.Q t'.factorTerm.kin.i ρL ρR * ·) ?_
  exact Finset.sum_congr rfl fun σ _ => congrArg (· * (N (spinOf (Γ := ⟨G, s⟩) σ (G.pair c))
    (spinOf (Γ := ⟨G, s⟩) σ a) * struckCol (colOf (Γ := ⟨G, s⟩) σ (G.pair c))
      (colOf (Γ := ⟨G, s⟩) σ a)))
    (struckOuter_congr S S' sx sy sx' sy' t t' hkin hi hi' hb hb' L L' η η' hl hr ρL ρR σ)

end GE

end DISFact
