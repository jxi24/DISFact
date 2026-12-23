import DISFact.Assembly.WitnessStruckCore
import DISFact.Assembly.OrderOnePdfColor

/-!
# `preIntegrand` of the struck-line graph [P5.V.d2] (B99 (A))

For every cut `s` of an order-two graph with ordering `QuarkLineOrder.struck`, every routing and every labelling:
`preIntegrand` [GE.E13] of a term without pair projection is a sum over the labels at `x, y` and the target of
`struckOuter` (photon vertices, target amplitude) times `struckMat` (the insertion), `preIntegrand_struck`.
Only the classification (`HasQuarkOrder`) is used, no routing computation.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2] Half-edges of a struck-line graph:** the insertion [`StruckLegs`], the photon vertices `x`
(before) and `y` (after), and the target lines `l : T → x`, `r : y → T`, by their quark ends. -/
structure StruckGraph (Γ : CutGraph nf) (f : Fin nf) (T p q x y : Fin Γ.g.nV)
    (a b c g l r : Fin Γ.g.nH) : Prop where
  legs : StruckLegs Γ f p q a b c g
  nodup : [T, p, q, x, y].Nodup
  cover : ∀ w, w = T ∨ w = p ∨ w = q ∨ w = x ∨ w = y
  uniq : ∀ h h', Γ.g.vtx h = Γ.g.vtx h' → Γ.g.field h = Γ.g.field h' → h = h'
  lines : ∀ h, (h = a ∨ h = b ∨ h = c ∨ h = g ∨ h = l ∨ h = r) ∨
    (Γ.g.pair h = a ∨ Γ.g.pair h = b ∨ Γ.g.pair h = c ∨ Γ.g.pair h = g ∨ Γ.g.pair h = l ∨
      Γ.g.pair h = r)
  kT : Γ.g.kind T = .target
  kx : Γ.g.kind x = .current f
  ky : Γ.g.kind y = .current f
  ax : Γ.g.vtx a = x
  cy : Γ.g.vtx (Γ.g.pair c) = y
  fl : Γ.g.field l = .quark f
  lT : Γ.g.vtx l = T
  lx : Γ.g.vtx (Γ.g.pair l) = x
  fr : Γ.g.field r = .quark f
  ry : Γ.g.vtx r = y
  rT : Γ.g.vtx (Γ.g.pair r) = T

/-- **[P5.V.d2]** Every graph with ordering `struck` has these half-edges, for every cut. -/
theorem exists_struckGraph {G : FGraph nf} {f : Fin nf} {T p q x y : Fin G.nV}
    (H : HasQuarkOrder G f .struck T p q x y) (s : Fin G.nV → Bool) :
    ∃ a b c g l r, StruckGraph (⟨G, s⟩ : CutGraph nf) f T p q x y a b c g l r := by
  have L := H.verts
  obtain ⟨g, g1, fg, g2⟩ := H.gluon
  have hch := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons,
    List.isChain_singleton, and_true] at hch
  obtain ⟨⟨l, l1, l2, l3⟩, ⟨a, a1, a2, a3⟩, ⟨b, b1, b2, b3⟩, ⟨c, c1, c2, c3⟩, ⟨r, r1, r2, r3⟩⟩ := hch
  have dual : ∀ {h : Fin G.nH}, G.field h = .quark f → G.field (G.pair h) = .antiquark f := by
    intro h hh
    rw [L.wf.dual, hh]; rfl
  have fg' : G.field (G.pair g) = .gluon := by rw [L.wf.dual, fg]; rfl
  have hn := L.nodup
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn'
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, ⟨npq, npx, npy⟩, ⟨nqx, nqy⟩, nxy⟩ := hn'
  -- every quark half-edge is one of the five
  have hq : ∀ h g', G.field h = .quark g' → h = a ∨ h = b ∨ h = c ∨ h = l ∨ h = r := by
    intro h g' hh
    have key : ∀ k, G.field k = .quark f → G.vtx h = G.vtx k → h = k := by
      intro k hk hv
      have := L.flav h k g' f hv (Or.inl hh) (Or.inl hk)
      exact L.uniq _ _ hv (by rw [hh, hk, this])
    rcases L.cover (G.vtx h) with e | e | e | e | e
    · exact .inr (.inr (.inr (.inl (key l l2 (e.trans l1.symm)))))
    · exact .inr (.inl (key b b2 (e.trans b1.symm)))
    · exact .inr (.inr (.inl (key c c2 (e.trans c1.symm))))
    · exact .inl (key a a2 (e.trans a1.symm))
    · exact .inr (.inr (.inr (.inr (key r r2 (e.trans r1.symm)))))
  refine ⟨a, b, c, g, l, r, ⟨⟨L.wf, npq, ⟨H.kp, a3, b1, g1, dual a2, b2, fg, ?_⟩,
    ⟨H.kq, b3, c1, g2, dual b2, c2, fg', ?_⟩, a2, ?_, ?_, ?_, ?_, ?_, ?_⟩, hn, L.cover, L.uniq, ?_,
    L.kT, H.kx, H.ky, a1, c3, l2, l1, l3, r2, r1, r3⟩⟩
  · exact fun h h' h1 h2 h3 => L.uniq h h' (h1.trans h2.symm) h3
  · exact fun h h' h1 h2 h3 => L.uniq h h' (h1.trans h2.symm) h3
  · change G.vtx a ≠ p; rw [a1]; exact Ne.symm npx
  · change G.vtx a ≠ q; rw [a1]; exact Ne.symm nqx
  · change G.vtx (G.pair c) ≠ p; rw [c3]; exact Ne.symm npy
  · change G.vtx (G.pair c) ≠ q; rw [c3]; exact Ne.symm nqy
  · change G.kind (G.vtx a) ≠ _; rw [a1, H.kx]; simp
  · change G.kind (G.vtx (G.pair c)) ≠ _; rw [c3, H.ky]; simp
  · intro h
    change (h = a ∨ h = b ∨ h = c ∨ h = g ∨ h = l ∨ h = r) ∨ (G.pair h = a ∨ G.pair h = b ∨
      G.pair h = c ∨ G.pair h = g ∨ G.pair h = l ∨ G.pair h = r)
    rcases L.species h with ⟨g', e⟩ | ⟨g', e⟩ | e
    · have := hq h g' e
      tauto
    · have := hq (G.pair h) g' (by rw [L.wf.dual, e]; rfl)
      tauto
    · rcases L.gluon h e with e1 | e1
      · have := L.uniq h g (e1.trans g1.symm) (e.trans fg.symm)
        tauto
      · have := L.uniq h (G.pair g) (e1.trans g2.symm) (e.trans fg'.symm)
        have h2 : G.pair h = g := by rw [this, G.pair_invol]
        tauto

/-! ### Factors outside the insertion -/

/-- **[P5.V.d2]** Representative of the line of `h`: the smaller of its two half-edges. -/
def lineRep (h : Fin Γ.g.nH) : Fin Γ.g.nH := if h < Γ.g.pair h then h else Γ.g.pair h

/-- **[P5.V.d2]** The representative is one of the two half-edges. -/
theorem lineRep_cases (h : Fin Γ.g.nH) : lineRep h = h ∨ lineRep h = Γ.g.pair h := by
  unfold lineRep; split_ifs <;> simp

/-- **[P5.V.d2]** The representative is the smaller half-edge of its line. -/
theorem lineRep_lt (hwf : Γ.g.WellFormed) (h : Fin Γ.g.nH) : lineRep h < Γ.g.pair (lineRep h) := by
  unfold lineRep
  split_ifs with hh
  · exact hh
  · rw [Γ.g.pair_invol]
    exact lt_of_le_of_ne (not_lt.mp hh) (hwf.no_external h)

/-- **[P5.V.d2]** The factor of a quark line, read at the representative. -/
theorem lineFactor_quarkRep (hD : Γ.IsDIS) (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    {h : Fin Γ.g.nH} {f : Fin nf} (hh : Γ.g.field h = .quark f) :
    lineFactor t σ L η (lineRep h) = quarkLineMat t L η h (spinOf σ (Γ.g.pair h)) (spinOf σ h) *
      colOne (colOf σ (Γ.g.pair h)) (colOf σ h) := by
  rw [lineFactor_quark_of_pair hD t σ L η hh (lineRep_cases h)]
  congr 1
  have fa : Γ.g.field (Γ.g.pair h) = .antiquark f := by rw [hD.wf.dual, hh]; rfl
  rw [colOne, Matrix.one_apply]
  rcases lineRep_cases h with e | e
  · rw [e]
    simp only [lineColor, hh]
    exact if_congr eq_comm rfl rfl
  · rw [e]
    simp only [lineColor, fa]
    have hc : col3 (Γ.g.field (Γ.g.pair (Γ.g.pair h))) (σ (Γ.g.pair (Γ.g.pair h))).2 =
        col3 (Γ.g.field h) (σ h).2 :=
      congrArg (fun x => col3 (Γ.g.field x) (σ x).2) (Γ.g.pair_invol h)
    exact if_congr (by rw [hc]; rfl) rfl rfl

/-- **[P5.V.d2]** The factor [GE.E9] of a photon vertex, by the half-edges in its two slots. -/
theorem vertexFactor_current {v : Fin Γ.g.nV} {f : Fin nf} (hk : Γ.g.kind v = .current f)
    (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (ρL ρR : Fin 4) {h0 h1 : Fin Γ.g.nH}
    (e1 : slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 1 = some h1)
    (e0 : slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 0 = some h0) :
    vertexFactor t σ L ρL ρR v =
      ((Chain.LineElem.vertex (Γ.side v) (Complex.I * ((1 : ℝ) : ℂ) * (t.kin.charge f : ℂ))
        (Chain.basisSlot (if Γ.side v then ρL else ρR))).toWord.eval D4) (spinOf σ h1) (spinOf σ h0) *
        colOne (colOf σ h1) (colOf σ h0) := by
  rw [vertexFactor_eq_mul _ _ _ _ _ _ (by simp [hk])]
  simp only [vertexDirac, vertexColor, hk, isPdfOp, Model.SM.slotKinds, Model.SM.lineRule, e1, e0,
    reduceCtorEq, ite_false, Bool.false_eq_true]
  rfl

/-- **[P5.V.d2]** A photon vertex with an empty slot has the factor `0`. -/
theorem vertexFactor_current_none {v : Fin Γ.g.nV} {f : Fin nf} (hk : Γ.g.kind v = .current f)
    (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (ρL ρR : Fin 4)
    (e : slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 1 = none ∨
      slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 0 = none) :
    vertexFactor t σ L ρL ρR v = 0 := by
  rw [vertexFactor_eq_mul _ _ _ _ _ _ (by simp [hk])]
  rcases e with e | e
  · simp [vertexDirac, hk, isPdfOp, Model.SM.slotKinds, Model.SM.lineRule, e]
  · cases e1 : slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 1 <;>
      simp [vertexDirac, hk, isPdfOp, Model.SM.slotKinds, Model.SM.lineRule, e, e1]

/-- **[P5.V.d2]** The factor of a photon vertex reads only the labels at the vertex. -/
theorem vertexFactor_current_update {v : Fin Γ.g.nV} {f : Fin nf} (hk : Γ.g.kind v = .current f)
    (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (ρL ρR : Fin 4) {h : Fin Γ.g.nH}
    (hh : Γ.g.vtx h ≠ v) (i : HIdx Γ h) :
    vertexFactor t (Function.update σ h i) L ρL ρR v = vertexFactor t σ L ρL ρR v := by
  have hS : ∀ l i' k, slotHE Γ v l i' = some k → k ≠ h := by
    intro l i' k hk' e
    exact hh (e ▸ (slotHE_spec hk').1)
  rcases e1 : slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 1 with _ | h1
  · rw [vertexFactor_current_none hk _ _ _ _ _ (.inl e1), vertexFactor_current_none hk _ _ _ _ _ (.inl e1)]
  rcases e0 : slotHE Γ v [FieldKind.antiquark f, FieldKind.quark f] 0 with _ | h0
  · rw [vertexFactor_current_none hk _ _ _ _ _ (.inr e0), vertexFactor_current_none hk _ _ _ _ _ (.inr e0)]
  rw [vertexFactor_current hk _ _ _ _ _ e1 e0, vertexFactor_current hk _ _ _ _ _ e1 e0,
    spinOf_update_ne (hS _ _ _ e1), spinOf_update_ne (hS _ _ _ e0), colOf_update_ne (hS _ _ _ e1),
    colOf_update_ne (hS _ _ _ e0)]

/-- **[P5.V.d2]** The factor of the gluon line, read at the representative. -/
theorem lineFactor_gluonRep {t : Term Γ} {g : Fin Γ.g.nH} (fg : Γ.g.field g = .gluon)
    (fg' : Γ.g.field (Γ.g.pair g) = .gluon)
    (k1 : Γ.g.kind (Γ.g.vtx g) ≠ .target) (k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .target)
    (hgn : ∀ h, t.gnum h = .feynman) (hξ : t.kin.gaugeParam = 1) (L : FullLoop Γ) (η : ℝ)
    (hgs : gluonScalar t L η (Γ.g.pair g) = gluonScalar t L η g) (σ : Assign Γ) :
    lineFactor t σ L η (lineRep g) = gluonScalar t L η g *
      ((if spinOf σ g = spinOf σ (Γ.g.pair g) then DiracModel4.η (spinOf σ g) else 0) *
        if adjLab σ g = adjLab σ (Γ.g.pair g) then 1 else 0) := by
  rcases lineRep_cases g with e | e
  · rw [e]
    exact lineFactor_gluon fg k1 k2 (hgn _) (hgn _) hξ σ L η
  · rw [e, lineFactor_gluon fg' k2 (by rw [Γ.g.pair_invol]; exact k1) (hgn _) (hgn _) hξ σ L η, hgs,
      Γ.g.pair_invol]
    congr 1
    by_cases h1 : spinOf σ g = spinOf σ (Γ.g.pair g) <;>
      by_cases h2 : adjLab σ g = adjLab σ (Γ.g.pair g)
    · rw [ite_eq_left h1.symm, ite_eq_left h2.symm, ite_eq_left h1, ite_eq_left h2, h1]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, zero_mul, zero_mul]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, zero_mul, zero_mul]

/-- **[P5.V.d2] Everything outside the insertion:** the photon vertices, the target lines and the target
amplitude. -/
noncomputable def struckOuter (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (T x y : Fin Γ.g.nV)
    (l r : Fin Γ.g.nH) (ρL ρR : Fin 4) (σ : Assign Γ) : ℂ :=
  vertexFactor t.factorTerm σ L ρL ρR x * vertexFactor t.factorTerm σ L ρL ρR y *
    (quarkLineMat t.factorTerm L η l (spinOf σ (Γ.g.pair l)) (spinOf σ l) *
      colOne (colOf σ (Γ.g.pair l)) (colOf σ l)) *
    (quarkLineMat t.factorTerm L η r (spinOf σ (Γ.g.pair r)) (spinOf σ r) *
      colOne (colOf σ (Γ.g.pair r)) (colOf σ r)) *
    targetFactor t σ L T

/-- **[P5.V.d2]** `struckOuter` does not read the labels at `p` and `q`. -/
theorem struckOuter_update {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}
    (S : StruckGraph Γ f T p q x y a b c g l r) (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ρL ρR : Fin 4) (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = p ∨ Γ.g.vtx h = q) (σ : Assign Γ)
    (i : HIdx Γ h) :
    struckOuter t L η T x y l r ρL ρR (Function.update σ h i) =
      struckOuter t L η T x y l r ρL ρR σ := by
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
  unfold struckOuter
  rw [vertexFactor_current_update S.kx _ _ _ _ _ hx, vertexFactor_current_update S.ky _ _ _ _ _ hy,
    spinOf_update_ne n1, spinOf_update_ne n2, spinOf_update_ne n3, spinOf_update_ne n4,
    colOf_update_ne n1, colOf_update_ne n2, colOf_update_ne n3, colOf_update_ne n4,
    targetFactor_congr_assign t L T fun e he => Function.update_of_ne (ne he hT) _ _]

/-- **[P5.V.d2]** The prefactor of [GE.E13]: labelling factor, `1/(4π)`, sign of the closed loops. -/
noncomputable def disPrefactor (Γ : CutGraph nf) : ℂ :=
  1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)

/-- **[P5.V.d2]** [GE.E13] for a DIS term, with the target vertex found. -/
theorem preIntegrand_dis {T : Fin Γ.g.nV} (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some T)
    (L : FullLoop Γ) (η : ℝ) :
    preIntegrand t L η = disPrefactor Γ * ∑ ρL : Fin 4, ∑ ρR : Fin 4,
      photonWeight 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i ρL ρR *
        ∑ σ : Assign Γ, (∏ v, vertexFactor t.factorTerm σ L ρL ρR v) *
          (∏ h ∈ univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t.factorTerm),
            lineFactor t.factorTerm σ L η h) *
          (t.factorTerm.pairProj.map (pairFactor t.factorTerm σ L η)).prod *
          targetFactor t σ L T := by
  have hpdf' : t.factorTerm.kin.pdf = none := hpdf
  unfold preIntegrand
  dsimp only
  rw [hpdf', hvT]
  rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] `preIntegrand` of a struck-line graph**, for any cut, labelling, routing and residue rules: the sum
over the labels of the insertion is done, and leaves [`struckMat`] between `x` and `y`. -/
theorem preIntegrand_struck {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}
    (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (t : Term Γ)
    (hpdf : t.kin.pdf = none) (hpp : t.pairProj = []) (hgn : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (L : FullLoop Γ) (η : ℝ)
    (hgs : gluonScalar t.factorTerm L η (Γ.g.pair g) = gluonScalar t.factorTerm L η g) :
    (12 ^ 4 * 32 ^ 2) * preIntegrand t L η = disPrefactor Γ *
      ∑ ρL : Fin 4, ∑ ρR : Fin 4,
        photonWeight 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i ρL ρR *
          ∑ σ : Assign Γ, struckOuter t L η T x y l r ρL ρR σ *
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
      {lineRep a, lineRep b, lineRep c, lineRep l, lineRep r, lineRep g} := by
    have hpe : pairEdges u = [] := by
      have : u.pairProj = [] := hpp
      simp [pairEdges, this]
    ext h
    simp only [mem_filter, mem_univ, true_and, hpe, List.not_mem_nil, not_false_eq_true, and_true,
      mem_insert, mem_singleton]
    constructor
    · intro hlt
      have e1 : lineRep h = h := by simp [lineRep, hlt]
      have e2 : lineRep (Γ.g.pair h) = h := by
        simp [lineRep, Γ.g.pair_invol, not_lt.mpr hlt.le]
      rcases S.lines h with (rfl | rfl | rfl | rfl | rfl | rfl) | (e | e | e | e | e | e)
      all_goals first
        | (rw [e1]; simp)
        | (rw [e] at e2; simp [e2])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact lineRep_lt hS.wf _
  have hprod : ∀ F : Fin Γ.g.nH → ℂ, ∏ h ∈ univ.filter (fun h : Fin Γ.g.nH =>
      h < Γ.g.pair h ∧ h ∉ pairEdges u), F h = F (lineRep a) * (F (lineRep b) * (F (lineRep c) *
        (F (lineRep l) * (F (lineRep r) * F (lineRep g))))) := by
    intro F
    have w1 := hqq S.legs.fa fb (by rw [S.ax, vb]; exact Ne.symm npx)
    have w2 := hqq S.legs.fa fc (by rw [S.ax, vc]; exact Ne.symm nqx)
    have w3 := hqq S.legs.fa S.fl (by rw [S.ax, S.lT]; exact Ne.symm nTx)
    have w4 := hqq S.legs.fa S.fr (by rw [S.ax, S.ry]; exact nxy)
    have w5 := hqq fb fc (by rw [vb, vc]; exact npq)
    have w6 := hqq fb S.fl (by rw [vb, S.lT]; exact Ne.symm nTp)
    have w7 := hqq fb S.fr (by rw [vb, S.ry]; exact npy)
    have w8 := hqq fc S.fl (by rw [vc, S.lT]; exact Ne.symm nTq)
    have w9 := hqq fc S.fr (by rw [vc, S.ry]; exact nqy)
    have w10 := hqq S.fl S.fr (by rw [S.lT, S.ry]; exact nTy)
    rw [hlines, prod_insert (by simp [w1, w2, w3, w4, hqg S.legs.fa]),
      prod_insert (by simp [w5, w6, w7, hqg fb]), prod_insert (by simp [w8, w9, hqg fc]),
      prod_insert (by simp [w10, hqg S.fl]), prod_pair (hqg S.fr)]
  have hgl : ∀ σ : Assign Γ, lineFactor u σ L η (lineRep g) = gluonScalar u L η g *
      ((if spinOf σ g = spinOf σ (Γ.g.pair g) then DiracModel4.η (spinOf σ g) else 0) *
        if adjLab σ g = adjLab σ (Γ.g.pair g) then 1 else 0) :=
    lineFactor_gluonRep (t := u) hS.Vp.fg hS.Vq.fg (by rw [hS.Vp.vg, hS.Vp.kind]; simp)
      (by rw [hS.Vq.vg, hS.Vq.kind]; simp) hgn hξ L η hgs
  have hO := struckOuter_update S t L η
  have hbody : ∀ (ρL ρR : Fin 4) (σ : Assign Γ),
      (∏ v, vertexFactor u σ L ρL ρR v) *
        (∏ h ∈ univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges u),
          lineFactor u σ L η h) * (u.pairProj.map (pairFactor u σ L η)).prod *
        targetFactor t σ L T =
      struckOuter t L η T x y l r ρL ρR σ *
        struckBody a b c g (quarkLineMat u L η a) (quarkLineMat u L η b) (quarkLineMat u L η c)
          (Chain.sideConj (Γ.side p) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)))
          (Chain.sideConj (Γ.side q) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)))
          (gluonScalar u L η g) σ := by
    intro ρL ρR σ
    have hpp' : u.pairProj = [] := hpp
    have hT1 : vertexFactor u σ L ρL ρR T = 1 := by simp [vertexFactor, S.kT]
    rw [hverts, hprod, hpp', hT1, vertexFactor_qqg hS.Vp, vertexFactor_qqg hS.Vq,
      lineFactor_quarkRep hD u σ L η hS.fa, lineFactor_quarkRep hD u σ L η fb,
      lineFactor_quarkRep hD u σ L η fc, lineFactor_quarkRep hD u σ L η S.fl,
      lineFactor_quarkRep hD u σ L η S.fr, hgl]
    simp only [List.map_nil, List.prod_nil, struckOuter, struckBody, ← hu]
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

end GE

end DISFact
