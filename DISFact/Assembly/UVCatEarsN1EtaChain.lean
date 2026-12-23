import DISFact.Assembly.UVCatEarsSplitR2Relabel
import DISFact.Graphs.BridgeLine

/-!
# [R.15a.3.E.h2y23] N1c-η: the vertex chain at `d = 4` in closed form

A chain `[h₀, a, b, c]` whose first and last lines end at the target, with a photon vertex between the
two `qqg` ends of one Feynman gluon line (`ξ = 1`): at `d = 4` its matrix [GE.E24q] is a constant times
`k̸_a V̸ k̸_b / (D_a D_b D_g)`. The regulated `l̸_T` atoms drop out for any hard split.
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y23a]** The `r = 2` pipeline succeeds on the four-term vertex line. -/
theorem uncrossSplitEps_vertex_isSome (j : ℕ) (d c₀ c₁ c₂ c₃ : ℂ) (a b e : Fin 4 → ℂ) :
    (uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d
      [(c₀, [.idx j, .vec a, .vec b, .vec e, .idx j]), (c₁, [.idx j, .vec a, .vec b, .lT, .idx j]),
        (c₂, [.idx j, .lT, .vec b, .vec e, .idx j]),
        (c₃, [.idx j, .lT, .vec b, .lT, .idx j])]).isSome = true := by
  simp [uncrossSplitEps, cdrTermEps, ltCount, splitLT2, splitLT, freshLabel, List.countP_cons,
    Atom.isLT, Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
    Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
    Chain.cpairRev, List.findSome?_cons, Chain.labelFree]

/-- **[R.15a.3.E.h2y23b]** [GE.E24g] at `d = 4`, scheme `r = 2`, of the vertex line
`γ^μ (a̸ + l̸_T) b̸ (e̸ + l̸_T) γ_μ`: the `l̸_T` terms drop out. -/
theorem flatMatD_vertex_four (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ) (c₀ c₁ c₂ c₃ : ℂ)
    (a b e : Fin 4 → ℂ) :
    flatMatD H 4 [(c₀, [.idx j, .vec a, .vec b, .vec e, .idx j]),
        (c₁, [.idx j, .vec a, .vec b, .lT, .idx j]), (c₂, [.idx j, .lT, .vec b, .vec e, .idx j]),
        (c₃, [.idx j, .lT, .vec b, .lT, .idx j])] =
      c₀ • ((2 : ℂ) • (DiracModel4.γ e * DiracModel4.γ a * DiracModel4.γ b) - (2 : ℂ) • (DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ e) +
        (2 - 4 : ℂ) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e)) := by
  obtain ⟨⟨w₀, w₁⟩, h⟩ := Option.isSome_iff_exists.1
    (uncrossSplitEps_vertex_isSome j 4 c₀ c₁ c₂ c₃ a b e)
  have he : Chain.elimN 4 5 (c₀, [Chain.Atom.idx j, .vec a, .vec b, .vec e, .idx j]) =
      [(c₀ * 2, [.vec e, .vec a, .vec b]), (-(c₀ * 2), [.vec b, .vec a, .vec e]),
        (c₀ * 2, [.vec a, .vec b, .vec e]), (-(c₀ * 4), [.vec a, .vec b, .vec e])] := by
    simp [Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, List.findSome?_cons]
  rw [flatMatD_four_extra H hx _ h]
  have hf : ([(c₀, [Atom.idx j, .vec a, .vec b, .vec e, .idx j]),
      (c₁, [.idx j, .vec a, .vec b, .lT, .idx j]), (c₂, [.idx j, .lT, .vec b, .vec e, .idx j]),
      (c₃, [.idx j, .lT, .vec b, .lT, .idx j])].filter fun t => ltCount t.2 = 0).flatMap
      (fun t => elimN 4 t.2.length t) =
      [(c₀ * 2, [.vec e, .vec a, .vec b]), (-(c₀ * 2), [.vec b, .vec a, .vec e]),
        (c₀ * 2, [.vec a, .vec b, .vec e]), (-(c₀ * 4), [.vec a, .vec b, .vec e])] := by
    rw [← he]
    simp [ltCount, Atom.isLT]
  rw [hf]
  have hw : ∀ (z : ℂ) (u v w : Fin 4 → ℂ) (l : List (FTerm (Fin 4 → ℂ))),
      (toWord ((z, [.vec u, .vec v, .vec w]) :: l)).eval (DiracModelD.rules 4) =
        z • (DiracModel4.γ u * DiracModel4.γ v * DiracModel4.γ w) + (toWord l).eval (DiracModelD.rules 4) := fun z u v w l => by
    simp [Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.DiracWord.prod, Chain.rules_γ, mul_assoc]
  have h0 : (toWord ([] : List (FTerm (Fin 4 → ℂ)))).eval (DiracModelD.rules 4) = 0 := by
    simp [Chain.toWord, Chain.wsum, Chain.LPoly.zeroW]
  rw [hw, hw, hw, hw, h0]
  module

/-- **[R.15a.3.E.h2y23c]** Terms with zero coefficient do not change [GE.E24g]. -/
theorem flatMatD_append_zero (H : HardSplit Γ) (d : ℂ) (xs ys : List (FTerm (Fin 4 → ℂ)))
    (h : ∀ y ∈ ys, y.1 = 0) : flatMatD H d (xs ++ ys) = flatMatD H d xs := by
  have e : (xs ++ ys).filter (fun t => decide (t.1 ≠ 0)) = xs.filter fun t => decide (t.1 ≠ 0) := by
    have e' : ys.filter (fun t => decide (t.1 ≠ 0)) = [] :=
      List.filter_eq_nil_iff.2 fun y hy => by simp [h y hy]
    rw [List.filter_append, e', List.append_nil]
  simp only [flatMatD, e]

/-- **[R.15a.3.E.h2y23d]** The photon atom of a chain: the label `nH` or the slashed `P`. -/
noncomputable def phWord (t : Term Γ) : PhotonMode → List (Atom (Fin 4 → ℂ))
  | .metric => [Atom.idx Γ.g.nH]
  | .momenta => [Atom.vec (cvec t.kin.projectorP)]

/-- **[R.15a.3.E.h2y23d]** The photon vertex as a one-term flat line. -/
theorem vertexLineD_current_eq (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} {f : Fin nf}
    (hv : Γ.g.kind v = .current f) :
    vertexLineD t pm ch v = [(sideConj (Γ.side v) (Complex.I * 1 * (t.kin.charge f : ℂ)),
      phWord t pm)] := by
  cases pm <;> simp [phWord, vertexLineD, hv, Model.SM.lineRule, fsmul]

/-- **[R.15a.3.E.h2y23d]** The `qqg` vertex at a label end of the gluon line `g`. -/
theorem vertexLineD_qqg_label (t : Term Γ) (pm : PhotonMode) (g a : Fin Γ.g.nH) (s : ℂ)
    {v : Fin Γ.g.nV} {f : Fin nf} (hv : Γ.g.kind v = .qqg f)
    (hf : findField Γ v .gluon 0 = some a) (ha : a = g ∨ a = Γ.g.pair g)
    (he : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .eikonalG) :
    vertexLineD t pm [(g, (s, GEnd.label, GEnd.label))] v =
      [(sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)), [Atom.idx (g : ℕ)])] := by
  have h1 : (g == a || Γ.g.pair g == a) = true := by rcases ha with rfl | rfl <;> simp
  unfold vertexLineD
  simp [hv, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hf, h1, he, fsmul]

/-- **[R.15a.3.E.h2y23e]** At `ξ = 1` the gluon line of a base term is `s g^{μν}` plus a term with
zero coefficient. -/
theorem gluonTermsD_feynman (k : Kin nf) (hξ : k.gaugeParam = 1) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (η : ℝ) (g : Fin Γ.g.nH) (hc : Canon.isCut Γ g = false) :
    ∃ e₁ e₂, gluonTermsD (Term.base k R) H η g =
      [(sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I) /
          Model.SM.feynmanDenom (Γ.side (Γ.g.vtx g)) (sqD (Term.base k R) H g) η,
          GEnd.label, GEnd.label), (0, e₁, e₂)] := by
  refine ⟨.lin (momLine (Term.base k R) H g ((Term.base k R).propMom g H.loops)),
    .lin (momLine (Term.base k R) H g ((Term.base k R).propMom g H.loops)), ?_⟩
  have h1 : ∀ h', (Term.base k R).gnum h' = .feynman := fun _ => rfl
  have h2 : (Term.base k R).kin.gaugeParam = 1 := hξ
  simp [gluonTermsD, hc, h1, h2]

/-- **[R.15a.3.E.h2y23f]** An uncut quark line of a base term off the target. -/
theorem quarkLineD_uncut (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (h1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) (hc : Canon.isCut Γ h = false) :
    quarkLineD (Term.base k R) H η h =
      [(sideConj (Γ.side (Γ.g.vtx h)) Complex.I /
          Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD (Term.base k R) H h) η,
          [Atom.vec (cvec ((Term.base k R).propMom h H.loops))]),
        (sideConj (Γ.side (Γ.g.vtx h)) Complex.I /
          Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD (Term.base k R) H h) η *
            ltCoeff (Term.base k R) H.dir h, [Atom.lT])] := by
  have e1 : (Γ.g.kind (Γ.g.vtx h) == .target) = false := beq_eq_false_iff_ne.mpr h1
  have e2 : (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) = false := beq_eq_false_iff_ne.mpr h2
  have hi : ∀ h', (Term.base k R).ins h' = 1 := fun _ => rfl
  simp [quarkLineD, e1, e2, hc, hi, matLine, fmul, fone, fsmul, momLine]

/-- **[R.15a.3.E.h2y23f]** A quark line of a base term at the target is the unit line. -/
theorem quarkLineD_tgt (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (h1 : Γ.g.kind (Γ.g.vtx h) = .target ∨
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) :
    quarkLineD (Term.base k R) H η h = fone := by
  have e : (Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) =
      true := by
    rcases h1 with h1 | h1
    · rw [h1]; rfl
    · rw [h1]; exact Bool.or_true _
  have hi : ∀ h', (Term.base k R).ins h' = 1 := fun _ => rfl
  simp [quarkLineD, e, hi, matLine, fmul, fone]

/-- **[R.15a.3.E.h2y23g]** The constant of the vertex chain: three vertices, three lines. -/
noncomputable def vertexConst (k : Kin nf) (a b c g : Fin Γ.g.nH) (f : Fin nf) : ℂ :=
  sideConj (Γ.side (Γ.g.vtx a)) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
    sideConj (Γ.side (Γ.g.vtx b)) (Complex.I * 1 * (k.charge f : ℂ)) *
    sideConj (Γ.side (Γ.g.vtx c)) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
    (sideConj (Γ.side (Γ.g.vtx a)) Complex.I * sideConj (Γ.side (Γ.g.vtx b)) Complex.I *
      sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I))

/-- **[R.15a.3.E.h2y23g]** Denominator of the line of `h` on its side of the cut. -/
noncomputable def lineDen (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) : ℂ :=
  Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD (Term.base k R) H h) η

/-- **[R.15a.3.E.h2y23g]** The photon vector of a chain: `P` in the momenta mode, `e_r` in the metric
mode with fixed photon index. -/
noncomputable def chainPhotonVec (k : Kin nf) : Option (Fin 4) → Fin 4 → ℂ
  | none => cvec k.projectorP
  | some r => basisSlot r

/-- **[R.15a.3.E.h2y23h]** The flat line of the vertex chain, from its lines and vertices. -/
theorem mdLine_vertex (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    {g h0 a b c : Fin Γ.g.nH} (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    {s Ca Cb Cc La Lb xa xb : ℂ} {ka kb : Fin 4 → ℂ} (hr : tgtGluonReps (Γ := Γ) = [])
    (qa : quarkLineD t H η a = [(La, [Atom.vec ka]), (La * xa, [Atom.lT])])
    (qb : quarkLineD t H η b = [(Lb, [Atom.vec kb]), (Lb * xb, [Atom.lT])])
    (q0 : quarkLineD t H η h0 = fone) (qc : quarkLineD t H η c = fone)
    (va : vertexLineD t pm [(g, (s, GEnd.label, GEnd.label))] (Γ.g.vtx a) = [(Ca, [Atom.idx (g : ℕ)])])
    (vb : vertexLineD t pm [(g, (s, GEnd.label, GEnd.label))] (Γ.g.vtx b) = [(Cb, phWord t pm)])
    (vc : vertexLineD t pm [(g, (s, GEnd.label, GEnd.label))] (Γ.g.vtx c) = [(Cc, [Atom.idx (g : ℕ)])])
    (na : ctVertexLineD t H pm a = []) (nb : ctVertexLineD t H pm b = [])
    (nc : ctVertexLineD t H pm c = [])
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    mdLine t H η pm [h0, a, b, c] μT ρ [(g, (s, GEnd.label, GEnd.label))] =
      [(s * (Cc * (Lb * (Cb * (La * Ca)))),
          [.idx g, .vec kb, .vec (chainPhotonVec t.kin ρ), .vec ka, .idx g]),
        (s * (Cc * (Lb * (Cb * (La * xa * Ca)))),
          [.idx g, .vec kb, .vec (chainPhotonVec t.kin ρ), .lT, .idx g]),
        (s * (Cc * (Lb * xb * (Cb * (La * Ca)))),
          [.idx g, .lT, .vec (chainPhotonVec t.kin ρ), .vec ka, .idx g]),
        (s * (Cc * (Lb * xb * (Cb * (La * xa * Ca)))),
          [.idx g, .lT, .vec (chainPhotonVec t.kin ρ), .lT, .idx g])] := by
  have hg : (g : ℕ) ≠ Γ.g.nH := g.isLt.ne
  rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, hs⟩
  · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mdLine, chainLineD, chainElemsD, hr, qa, qb,
      q0, qc, va, vb, vc, na, nb, nc, fmul, fone, fsmul, chainPhotonVec, phWord]
  · obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 hs
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mdLine, chainLineD, chainElemsD, hr, qa, qb,
      q0, qc, va, vb, vc, na, nb, nc, fmul, fone, fsmul, chainPhotonVec, phWord, photonSubst, hg]

/-- **[R.15a.3.E.h2y23i]** Collecting the constants of the vertex chain. -/
theorem vertexConst_aux (S Dg Cc Lb Db Cb La Da Ca : ℂ) :
    S / Dg * (Cc * (Lb / Db * (Cb * (La / Da * Ca)))) =
      Ca * Cb * Cc * (La * Lb * S) / (Da * Db * Dg) := by ring

/-- **[R.15a.3.E.h2y23i]** At `ξ = 1` only the `g^{μν}` term of the chain's gluon line survives in the
chain matrix [GE.E24q]. -/
theorem chainMatMD_feynman {g : Fin Γ.g.nH} (k : Kin nf) (hξ : k.gaugeParam = 1)
    (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (hr : chainGluonReps (Γ := Γ) hs = [g])
    (cg : Canon.isCut Γ g = false) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) :
    chainMatMD (Term.base k R) H η d pm hs μT ρ = flatMatD H d
      (mdLine (Term.base k R) H η pm hs μT ρ
        [(g, (sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I) / lineDen k R H η g,
          GEnd.label, GEnd.label))]) := by
  obtain ⟨e₁, e₂, hgl⟩ := gluonTermsD_feynman k hξ R H η g cg
  refine Eq.trans ?_ (flatMatD_append_zero H d _
    (mdLine (Term.base k R) H η pm hs μT ρ [(g, (0, e₁, e₂))]) ?_)
  · unfold chainMatMD
    rw [hr]
    simp only [List.map_cons, List.map_nil, hgl]
    cases ρ <;> simp [mdLine, List.sections, lineDen]
  · intro y hy
    cases ρ <;> simp [mdLine, chainLineD, fsmul, photonSubst] at hy
    · obtain ⟨_, _, _, rfl⟩ := hy; rfl
    · obtain ⟨_, _, _, rfl⟩ := hy; rfl

/-- **[R.15a.3.E.h2y23h] The vertex chain at `d = 4`, `ξ = 1`**, for any hard split of the scheme
`r = 2`: `const (D_a D_b D_g)⁻¹ γ_μ k̸_b V̸ k̸_a γ^μ`, reduced. -/
theorem chainMatMD_vertex_four {g h0 a b c : Fin Γ.g.nH} (hG : OneGluon Γ g) (hlt : g < Γ.g.pair g)
    (k : Kin nf) (hξ : k.gaugeParam = 1) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (hx : H.extra = true) (η : ℝ) {f₁ f₂ f₃ : Fin nf} {ga gc : Fin Γ.g.nH}
    (ka : Γ.g.kind (Γ.g.vtx a) = .qqg f₁) (kb : Γ.g.kind (Γ.g.vtx b) = .current f₂)
    (kc : Γ.g.kind (Γ.g.vtx c) = .qqg f₃)
    (fa : findField Γ (Γ.g.vtx a) .gluon 0 = some ga) (ha : ga = g ∨ ga = Γ.g.pair g)
    (fc : findField Γ (Γ.g.vtx c) .gluon 0 = some gc) (hc : gc = g ∨ gc = Γ.g.pair g)
    (hv : Γ.g.vtx a = Γ.g.vtx g ∨ Γ.g.vtx c = Γ.g.vtx g)
    (t0 : Γ.g.kind (Γ.g.vtx h0) = .target) (tc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) = .target)
    (pa : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target)
    (pb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target)
    (ca : Canon.isCut Γ a = false) (cb : Canon.isCut Γ b = false) (cg : Canon.isCut Γ g = false)
    (μT : Fin Γ.g.nH → Fin 4) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    chainMatMD (Term.base k R) H η 4 pm [h0, a, b, c] μT ρ =
      (vertexConst k a b c g f₂ /
          (lineDen k R H η a * lineDen k R H η b * lineDen k R H η g)) •
        ((2 : ℂ) • (DiracModel4.γ (cvec ((Term.base k R).propMom a H.loops)) *
              DiracModel4.γ (cvec ((Term.base k R).propMom b H.loops)) * DiracModel4.γ (chainPhotonVec k ρ)) -
          (2 : ℂ) • (DiracModel4.γ (chainPhotonVec k ρ) * DiracModel4.γ (cvec ((Term.base k R).propMom b H.loops)) *
              DiracModel4.γ (cvec ((Term.base k R).propMom a H.loops))) +
          (2 - 4 : ℂ) • (DiracModel4.γ (cvec ((Term.base k R).propMom b H.loops)) * DiracModel4.γ (chainPhotonVec k ρ) *
              DiracModel4.γ (cvec ((Term.base k R).propMom a H.loops)))) := by
  obtain ⟨hr1, hr2, -⟩ := hG.reps hlt [h0, a, b, c]
  have hr := hr2 (hv.elim (fun h => ⟨a, by simp, h⟩) fun h => ⟨c, by simp, h⟩)
  have he : ∀ x, x = g ∨ x = Γ.g.pair g → Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) ≠ .eikonalG := by
    rintro x (rfl | rfl)
    · exact hG.e2
    · rw [Γ.g.pair_invol]; exact hG.e1
  have qa := quarkLineD_uncut k R H η a (by rw [ka]; simp) pa ca
  have qb := quarkLineD_uncut k R H η b (by rw [kb]; simp) pb cb
  have q0 := quarkLineD_tgt k R H η h0 (.inl t0)
  have qc := quarkLineD_tgt k R H η c (.inr tc)
  have va := vertexLineD_qqg_label (Term.base k R) pm g ga
    (sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I) / lineDen k R H η g) ka fa ha (he _ ha)
  have vc := vertexLineD_qqg_label (Term.base k R) pm g gc
    (sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I) / lineDen k R H η g) kc fc hc (he _ hc)
  have vb := vertexLineD_current_eq (Term.base k R) pm [(g,
    (sideConj (Γ.side (Γ.g.vtx g)) (-Complex.I) / lineDen k R H η g, GEnd.label, GEnd.label))] kb
  have na := ctVertexLineD_eq_nil (Term.base k R) H pm a (by simp [ka]) (by simp [ka])
  have nb := ctVertexLineD_eq_nil (Term.base k R) H pm b (by simp [kb]) (by simp [kb])
  have nc := ctVertexLineD_eq_nil (Term.base k R) H pm c (by simp [kc]) (by simp [kc])
  rw [chainMatMD_feynman k hξ R H η 4 pm _ hr cg, mdLine_vertex (Term.base k R) H η pm μT ρ hr1 qa qb q0 qc va vb vc na nb nc hρ,
    flatMatD_vertex_four H hx]
  exact congrArg₂ (· • ·) (vertexConst_aux _ _ _ _ _ _ _ _ _) rfl

end DISFact.GE
