import DISFact.Assembly.WilsonTwoDirac
import DISFact.Assembly.OrderTwoSkeleton
import DISFact.Assembly.OrderTwoLadderPoint

/-!
# [P4.h12.b] Hard matrix of the DIS graphs with two target K gluons

The pair-projected hard matrix [GE.E24x] of the representative `repGraphW` [P4.h10.a.d4e] on its quark flow, for both gluons left,
both right, and one on each side of the cut: two K-gluon entries, the two uncut struck propagators, and `(2 q̂⁻)²` times the Born
matrix. Model: `pairHardMatD_adjChain` [P4.h8.w.h5].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.a10]** [P4.h12.b.3] for multiples of the five vectors. -/
theorem flatMatD_ward_two_smul {Γ : CutGraph nf} (H : HardSplit Γ) (hx : H.extra = true) (j : ℕ) (d c : ℂ)
    (P p n : Fin 4 → ℂ) (a₁ a₂ a₃ s₁ s₂ s₃ r₁ r₂ : ℂ) (hp : DiracModel4.g p p = 0) (hn : DiracModel4.g n n = 0)
    {v₁ v₂ v₃ n₁ n₂ : Fin 4 → ℂ} (h1 : n₁ = r₁ • n) (h2 : n₂ = r₂ • n) (e1 : v₁ = s₁ • (p + a₁ • n))
    (e2 : v₂ = s₂ • (p + a₂ • n)) (e3 : v₃ = s₃ • (p + a₃ • n)) :
    flatMatD H d (hardLineFive (.idx j) (.idx j) c v₁ n₁ v₂ n₂ v₃) =
        (c * (s₁ * r₁ * s₂ * r₂ * s₃) * (2 * DiracModel4.g p n) ^ 2) • photonChainMat d P p .metric ∧
      flatMatD H d (hardLineFive (.vec P) (.vec P) c v₁ n₁ v₂ n₂ v₃) =
        (c * (s₁ * r₁ * s₂ * r₂ * s₃) * (2 * DiracModel4.g p n) ^ 2) • photonChainMat d P p .momenta := by
  have w1 := ward_exchange_outer p n hp hn a₁ a₂ a₃
  have w2 := ward_exchange_inner n hn (p + a₁ • n) (p + a₂ • n) (p + a₃ • n)
  have w3 := ward_exchange_inner' p n hp hn a₁ a₂ (p + a₃ • n)
  have w4 := ward_step_two p n hp hn a₁ a₂ a₃
  simp only [← mul_assoc] at w1 w2 w3
  rw [flatMatD_metric_vec5_lT H hx, flatMatD_momenta_vec5_lT H hx, h1, h2, e1, e2, e3]
  generalize p + a₁ • n = x₁ at *
  generalize p + a₂ • n = x₂ at *
  generalize p + a₃ • n = x₃ at *
  constructor
  · simp only [map_smul, smul_mul_assoc, mul_smul_comm, w1, w2, w3, w4, photonChainMat]; module
  · simp only [map_smul, smul_mul_assoc, mul_smul_comm, w4, photonChainMat]; module

/-- **[P4.h12.b.d3]** The quark flow of `repGraphW` [P4.h10.a.d4e], as outgoing quark half-edges. -/
def wilChain (anti : Bool) : List (Fin 14) := if anti then [1, 5, 10, 7, 3] else [0, 2, 6, 9, 4]

/-- **[P4.h12.b.d4]** Denominators of the two uncut struck lines, `gᵢ` the plus momentum missing on the `i`-th line after the left
current (`c = some b`: both gluons on side `b`; `none`: one on each side). -/
noncomputable def struckDen (c : Option Bool) (qm g₁ g₂ g₃ η : ℝ) : ℂ :=
  match c with
  | some true => Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η
  | some false => Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η
  | none => Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η

/-- **[P4.h12.b.4a]** A struck momentum as the cut quark plus a multiple of the gluon direction. -/
theorem cvec_struck (g qm : ℝ) : cvec ⟨-g, qm, 0⟩ = (1 : ℂ) • (cvec ⟨0, qm, 0⟩ + (-g : ℂ) • cvec ⟨1, 0, 0⟩) := by
  funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring

/-- **[P4.h12.b.4b]** The same for the reversed momentum. -/
theorem cvec_struck_neg (g qm : ℝ) : cvec ⟨g, -qm, 0⟩ = (-1 : ℂ) • (cvec ⟨0, qm, 0⟩ + (-g : ℂ) • cvec ⟨1, 0, 0⟩) := by
  funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring

/-- **[P4.h12.b.4e]** Even powers of `i` in the coupling factors. -/
theorem I_pow_even_values : Complex.I ^ 2 = -1 ∧ Complex.I ^ 4 = 1 ∧ Complex.I ^ 6 = -1 ∧ Complex.I ^ 8 = 1 := by
  have h := Complex.I_sq
  refine ⟨h, Complex.I_pow_four, ?_, ?_⟩
  · rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, h]; norm_num
  · rw [show Complex.I ^ 8 = (Complex.I ^ 2) ^ 4 by ring, h]; norm_num

/-- **[P4.h12.b.d3a]** `repGraphW` [P4.h10.a.d4e] with its tables written out, reducible for the evaluation of the hard line. -/
abbrev wilD (f : Fin nf) (anti sx sy : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11]
      pair_invol := by decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
          .antiquark f, .gluon, .quark f, .antiquark f, .gluon, .gluon, .gluon] : Fin 14 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, sx, sy]

/-- **[P4.h12.b.4d]** It is `repGraphW`. -/
theorem wilD_eq (f : Fin nf) (anti sx sy : Bool) : wilD f anti sx sy = repGraphW f anti sx sy := rfl

/-- **[P4.h12.b.4g] The hard line of a chain with two target gluons**, from its factors: two photon vertices, two gluon
vertices with a slashed vector, three quark lines without regulated momentum. -/
theorem pairHardMatD_two {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin Γ.g.nH → Fin 4) {a b c e k r₁ r₂ : Fin Γ.g.nH} {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    {c₁ c₂ κk κb we wc le lc lb : ℂ} {x y ve vc vb : Fin 4 → ℂ} {ph : Chain.Atom (Fin 4 → ℂ)}
    (hI : innerGluonReps (Γ := Γ) = []) (hG : tgtGluonReps (Γ := Γ) = [r₁, r₂])
    (hch : [r₁, r₂].map (tgtGluonKEntry t H μT) = ch) (hcc : (ch.map fun e => e.2.1).prod = c₁ * c₂)
    (hVk : vertexLineD t pm ch (Γ.g.vtx k) ++ ctVertexLineD t H pm k = [(κk, [ph])])
    (hVb : vertexLineD t pm ch (Γ.g.vtx b) ++ ctVertexLineD t H pm b = [(κb, [ph])])
    (hVe : vertexLineD t pm ch (Γ.g.vtx e) ++ ctVertexLineD t H pm e = [(we, [.vec x])])
    (hVc : vertexLineD t pm ch (Γ.g.vtx c) ++ ctVertexLineD t H pm c = [(wc, [.vec y])])
    (hLe : quarkLineD t H η e = [(le, [.vec ve]), (0, [.lT])]) (hLc : quarkLineD t H η c = [(lc, [.vec vc]), (0, [.lT])])
    (hLb : quarkLineD t H η b = [(lb, [.vec vb]), (0, [.lT])]) :
    pairHardMatD t H η d pm [a, b, c, e, k] μT =
      flatMatD H d (hardLineFive ph ph (c₁ * c₂ * (κk * (le * (we * (lc * (wc * (lb * κb))))))) ve x vc y vb) := by
  have hl : pairHardLineD t H η pm [a, b, c, e, k] ch =
      hardLineFive ph ph (c₁ * c₂ * (κk * (le * (we * (lc * (wc * (lb * κb))))))) ve x vc y vb := by
    unfold pairHardLineD
    rw [hcc]
    have he : chainElemsD t H η pm [a, b, c, e, k] ch = [quarkLineD t H η k, [(κk, [ph])], [(le, [.vec ve]), (0, [.lT])],
        [(we, [.vec x])], [(lc, [.vec vc]), (0, [.lT])], [(wc, [.vec y])], [(lb, [.vec vb]), (0, [.lT])], [(κb, [ph])],
        quarkLineD t H η a] := by
      rw [← hVk, ← hVb, ← hVe, ← hVc, ← hLe, ← hLc, ← hLb]
      rfl
    rw [he]
    simp [fmul, fone, fsmul, hardLineFive]
  unfold pairHardMatD
  rw [hI, hG, hch]
  simp [hl]

/-- **[P4.h12.b.4h]** A gluon vertex on the chain whose gluon ends in a slashed vector. -/
theorem vertexLineD_slash {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode)
    {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))} {ho hg r : Fin Γ.g.nH} {f : Fin nf} {c : ℂ} {e1 e2 : GEnd} {x : Fin 4 → ℂ}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .qqg f) (hf : findField Γ (Γ.g.vtx ho) .gluon 0 = some hg)
    (hr : ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) = some (r, (c, e1, e2)))
    (he : (if r == hg then e1 else e2) = .lin [(1, [.vec x])]) :
    vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      [(Chain.sideConj (Γ.side (Γ.g.vtx ho)) (Complex.I * (4 * Real.pi : ℝ)), [.vec x])] := by
  simp only [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, hf, hr, he, List.append_nil]
  simp only [fsmul, List.map_cons, List.map_nil, mul_one]
  rfl

/-- **[P4.h12.b.4i]** An uncut quark line of a tree term. -/
theorem quarkLineD_uncut_tree {Γ : CutGraph nf} (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (L : FullLoop Γ) (η : ℝ) {ho : Fin Γ.g.nH} {s : Bool} {v : LC} {δ : ℝ}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = false) (hs : Γ.side (Γ.g.vtx ho) = s) (hv : t.propMom ho L = v) (hδ : LC.dot v v = δ) :
    quarkLineD t ⟨0, L, 0, true⟩ η ho =
      [(Chain.sideConj s Complex.I / Model.SM.feynmanDenom s (δ : ℝ) η, [.vec (cvec v)]), (0, [.lT])] := by
  rw [quarkLineD_uncut t hins hres _ η hT hc, hs]
  simp [fsmul, momLine, sqD, ltCoeff_zero, hv, hδ]

/-- **[P4.h12.b.4j]** The entry [GE.E24m] of a target K gluon with collinear momentum. -/
theorem tgtGluonKEntry_K {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (μT : Fin Γ.g.nH → Fin 4) {h h' : Fin Γ.g.nH} {r : ℝ}
    (hk : (Γ.g.kind (Γ.g.vtx h) == .target) = false) (hp : Γ.g.pair h = h') (hg : t.gnum h = .kGluon)
    (hm : t.vertexMom h H.loops = ⟨r, 0, 0⟩) :
    tgtGluonKEntry t H μT h = (h, (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT h')) / (r : ℂ),
      .lin [(1, [.vec (cvec ⟨r, 0, 0⟩)])], .lin [(1, [.vec (Chain.basisSlot (μT h'))])])) := by
  have d1 : LC.dot wilsonDir ⟨r, 0, 0⟩ = r := by simp [LC.dot, wilsonDir]
  subst hp
  simp only [tgtGluonKEntry, hk, Bool.false_eq_true, ite_false, hg, hm, d1]

/-- **[P4.h12.b.4k]** The Clifford vector of a collinear momentum. -/
theorem er (r : ℝ) : cvec ⟨r, 0, 0⟩ = (r : ℂ) • cvec ⟨1, 0, 0⟩ := by
  funext μ; fin_cases μ <;> simp [cvec, LC.toMink] <;> ring

/-- **[P4.h12.b.4l]** [P4.h12.b.a10] at the light-cone momenta, for both photon modes. -/
theorem hardLineFive_value {Γ : CutGraph nf} {H : HardSplit Γ} (hx : H.extra = true) (c d : ℂ) (t : Term Γ) {qm : ℝ}
    {a₁ a₂ a₃ s₁ s₂ s₃ r₁ r₂ : ℂ} {v₁ v₂ v₃ n₁ n₂ : Fin 4 → ℂ} (h1 : n₁ = r₁ • cvec ⟨1, 0, 0⟩)
    (h2 : n₂ = r₂ • cvec ⟨1, 0, 0⟩) (e1 : v₁ = s₁ • (cvec ⟨0, qm, 0⟩ + a₁ • cvec ⟨1, 0, 0⟩))
    (e2 : v₂ = s₂ • (cvec ⟨0, qm, 0⟩ + a₂ • cvec ⟨1, 0, 0⟩)) (e3 : v₃ = s₃ • (cvec ⟨0, qm, 0⟩ + a₃ • cvec ⟨1, 0, 0⟩))
    (pm : PhotonMode) :
    flatMatD H d (hardLineFive (match pm with
        | .metric => .idx Γ.g.nH
        | .momenta => .vec (cvec t.kin.projectorP)) (match pm with
        | .metric => .idx Γ.g.nH
        | .momenta => .vec (cvec t.kin.projectorP)) c v₁ n₁ v₂ n₂ v₃) =
      (c * (s₁ * r₁ * s₂ * r₂ * s₃) * (2 * qm) ^ 2) • photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have eg : ∀ k l : LC, DiracModel4.g (cvec k) (cvec l) = (LC.dot k l : ℂ) := fun k l => g_cvec k l
  have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hp : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨0, qm, 0⟩) = 0 := by rw [eg]; simp [LC.dot]
  have hpn : DiracModel4.g (cvec ⟨0, qm, 0⟩) (cvec ⟨1, 0, 0⟩) = qm := by rw [eg]; simp [LC.dot]
  have h := flatMatD_ward_two_smul H hx Γ.g.nH d c (cvec t.kin.projectorP) _ _ a₁ a₂ a₃ s₁ s₂ s₃ r₁ r₂ hp hn h1 h2 e1 e2 e3
  rw [hpn] at h
  cases pm
  · exact h.1
  · exact h.2

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.4c1]** One case of [P4.h12.b.4]: gluon sides `(true, false)`, antiquark flow `false`. -/
private theorem pairHardMatD_wilLR_quark (f : Fin nf) (t : Term (wilD f false true false)) (L : FullLoop (wilD f false true false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hins : ∀ h, t.ins h = 1 := fun h => by rw [ht]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have E := pairHardMatD_two t ⟨0, L, 0, true⟩ η d pm μT (a := (0 : Fin 14)) (b := (2 : Fin 14))
    (c := (6 : Fin 14)) (e := (9 : Fin 14)) (k := (4 : Fin 14)) (r₁ := (8 : Fin 14)) (r₂ := (11 : Fin 14))
    (c₁ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (12 : Fin 14))) / (r₁ : ℂ))
    (c₂ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (13 : Fin 14))) / (r₂ : ℂ))
    rfl rfl
    (congrArg₂ (fun u v => [u, v]) (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (8 : Fin 14)) (h' := (12 : Fin 14)) rfl rfl hg8 h8)
      (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (11 : Fin 14)) (h' := (13 : Fin 14)) rfl rfl hg11 h11))
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one])
    (vertexLineD_current t _ pm _ (ho := (4 : Fin 14)) (f := f) rfl)
    (vertexLineD_current t _ pm _ (ho := (2 : Fin 14)) (f := f) rfl)
    (vertexLineD_slash t _ pm (ho := (9 : Fin 14)) (hg := (11 : Fin 14)) (f := f) rfl rfl ((List.find?_cons_of_neg (by simp)).trans (List.find?_cons_of_pos (by rfl))) rfl)
    (vertexLineD_slash t _ pm (ho := (6 : Fin 14)) (hg := (8 : Fin 14)) (f := f) rfl rfl (List.find?_cons_of_pos (by rfl)) rfl)
    (quarkLineD_uncut_tree t hins htr L η (ho := (9 : Fin 14)) (s := false) rfl rfl rfl h9 (d2 _))
    (quarkLineD_cut t hins htr _ η (ho := (6 : Fin 14)) (hl := (6 : Fin 14)) rfl rfl rfl (ltCoeff_zero t _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (2 : Fin 14)) (s := true) rfl rfl rfl h2 (d2 _))
  refine E.trans ?_
  rw [show t.propMom (6 : Fin 14) (⟨0, L, 0, true⟩ : HardSplit (wilD f false true false)).loops = _ from h6]
  refine (hardLineFive_value rfl _ d t (qm := qm) (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _) pm).trans ?_
  refine congrArg (· • _) ?_
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  have S4 : (wilD f false true false).side ((wilD f false true false).g.vtx (4 : Fin 14)) = false := rfl
  have S9 : (wilD f false true false).side ((wilD f false true false).g.vtx (9 : Fin 14)) = false := rfl
  have S6 : (wilD f false true false).side ((wilD f false true false).g.vtx (6 : Fin 14)) = true := rfl
  have S2 : (wilD f false true false).side ((wilD f false true false).g.vtx (2 : Fin 14)) = true := rfl
  rw [S4, S9, S6, S2]
  clear * - hrC₁ hrC₂
  simp only [Chain.sideConj_left, Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  try ring_nf
  try simp only [i2, i4, i6, i8]
  try ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.4c2]** One case of [P4.h12.b.4]: gluon sides `(true, false)`, antiquark flow `true`. -/
private theorem pairHardMatD_wilLR_anti (f : Fin nf) (t : Term (wilD f true true false)) (L : FullLoop (wilD f true true false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hins : ∀ h, t.ins h = 1 := fun h => by rw [ht]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have E := pairHardMatD_two t ⟨0, L, 0, true⟩ η d pm μT (a := (1 : Fin 14)) (b := (5 : Fin 14))
    (c := (10 : Fin 14)) (e := (7 : Fin 14)) (k := (3 : Fin 14)) (r₁ := (8 : Fin 14)) (r₂ := (11 : Fin 14))
    (c₁ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (12 : Fin 14))) / (r₁ : ℂ))
    (c₂ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (13 : Fin 14))) / (r₂ : ℂ))
    rfl rfl
    (congrArg₂ (fun u v => [u, v]) (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (8 : Fin 14)) (h' := (12 : Fin 14)) rfl rfl hg8 h8)
      (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (11 : Fin 14)) (h' := (13 : Fin 14)) rfl rfl hg11 h11))
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one])
    (vertexLineD_current t _ pm _ (ho := (3 : Fin 14)) (f := f) rfl)
    (vertexLineD_current t _ pm _ (ho := (5 : Fin 14)) (f := f) rfl)
    (vertexLineD_slash t _ pm (ho := (7 : Fin 14)) (hg := (8 : Fin 14)) (f := f) rfl rfl (List.find?_cons_of_pos (by rfl)) rfl)
    (vertexLineD_slash t _ pm (ho := (10 : Fin 14)) (hg := (11 : Fin 14)) (f := f) rfl rfl ((List.find?_cons_of_neg (by simp)).trans (List.find?_cons_of_pos (by rfl))) rfl)
    (quarkLineD_uncut_tree t hins htr L η (ho := (7 : Fin 14)) (s := true) rfl rfl rfl h7 (d3 _))
    (quarkLineD_cut t hins htr _ η (ho := (10 : Fin 14)) (hl := (6 : Fin 14)) rfl rfl rfl (ltCoeff_zero t _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (5 : Fin 14)) (s := false) rfl rfl rfl h5 (d3 _))
  refine E.trans ?_
  rw [show t.propMom (6 : Fin 14) (⟨0, L, 0, true⟩ : HardSplit (wilD f true true false)).loops = _ from h6]
  refine (hardLineFive_value rfl _ d t (qm := qm) (er _) (er _) (cvec_struck_neg _ _) (cvec_struck _ _) (cvec_struck_neg _ _) pm).trans ?_
  refine congrArg (· • _) ?_
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  have S3 : (wilD f true true false).side ((wilD f true true false).g.vtx (3 : Fin 14)) = true := rfl
  have S7 : (wilD f true true false).side ((wilD f true true false).g.vtx (7 : Fin 14)) = true := rfl
  have S10 : (wilD f true true false).side ((wilD f true true false).g.vtx (10 : Fin 14)) = false := rfl
  have S5 : (wilD f true true false).side ((wilD f true true false).g.vtx (5 : Fin 14)) = false := rfl
  rw [S3, S7, S10, S5]
  clear * - hrC₁ hrC₂
  simp only [Chain.sideConj_left, Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  try ring_nf
  try simp only [i2, i4, i6, i8]
  try ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.4c3]** One case of [P4.h12.b.4]: gluon sides `(false, false)`, antiquark flow `false`. -/
private theorem pairHardMatD_wilRR_quark (f : Fin nf) (t : Term (wilD f false false false)) (L : FullLoop (wilD f false false false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hins : ∀ h, t.ins h = 1 := fun h => by rw [ht]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have E := pairHardMatD_two t ⟨0, L, 0, true⟩ η d pm μT (a := (0 : Fin 14)) (b := (2 : Fin 14))
    (c := (6 : Fin 14)) (e := (9 : Fin 14)) (k := (4 : Fin 14)) (r₁ := (8 : Fin 14)) (r₂ := (11 : Fin 14))
    (c₁ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (12 : Fin 14))) / (r₁ : ℂ))
    (c₂ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (13 : Fin 14))) / (r₂ : ℂ))
    rfl rfl
    (congrArg₂ (fun u v => [u, v]) (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (8 : Fin 14)) (h' := (12 : Fin 14)) rfl rfl hg8 h8)
      (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (11 : Fin 14)) (h' := (13 : Fin 14)) rfl rfl hg11 h11))
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one])
    (vertexLineD_current t _ pm _ (ho := (4 : Fin 14)) (f := f) rfl)
    (vertexLineD_current t _ pm _ (ho := (2 : Fin 14)) (f := f) rfl)
    (vertexLineD_slash t _ pm (ho := (9 : Fin 14)) (hg := (11 : Fin 14)) (f := f) rfl rfl ((List.find?_cons_of_neg (by simp)).trans (List.find?_cons_of_pos (by rfl))) rfl)
    (vertexLineD_slash t _ pm (ho := (6 : Fin 14)) (hg := (8 : Fin 14)) (f := f) rfl rfl (List.find?_cons_of_pos (by rfl)) rfl)
    (quarkLineD_uncut_tree t hins htr L η (ho := (9 : Fin 14)) (s := false) rfl rfl rfl h9 (d2 _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (6 : Fin 14)) (s := false) rfl rfl rfl h6 (d2 _))
    (quarkLineD_cut t hins htr _ η (ho := (2 : Fin 14)) (hl := (2 : Fin 14)) rfl rfl rfl (ltCoeff_zero t _))
  refine E.trans ?_
  rw [show t.propMom (2 : Fin 14) (⟨0, L, 0, true⟩ : HardSplit (wilD f false false false)).loops = _ from h2]
  refine (hardLineFive_value rfl _ d t (qm := qm) (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _) pm).trans ?_
  refine congrArg (· • _) ?_
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  have S4 : (wilD f false false false).side ((wilD f false false false).g.vtx (4 : Fin 14)) = false := rfl
  have S9 : (wilD f false false false).side ((wilD f false false false).g.vtx (9 : Fin 14)) = false := rfl
  have S6 : (wilD f false false false).side ((wilD f false false false).g.vtx (6 : Fin 14)) = false := rfl
  have S2 : (wilD f false false false).side ((wilD f false false false).g.vtx (2 : Fin 14)) = true := rfl
  rw [S4, S9, S6, S2]
  clear * - hrC₁ hrC₂
  simp only [Chain.sideConj_left, Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  try ring_nf
  try simp only [i2, i4, i6, i8]
  try ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.4c4]** One case of [P4.h12.b.4]: gluon sides `(false, false)`, antiquark flow `true`. -/
private theorem pairHardMatD_wilRR_anti (f : Fin nf) (t : Term (wilD f true false false)) (L : FullLoop (wilD f true false false))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom false (-(2 * qm * g₂) : ℝ) η * Model.SM.feynmanDenom false (-(2 * qm * g₃) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hins : ∀ h, t.ins h = 1 := fun h => by rw [ht]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have E := pairHardMatD_two t ⟨0, L, 0, true⟩ η d pm μT (a := (1 : Fin 14)) (b := (5 : Fin 14))
    (c := (10 : Fin 14)) (e := (7 : Fin 14)) (k := (3 : Fin 14)) (r₁ := (8 : Fin 14)) (r₂ := (11 : Fin 14))
    (c₁ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (12 : Fin 14))) / (r₁ : ℂ))
    (c₂ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (13 : Fin 14))) / (r₂ : ℂ))
    rfl rfl
    (congrArg₂ (fun u v => [u, v]) (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (8 : Fin 14)) (h' := (12 : Fin 14)) rfl rfl hg8 h8)
      (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (11 : Fin 14)) (h' := (13 : Fin 14)) rfl rfl hg11 h11))
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one])
    (vertexLineD_current t _ pm _ (ho := (3 : Fin 14)) (f := f) rfl)
    (vertexLineD_current t _ pm _ (ho := (5 : Fin 14)) (f := f) rfl)
    (vertexLineD_slash t _ pm (ho := (7 : Fin 14)) (hg := (8 : Fin 14)) (f := f) rfl rfl (List.find?_cons_of_pos (by rfl)) rfl)
    (vertexLineD_slash t _ pm (ho := (10 : Fin 14)) (hg := (11 : Fin 14)) (f := f) rfl rfl ((List.find?_cons_of_neg (by simp)).trans (List.find?_cons_of_pos (by rfl))) rfl)
    (quarkLineD_cut t hins htr _ η (ho := (7 : Fin 14)) (hl := (2 : Fin 14)) rfl rfl rfl (ltCoeff_zero t _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (10 : Fin 14)) (s := false) rfl rfl rfl h10 (d3 _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (5 : Fin 14)) (s := false) rfl rfl rfl h5 (d3 _))
  refine E.trans ?_
  rw [show t.propMom (2 : Fin 14) (⟨0, L, 0, true⟩ : HardSplit (wilD f true false false)).loops = _ from h2]
  refine (hardLineFive_value rfl _ d t (qm := qm) (er _) (er _) (cvec_struck _ _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) pm).trans ?_
  refine congrArg (· • _) ?_
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  have S3 : (wilD f true false false).side ((wilD f true false false).g.vtx (3 : Fin 14)) = true := rfl
  have S7 : (wilD f true false false).side ((wilD f true false false).g.vtx (7 : Fin 14)) = false := rfl
  have S10 : (wilD f true false false).side ((wilD f true false false).g.vtx (10 : Fin 14)) = false := rfl
  have S5 : (wilD f true false false).side ((wilD f true false false).g.vtx (5 : Fin 14)) = false := rfl
  rw [S3, S7, S10, S5]
  clear * - hrC₁ hrC₂
  simp only [Chain.sideConj_left, Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  try ring_nf
  try simp only [i2, i4, i6, i8]
  try ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.4c5]** One case of [P4.h12.b.4]: gluon sides `(true, true)`, antiquark flow `false`. -/
private theorem pairHardMatD_wilLL_quark (f : Fin nf) (t : Term (wilD f false true true)) (L : FullLoop (wilD f false true true))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain false) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hins : ∀ h, t.ins h = 1 := fun h => by rw [ht]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have E := pairHardMatD_two t ⟨0, L, 0, true⟩ η d pm μT (a := (0 : Fin 14)) (b := (2 : Fin 14))
    (c := (6 : Fin 14)) (e := (9 : Fin 14)) (k := (4 : Fin 14)) (r₁ := (8 : Fin 14)) (r₂ := (11 : Fin 14))
    (c₁ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (12 : Fin 14))) / (r₁ : ℂ))
    (c₂ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (13 : Fin 14))) / (r₂ : ℂ))
    rfl rfl
    (congrArg₂ (fun u v => [u, v]) (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (8 : Fin 14)) (h' := (12 : Fin 14)) rfl rfl hg8 h8)
      (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (11 : Fin 14)) (h' := (13 : Fin 14)) rfl rfl hg11 h11))
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one])
    (vertexLineD_current t _ pm _ (ho := (4 : Fin 14)) (f := f) rfl)
    (vertexLineD_current t _ pm _ (ho := (2 : Fin 14)) (f := f) rfl)
    (vertexLineD_slash t _ pm (ho := (9 : Fin 14)) (hg := (11 : Fin 14)) (f := f) rfl rfl ((List.find?_cons_of_neg (by simp)).trans (List.find?_cons_of_pos (by rfl))) rfl)
    (vertexLineD_slash t _ pm (ho := (6 : Fin 14)) (hg := (8 : Fin 14)) (f := f) rfl rfl (List.find?_cons_of_pos (by rfl)) rfl)
    (quarkLineD_cut t hins htr _ η (ho := (9 : Fin 14)) (hl := (9 : Fin 14)) rfl rfl rfl (ltCoeff_zero t _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (6 : Fin 14)) (s := true) rfl rfl rfl h6 (d2 _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (2 : Fin 14)) (s := true) rfl rfl rfl h2 (d2 _))
  refine E.trans ?_
  rw [show t.propMom (9 : Fin 14) (⟨0, L, 0, true⟩ : HardSplit (wilD f false true true)).loops = _ from h9]
  refine (hardLineFive_value rfl _ d t (qm := qm) (er _) (er _) (cvec_struck _ _) (cvec_struck _ _) (cvec_struck _ _) pm).trans ?_
  refine congrArg (· • _) ?_
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  have S4 : (wilD f false true true).side ((wilD f false true true).g.vtx (4 : Fin 14)) = false := rfl
  have S9 : (wilD f false true true).side ((wilD f false true true).g.vtx (9 : Fin 14)) = true := rfl
  have S6 : (wilD f false true true).side ((wilD f false true true).g.vtx (6 : Fin 14)) = true := rfl
  have S2 : (wilD f false true true).side ((wilD f false true true).g.vtx (2 : Fin 14)) = true := rfl
  rw [S4, S9, S6, S2]
  clear * - hrC₁ hrC₂
  simp only [Chain.sideConj_left, Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  try ring_nf
  try simp only [i2, i4, i6, i8]
  try ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h12.b.4c6]** One case of [P4.h12.b.4]: gluon sides `(true, true)`, antiquark flow `true`. -/
private theorem pairHardMatD_wilLL_anti (f : Fin nf) (t : Term (wilD f true true true)) (L : FullLoop (wilD f true true true))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain true) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / (Model.SM.feynmanDenom true (-(2 * qm * g₁) : ℝ) η * Model.SM.feynmanDenom true (-(2 * qm * g₂) : ℝ) η) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  have hins : ∀ h, t.ins h = 1 := fun h => by rw [ht]
  have d2 : ∀ g : ℝ, LC.dot ⟨-g, qm, 0⟩ ⟨-g, qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have d3 : ∀ g : ℝ, LC.dot ⟨g, -qm, 0⟩ ⟨g, -qm, 0⟩ = -(2 * qm * g) := fun g => by simp [LC.dot]; ring
  have E := pairHardMatD_two t ⟨0, L, 0, true⟩ η d pm μT (a := (1 : Fin 14)) (b := (5 : Fin 14))
    (c := (10 : Fin 14)) (e := (7 : Fin 14)) (k := (3 : Fin 14)) (r₁ := (8 : Fin 14)) (r₂ := (11 : Fin 14))
    (c₁ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (12 : Fin 14))) / (r₁ : ℂ))
    (c₂ := DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT (13 : Fin 14))) / (r₂ : ℂ))
    rfl rfl
    (congrArg₂ (fun u v => [u, v]) (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (8 : Fin 14)) (h' := (12 : Fin 14)) rfl rfl hg8 h8)
      (tgtGluonKEntry_K t ⟨0, L, 0, true⟩ μT (h := (11 : Fin 14)) (h' := (13 : Fin 14)) rfl rfl hg11 h11))
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one])
    (vertexLineD_current t _ pm _ (ho := (3 : Fin 14)) (f := f) rfl)
    (vertexLineD_current t _ pm _ (ho := (5 : Fin 14)) (f := f) rfl)
    (vertexLineD_slash t _ pm (ho := (7 : Fin 14)) (hg := (8 : Fin 14)) (f := f) rfl rfl (List.find?_cons_of_pos (by rfl)) rfl)
    (vertexLineD_slash t _ pm (ho := (10 : Fin 14)) (hg := (11 : Fin 14)) (f := f) rfl rfl ((List.find?_cons_of_neg (by simp)).trans (List.find?_cons_of_pos (by rfl))) rfl)
    (quarkLineD_uncut_tree t hins htr L η (ho := (7 : Fin 14)) (s := true) rfl rfl rfl h7 (d3 _))
    (quarkLineD_uncut_tree t hins htr L η (ho := (10 : Fin 14)) (s := true) rfl rfl rfl h10 (d3 _))
    (quarkLineD_cut t hins htr _ η (ho := (5 : Fin 14)) (hl := (9 : Fin 14)) rfl rfl rfl (ltCoeff_zero t _))
  refine E.trans ?_
  rw [show t.propMom (9 : Fin 14) (⟨0, L, 0, true⟩ : HardSplit (wilD f true true true)).loops = _ from h9]
  refine (hardLineFive_value rfl _ d t (qm := qm) (er _) (er _) (cvec_struck_neg _ _) (cvec_struck_neg _ _) (cvec_struck _ _) pm).trans ?_
  refine congrArg (· • _) ?_
  have hrC₁ : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
  have hrC₂ : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂
  have S3 : (wilD f true true true).side ((wilD f true true true).g.vtx (3 : Fin 14)) = true := rfl
  have S7 : (wilD f true true true).side ((wilD f true true true).g.vtx (7 : Fin 14)) = true := rfl
  have S10 : (wilD f true true true).side ((wilD f true true true).g.vtx (10 : Fin 14)) = true := rfl
  have S5 : (wilD f true true true).side ((wilD f true true true).g.vtx (5 : Fin 14)) = false := rfl
  rw [S3, S7, S10, S5]
  clear * - hrC₁ hrC₂
  simp only [Chain.sideConj_left, Chain.sideConj_right, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  generalize Model.SM.feynmanDenom _ _ η = D
  generalize Model.SM.feynmanDenom _ _ η = E
  obtain ⟨i2, i4, i6, i8⟩ := I_pow_even_values
  by_cases hD : D = 0
  · simp [hD]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  try ring_nf
  try simp only [i2, i4, i6, i8]
  try ring

/-- **[P4.h12.b.4] Hard matrix with two target K gluons** on the quark flow, for the three placements of the gluons and both flows:
`e_f² (4π · 2q̂⁻)² / (D₁ D₂)`, the two target slots contracted with `n`, times the Born matrix. -/
theorem pairHardMatD_wilChain (f : Fin nf) (anti : Bool) (c : Option Bool)
    (t : Term (repGraphW f anti (c.getD true) (c.getD false))) (L : FullLoop (repGraphW f anti (c.getD true) (c.getD false)))
    (ht : t.ins = fun _ => 1) (htr : ∀ e, t.res e = none) (hg8 : t.gnum (8 : Fin 14) = .kGluon)
    (hg11 : t.gnum (11 : Fin 14) = .kGluon) {qm r₁ r₂ g₁ g₂ g₃ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h8 : t.vertexMom (8 : Fin 14) L = ⟨r₁, 0, 0⟩) (h11 : t.vertexMom (11 : Fin 14) L = ⟨r₂, 0, 0⟩)
    (h2 : t.propMom (2 : Fin 14) L = ⟨-g₁, qm, 0⟩) (h7 : t.propMom (7 : Fin 14) L = ⟨g₁, -qm, 0⟩)
    (h6 : t.propMom (6 : Fin 14) L = ⟨-g₂, qm, 0⟩) (h10 : t.propMom (10 : Fin 14) L = ⟨g₂, -qm, 0⟩)
    (h9 : t.propMom (9 : Fin 14) L = ⟨-g₃, qm, 0⟩) (h5 : t.propMom (5 : Fin 14) L = ⟨g₃, -qm, 0⟩)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    pairHardMatD t ⟨0, L, 0, true⟩ η d pm (wilChain anti) μT =
      ((t.kin.charge f : ℂ) ^ 2 * (((4 * Real.pi : ℝ) : ℂ) * (2 * qm)) ^ 2 / struckDen c qm g₁ g₂ g₃ η *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 12)) *
          DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 13)))) •
      photonChainMat d (cvec t.kin.projectorP) (cvec ⟨0, qm, 0⟩) pm := by
  rcases c with _ | _ | _ <;> cases anti
  · exact pairHardMatD_wilLR_quark f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d pm μT
  · exact pairHardMatD_wilLR_anti f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d pm μT
  · exact pairHardMatD_wilRR_quark f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d pm μT
  · exact pairHardMatD_wilRR_anti f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d pm μT
  · exact pairHardMatD_wilLL_quark f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d pm μT
  · exact pairHardMatD_wilLL_anti f t L ht htr hg8 hg11 hr₁ hr₂ h8 h11 h2 h7 h6 h10 h9 h5 η d pm μT

end OrderTwo

end DISFact
