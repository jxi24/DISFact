import DISFact.Assembly.PartnerIdentityRegroup

/-!
# The partner identity of the counterterm handbags ([R.15a.3.p2j], B54 steps 3–4): helpers

The counterterm handbags have no nontrivial automorphism (their vertices are told apart by kind and
side, their half-edges by vertex and species), so each labelling class [R.15a.3.c9] has
`nV! · nH!` elements: with the label factor `1/(nV! nH!)` of the evaluator each class counts once.
-/

namespace DISFact

open Classical

variable {nf : ℕ}

namespace CtGraphs

section

open _root_.DISFact.GE

/-- **[R.15a.3.p2j.h18]** [GE.E24g] of the metric Born line `c γ^μ v̸ γ_μ` plus a zero `l̸_T`
term: `c (2 − d) v̸`. -/
theorem flatMatD_metric_lT {Γ : CutGraph nf} (H : HardSplit Γ) (j : ℕ) (d c : ℂ)
    (v : Fin 4 → ℂ) :
    flatMatD H d [(c, [.idx j, .vec v, .idx j]), (0, [.idx j, .lT, .idx j])] =
      (c * (2 - d)) • DiracModel4.γ v := by
  have he : Chain.elimN d 3 (c, [Chain.Atom.idx j, .vec v, .idx j]) =
      [(c * 2, [.vec v]), (c * -d, [.vec v])] := by
    simp [Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev]
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, he, ← sub_smul,
      mul_sub, ← sub_eq_add_neg, List.countP_cons]

/-- **[R.15a.3.p2j.h19]** [GE.E24g] of the momenta Born line `c P̸ v̸ P̸` plus a zero `l̸_T` term. -/
theorem flatMatD_momenta_lT {Γ : CutGraph nf} (H : HardSplit Γ) (d c : ℂ) (P v : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec P, .vec v, .vec P]), (0, [.vec P, .lT, .vec P])] =
      c • (DiracModel4.γ P * DiracModel4.γ v * DiracModel4.γ P) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]

/-- **[R.15a.3.p2j.h22] Photon matrix of the Born chain** in a photon mode [GE.E24b]: `(2 − d) v̸`
(metric) or `P̸ v̸ P̸` (momenta), `v` the cut momentum. -/
noncomputable def photonChainMat (d : ℂ) (P v : Fin 4 → ℂ) : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ
  | .metric => (2 - d) • DiracModel4.γ v
  | .momenta => DiracModel4.γ P * DiracModel4.γ v * DiracModel4.γ P

end

/-- **[P4.h8.h3]** A graph with vertices distinguished by kind and cut side, and
half-edges distinguished by both endpoints and species, has `nV! · nH!` labellings. -/
theorem card_labellings_of_rigid_incidence (Γ₀ : CutGraph nf)
    (hV : ∀ v w, Γ₀.g.kind v = Γ₀.g.kind w → Γ₀.side v = Γ₀.side w → v = w)
    (hH : ∀ a b, Γ₀.g.vtx a = Γ₀.g.vtx b →
      Γ₀.g.vtx (Γ₀.g.pair a) = Γ₀.g.vtx (Γ₀.g.pair b) → Γ₀.g.field a = Γ₀.g.field b → a = b) :
    (labellings Γ₀).card = Nat.factorial Γ₀.g.nV * Nat.factorial Γ₀.g.nH := by
  have inj : Function.Injective
      fun σ : Equiv.Perm (Fin Γ₀.g.nV) × Equiv.Perm (Fin Γ₀.g.nH) => Γ₀.relabel σ.1 σ.2 := by
    rintro ⟨σV, σH⟩ ⟨τV, τH⟩ heq
    simp only at heq
    have hv := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nV then some (Γ'.g.kind ⟨n, h⟩, Γ'.side ⟨n, h⟩) else none) heq
    have hh := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nH then some ((Γ'.g.vtx ⟨n, h⟩ : ℕ),
        (Γ'.g.vtx (Γ'.g.pair ⟨n, h⟩) : ℕ), Γ'.g.field ⟨n, h⟩) else none) heq
    have hV' : σV.symm = τV.symm := by
      ext u
      have hu : (u : ℕ) < Γ₀.g.nV := u.isLt
      have := congrFun hv u.val
      simp only [CutGraph.relabel, hu, ↓reduceDIte, Fin.eta, Option.some.injEq,
        Prod.mk.injEq] at this
      exact congrArg Fin.val (hV _ _ this.1 this.2)
    have hσV : σV = τV := by
      rw [← σV.symm_symm, hV', τV.symm_symm]
    subst hσV
    have hH' : σH.symm = τH.symm := by
      ext h
      have hu : (h : ℕ) < Γ₀.g.nH := h.isLt
      have := congrFun hh h.val
      simp only [CutGraph.relabel, hu, ↓reduceDIte, Fin.eta, Option.some.injEq,
        Prod.mk.injEq, Equiv.symm_apply_apply, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
      exact congrArg Fin.val (hH _ _ this.1 this.2.1 this.2.2)
    have hσH : σH = τH := by
      rw [← σH.symm_symm, hH', τH.symm_symm]
    rw [hσH]
  rw [labellings, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- **[R.15a.3.p2j.h1]** A graph whose vertices are told apart by (kind, side) and whose
half-edges by (vertex, species) has `nV! · nH!` labellings. -/
theorem card_labellings_of_rigid (Γ₀ : CutGraph nf)
    (hV : ∀ v w, Γ₀.g.kind v = Γ₀.g.kind w → Γ₀.side v = Γ₀.side w → v = w)
    (hH : ∀ a b, Γ₀.g.vtx a = Γ₀.g.vtx b → Γ₀.g.field a = Γ₀.g.field b → a = b) :
    (labellings Γ₀).card = Nat.factorial Γ₀.g.nV * Nat.factorial Γ₀.g.nH :=
  card_labellings_of_rigid_incidence Γ₀ hV (fun a b hv _ hf => hH a b hv hf)

/-- **[R.15a.3.p2j.h2]** Each counterterm handbag has `nV! · nH!` labellings (no nontrivial
automorphism). -/
theorem card_labellings_rep (f : Fin nf) (c : Fin 4) :
    (labellings (rep f c)).card =
      Nat.factorial (rep f c).g.nV * Nat.factorial (rep f c).g.nH := by
  apply card_labellings_of_rigid
  · match c with
    | 0 => intro v w; fin_cases v <;> fin_cases w <;> simp [rep]
    | 1 => intro v w; fin_cases v <;> fin_cases w <;> simp [rep]
    | 2 => intro v w; fin_cases v <;> fin_cases w <;> simp [rep]
    | 3 => intro v w; fin_cases v <;> fin_cases w <;> simp [rep]
  · match c with
    | 0 => intro a b; fin_cases a <;> fin_cases b <;> simp [rep]
    | 1 => intro a b; fin_cases a <;> fin_cases b <;> simp [rep]
    | 2 => intro a b; fin_cases a <;> fin_cases b <;> simp [rep]
    | 3 => intro a b; fin_cases a <;> fin_cases b <;> simp [rep]

/-- **[R.15a.3.p2j.h3]** With the label factor `1/(nV! nH!)` of the evaluator, each labelling
class of a counterterm handbag counts once. -/
theorem card_labellings_rep_mul_label (f : Fin nf) (c : Fin 4) :
    ((labellings (rep f c)).card : ℂ) *
      (1 / ((Nat.factorial (rep f c).g.nV : ℂ) * (Nat.factorial (rep f c).g.nH : ℂ))) = 1 := by
  rw [card_labellings_rep]
  push_cast
  have h1 : (Nat.factorial (rep f c).g.nV : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (Nat.factorial (rep f c).g.nH : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end CtGraphs

end DISFact
