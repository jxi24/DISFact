import DISFact.Graphs.GraphExpr
import DISFact.Graphs.GluonPDFColor

/-!
# [G.38] Single gluon PDF endpoint and adjoint Wilson path

Unused rules for N1 of #288 (B144, E1 A). Each operator contributes one
gluon half-edge. Its eikonal colour indices are internal to the path.
No fundamental eikonal label enters the colour sum below.
-/

namespace DISFact.GE

open scoped RealInnerProductSpace

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E23a]** Transverse part of an absorbed momentum, with signed
coefficient of the regulated vector. -/
noncomputable def gluonOpTransverse (q : LC) (c : ℂ) : GEnd :=
  .lin [(1, [Chain.Atom.vec (cvec ⟨0, 0, q.perp⟩)]), (c, [Chain.Atom.lT])]

/-- **[GE.E23a]** Euclidean transverse product in the orthogonal split.
The absorbed coefficients are −cL and +cR, and lsq is Minkowskian. -/
noncomputable def gluonOpDot (q q' : LC) (cL cR : ℂ) (lsq : ℝ) : ℂ :=
  (⟪q.perp, q'.perp⟫ : ℝ) + cL * cR * lsq

/-- **[GE.E23a]** The six terms of the operator pair, including the two
conjugate derivative phases and 1/K. Each linear end contracts with the
opposite operator momentum in the mixed terms. -/
noncomputable def gluonOpExpansion (K : ℂ) (qT qT' : GEnd) (qq : ℂ) :
    List (ℂ × GEnd × GEnd) :=
  let n : GEnd := .lin [(1, [Chain.Atom.vec (cvec wilsonDir)])]
  let nb : GEnd := .lin [(1, [Chain.Atom.vec (cvec ⟨1, 0, 0⟩)])]
  [(-K, .label, .label), (K, n, nb), (K, nb, n),
   (1, qT', n), (1, n, qT), (qq / K, n, n)]

/-- **[GE.E23a]** Operator gluon half-edges hL and hR in left/right order.
K is the measured ξP⁺, common to both operators. The six-term contraction
applies to the orthogonal split or vanishing regulated coefficients. -/
noncomputable def gluonOpTerms (t : Term Γ) (H : HardSplit Γ) (K : ℝ)
    (hL hR : Fin Γ.g.nH) : List (ℂ × GEnd × GEnd) :=
  let q := lcNeg (t.propMom hL H.loops)
  let q' := t.propMom hR H.loops
  let cL := ltCoeff t H.dir hL
  let cR := ltCoeff t H.dir hR
  gluonOpExpansion K (gluonOpTransverse q (-cL)) (gluonOpTransverse q' cR)
    (gluonOpDot q q' cL cR H.lsq)

/-- **[GE.E23a]** One metric link and five linear pairs at every order. -/
theorem gluonOpTerms_length (t : Term Γ) (H : HardSplit Γ) (K : ℝ)
    (hL hR : Fin Γ.g.nH) : (gluonOpTerms t H K hL hR).length = 6 := rfl

/-- **[G.38]** Test the actual six-term sum against two external vectors.
AB, Aq' and qB are Euclidean transverse products, ap and bp the two plus
components. The minus signs on the mixed terms come from the metric. -/
theorem gluonOpExpansion_contract (K : ℂ) (hK : K ≠ 0) (qT qT' : GEnd)
    (qq ap am bp bm AB Aq' qB : ℂ) (pair : GEnd → GEnd → ℂ)
    (metric : pair .label .label = ap * bm + am * bp - AB)
    (n nb : GEnd)
    (hn : n = .lin [(1, [Chain.Atom.vec (cvec wilsonDir)])])
    (hb : nb = .lin [(1, [Chain.Atom.vec (cvec ⟨1, 0, 0⟩)])])
    (pn : pair n nb = ap * bm) (pb : pair nb n = am * bp)
    (pl : pair qT' n = -Aq' * bp) (pr : pair n qT = -ap * qB)
    (pp : pair n n = ap * bp) :
    ((gluonOpExpansion K qT qT' qq).map fun x => x.1 * pair x.2.1 x.2.2).sum =
      (K ^ 2 * AB - K * Aq' * bp - K * ap * qB + qq * ap * bp) / K := by
  subst n
  subst nb
  simp only [gluonOpExpansion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    metric, pn, pb, pl, pr, pp]
  field_simp
  ring

/-- **[GE.E25]** Product of adjoint generators, in order from the operator
to the cut. The first colour in the list acts first on the column index. -/
noncomputable def adjointPath : List Model.SM.Adj → Model.SM.Adj → Model.SM.Adj → ℂ
  | [], b, a => if b = a then 1 else 0
  | g :: gs, b, a => ∑ c, adjointPath gs b c * GluonPDF.adjointGenerator g c a

/-- **[GE.E25]** The outgoing colour is the row of a single generator. -/
theorem adjointPath_one (g b a : Model.SM.Adj) :
    adjointPath [g] b a = GluonPDF.adjointGenerator g b a := by
  simp [adjointPath, ite_mul]

/-- **[GE.E25]** Emission next to the cut multiplies from the left. -/
theorem adjointPath_two (g h b a : Model.SM.Adj) :
    adjointPath [g, h] b a =
      ∑ c, GluonPDF.adjointGenerator h b c * GluonPDF.adjointGenerator g c a := by
  rw [adjointPath]
  exact Finset.sum_congr rfl fun c _ => congrArg (· * GluonPDF.adjointGenerator g c a)
    (adjointPath_one h b c)

/-- **[GE.E25]** The common colour at the cut is summed once. -/
noncomputable def adjointCut (L R : List Model.SM.Adj) (a b : Model.SM.Adj) : ℂ :=
  ∑ c, adjointPath L c a * star (adjointPath R c b)

/-- **[GE.E25]** Without emissions the cut carries the adjoint identity. -/
theorem adjointCut_nil (a b : Model.SM.Adj) :
    adjointCut [] [] a b = if a = b then 1 else 0 := by
  by_cases eq : a = b
  · subst b
    simp [adjointCut, adjointPath]
  · simp [adjointCut, adjointPath, eq, Ne.symm eq]

/-- **[G.21b]** One outward step [GE.E9c] records the colour of the
emitted gluon at the reached vertex. The caller checks for the cut. -/
def wilsonAdvance (σ : Assign Γ) (e : Fin Γ.g.nH) :
    Option (Model.SM.Adj × Fin Γ.g.nH) :=
  if Γ.g.field e = .eikonal then
    match eikNext (Γ := Γ) e, findField Γ (Γ.g.vtx (Γ.g.pair e)) .gluon 0 with
    | some e', some g => some (adjOf (Γ.g.field g) (σ g).2, e')
    | _, _ => none
  else none

/-- **[G.21b]** Bounded walk as in [GE.E9d], returning failure for a
broken path or an exhausted budget before the cut. -/
def wilsonWalk (σ : Assign Γ) : ℕ → Fin Γ.g.nH → Option (List Model.SM.Adj)
  | 0, _ => none
  | m + 1, e =>
    if Canon.isCut Γ e then some [] else
      match wilsonAdvance σ e with
      | some (g, e') => (wilsonWalk σ m e').map (g :: ·)
      | none => none

/-- **[GE.E25]** Path colours from the operator containing gluon slot h.
The bound counts half-edges including the final cut segment. -/
def wilsonPathColors (σ : Assign Γ) (h : Fin Γ.g.nH) : Option (List Model.SM.Adj) :=
  match findField Γ (Γ.g.vtx h) .eikonal 0 with
  | some e => wilsonWalk σ Γ.g.nH e
  | none => none

/-- **[GE.E25]** Adjoint line joining the left and right operator gluons.
The ordinary colour factors on non-eikonal lines are supplied separately. -/
noncomputable def wilsonColor (σ : Assign Γ) (hL hR : Fin Γ.g.nH) : ℂ :=
  match wilsonPathColors σ hL, wilsonPathColors σ hR with
  | some L, some R => adjointCut L R (adjOf (Γ.g.field hL) (σ hL).2)
      (adjOf (Γ.g.field hR) (σ hR).2)
  | _, _ => 0

/-- **[GE.E25]** The zero-emission colour identity on any graph. -/
theorem wilsonColor_of_nil (σ : Assign Γ) (hL hR : Fin Γ.g.nH)
    (hl : wilsonPathColors σ hL = some []) (hr : wilsonPathColors σ hR = some []) :
    wilsonColor σ hL hR =
      if adjOf (Γ.g.field hL) (σ hL).2 = adjOf (Γ.g.field hR) (σ hR).2 then 1 else 0 := by
  simp only [wilsonColor, hl, hr, adjointCut_nil]

/-- **[GE.E25]** At tree level [GE.27] both walks encounter the cut immediately. -/
theorem wilsonColor_pdfTree (σ : Assign (pdfTree (.gluon : Parton nf))) :
    wilsonColor σ 2 4 =
      if adjOf (.gluon : FieldKind nf) (σ 2).2 = adjOf (.gluon : FieldKind nf) (σ 4).2 then 1 else 0 :=
  wilsonColor_of_nil σ 2 4 rfl rfl

/-- **[G.21b]** A half-edge map preserving cuts and the coloured step
preserves the ordered emission word, including failures at finite fuel. -/
theorem wilsonWalk_transport {Δ : CutGraph nf} (σ : Assign Γ) (τ : Assign Δ)
    (φ : Fin Γ.g.nH → Fin Δ.g.nH)
    (cut : ∀ e, Canon.isCut Δ (φ e) = Canon.isCut Γ e)
    (step : ∀ e, wilsonAdvance τ (φ e) =
      (wilsonAdvance σ e).map fun p => (p.1, φ p.2))
    (m : ℕ) (e : Fin Γ.g.nH) :
    wilsonWalk τ m (φ e) = wilsonWalk σ m e := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    cases hx : wilsonAdvance σ e with
    | none => simp [wilsonWalk, cut, step, hx]
    | some x =>
      obtain ⟨g, k⟩ := x
      simp [wilsonWalk, cut, step, hx, ih]

/-- **[GE.E25]** Relabelling the operator slot and its outward Wilson walk
preserves the path colours. The hypotheses are local slot and step tests. -/
theorem wilsonPathColors_transport {Δ : CutGraph nf} (σ : Assign Γ) (τ : Assign Δ)
    (φ : Fin Γ.g.nH ≃ Fin Δ.g.nH)
    (cut : ∀ e, Canon.isCut Δ (φ e) = Canon.isCut Γ e)
    (step : ∀ e, wilsonAdvance τ (φ e) =
      (wilsonAdvance σ e).map fun p => (p.1, φ p.2))
    (h : Fin Γ.g.nH)
    (root : findField Δ (Δ.g.vtx (φ h)) .eikonal 0 =
      (findField Γ (Γ.g.vtx h) .eikonal 0).map φ) :
    wilsonPathColors τ (φ h) = wilsonPathColors σ h := by
  have size : Δ.g.nH = Γ.g.nH := by simpa using Fintype.card_congr φ.symm
  unfold wilsonPathColors
  cases hx : findField Γ (Γ.g.vtx h) .eikonal 0 with
  | none => simp [root, hx]
  | some e =>
    simp only [root, hx, Option.map_some]
    exact (congrArg (fun m => wilsonWalk τ m (φ e)) size).trans
      (wilsonWalk_transport σ τ φ cut step Γ.g.nH e)

end DISFact.GE
