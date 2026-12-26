import DISFact.Assembly.OrderTwoLadderFlat
import DISFact.Assembly.OrderTwoLadderFlip

/-!
# [P4.h11.c3.f] The Dirac matrix of the ladder on both sides

The rung `γ^α k̸ (γ⁺/2) k̸ γ_α` is the same flat line in the PDF ladder and in the outer piece [GE.E24z2]
of the region term `{T, x, y}` of the DIS ladder.
-/

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h11.c3.f.h8]** A quark–gluon vertex whose gluon line has the numerator `−g^{μν}`. -/
theorem vertexLineD_qqg (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) {ho hg r : Fin Γ.g.nH} {f : Fin nf}
    (c : ℂ) (hk : Γ.g.kind (Γ.g.vtx ho) = .qqg f) (hf : findField Γ (Γ.g.vtx ho) .gluon 0 = some hg)
    (hr : (r == hg || Γ.g.pair r == hg) = true) (hn : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG) :
    vertexLineD t pm [(r, (c, .label, .label))] (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      fsmul (Chain.sideConj (Γ.side (Γ.g.vtx ho)) (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx (r : ℕ)])] := by
  simp only [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, hf, List.find?_cons, hr, ite_eq_right hn,
    ite_self, List.append_nil]
  rfl

/-- **[P4.h11.c3.f.h9]** A current vertex. -/
theorem vertexLineD_current (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {ho : Fin Γ.g.nH} {f : Fin nf}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .current f) :
    vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      [(Chain.sideConj (Γ.side (Γ.g.vtx ho)) (Complex.I * (t.kin.charge f : ℂ)), [match pm with
        | .metric => .idx Γ.g.nH
        | .momenta => .vec (cvec t.kin.projectorP)])] := by
  cases pm <;> simp [vertexLineD, ctVertexLineD, hk, Model.SM.lineRule, fsmul]

/-- **[P4.h11.c3.f.d2] The two pieces `[e₀, e₁]`, `[e₂, e₃]` of a chain that form the rung:** target legs
`e₀`, `e₃`, propagators `e₁`, `e₂` with momentum `σ(X, m, v)` and regulated coefficient `c`. -/
structure RungData (t : Term Γ) (H : HardSplit Γ) (r e0 e1 e2 e3 : Fin Γ.g.nH) (s : Bool) (X m : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (σ c : ℂ) : Prop where
  ins : ∀ h, t.ins h = 1
  res : ∀ h, t.res h = none
  t0 : (Γ.g.kind (Γ.g.vtx e0) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair e0)) == .target) = true
  t1 : (Γ.g.kind (Γ.g.vtx e1) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair e1)) == .target) = false
  t2 : (Γ.g.kind (Γ.g.vtx e2) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair e2)) == .target) = false
  t3 : (Γ.g.kind (Γ.g.vtx e3) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair e3)) == .target) = true
  c1 : Canon.isCut Γ e1 = false
  c2 : Canon.isCut Γ e2 = false
  s1 : Γ.side (Γ.g.vtx e1) = !s
  s2 : Γ.side (Γ.g.vtx e2) = s
  s3 : Γ.side (Γ.g.vtx e3) = s
  v1 : ∃ f, Γ.g.kind (Γ.g.vtx e1) = .qqg f
  v3 : ∃ f, Γ.g.kind (Γ.g.vtx e3) = .qqg f
  g1 : ∃ hg, findField Γ (Γ.g.vtx e1) .gluon 0 = some hg ∧ (r == hg || Γ.g.pair r == hg) = true ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG
  g3 : ∃ hg, findField Γ (Γ.g.vtx e3) .gluon 0 = some hg ∧ (r == hg || Γ.g.pair r == hg) = true ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG
  m1 : cvec (t.propMom e1 H.loops) = σ • cvec ⟨X, m, v⟩
  m2 : cvec (t.propMom e2 H.loops) = σ • cvec ⟨X, m, v⟩
  l1 : ltCoeff t H.dir e1 = c
  l2 : ltCoeff t H.dir e2 = c
  hσ : σ = 1 ∨ σ = -1
  hc : c ^ 2 = 1

/-- **[P4.h11.c3.f.h10]** The unit of the product of flat lines. -/
theorem fone_fmul_fmul_fone {V : Type*} (x : List (Chain.FTerm V)) : fmul fone x = x ∧ fmul x fone = x := by
  constructor
  · simp [fmul, fone]
  · simp [fmul, fone]

/-- **[P4.h11.c3.f.h11]** The product of flat lines is associative. -/
theorem fmul_assoc' {V : Type*} (x y z : List (Chain.FTerm V)) : fmul (fmul x y) z = fmul x (fmul y z) := by
  simp only [fmul, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun a _ => List.flatMap_congr fun b _ => List.map_congr_left fun c _ => ?_
  simp [mul_assoc]

namespace RungData

variable {t : Term Γ} {H : HardSplit Γ} {r e0 e1 e2 e3 : Fin Γ.g.nH} {s : Bool} {X m : ℝ}
  {v : EuclideanSpace ℝ (Fin 2)} {σ c : ℂ}

/-- **[P4.h11.c3.f.h12]** Virtuality of the two propagators. -/
theorem sq (h : RungData t H r e0 e1 e2 e3 s X m v σ c) {ρ : ℝ} (hl : H.lsq = -ρ ^ 2) :
    sqD t H e1 = ((2 * X * m - ‖v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) ∧
      sqD t H e2 = ((2 * X * m - ‖v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) := by
  have hσ2 : σ * σ = 1 := by rcases h.hσ with z | z <;> rw [z] <;> norm_num
  have key : ∀ k : LC, cvec k = σ • cvec ⟨X, m, v⟩ → (LC.dot k k : ℂ) = ((2 * X * m - ‖v‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    have e : LC.dot ⟨X, m, v⟩ ⟨X, m, v⟩ = 2 * X * m - ‖v‖ ^ 2 := by
      rw [LC.dot, real_inner_self_eq_norm_sq]; ring
    have hg : ∀ w : Fin 4 → ℂ, DiracModel4.g (σ • w) (σ • w) = σ * σ * DiracModel4.g w w := by
      intro w; simp [DiracModel4.g]; ring
    rw [← g_cvec, hk, hg, hσ2, one_mul, g_cvec, e]
  constructor
  · rw [sqD, key _ h.m1, h.l1, h.hc, hl]; push_cast; ring
  · rw [sqD, key _ h.m2, h.l2, h.hc, hl]; push_cast; ring

/-- **[P4.h11.c3.f.h13]** The rung as a product of flat lines. -/
theorem line (h : RungData t H r e0 e1 e2 e3 s X m v σ c) (η : ℝ) (pm : PhotonMode) {ρ : ℝ}
    (hl : H.lsq = -ρ ^ 2) {S : ℂ} (hS : S = ((2 * X * m - ‖v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ)) :
    let ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) := [(r, (-1, .label, .label))]
    fmul (quarkLineD t H η e3) (fmul (vertexLineD t pm ch (Γ.g.vtx e3) ++ ctVertexLineD t H pm e3)
      (fmul (quarkLineD t H η e2) (fmul gPlusLine (fmul (quarkLineD t H η e1)
        (fmul (vertexLineD t pm ch (Γ.g.vtx e1) ++ ctVertexLineD t H pm e1) (quarkLineD t H η e0)))))) =
    fmul (fsmul (Chain.sideConj s (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx (r : ℕ)])])
      (fmul (fsmul (Chain.sideConj s Complex.I / Model.SM.feynmanDenom s S η)
          [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
        (fmul gPlusLine
          (fmul (fsmul (Chain.sideConj (!s) Complex.I / Model.SM.feynmanDenom (!s) S η)
              [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
            (fsmul (Chain.sideConj (!s) (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx (r : ℕ)])])))) := by
  intro ch
  obtain ⟨f1, k1⟩ := h.v1
  obtain ⟨f3, k3⟩ := h.v3
  obtain ⟨a1, b1, c1, d1⟩ := h.g1
  obtain ⟨a3, b3, c3, d3⟩ := h.g3
  obtain ⟨q1, q2⟩ := h.sq hl
  rw [vertexLineD_qqg t H pm _ k1 b1 c1 d1, vertexLineD_qqg t H pm _ k3 b3 c3 d3,
    quarkLineD_target t h.ins H η h.t0, quarkLineD_target t h.ins H η h.t3,
    quarkLineD_uncut t h.ins h.res H η h.t1 h.c1, quarkLineD_uncut t h.ins h.res H η h.t2 h.c2,
    (fone_fmul_fmul_fone _).1, (fone_fmul_fmul_fone _).2, h.s1, h.s2, h.s3, q1, q2, ← hS]
  simp only [momLine, h.m1, h.m2, h.l1, h.l2]

end RungData

/-! ### The PDF ladder -/

variable {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c3.f.h14]** The one gluon choice of a chain with a cut gluon line of the base numerator. -/
theorem gluon_choice {t : Term Γ} {H : HardSplit Γ} {η : ℝ} {r : Fin Γ.g.nH}
    (hg : gluonTermsD t H η r = [(-1, .label, .label)]) :
    ((([r] : List (Fin Γ.g.nH)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections) =
      [[(r, (-1, .label, .label))]] := by
  simp only [List.map_cons, List.map_nil, hg]
  rfl

/-- **[P4.h11.c3.f.h15] The Dirac matrix of the PDF ladder.** -/
theorem pdfMatD_ladder (t : Term (pdfLit f anti)) (H : HardSplit (pdfLit f anti)) (hx : H.extra = true)
    (hg : ∀ η, gluonTermsD t H η (8 : Fin 12) = [(-1, .label, .label)])
    {X m : ℝ} {v : EuclideanSpace ℝ (Fin 2)} {σ c : ℂ}
    (h : RungData t H (8 : Fin 12) (pdfEnds anti).1.1 (pdfEnds anti).1.2 (pdfEnds anti).2.1
      (pdfEnds anti).2.2 anti X m v σ c) {ρ : ℝ} (hl : H.lsq = -ρ ^ 2) (η : ℝ) {d : ℂ} (hd : d ≠ 4) {S : ℂ}
    (hS : S = ((2 * X * m - ‖v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ)) :
    pdfMatD t H η d [(pdfEnds anti).1.1, (pdfEnds anti).1.2] [(pdfEnds anti).2.1, (pdfEnds anti).2.2] 1 =
      (-1 * (8 * Real.pi ^ 2 * (2 - d)) * ((S + Complex.I * η) * (S - Complex.I * η))⁻¹) • ladNum X v ρ := by
  have hG : gluonReps (Γ := pdfLit f anti) = [(8 : Fin 12)] :=
    (gluonReps_eq_inner (pdfLit_oneGluonLine f anti).tgt).trans (pdfLit_oneGluonLine f anti).inner
  have hE : ((List.finRange (pdfLit f anti).g.nV).filter fun v => (pdfLit f anti).g.kind v == .eikonalG) = [] := by
    cases anti <;> rfl
  unfold pdfMatD
  rw [hG, gluon_choice (hg η), List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine Eq.trans (congrArg (flatMatD H d) ?_) (flatMatD_rungLine H hx hd (-1) 8 X m v ρ η hl anti h.hσ h.hc)
  unfold pdfLineD
  rw [hE]
  have hj : pdfJunction 1 = gPlusLine := rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hj, chainElemsD,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.foldr_cons, List.foldr_nil, (fone_fmul_fmul_fone _).2]
  exact congrArg (fsmul (-1)) (h.line η .metric hl hS)

/-! ### The DIS ladder -/

/-- **[P4.h11.c3.f.h16]** The hard piece: photon vertices around the cut quark line. -/
theorem flatMatD_hard (H : HardSplit Γ) (d : ℂ) (e : ℝ) (P p : Fin 4 → ℂ) (s : Bool) (j : ℕ) (pm : PhotonMode) :
    flatMatD H d (fmul [(Chain.sideConj s (Complex.I * (e : ℂ)), [match pm with
        | .metric => .idx j | .momenta => .vec P])] (fmul [(1, [.vec p]), (0, [.lT])]
          [(Chain.sideConj (!s) (Complex.I * (e : ℂ)), [match pm with
            | .metric => .idx j | .momenta => .vec P])])) = (e : ℂ) ^ 2 • photonChainMat d P p pm := by
  have hc : Chain.sideConj s (Complex.I * (e : ℂ)) * Chain.sideConj (!s) (Complex.I * (e : ℂ)) = (e : ℂ) ^ 2 := by
    have s1 : star (Complex.I * (e : ℂ)) = -(Complex.I * (e : ℂ)) := by
      change (starRingEnd ℂ) _ = _
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    cases s <;> simp only [Chain.sideConj, ite_true, Bool.false_eq_true, ite_false, Bool.not_false,
      Bool.not_true, s1] <;> linear_combination (-(e : ℂ) ^ 2) * Complex.I_sq
  cases pm
  · have := flatMatD_metric_lT H j d ((e : ℂ) ^ 2) p
    simp only [fmul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, one_mul, zero_mul, mul_zero, hc, this, photonChainMat, smul_smul]
  · have := flatMatD_momenta_lT H d ((e : ℂ) ^ 2) P p
    simp only [fmul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, one_mul, zero_mul, mul_zero, hc, this, photonChainMat]

/-- **[P4.h11.c3.f.d3]** The struck line's half-edge on the chain. -/
def ladderCut (anti : Bool) : Fin 12 := cond anti 5 2

/-- **[P4.h11.c3.f.h17]** The cut positions of the projection of the region term. -/
theorem ladder_pairCuts_eq (f : Fin nf) (anti : Bool) :
    pairCuts (Γ := ladderRep f anti) (ladderChain anti) [.quark (6 : Fin 12) (10 : Fin 12)] = some [(1, 3)] := by
  change pairCuts (Γ := ladderLit f anti) (ladderChain anti) [.quark 6 10] = _
  cases anti <;> simp (config := {decide := true}) [ladderChain, pairCuts, pairPos, pairFlow,
    pairPosAt, pairNested, repField, FieldKind.dual]

/-- **[P4.h11.c3.f.h17a]** The pieces [GE.E24z2] of a chain of five lines cut at the positions `(1, 3)`. -/
theorem pairPieceLines_five (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (h0 h1 h2 h3 h4 : Fin Γ.g.nH) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    let V := fun ho => vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho
    let L := quarkLineD t H η
    pairPieceLines t H η pm [h0, h1, h2, h3, h4] [(1, 3)] ch =
      [fmul (V h3) (fmul (L h2) (V h2)),
        fmul (L h4) (fmul (V h4) (fmul (L h3) (fmul gPlusLine (fmul (L h1) (fmul (V h1) (L h0))))))] := by
  intro V L
  simp [pairPieceLines, chainElemsD, elemSlice, (fone_fmul_fmul_fone _).2, fmul_assoc', V, L]

/-- **[P4.h11.c3.f.h18] The two pieces of the chain of the region term** [GE.E24z2]: the hard piece and
the rung of the PDF ladder. -/
theorem ladder_pieces (t : Term (ladderRep f anti)) (H : HardSplit (ladderRep f anti))
    (hg : ∀ h, t.ins h = 1) (hr : ∀ h, t.res h = none) (pm : PhotonMode)
    {X m : ℝ} {v : EuclideanSpace ℝ (Fin 2)} {σ c : ℂ}
    (h : RungData t H (8 : Fin 12) (pdfEnds anti).1.1 (pdfEnds anti).1.2 (pdfEnds anti).2.1
      (pdfEnds anti).2.2 anti X m v σ c) {ρ : ℝ} (hl : H.lsq = -ρ ^ 2) (η : ℝ) {S : ℂ}
    (hS : S = ((2 * X * m - ‖v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ)) (h0 : ltCoeff t H.dir (2 : Fin 12) = 0) :
    pairPieceLines t H η pm (ladderChain anti) [(1, 3)] [((8 : Fin 12), (-1, .label, .label))] =
      [fmul [(Chain.sideConj anti (Complex.I * (t.kin.charge f : ℂ)), [match pm with
          | .metric => .idx 12 | .momenta => .vec (cvec t.kin.projectorP)])]
        (fmul [(1, [.vec (cvec (t.propMom (2 : Fin 12) H.loops))]), (0, [.lT])]
          [(Chain.sideConj (!anti) (Complex.I * (t.kin.charge f : ℂ)), [match pm with
            | .metric => .idx 12 | .momenta => .vec (cvec t.kin.projectorP)])]),
      fmul (fsmul (Chain.sideConj anti (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx 8])])
        (fmul (fsmul (Chain.sideConj anti Complex.I / Model.SM.feynmanDenom anti S η)
            [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
          (fmul gPlusLine
            (fmul (fsmul (Chain.sideConj (!anti) Complex.I / Model.SM.feynmanDenom (!anti) S η)
                [(1, [.vec (σ • cvec ⟨X, m, v⟩)]), (c, [.lT])])
              (fsmul (Chain.sideConj (!anti) (Complex.I * (4 * Real.pi : ℝ))) [(1, [.idx 8])]))))] := by
  have hrung := h.line η pm hl hS
  dsimp only at hrung
  have hcut : quarkLineD t H η (ladderCut anti) =
      [(1, [.vec (cvec (t.propMom (2 : Fin 12) H.loops))]), (0, [.lT])] := by
    refine quarkLineD_cut t hg hr H η ?_ ?_ ?_ h0 <;> cases anti <;> rfl
  have hv1 := vertexLineD_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := ladderCut anti) (f := f)
    (by cases anti <;> rfl)
  have hv2 := vertexLineD_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (pdfEnds anti).2.1)
    (f := f) (by cases anti <;> rfl)
  have s1 : (ladderRep f anti).side ((ladderRep f anti).g.vtx (ladderCut anti)) = !anti := by
    cases anti <;> rfl
  rw [s1] at hv1
  rw [h.s2] at hv2
  have hch : ladderChain anti = [(pdfEnds anti).1.1, (pdfEnds anti).1.2, ladderCut anti, (pdfEnds anti).2.1,
      (pdfEnds anti).2.2] := by cases anti <;> rfl
  rw [hch]
  refine (pairPieceLines_five t H η pm _ _ _ _ _ _).trans ?_
  dsimp only
  rw [hcut]
  exact congrArg₂ (fun x y => [x, y]) (congrArg₂ fmul hv2 (congrArg (fmul _) hv1)) hrung

end OrderTwo

end DISFact
