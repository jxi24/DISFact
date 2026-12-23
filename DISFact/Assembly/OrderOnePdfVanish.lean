import DISFact.Assembly.OrderOnePdfClassify
import DISFact.Graphs.RelabelValue

/-! # Vanishing order-one PDF graphs: structure and scaleless loops

The dim-reg value [GE.15] of a PDF graph for an arbitrary functional `D` [H1.d2] (no axioms on
`D`, so `D.integral 0` need not be `0`) vanishes if the pre-integrand [GE.E26a] is `0` and its
hard loop, if any, has at most one light-front breakpoint [GE.E29b] (a scaleless tadpole). Here:
this criterion, and the leg structure of an order-one PDF graph. Used in
[P4.h8.s2.z5]–[P4.h8.s2.z8]. -/

namespace DISFact

open Filter Set Topology MeasureTheory
open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-! ### The vanishing criterion -/

/-- **[P4.h8.s2.z22]** Plus momentum of a line of an unmodified term without external momentum. -/
theorem propMom_base_plus {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (e : Fin Γ.g.nH) (hq : R.qCoeff e = 0) (L : FullLoop Γ) :
    ((Term.base k R).propMom e L).plus = ∑ i, (R.loopCoeff e i : ℝ) * (L i).plus := by
  simp [Term.propMom, Term.base, MomSub.id_apply, lineMomentum, lcAdd, zlin, lcZsmul, hq]

/-- **[P4.h8.s2.z22]** If only one line of an unmodified term carries the loop `j`, that loop has
at most one light-front breakpoint [GE.E29b]. -/
theorem breakpoints_length_le_one {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (hq : ∀ e, R.qCoeff e = 0) (j : Fin Γ.g.loops) (a : Fin Γ.g.nH)
    (h : ∀ e, R.loopCoeff e j ≠ 0 → e = a ∨ e = Γ.g.pair a) (ℓ : LoopMomenta Γ) :
    (breakpoints (Term.base k R) j ℓ).length ≤ 1 := by
  classical
  have hpc : ∀ e, plusCoeff (Term.base k R) j e = R.loopCoeff e j := by
    intro e
    unfold plusCoeff
    simp only [propMom_base_plus k R e (hq e)]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hneg : ∀ i, R.loopCoeff (Γ.g.pair a) i = -R.loopCoeff a i := fun i =>
    congrFun (R.pair_loop a) i
  have hft : ∀ e L, ((Term.base k R).factorTerm.propMom e L).plus =
      ∑ i, (R.loopCoeff e i : ℝ) * (L i).plus := fun e L => propMom_base_plus _ R e (hq e) L
  unfold breakpoints
  rw [List.length_insertionSort]
  simp only [hpc, hft]
  set L0 : FullLoop Γ := fun i => if i = j then ⟨0, 0, 0⟩ else ⟨(ℓ i).1, 0, (ℓ i).2⟩
  refine le_trans ((List.nodup_dedup _).subperm (l₂ :=
    [-(∑ i, (R.loopCoeff a i : ℝ) * (L0 i).plus) / (R.loopCoeff a j : ℝ)]) ?_).length_le
    (by simp)
  intro r hr
  rw [List.mem_dedup, List.mem_map] at hr
  obtain ⟨e, he, rfl⟩ := hr
  simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq,
    Int.cast_eq_zero] at he
  rw [List.mem_singleton]
  rcases h e he with rfl | rfl
  · rfl
  · simp only [hneg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_neg, div_neg]
    rw [neg_div]

/-- **[P4.h8.s2.z23]** Criterion for a vanishing dim-reg value [GE.15] with an arbitrary
functional `D`, for a PDF term: the pre-integrand is `0`, and a hard loop is not the eikonal-cut loop
and has at most one breakpoint. Old → new (B102, project lead 2026-12-22): hypotheses `hhp`, `hpin` added,
since [GE.E29n] integrates `hardPlus` terms and pinned loops without breakpoints. -/
theorem termEvalD_eq_zero_of_breakpoints {Γ : CutGraph nf} (D : DimReg) (t : Term Γ)
    (hct : t.pdfCt = none) (hpdf : t.kin.pdf.isSome = true) (hhp : t.hardPlus = none)
    (hpin : ∀ j c, hardShape t.route = .one j c → eikCoord t.route j = false)
    (h0 : ∀ H η d, preIntegrandD t H η d = 0)
    (hb : ∀ j c, hardShape t.route = .one j c → ∀ ℓ, (breakpoints t j ℓ).length ≤ 1) (ε : ℂ) :
    termEvalD D t ε = 0 := by
  rw [termEvalD_of_pdfCt_none _ _ hct]
  have hA : ∀ ℓ η, termEvalDAt t false 0 0 ℓ η ε = 0 := by
    intro ℓ η; simp [termEvalDAt, h0]
  have hl : limUnder (𝓝[>] (0 : ℝ)) (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  unfold termEvalDBare
  split_ifs
  · simp [struckValueD, hpdf]
  · cases hs : hardShape t.route with
    | tree => simp [hA, hl]
    | other => simp
    | one j c =>
      have hv : ∀ b η ε, hardValueOne D t j c b η ε = 0 := by
        intro b η ε
        have hp : pinPlus t j = none := by
          unfold pinPlus
          split
          · simp [hpin j c hs]
          · rfl
        rw [hardValueOne_of_none D t j c b η ε hp hhp]
        have hlen := hb j c hs (withHard j b 0 0)
        unfold hardValue
        dsimp only
        generalize breakpoints t j (withHard j b 0 0) = l at hlen ⊢
        match l, hlen with
        | [], _ => rfl
        | [_], _ => rfl
        | _ :: _ :: _, h => simp at h
      simp [hv, DR.limCont_zero]

/-- **[P4.h8.s2.z24]** The regulated direction of a hard loop [GE.E27g] has a nonzero entry on it and
avoids the target; the loop is the eikonal-cut loop only if a target leg carries a loop momentum.
Old → new (B102, project lead 2026-12-22): "is not the eikonal-cut loop" → the last clause. -/
theorem hardShape_one_spec {Γ : CutGraph nf} {R : MomentumRouting Γ} {j : Fin Γ.g.loops}
    {c : Fin Γ.g.loops → ℤ} (h : hardShape R = .one j c) :
    annihTarget R c = true ∧ c j ≠ 0 ∧
      (eikCoord R j = false ∨ ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ R.loopCoeff h ≠ 0) := by
  unfold hardShape at h
  split at h
  · next c' hc' =>
    split at h
    · next j' hj' =>
      cases h
      have hm : c ∈ hardDirs R := by rw [hc']; simp
      refine ⟨(List.mem_filter.1 hm).2, ?_⟩
      rcases Option.or_eq_some_iff.1 hj' with hf | ⟨-, hf⟩
      · have hf := List.find?_some hf
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
        have ht := hf.2
        unfold tgtCarriesLoop at ht
        obtain ⟨h, -, hh⟩ := List.any_eq_true.1 ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hh
        obtain ⟨i, -, hi⟩ := List.any_eq_true.1 hh.2
        refine ⟨hf.1.1, .inr ⟨h, hh.1, fun h0 => ?_⟩⟩
        rw [h0] at hi
        simp at hi
      · have hf := List.find?_some hf
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hf
        exact ⟨hf.1, .inl hf.2⟩
    · cases h
  · split_ifs at h
  · cases h

/-- **[P4.h8.s2.z24a]** A loop that runs through a single line is not the eikonal-cut loop: momentum
conservation at an end of its coordinate line needs a second line there (B102). -/
theorem eikCoord_eq_false_of_single_line {Γ : CutGraph nf} {R : MomentumRouting Γ}
    {j : Fin Γ.g.loops} (a : Fin Γ.g.nH)
    (h : ∀ e, R.loopCoeff e j ≠ 0 → e = a ∨ e = Γ.g.pair a) : eikCoord R j = false := by
  classical
  rw [Bool.eq_false_iff]
  intro he
  have hcut : Canon.isCut Γ (R.coord j) = true := by
    unfold eikCoord at he
    exact ((Bool.and_eq_true _ _).mp he).1
  have hside : Γ.side (Γ.g.vtx (R.coord j)) ≠ Γ.side (Γ.g.vtx (Γ.g.pair (R.coord j))) := by
    unfold Canon.isCut at hcut
    simpa using ((Bool.and_eq_true _ _).mp hcut).2
  have h1 : R.loopCoeff (R.coord j) j = 1 := by rw [R.coord_loop]; simp
  have hcons := congrFun (R.cons_loop (Γ.g.vtx (R.coord j))) j
  rw [Finset.sum_apply, Finset.sum_eq_single (R.coord j)] at hcons
  · rw [h1] at hcons; simp at hcons
  · intro e hev hne
    by_contra h0
    have hv : Γ.g.vtx e = Γ.g.vtx (R.coord j) := by simpa [FGraph.halfEdgesAt] using hev
    have hpe : e = Γ.g.pair (R.coord j) := by
      rcases h e h0 with e1 | e1 <;> rcases h (R.coord j) (by rw [h1]; exact one_ne_zero) with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · rw [e2, Γ.g.pair_invol, e1]
      · rw [e1, e2]
      · exact absurd (e1.trans e2.symm) hne
    exact hside (by rw [← hpe, hv])
  · intro hn
    exact absurd (by simp [FGraph.halfEdgesAt]) hn

/-- **[P4.h8.s2.z25]** If every line except that of `a` carries, up to orientation, the momentum
of a target leg, then a hard loop runs through the line of `a` only. -/
theorem loopCoeff_of_target_like {Γ : CutGraph nf} {R : MomentumRouting Γ} (a : Fin Γ.g.nH)
    (hT : ∀ e, e = a ∨ e = Γ.g.pair a ∨ ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      (R.loopCoeff e = R.loopCoeff h ∨ R.loopCoeff e = -R.loopCoeff h))
    {j : Fin Γ.g.loops} {c : Fin Γ.g.loops → ℤ} (hs : hardShape R = .one j c)
    (e : Fin Γ.g.nH) (he : R.loopCoeff e j ≠ 0) : e = a ∨ e = Γ.g.pair a := by
  classical
  obtain ⟨hc, hcj, -⟩ := hardShape_one_spec hs
  have hann : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → ∑ k, R.loopCoeff h k * c k = 0 := by
    intro h hh
    have := List.all_eq_true.1 hc h (List.mem_finRange h)
    simpa [hh] using this
  have hlike : ∀ e, (∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      (R.loopCoeff e = R.loopCoeff h ∨ R.loopCoeff e = -R.loopCoeff h)) →
      ∑ k, R.loopCoeff e k * c k = 0 := by
    rintro e ⟨h, hh, h' | h'⟩
    · rw [h']; exact hann h hh
    · simp only [h', Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hann h hh, neg_zero]
  have hcoord : ∀ i, ∑ k, R.loopCoeff (R.coord i) k * c k = c i := by
    intro i
    rw [R.coord_loop, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hco : ∀ i, c i ≠ 0 → R.coord i = a ∨ R.coord i = Γ.g.pair a := by
    intro i hi
    rcases hT (R.coord i) with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ((hcoord i).symm.trans (hlike _ h)) hi
  have hrow : ∀ i, c i ≠ 0 → R.loopCoeff a = Pi.single i 1 ∨ R.loopCoeff a = -Pi.single i 1 := by
    intro i hi
    rcases hco i hi with h | h
    · left; rw [← h, R.coord_loop]
    · right
      have h1 := R.coord_loop i
      rw [h, R.pair_loop] at h1
      rw [← h1, neg_neg]
  have hother : ∀ i, i ≠ j → c i = 0 := by
    intro i hij
    by_contra hi
    have hz : R.loopCoeff a j ≠ 0 := by
      rcases hrow j hcj with h | h <;> rw [h] <;> simp
    apply hz
    rcases hrow i hi with h | h <;> rw [h] <;> simp [Ne.symm hij]
  rcases hT e with h | h | h
  · exact .inl h
  · exact .inr h
  · exfalso
    have h0 := hlike e h
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hother i hi, mul_zero]) (by simp)] at h0
    exact (mul_ne_zero he hcj) h0

/-- **[P4.h8.s2.z26]** A PDF graph has a cut Wilson half-edge on the left of the cut. -/
theorem exists_cutWilson_left {Γ : CutGraph nf} {a : Parton nf} (hP : Γ.IsPDF a) :
    ∃ h, Canon.cutWilson Γ h = true ∧ Γ.side (Γ.g.vtx h) = true := by
  obtain ⟨p, -, -, kp, -⟩ := hP.ops
  obtain ⟨-, e, -, -, -, he, -⟩ := pdf_op_legs hP kp
  obtain ⟨-, -, stop, -, -, -, -, -, hs⟩ := hP.wilson_paths e he
  have hw := (Canon.cutWilson_iff Γ stop).2 hs
  by_cases h : Γ.side (Γ.g.vtx stop) = true
  · exact ⟨stop, hw, h⟩
  · refine ⟨Γ.g.pair stop, by rwa [Canon.cutWilson_pair Γ hP.wf], ?_⟩
    have := hs.1.2.2
    cases h1 : Γ.side (Γ.g.vtx stop) <;> cases h2 : Γ.side (Γ.g.vtx (Γ.g.pair stop)) <;>
      simp_all

/-- **[P4.h8.s2.z27]** A PDF graph has value `0` if its pre-integrand [GE.E26a] vanishes and every
hard loop of its routing runs through a single line. -/
theorem pdfGraphValue_eq_zero_of_single_line {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {a : Parton th.nf} {Γ : CutGraph th.nf}
    (hP : Γ.IsPDF a) (h0 : ∀ (t : Term Γ) H η d, pdfPreIntegrandD t H η d = 0)
    (hb : ∀ R : MomentumRouting Γ, (∃ i h, R.coord i = h ∧ Canon.cutWilson Γ h = true) →
      ∀ j c, hardShape R = .one j c →
        ∃ b, ∀ e, R.loopCoeff e j ≠ 0 → e = b ∨ e = Γ.g.pair b)
    (ξ μ : ℝ) (ε : ℂ) : pdfGraphValue th D ct T a Γ ξ μ ε = 0 := by
  obtain ⟨h, hw, hl⟩ := exists_cutWilson_left hP
  obtain ⟨R, hR, ⟨i, hi⟩, hq⟩ := routing_pdf_cutWilson hP h hw hl
  have hR' : routing Γ = some R := hR
  unfold pdfGraphValue pdfExpr
  rw [hR']
  dsimp only
  split_ifs
  · simp
  · simp only [evalD, Finsupp.linearCombination_single, one_smul]
    refine termEvalD_eq_zero_of_breakpoints D _ rfl rfl rfl (fun j c hs => ?_) (fun H η d => ?_)
      (fun j c hs ℓ => ?_) ε
    · obtain ⟨b, hb'⟩ := hb R ⟨i, h, hi, hw⟩ j c hs
      exact eikCoord_eq_false_of_single_line b hb'
    · unfold preIntegrandD
      rw [if_pos (by rfl)]
      exact h0 _ H η d
    · obtain ⟨b, hb'⟩ := hb R ⟨i, h, hi, hw⟩ j c hs
      exact breakpoints_length_le_one _ R hq j b hb' ℓ

/-! ### Leg structure -/

/-- **[P4.h8.s2.z28] Vertices and operator legs of an order-one PDF graph:** target `u`, left and
right operators `p`, `q` with parton legs `yp`, `yq` and eikonal legs `ep`, `eq`, and the
interaction vertex `x`. -/
structure OrderOnePdfData (Γ : CutGraph nf) (a : Parton nf) where
  /-- target -/
  u : Fin Γ.g.nV
  /-- left operator -/
  p : Fin Γ.g.nV
  /-- right operator -/
  q : Fin Γ.g.nV
  /-- interaction vertex -/
  x : Fin Γ.g.nV
  /-- parton leg of the left operator -/
  yp : Fin Γ.g.nH
  /-- eikonal leg of the left operator -/
  ep : Fin Γ.g.nH
  /-- parton leg of the right operator -/
  yq : Fin Γ.g.nH
  /-- eikonal leg of the right operator -/
  eq : Fin Γ.g.nH
  ht : ∀ w, Γ.g.kind w = .target ↔ w = u
  kp : Γ.g.kind p = .pdfOp a
  kq : Γ.g.kind q = .pdfOp a
  hpq : p ≠ q
  hxu : x ≠ u
  hxp : x ≠ p
  hxq : x ≠ q
  hup : u ≠ p
  huq : u ≠ q
  cover : ∀ w, w = u ∨ w = p ∨ w = q ∨ w = x
  hyp : Γ.g.vtx yp = p
  hep : Γ.g.vtx ep = p
  hyq : Γ.g.vtx yq = q
  heq : Γ.g.vtx eq = q
  fyp : CutGraph.isQuarkLike (Γ.g.field yp)
  fyq : CutGraph.isQuarkLike (Γ.g.field yq)
  fep : Γ.g.field ep = .eikonal
  feq : Γ.g.field eq = .eikonal
  atp : ∀ z, Γ.g.vtx z = p → z = yp ∨ z = ep
  atq : ∀ z, Γ.g.vtx z = q → z = yq ∨ z = eq
  kx : (∃ f, Γ.g.kind x = .qqg f) ∨ Γ.g.kind x = .ggg ∨ Γ.g.kind x = .ghost ∨
    Γ.g.kind x = .eikonalG

/-- **[P4.h8.s2.z28]** Every order-one quark or antiquark PDF graph has the structure
[P4.h8.s2.z28]. -/
theorem exists_orderOnePdfData (f : Fin nf) (anti : Bool) {Γ : CutGraph nf}
    (hP : Γ.IsPDF (orderOneParton f anti)) (h1 : Γ.g.gPower = 1) :
    Nonempty (OrderOnePdfData Γ (orderOneParton f anti)) := by
  classical
  have hqa : ∀ g : Bool, CutGraph.isQuarkLike (if g then (orderOneParton f anti).toField.dual
      else (orderOneParton f anti).toField) := by
    intro g; cases g <;> cases anti <;>
      simp [orderOneParton, Parton.toField, FieldKind.dual, CutGraph.isQuarkLike]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hP.one_target
  have ht (w : Fin Γ.g.nV) : Γ.g.kind w = .target ↔ w = u := by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut := (ht u).2 rfl
  obtain ⟨p, q, hpq, kp, kq, -, -, hops⟩ := hP.ops
  have hex : ∃ x, 1 ≤ (Γ.g.kind x).gPower := by
    by_contra hno
    push_neg at hno
    have h0 : Γ.g.gPower = 0 := Finset.sum_eq_zero fun v _ => by have := hno v; omega
    omega
  obtain ⟨x, hx1⟩ := hex
  have hxu : x ≠ u := by rintro rfl; rw [hut] at hx1; simp [VertexKind.gPower] at hx1
  have hxp : x ≠ p := by rintro rfl; rw [kp] at hx1; simp [VertexKind.gPower] at hx1
  have hxq : x ≠ q := by rintro rfl; rw [kq] at hx1; simp [VertexKind.gPower] at hx1
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have cover (w : Fin Γ.g.nV) : w = u ∨ w = p ∨ w = q ∨ w = x := by
    have hX : 1 ≤ (Γ.g.kind w).gPower → w = x := by
      intro hw1
      by_contra hw
      have := two_le_gPower_of_ne hw hw1 hx1
      omega
    rcases pdfOrderOne_vertex_kind hP h1 w with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h | h
    · exact .inl ((ht w).1 h)
    · exact .inr ((hops w k h).imp id .inl)
    all_goals exact .inr (.inr (.inr (hX (by simp [h, VertexKind.gPower]))))
  obtain ⟨yp, ep, hyp, hep, hfyp, hfep, hatp⟩ := pdf_op_legs hP kp
  obtain ⟨yq, eq, hyq, heq, hfyq, hfeq, hatq⟩ := pdf_op_legs hP kq
  refine ⟨⟨u, p, q, x, yp, ep, yq, eq, ht, kp, kq, hpq, hxu, hxp, hxq, hup, huq, cover, hyp, hep,
    hyq, heq, by rw [hfyp]; exact hqa _, by rw [hfyq]; exact hqa _, hfep, hfeq, hatp, hatq, ?_⟩⟩
  rcases pdfOrderOne_vertex_kind hP h1 x with h | ⟨k, h⟩ | h | h | h | h
  · exact absurd ((ht x).1 h) hxu
  · rcases hops x k h with e | e
    exacts [absurd e hxp, absurd e hxq]
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

namespace OrderOnePdfData

variable {Γ : CutGraph nf} {a : Parton nf} (X : OrderOnePdfData Γ a)
include X

/-- **[P4.h8.s2.z29]** Quark-like species are closed under duality and are neither gluons nor
eikonal lines. -/
theorem quark_pair (hP : Γ.IsPDF a) {h : Fin Γ.g.nH} (hh : CutGraph.isQuarkLike (Γ.g.field h)) :
    CutGraph.isQuarkLike (Γ.g.field (Γ.g.pair h)) ∧ Γ.g.field (Γ.g.pair h) ≠ .gluon ∧
      Γ.g.field (Γ.g.pair h) ≠ .eikonal := by
  rw [hP.wf.dual]
  cases hf : Γ.g.field h <;> simp [hf, CutGraph.isQuarkLike, FieldKind.dual] at hh ⊢

/-- **[P4.h8.s2.z29]** The operators are not closed among themselves: the graph is connected to
the target. -/
theorem not_closed (hP : Γ.IsPDF a) (h1 : Γ.g.pair X.yp = X.yq) (h2 : Γ.g.pair X.ep = X.eq) :
    False := by
  have pinv := Γ.g.pair_invol
  have key : ∀ w, Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) X.p w → w = X.p ∨ w = X.q := by
    intro w hw
    induction hw with
    | refl => exact .inl rfl
    | tail _ hs ih =>
      obtain ⟨h, hh, hp, -⟩ := hs
      rw [← hp]
      rcases ih with e | e
      · rcases X.atp h (hh.trans e) with rfl | rfl
        · right; rw [h1, X.hyq]
        · right; rw [h2, X.heq]
      · rcases X.atq h (hh.trans e) with rfl | rfl
        · left; rw [← h1, pinv, X.hyp]
        · left; rw [← h2, pinv, X.hep]
  rcases key _ (hP.wilson_reach X.p X.u ((X.ht _).2 rfl)) with e | e
  exacts [X.hup e, X.huq e]

/-- **[P4.h8.s2.z29]** Unless the interaction vertex is an `eikonalG` vertex, the operators'
eikonal legs join each other. -/
theorem pair_ep (hP : Γ.IsPDF a) (hx : Γ.g.kind X.x ≠ .eikonalG) : Γ.g.pair X.ep = X.eq := by
  have hf : Γ.g.field (Γ.g.pair X.ep) = .eikonal := by rw [hP.wf.dual, X.fep]; rfl
  rcases X.cover (Γ.g.vtx (Γ.g.pair X.ep)) with h | h | h | h
  · exact absurd ((X.ht _).2 h) (pdf_eikonal_not_target hP hf)
  · rcases X.atp _ h with e | e
    · have := X.fyp; rw [← e, hf] at this; exact this.elim
    · exact absurd e (hP.wf.no_external _)
  · rcases X.atq _ h with e | e
    · have := X.fyq; rw [← e, hf] at this; exact this.elim
    · exact e
  · exfalso
    rcases X.kx with ⟨f, k⟩ | k | k | k
    · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) h
      rw [hf] at this; simp at this
    · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) h
      rw [hf] at this; simp at this
    · have := field_mem_signature hP.wf (by rw [k]; simp) (by rw [k]; rfl) h
      rw [hf] at this; simp at this
    · exact hx k

/-- **[P4.h8.s2.z29]** The parton leg of an operator ends at the target, at the other operator or
at the interaction vertex. -/
theorem pair_y (hP : Γ.IsPDF a) :
    (Γ.g.vtx (Γ.g.pair X.yp) = X.u ∨ Γ.g.pair X.yp = X.yq ∨ Γ.g.vtx (Γ.g.pair X.yp) = X.x) ∧
    (Γ.g.vtx (Γ.g.pair X.yq) = X.u ∨ Γ.g.pair X.yq = X.yp ∨ Γ.g.vtx (Γ.g.pair X.yq) = X.x) := by
  have h1 := (quark_pair X hP X.fyp).2.2
  have h2 := (quark_pair X hP X.fyq).2.2
  constructor
  · rcases X.cover (Γ.g.vtx (Γ.g.pair X.yp)) with h | h | h | h
    · exact .inl h
    · rcases X.atp _ h with e | e
      · exact absurd e (hP.wf.no_external _)
      · rw [e, X.fep] at h1; exact absurd rfl h1
    · rcases X.atq _ h with e | e
      · exact .inr (.inl e)
      · rw [e, X.feq] at h1; exact absurd rfl h1
    · exact .inr (.inr h)
  · rcases X.cover (Γ.g.vtx (Γ.g.pair X.yq)) with h | h | h | h
    · exact .inl h
    · rcases X.atp _ h with e | e
      · exact .inr (.inl e)
      · rw [e, X.fep] at h2; exact absurd rfl h2
    · rcases X.atq _ h with e | e
      · exact absurd e (hP.wf.no_external _)
      · rw [e, X.feq] at h2; exact absurd rfl h2
    · exact .inr (.inr h)

/-- **[P4.h8.s2.z30]** Momentum conservation at an operator: its two legs carry opposite loop
momenta. -/
theorem loopCoeff_op (R : MomentumRouting Γ) :
    R.loopCoeff X.ep = -R.loopCoeff X.yp ∧ R.loopCoeff X.eq = -R.loopCoeff X.yq := by
  classical
  have key : ∀ (v : Fin Γ.g.nV) (y e : Fin Γ.g.nH), y ≠ e → Γ.g.vtx y = v → Γ.g.vtx e = v →
      (∀ z, Γ.g.vtx z = v → z = y ∨ z = e) → R.loopCoeff e = -R.loopCoeff y := by
    intro v y e hne hy he hat
    have hs : Γ.g.halfEdgesAt v = {y, e} := by
      ext z
      simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hat z, by rintro (rfl | rfl) <;> assumption⟩
    have := R.cons_loop v
    rw [hs, Finset.sum_pair hne] at this
    exact eq_neg_of_add_eq_zero_right this
  refine ⟨key X.p _ _ (fun h => ?_) X.hyp X.hep X.atp, key X.q _ _ (fun h => ?_) X.hyq X.heq X.atq⟩
  · have := X.fyp; rw [h, X.fep] at this; exact this
  · have := X.fyq; rw [h, X.feq] at this; exact this

/-- **[P4.h8.s2.z31]** If both parton legs end at the target and every leg of the interaction
vertex off the line of `b` ends there too, every line except that of `b` carries the momentum of
a target leg. -/
theorem target_like (b : Fin Γ.g.nH) (hyp : Γ.g.vtx (Γ.g.pair X.yp) = X.u)
    (hyq : Γ.g.vtx (Γ.g.pair X.yq) = X.u)
    (hx : ∀ e, Γ.g.vtx e = X.x → e = b ∨ e = Γ.g.pair b ∨ Γ.g.vtx (Γ.g.pair e) = X.u)
    (R : MomentumRouting Γ) (e : Fin Γ.g.nH) :
    e = b ∨ e = Γ.g.pair b ∨ ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      (R.loopCoeff e = R.loopCoeff h ∨ R.loopCoeff e = -R.loopCoeff h) := by
  have hpr : ∀ e, R.loopCoeff e = -R.loopCoeff (Γ.g.pair e) := fun e => by
    rw [R.pair_loop, neg_neg]
  obtain ⟨o1, o2⟩ := loopCoeff_op X R
  rcases X.cover (Γ.g.vtx e) with h | h | h | h
  · exact .inr (.inr ⟨e, (X.ht _).2 h, .inl rfl⟩)
  · refine .inr (.inr ⟨Γ.g.pair X.yp, (X.ht _).2 hyp, ?_⟩)
    rcases X.atp e h with rfl | rfl
    · exact .inr (hpr _)
    · left; rw [o1, R.pair_loop]
  · refine .inr (.inr ⟨Γ.g.pair X.yq, (X.ht _).2 hyq, ?_⟩)
    rcases X.atq e h with rfl | rfl
    · exact .inr (hpr _)
    · left; rw [o2, R.pair_loop]
  · rcases hx e h with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨Γ.g.pair e, (X.ht _).2 h', .inr (hpr e)⟩)

end OrderOnePdfData

end DISFact
