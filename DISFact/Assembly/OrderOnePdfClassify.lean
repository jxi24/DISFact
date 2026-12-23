import DISFact.Assembly.OrderOneTargetOnly

/-! # Order-one PDF graphs: classification helpers

Vertices and legs of an order-one PDF graph for a quark or antiquark, the position of the
eikonal half-edges, and the Wilson analogue of [P4.h8.s1.z14]. Used in [P4.h8.s2.z3]. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s2.z1]** The target has a single leg, a gluon: the quark line joins the two
operators (directly, or through the `qqg` vertex) and only a gluon attaches to the target. -/
def TargetSingleGluon {nf : ℕ} (Γ : CutGraph nf) : Prop :=
  ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .gluon ∧
    ∀ h', Γ.g.kind (Γ.g.vtx h') = .target → h' = h

/-- **[P4.h8.s2.z2]** A quark tadpole: a quark-like leg of a `qqg` vertex pairs with a leg of
the same vertex. -/
def HasQuarkTadpole {nf : ℕ} (Γ : CutGraph nf) : Prop :=
  ∃ h, (∃ f, Γ.g.kind (Γ.g.vtx h) = .qqg f) ∧ CutGraph.isQuarkLike (Γ.g.field h) ∧
    Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx h

/-- **[P4.h8.s2.z9]** An eikonal half-edge of a PDF graph is never at the target: its Wilson
path starts at an operator, steps land at `eikonalG` vertices, and its end is cut. -/
theorem pdf_eikonal_not_target {Γ : CutGraph nf} {a : Parton nf} (hP : Γ.IsPDF a)
    {h : Fin Γ.g.nH} (hh : Γ.g.field h = .eikonal) : Γ.g.kind (Γ.g.vtx h) ≠ .target := by
  obtain ⟨root, near, stop, hr, -, h1, hn, h2, hs⟩ := hP.wilson_paths h hh
  have a1 : Γ.g.kind (Γ.g.vtx near) ≠ .target := by
    rcases Relation.ReflTransGen.cases_tail h1 with e | ⟨m, -, hm⟩
    · rw [e, hr]; simp
    · rw [hm.2.2.2.1, hm.2.2.1]; simp
  have a2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair near)) ≠ .target := by
    rcases Relation.ReflTransGen.cases_head h2 with e | ⟨m, hm, -⟩
    · rw [e]; exact hs.1.2.1
    · rw [hm.2.2.1]; simp
  rcases hn with rfl | rfl
  · exact a1
  · rwa [Γ.g.pair_invol] at a2

/-- **[P4.h8.s2.z10]** If the eikonal legs of the two operators are paired, there is no
`eikonalG` leg: a Wilson path cannot leave the operators. -/
theorem pdf_no_eikonalG_of_op_pair {Γ : CutGraph nf} {a : Parton nf} (hP : Γ.IsPDF a)
    (hop : ∀ r, Γ.g.kind (Γ.g.vtx r) = .pdfOp a → Γ.g.field r = .eikonal →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) = .pdfOp a)
    {h : Fin Γ.g.nH} (hh : Γ.g.field h = .eikonal) : Γ.g.kind (Γ.g.vtx h) = .pdfOp a := by
  obtain ⟨root, near, stop, hr, hre, h1, hn, -, -⟩ := hP.wilson_paths h hh
  have e : near = root := by
    rcases Relation.ReflTransGen.cases_head h1 with e | ⟨m, hm, -⟩
    · exact e.symm
    · have := hop root hr hre
      rw [hm.2.2.1] at this; cases this
  subst e
  rcases hn with rfl | rfl
  · exact hr
  · have := hop _ hr hre
    rwa [Γ.g.pair_invol] at this

/-- **[P4.h8.s2.z11]** The two legs of an operator of a PDF graph: the parton leg, oriented by
the side of the operator, and the eikonal leg. -/
theorem pdf_op_legs {Γ : CutGraph nf} {a : Parton nf} (hP : Γ.IsPDF a) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v = .pdfOp a) :
    ∃ y e, Γ.g.vtx y = v ∧ Γ.g.vtx e = v ∧
      Γ.g.field y = (if Γ.side v then a.toField.dual else a.toField) ∧
      Γ.g.field e = .eikonal ∧ ∀ z, Γ.g.vtx z = v → z = y ∨ z = e := by
  classical
  have key : ∃ F : FieldKind nf, F ≠ .eikonal ∧
      (Γ.g.halfEdgesAt v).val.map Γ.g.field = F ::ₘ {FieldKind.eikonal} := by
    obtain ⟨S, hS, hS'⟩ : ∃ S, (Γ.g.kind v).signature = some S ∧
        S = a.toField ::ₘ {FieldKind.eikonal} := by
      rw [hv]; cases a <;> exact ⟨_, rfl, rfl⟩
    rcases hP.wf.signature v S hS with h | ⟨b, hb, h⟩
    · exact ⟨a.toField, by cases a <;> simp [Parton.toField], h.trans hS'⟩
    · exact ⟨b.toField.dual, by cases b <;> simp [Parton.toField, FieldKind.dual], h⟩
  obtain ⟨F, hF, hmap⟩ := key
  obtain ⟨y, hy, hfy, hrest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hmap
  obtain ⟨e, he, hfe⟩ := Multiset.map_eq_singleton.mp hrest
  have hlegs : (Γ.g.halfEdgesAt v).val = y ::ₘ {e} := by rw [← he, Multiset.cons_erase hy]
  have hat (z : Fin Γ.g.nH) : Γ.g.vtx z = v ↔ z = y ∨ z = e := by
    have : z ∈ (Γ.g.halfEdgesAt v).val ↔ z ∈ y ::ₘ {e} := by rw [hlegs]
    simpa [FGraph.halfEdgesAt] using this
  have hyv := (hat y).2 (.inl rfl)
  refine ⟨y, e, hyv, (hat e).2 (.inr rfl), ?_, hfe, fun z hz => (hat z).1 hz⟩
  have := hP.op_orient y (by rw [hyv, hv]) (by rw [hfy]; exact hF)
  rwa [hyv] at this

/-- **[P4.h8.s2.z12]** The three legs of an `eikonalG` vertex of a well-formed graph. -/
theorem orderOne_eikonalG_legs {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v = .eikonalG) :
    ∃ a b c, Γ.g.vtx a = v ∧ Γ.g.vtx b = v ∧ Γ.g.vtx c = v ∧ Γ.g.field a = .eikonal ∧
      Γ.g.field b = .eikonal ∧ Γ.g.field c = .gluon ∧
      ∀ z, Γ.g.vtx z = v → z = a ∨ z = b ∨ z = c := by
  classical
  have hsig : (Γ.g.kind v).signature = some {.eikonal, .eikonal, .gluon} := by rw [hv]; rfl
  rcases hwf.signature _ _ hsig with hmap | ⟨a, ha, _⟩
  · obtain ⟨a, ha, hfa, h1⟩ := (Multiset.map_eq_cons _ _ _ _).mpr
      (show _ = FieldKind.eikonal ::ₘ FieldKind.eikonal ::ₘ {FieldKind.gluon} from hmap)
    obtain ⟨b, hb, hfb, h2⟩ := (Multiset.map_eq_cons _ _ _ _).mpr h1
    obtain ⟨c, hc, hfc⟩ := Multiset.map_eq_singleton.mp h2
    have hlegs : (Γ.g.halfEdgesAt v).val = a ::ₘ b ::ₘ {c} := by
      rw [← hc, Multiset.cons_erase hb, Multiset.cons_erase ha]
    have hat (z : Fin Γ.g.nH) : Γ.g.vtx z = v ↔ z = a ∨ z = b ∨ z = c := by
      have : z ∈ (Γ.g.halfEdgesAt v).val ↔ z ∈ a ::ₘ b ::ₘ {c} := by rw [hlegs]
      simpa [FGraph.halfEdgesAt] using this
    exact ⟨a, b, c, (hat a).2 (.inl rfl), (hat b).2 (.inr (.inl rfl)),
      (hat c).2 (.inr (.inr rfl)), hfa, hfb, hfc, fun z hz => (hat z).1 hz⟩
  · rw [hv] at ha; cases ha

/-- **[P4.h8.s2.z13]** A vertex of an order-one PDF graph is the target, an operator, or a
`qqg`, `ggg`, ghost or `eikonalG` vertex. -/
theorem pdfOrderOne_vertex_kind {Γ : CutGraph nf} {a : Parton nf} (hP : Γ.IsPDF a)
    (h1 : Γ.g.gPower = 1) (v : Fin Γ.g.nV) :
    Γ.g.kind v = .target ∨ (∃ b, Γ.g.kind v = .pdfOp b) ∨ (∃ f, Γ.g.kind v = .qqg f) ∨
      Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost ∨ Γ.g.kind v = .eikonalG := by
  have hp := Γ.g.gPower_kind_le v
  rw [h1] at hp
  have hct := hP.wf.ct_pos v
  have hcu := hP.no_current v
  cases hk : Γ.g.kind v <;> simp_all [VertexKind.gPower, VertexKind.ctOrder] <;> omega

/-- **[P4.h8.s2.z14]** Wilson analogue of [P4.h8.s1.z14]: an order-one graph with target `u`,
operators `p` (left) and `q` (right) whose parton legs end at the target, and an `eikonalG`
vertex `x` joined to both operators and to the target, is a one-emission Wilson labelling. -/
theorem mem_orderOneWilsonLabellings_of_legs {Γ : CutGraph nf} (f : Fin nf) (anti : Bool)
    {u p q x : Fin Γ.g.nV} {yp yq ep eq c : Fin Γ.g.nH}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .pdfOp (orderOneParton f anti))
    (kq : Γ.g.kind q = .pdfOp (orderOneParton f anti)) (kx : Γ.g.kind x = .eikonalG)
    (hsu : Γ.side u = true) (hsp : Γ.side p = true) (hsq : Γ.side q = false)
    (hup : u ≠ p) (huq : u ≠ q) (hux : u ≠ x) (hpq : p ≠ q) (hpx : p ≠ x) (hqx : q ≠ x)
    (cover : ∀ w, w = u ∨ w = p ∨ w = q ∨ w = x)
    (hyp : Γ.g.vtx yp = p) (hyq : Γ.g.vtx yq = q) (hep : Γ.g.vtx ep = p) (heq : Γ.g.vtx eq = q)
    (hc : Γ.g.vtx c = x)
    (hyp' : Γ.g.vtx (Γ.g.pair yp) = u) (hyq' : Γ.g.vtx (Γ.g.pair yq) = u)
    (hep' : Γ.g.vtx (Γ.g.pair ep) = x) (heq' : Γ.g.vtx (Γ.g.pair eq) = x)
    (hc' : Γ.g.vtx (Γ.g.pair c) = u)
    (hatu : ∀ z, Γ.g.vtx z = u → z = Γ.g.pair yp ∨ z = Γ.g.pair yq ∨ z = Γ.g.pair c)
    (hatp : ∀ z, Γ.g.vtx z = p → z = yp ∨ z = ep)
    (hatq : ∀ z, Γ.g.vtx z = q → z = yq ∨ z = eq)
    (hatx : ∀ z, Γ.g.vtx z = x → z = Γ.g.pair ep ∨ z = Γ.g.pair eq ∨ z = c)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hfp : Γ.g.field yp = (orderOneParton f anti).toField.dual)
    (hfq : Γ.g.field yq = (orderOneParton f anti).toField)
    (hfep : Γ.g.field ep = .eikonal) (hfeq : Γ.g.field eq = .eikonal)
    (hfc : Γ.g.field c = .gluon) :
    Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f (Γ.side x) anti) := by
  classical
  have pinv := Γ.g.pair_invol
  let V : Fin 4 → Fin Γ.g.nV := ![u, p, q, x]
  let H : Fin 10 → Fin Γ.g.nH :=
    ![Γ.g.pair yp, Γ.g.pair yq, Γ.g.pair c, yp, ep, yq, eq, Γ.g.pair ep, Γ.g.pair eq, c]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hup hij | exact hup hij.symm | exact huq hij | exact huq hij.symm
        | exact hux hij | exact hux hij.symm | exact hpq hij | exact hpq hij.symm
        | exact hpx hij | exact hpx hij.symm | exact hqx hij | exact hqx hij.symm
    · rcases cover w with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hvtx : ∀ h : Fin 10,
      Γ.g.vtx (H h) = V ((orderOneWilsonGraph f (Γ.side x) anti).g.vtx h) := by
    intro h
    fin_cases h <;> simp [H, V, hyp, hyq, hep, heq, hc, hyp', hyq', hep', heq', hc']
  have hpair : ∀ h : Fin 10,
      H ((orderOneWilsonGraph f (Γ.side x) anti).g.pair h) = Γ.g.pair (H h) := by
    intro h
    fin_cases h <;> simp [H, pinv _]
  have hrigid : ∀ i j : Fin 10,
      (orderOneWilsonGraph f (Γ.side x) anti).g.vtx i =
        (orderOneWilsonGraph f (Γ.side x) anti).g.vtx j →
      (orderOneWilsonGraph f (Γ.side x) anti).g.vtx
          ((orderOneWilsonGraph f (Γ.side x) anti).g.pair i) =
        (orderOneWilsonGraph f (Γ.side x) anti).g.vtx
          ((orderOneWilsonGraph f (Γ.side x) anti).g.pair j) → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [orderOneWilsonGraph]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => hrigid i j ?_ ?_, fun z => ?_⟩
    · exact hV.1 (by rw [← hvtx, ← hvtx, hij])
    · exact hV.1 (by rw [← hvtx, ← hvtx, hpair, hpair, hij])
    · rcases cover (Γ.g.vtx z) with h | h | h | h
      · rcases hatu z h with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · rcases hatp z h with rfl | rfl
        exacts [⟨3, rfl⟩, ⟨4, rfl⟩]
      · rcases hatq z h with rfl | rfl
        exacts [⟨5, rfl⟩, ⟨6, rfl⟩]
      · rcases hatx z h with rfl | rfl | rfl
        exacts [⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
  exact CtGraphs.mem_labellings_of_bijective V H hV hH hvtx
    (fun v => by fin_cases v <;> simp [V, ku, kp, kq, kx])
    (fun h => (hpair h).symm)
    (fun h => by
      cases anti <;> simp only [orderOneParton, if_true, if_false, Bool.false_eq_true,
        Parton.toField, FieldKind.dual] at hfp hfq <;> fin_cases h <;>
        simp [H, hdual, hfp, hfq, hfep, hfeq, hfc, FieldKind.dual])
    (fun v => by fin_cases v <;> simp [V, hsu, hsp, hsq])

/-- **[P4.h8.s2.z3] Classification of order-one PDF graphs.** An order-one quark or
antiquark PDF graph outside the one-emission Wilson classes [P4.h8.d2] has a target-only `qqg`
insertion [P4.h8.s1.z1], a single gluon target leg [P4.h8.s2.z1], a quark tadpole
[P4.h8.s2.z2], a `ggg` vertex or a ghost vertex. The graph has the target, two operators
and one vertex `X` of `g_s` power one (`qqg`, `ggg`, ghost or `eikonalG`; counterterms have
power `≥ 2`). For `X = eikonalG`, `wilson_paths` forces both operator eikonal legs onto `X`
([P4.h8.s2.z10]) and the gluon on the target; then either both parton legs end at the target (a
Wilson labelling [P4.h8.s2.z14]) or they join each other (single gluon target leg). For
`X = qqg` the gluon ends at the target; enumerate the quark legs of `X`
(target / operator / self-loop). -/
theorem pdfOrderOne_classify {nf : ℕ} (f : Fin nf) (anti : Bool) {Γ : CutGraph nf}
    (hΓ : Γ ∈ pdfGraphs nf (orderOneParton f anti) 1)
    (hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) :
    IsTargetOnlyInsertion Γ ∨ TargetSingleGluon Γ ∨ HasQuarkTadpole Γ ∨
      (∃ v, Γ.g.kind v = .ggg) ∨ (∃ v, Γ.g.kind v = .ghost) := by
  classical
  by_cases hggg : ∃ v, Γ.g.kind v = .ggg
  · exact .inr (.inr (.inr (.inl hggg)))
  by_cases hgh : ∃ v, Γ.g.kind v = .ghost
  · exact .inr (.inr (.inr (.inr hgh)))
  have hΓ' := hΓ
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨hP, h1⟩ := hΓ'
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hne := hP.wf.no_external
  have hdual := hP.wf.dual
  have hqa : ∀ g : Bool, (if g then (orderOneParton f anti).toField.dual
      else (orderOneParton f anti).toField) ≠ .gluon ∧
      (if g then (orderOneParton f anti).toField.dual
        else (orderOneParton f anti).toField) ≠ .eikonal := by
    intro g; cases g <;> cases anti <;> simp [orderOneParton, Parton.toField, FieldKind.dual]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hP.one_target
  have ht (w : Fin Γ.g.nV) : Γ.g.kind w = .target ↔ w = u := by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut := (ht u).2 rfl
  have hus := hP.target_side u hut
  obtain ⟨p, q, hpq, kp, kq, sdp, sdq, hops⟩ := hP.ops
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
  -- a gluon leg is never at an operator
  have hgop : ∀ z, Γ.g.field z = .gluon → Γ.g.vtx z ≠ p ∧ Γ.g.vtx z ≠ q := by
    intro z hz
    constructor <;> intro h
    · rcases hatp z h with e | e <;> rw [e] at hz
      · rw [hfyp] at hz; exact (hqa _).1 hz
      · rw [hfep] at hz; cases hz
    · rcases hatq z h with e | e <;> rw [e] at hz
      · rw [hfyq] at hz; exact (hqa _).1 hz
      · rw [hfeq] at hz; cases hz
  -- an eikonal half-edge is never paired with a target leg
  have heik : ∀ z, Γ.g.field z = .eikonal → Γ.g.vtx (Γ.g.pair z) ≠ u := by
    intro z hz h
    exact pdf_eikonal_not_target hP (h := Γ.g.pair z) (by rw [hdual, hz]; rfl) (by rw [h, hut])
  have hnt : ∀ z, Γ.g.vtx z = u → Γ.g.vtx (Γ.g.pair z) ≠ u := by
    intro z hz h
    exact hP.wf.no_target_selfloop z (by rw [hz]; exact hut) (by rw [h]; exact hut)
  rcases pdfOrderOne_vertex_kind hP h1 x with h | ⟨k, h⟩ | ⟨k, kx⟩ | h | h | kx
  · exact absurd ((ht x).1 h) hxu
  · rcases hops x k h with e | e
    exacts [absurd e hxp, absurd e hxq]
  · -- `qqg`
    obtain ⟨a, b, c, hva, hvb, hvc, hfa, hfb, hfc, hatx⟩ := orderOne_qqg_legs hP.wf kx
    have hfpc : Γ.g.field (Γ.g.pair c) = .gluon := by rw [hdual, hfc]; rfl
    have hpcu : Γ.g.vtx (Γ.g.pair c) = u := by
      rcases cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h | h
      · exact h
      · exact absurd h (hgop _ hfpc).1
      · exact absurd h (hgop _ hfpc).2
      · rcases hatx _ h with e | e | e
        · rw [e, hfa] at hfpc; cases hfpc
        · rw [e, hfb] at hfpc; cases hfpc
        · exact absurd e (hne c)
    have hxk : ∃ f, Γ.g.kind (Γ.g.vtx c) = .qqg f := ⟨k, by rw [hvc, kx]⟩
    by_cases hau : Γ.g.vtx (Γ.g.pair a) = u
    · exact .inl ⟨c, a, by rw [hva, hvc], hxk, hfc, by rw [hfa]; exact trivial,
        by rw [hpcu]; exact hut, by rw [hau]; exact hut⟩
    by_cases hbu : Γ.g.vtx (Γ.g.pair b) = u
    · exact .inl ⟨c, b, by rw [hvb, hvc], hxk, hfc, by rw [hfb]; exact trivial,
        by rw [hpcu]; exact hut, by rw [hbu]; exact hut⟩
    by_cases hax : Γ.g.vtx (Γ.g.pair a) = x
    · exact .inr (.inr (.inl ⟨a, ⟨k, by rw [hva, kx]⟩, by rw [hfa]; exact trivial,
        by rw [hax, hva]⟩))
    by_cases hbx : Γ.g.vtx (Γ.g.pair b) = x
    · exact .inr (.inr (.inl ⟨b, ⟨k, by rw [hvb, kx]⟩, by rw [hfb]; exact trivial,
        by rw [hbx, hvb]⟩))
    have hab : a ≠ b := fun h => by rw [h, hfb] at hfa; cases hfa
    -- both quark legs end at the parton legs of the operators
    have hop : ∀ s, (s = a ∨ s = b) → Γ.g.pair s = yp ∨ Γ.g.pair s = yq := by
      intro s hs
      have hfs : Γ.g.field (Γ.g.pair s) ≠ .eikonal := by
        rw [hdual]; rcases hs with rfl | rfl
        · rw [hfa]; simp [FieldKind.dual]
        · rw [hfb]; simp [FieldKind.dual]
      rcases cover (Γ.g.vtx (Γ.g.pair s)) with h | h | h | h
      · rcases hs with rfl | rfl
        exacts [absurd h hau, absurd h hbu]
      · rcases hatp _ h with e | e
        · exact .inl e
        · exact absurd (e ▸ hfep) hfs
      · rcases hatq _ h with e | e
        · exact .inr e
        · exact absurd (e ▸ hfeq) hfs
      · rcases hs with rfl | rfl
        exacts [absurd h hax, absurd h hbx]
    have hy : Γ.g.vtx (Γ.g.pair yp) = x ∧ Γ.g.vtx (Γ.g.pair yq) = x := by
      rcases hop a (.inl rfl) with e | e <;> rcases hop b (.inr rfl) with e' | e'
      · exact absurd (pinj (e.trans e'.symm)) hab
      · rw [← e, ← e', pinv, pinv]; exact ⟨hva, hvb⟩
      · rw [← e, ← e', pinv, pinv]; exact ⟨hvb, hva⟩
      · exact absurd (pinj (e.trans e'.symm)) hab
    refine .inr (.inl ⟨Γ.g.pair c, by rw [hpcu, hut], hfpc, fun z hz => ?_⟩)
    have hz := (ht _).1 hz
    rcases cover (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h
    · exact absurd h (hnt z hz)
    · rcases hatp _ h with e | e
      · have := hy.1; rw [← e, pinv, hz] at this; exact absurd this hxu.symm
      · exact absurd (by rw [← e, pinv, hz]) (heik _ hfep)
    · rcases hatq _ h with e | e
      · have := hy.2; rw [← e, pinv, hz] at this; exact absurd this hxu.symm
      · exact absurd (by rw [← e, pinv, hz]) (heik _ hfeq)
    · rcases hatx _ h with e | e | e
      · exact absurd (by rw [← e, pinv, hz]) hau
      · exact absurd (by rw [← e, pinv, hz]) hbu
      · rw [← e, pinv]
  · exact absurd ⟨x, h⟩ hggg
  · exact absurd ⟨x, h⟩ hgh
  · -- `eikonalG`
    obtain ⟨a, b, c, hva, hvb, hvc, hfa, hfb, hfc, hatx⟩ := orderOne_eikonalG_legs hP.wf kx
    have hfpc : Γ.g.field (Γ.g.pair c) = .gluon := by rw [hdual, hfc]; rfl
    have hpcu : Γ.g.vtx (Γ.g.pair c) = u := by
      rcases cover (Γ.g.vtx (Γ.g.pair c)) with h | h | h | h
      · exact h
      · exact absurd h (hgop _ hfpc).1
      · exact absurd h (hgop _ hfpc).2
      · rcases hatx _ h with e | e | e
        · rw [e, hfa] at hfpc; cases hfpc
        · rw [e, hfb] at hfpc; cases hfpc
        · exact absurd e (hne c)
    have hfpe : ∀ z, Γ.g.field z = .eikonal → Γ.g.field (Γ.g.pair z) = .eikonal := by
      intro z hz; rw [hdual, hz]; rfl
    -- the operators' eikonal legs are not paired with each other
    have hee : Γ.g.pair ep ≠ eq := by
      intro h
      have := pdf_no_eikonalG_of_op_pair hP (h := a) (fun r hr hre => ?_) hfa
      · rw [hva, kx] at this; cases this
      rcases hops _ _ hr with e | e
      · rcases hatp r e with e | e
        · rw [e, hfyp] at hre; exact absurd hre (hqa _).2
        · rw [e, h, heq, kq]
      · rcases hatq r e with e | e
        · rw [e, hfyq] at hre; exact absurd hre (hqa _).2
        · rw [e, ← h, pinv, hep, kp]
    have hep' : Γ.g.vtx (Γ.g.pair ep) = x := by
      rcases cover (Γ.g.vtx (Γ.g.pair ep)) with h | h | h | h
      · exact absurd h (heik _ hfep)
      · rcases hatp _ h with e | e
        · have := hfpe _ hfep; rw [e, hfyp] at this; exact absurd this (hqa _).2
        · exact absurd e (hne _)
      · rcases hatq _ h with e | e
        · have := hfpe _ hfep; rw [e, hfyq] at this; exact absurd this (hqa _).2
        · exact absurd e hee
      · exact h
    have heq' : Γ.g.vtx (Γ.g.pair eq) = x := by
      rcases cover (Γ.g.vtx (Γ.g.pair eq)) with h | h | h | h
      · exact absurd h (heik _ hfeq)
      · rcases hatp _ h with e | e
        · have := hfpe _ hfeq; rw [e, hfyp] at this; exact absurd this (hqa _).2
        · exact absurd (by rw [← e, pinv]) hee
      · rcases hatq _ h with e | e
        · have := hfpe _ hfeq; rw [e, hfyq] at this; exact absurd this (hqa _).2
        · exact absurd e (hne _)
      · exact h
    have hatx' : ∀ z, Γ.g.vtx z = x → z = Γ.g.pair ep ∨ z = Γ.g.pair eq ∨ z = c := by
      have hne' : Γ.g.pair ep ≠ Γ.g.pair eq := fun h =>
        hpq (by rw [← hep, pinj h, heq])
      have hcp : Γ.g.pair ep ≠ c := fun h => by
        have := hfpe _ hfep; rw [h, hfc] at this; cases this
      have hcq : Γ.g.pair eq ≠ c := fun h => by
        have := hfpe _ hfeq; rw [h, hfc] at this; cases this
      intro z hz
      rcases hatx _ hep' with e | e | e <;> rcases hatx _ heq' with e' | e' | e' <;>
        first
        | exact absurd (e.trans e'.symm) hne'
        | exact absurd e hcp
        | exact absurd e' hcq
        | (rw [e, e']; rcases hatx z hz with h | h | h <;> simp [h])
    -- where the left parton leg ends
    have hypx : ∀ y, Γ.g.field y ≠ .eikonal → Γ.g.field y ≠ .gluon → Γ.g.vtx y ≠ u →
        Γ.g.vtx (Γ.g.pair y) ≠ x := by
      intro y hy hy' _ h
      rcases hatx' _ h with e | e | e
      · rw [pinj e] at hy; exact hy hfep
      · rw [pinj e] at hy; exact hy hfeq
      · rw [← pinv y, e] at hy'; exact hy' hfpc
    have hypx' : Γ.g.vtx (Γ.g.pair yp) ≠ x :=
      hypx yp (by rw [hfyp]; exact (hqa _).2) (by rw [hfyp]; exact (hqa _).1)
        (by rw [hyp]; exact hup.symm)
    have hyqx' : Γ.g.vtx (Γ.g.pair yq) ≠ x :=
      hypx yq (by rw [hfyq]; exact (hqa _).2) (by rw [hfyq]; exact (hqa _).1)
        (by rw [hyq]; exact huq.symm)
    have hype : Γ.g.pair yp ≠ ep := fun h => by
      apply hxp; rw [← hep', ← h, pinv, hyp]
    have hype' : Γ.g.pair yp ≠ eq := fun h => by
      apply hxp; rw [← heq', ← h, pinv, hyp]
    have hyqe : Γ.g.pair yq ≠ ep := fun h => by
      apply hxq; rw [← hep', ← h, pinv, hyq]
    have hyqe' : Γ.g.pair yq ≠ eq := fun h => by
      apply hxq; rw [← heq', ← h, pinv, hyq]
    have hatu : ∀ z, Γ.g.vtx z = u →
        z = Γ.g.pair yp ∨ z = Γ.g.pair yq ∨ z = Γ.g.pair c := by
      intro z hz
      rcases cover (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h
      · exact absurd h (hnt z hz)
      · rcases hatp _ h with e | e
        · exact .inl (by rw [← e, pinv])
        · exact absurd (by rw [← e, pinv, hz]) (heik _ hfep)
      · rcases hatq _ h with e | e
        · exact .inr (.inl (by rw [← e, pinv]))
        · exact absurd (by rw [← e, pinv, hz]) (heik _ hfeq)
      · rcases hatx' _ h with e | e | e
        · exact absurd (show u = p by rw [← hz, pinj e, hep]) hup
        · exact absurd (show u = q by rw [← hz, pinj e, heq]) huq
        · exact .inr (.inr (by rw [← e, pinv]))
    by_cases hj : Γ.g.pair yp = yq
    · -- the parton legs join each other: a single gluon target leg
      refine .inr (.inl ⟨Γ.g.pair c, by rw [hpcu, hut], hfpc, fun z hz => ?_⟩)
      have hz := (ht _).1 hz
      rcases hatu z hz with e | e | e
      · exact absurd (show u = q by rw [← hz, e, hj, hyq]) huq
      · exact absurd (show u = p by rw [← hz, e, ← hj, pinv, hyp]) hup
      · exact e
    · -- both parton legs at the target: a Wilson labelling
      exfalso
      have hyp' : Γ.g.vtx (Γ.g.pair yp) = u := by
        rcases cover (Γ.g.vtx (Γ.g.pair yp)) with h | h | h | h
        · exact h
        · rcases hatp _ h with e | e
          exacts [absurd e (hne _), absurd e hype]
        · rcases hatq _ h with e | e
          exacts [absurd e hj, absurd e hype']
        · exact absurd h hypx'
      have hyq' : Γ.g.vtx (Γ.g.pair yq) = u := by
        rcases cover (Γ.g.vtx (Γ.g.pair yq)) with h | h | h | h
        · exact h
        · rcases hatp _ h with e | e
          exacts [absurd (by rw [← e, pinv]) hj, absurd e hyqe]
        · rcases hatq _ h with e | e
          exacts [absurd e (hne _), absurd e hyqe']
        · exact absurd h hyqx'
      exact hn (Γ.side x) (mem_orderOneWilsonLabellings_of_legs f anti
        hut kp kq kx hus sdp sdq hup huq hxu.symm hpq hxp.symm hxq.symm cover
        hyp hyq hep heq hvc hyp' hyq' hep' heq' hpcu hatu hatp hatq hatx' hdual
        (by rw [hfyp, sdp]; rfl) (by rw [hfyq, sdq]; rfl) hfep hfeq hfc)

end DISFact
