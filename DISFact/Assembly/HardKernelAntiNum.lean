import DISFact.Assembly.HardKernelAntiData
import DISFact.Assembly.HardKernelAntiLines

/-!
# The numerator of the reversed graph (P4.h13.m)

For an order-two DIS graph with a quark target and at most two cut lines, the numerator [G.37.E28] of the reversed graph equals the
numerator of the graph, at every split without regulated direction. The same holds for the residue terms [GE.E27r].
-/

namespace DISFact.GE

open Complex _root_.DISFact.PartonicEval _root_.DISFact.HardKernelReal _root_.DISFact.HardKernelAnti

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Data of the chain -/

/-- **[P4.h13.m1]** The vertex kind from its code [P4.h13.k6]. -/
theorem kind_of_code {v : VertexKind nf} (hk : chainKind v = true) :
    (code v = 0 → ∃ g, v = .qqg g) ∧ (code v = 1 → ∃ g, v = .current g) ∧ (code v = 2 → ∃ g j, v = .ctQuark g j) ∧
      (code v = 3 → ∃ g j, v = .ctCurrent g j) := by
  cases v <;> first
    | (simp [chainKind] at hk; done)
    | simp [code]

/-- **[P4.h13.m1]** The kinds of the vertices of a graph with a chain. -/
theorem QChain.kinds4 {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) (v : Fin Γ.g.nV) :
    Γ.g.kind v = .target ∨ (∃ f, Γ.g.kind v = .qqg f) ∨ (∃ f, Γ.g.kind v = .current f) ∨ (∃ f j, Γ.g.kind v = .ctQuark f j) ∨
      ∃ f j, Γ.g.kind v = .ctCurrent f j := by
  by_cases hT : Γ.g.kind v = .target
  · exact .inl hT
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Q.cover v hT)
  have hk := Q.kinds x hx
  cases h : Γ.g.kind (Γ.g.vtx x) <;> rw [h] at hk <;> first
    | (simp [chainKind] at hk; done)
    | simp

/-- **[P4.h13.m1]** The gluon line of a chain whose quark–gluon vertices are `v` and `w`. -/
theorem gluon_data (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (Q : QChain Γ f h0 l) {v w : Fin Γ.g.nV} (hv : ∃ g, Γ.g.kind v = .qqg g) (hw : ∃ g, Γ.g.kind w = .qqg g)
    (hu : ∀ u g, Γ.g.kind u = .qqg g → u = v ∨ u = w) :
    ∃ r, gluonReps (Γ := Γ) = [r] ∧ QuarkLineKinds Γ ∧ ∀ u, (u = v ∨ u = w) → ∃ hg,
      findField Γ u .gluon 0 = some hg ∧ (r == hg || Γ.g.pair r == hg) = true := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := gluon_line hD hl Q hv hu
  have hne : Γ.g.vtx r ≠ Γ.g.vtx (Γ.g.pair r) := by
    intro e
    rw [e, h6] at h5
    exact hD.wf.no_external r (Option.some.inj h5)
  refine ⟨r, h1, ⟨Q.kinds4, .inr ⟨r, h2, h3, hne, h5, h6, ?_, ?_, fun u g hg => ?_⟩⟩, fun u hu' => ?_⟩
  · rcases h4 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> assumption
  · rcases h4 with ⟨-, a⟩ | ⟨-, a⟩ <;> rw [a] <;> assumption
  · rcases h4 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exacts [hu u g hg, (hu u g hg).symm]
  · have : u = Γ.g.vtx r ∨ u = Γ.g.vtx (Γ.g.pair r) := by
      rcases h4 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exacts [hu', hu'.symm]
    rcases this with rfl | rfl
    · exact ⟨r, h5, by simp⟩
    · exact ⟨_, h6, by simp⟩

/-- **[P4.h13.m2]** The sign of a line from the sides of its ends. -/
theorem lineSign_eq {h : Fin Γ.g.nH} (h1 : Γ.g.kind (Γ.g.vtx h) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) :
    lineSign Γ h = if Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)) then -1 else 1 := by
  unfold lineSign Canon.isCut
  cases Γ.side (Γ.g.vtx h) <;> cases Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp [h1, h2]

/-- **[P4.h13.m2]** What the comparison of the numerators uses of a graph: the chain on both graphs, the two target legs, and no
sign [GE.E12b]. -/
structure RevData (Γ : CutGraph nf) (f : Fin nf) (h0 : Fin Γ.g.nH) (l : List (Fin Γ.g.nH)) (b : Fin Γ.g.nH) : Prop where
  Q : QChain Γ f h0 l
  last : Γ.g.pair ((h0 :: l).getLast (by simp)) = b
  tb : Γ.g.kind (Γ.g.vtx b) = .target
  fb : Γ.g.field b = .antiquark f
  sa : Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true
  sb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false

/-- **[P4.h13.m2]** The data of a chain with a quark target. -/
theorem revData_of (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (Q : QChain Γ f h0 l) : RevData Γ f h0 l (Γ.g.pair ((h0 :: l).getLast (by simp))) := by
  have hm : (h0 :: l).getLast (by simp) ∈ h0 :: l := List.getLast_mem _
  have hT := Q.last _ (List.getLast?_eq_some_getLast (by simp))
  have hf : Γ.g.field (Γ.g.pair ((h0 :: l).getLast (by simp))) = .antiquark f := by rw [hD.wf.dual, Q.quark _ hm]; rfl
  refine ⟨Q, rfl, hT, hf, ?_, ?_⟩
  · rcases leg_cases hl Q.tgt with h | h
    · exact h.2
    · have := h.1; rw [Q.quark h0 (by simp)] at this; cases this
  · rcases leg_cases hl hT with h | h
    · have := h.1; rw [hf] at this; cases this
    · exact h.2

/-- **[P4.h13.m3]** Both sign exponents [GE.E12b] are `0` if the chain never goes from the right to the left of the cut. -/
theorem RevData.loops (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 b : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (S : RevData Γ f h0 l b) {t : Term Γ} {t' : Term Γ.rev} (hpp : t'.pairProj = []) (hpdf : t'.kin.pdf = none)
    (hoc : openChain t = some (h0 :: l))
    (hs : ∀ h ∈ l, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target → Γ.side (Γ.g.vtx h) = false → Γ.side (Γ.g.vtx (Γ.g.pair h)) = true → False) :
    closedFermionLoops (Γ := Γ) = 0 ∧ closedFermionLoops (Γ := Γ.rev) = 0 := by
  refine ⟨S.Q.closedFermionLoops hD false hs, ?_⟩
  have hoc' := openChain_rev hD.wf hD.no_pdfOp (target_unique hD) hpp hpdf hoc
  obtain ⟨h0', l', e, Q'⟩ := qChain_of_openChain (Γ := Γ.rev) hD.rev (f := f) (fun h g hT hg => by
    change (Γ.g.field h).dual = .quark g at hg
    rcases leg_cases hl hT with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hg <;> cases hg
    rfl) hoc'
  refine Q'.closedFermionLoops hD.rev true fun x hx h1 h2 h3 => ?_
  have hx' : x ∈ (h0 :: l).reverse.map Γ.g.pair := by rw [e]; exact List.mem_cons_of_mem _ hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
  have hp : Γ.rev.g.pair (Γ.g.pair y) = y := Γ.g.pair_invol y
  rw [hp] at h1 h3
  rcases List.mem_cons.1 (List.mem_reverse.1 hy) with rfl | hy
  · exact h1 S.Q.tgt
  · exact hs y hy (Q'.inner _ hx) h3 h2

/-! ### Two quark–gluon vertices -/

/-- **[P4.h13.m4]** The chain does not return across the cut if at most two lines are cut. -/
theorem no_return4 (hD : Γ.IsDIS) {f : Fin nf} {h0 h1 h2 h3 h4 b : Fin Γ.g.nH} (S : RevData Γ f h0 [h1, h2, h3, h4] b)
    (hcut : (cutReps (Γ := Γ)).length ≤ 2) (e1 : Γ.g.vtx (Γ.g.pair h1) = Γ.g.vtx h2) (e2 : Γ.g.vtx (Γ.g.pair h2) = Γ.g.vtx h3)
    (e3 : Γ.g.vtx (Γ.g.pair h3) = Γ.g.vtx h4) (s1 : Γ.side (Γ.g.vtx h1) = true) (s4 : Γ.side (Γ.g.vtx h4) = false) :
    ¬ (Γ.side (Γ.g.vtx h2) = false ∧ Γ.side (Γ.g.vtx h3) = true) := by
  rintro ⟨s2, s3⟩
  have n := S.Q.inner
  have q := S.Q.quark
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n q
  have hnd := S.Q.nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have c1 : Canon.isCut Γ h1 = true := by simp [Canon.isCut, n.1, n.2.1, e1, s1, s2]
  have c2 : Canon.isCut Γ h2 = true := by simp [Canon.isCut, n.2.1, n.2.2.1, e2, s2, s3]
  have c3 : Canon.isCut Γ h3 = true := by simp [Canon.isCut, n.2.2.1, n.2.2.2, e3, s3, s4]
  have f2 : Γ.g.field (Γ.g.pair h2) = .antiquark f := by rw [hD.wf.dual, q.2.2.1]; rfl
  have m1 : h1 ∈ cutReps (Γ := Γ) := by simp [cutReps, c1, s1, q.2.1]
  have m2 : Γ.g.pair h2 ∈ cutReps (Γ := Γ) := by simp [cutReps, isCut_pair_eq, c2, e2, s3, f2]
  have m3 : h3 ∈ cutReps (Γ := Γ) := by simp [cutReps, c3, s3, q.2.2.2.1]
  have hl : [h1, Γ.g.pair h2, h3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩
    · have := q.2.1; rw [e, f2] at this; cases this
    · exact hnd.1.2.1 (by rw [e])
    · have := q.2.2.2.1; rw [← e, f2] at this; cases this
  have := (hl.subperm (l₂ := cutReps (Γ := Γ)) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)).length_le
  simp at this
  omega

/-- **[P4.h13.m5]** Steps of a chain, as vertices. -/
theorem vtx_step {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) :
    List.IsChain (fun a b => Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx b) (h0 :: l) :=
  Q.chain.imp fun _ _ h => (vtx_of_nextQuark h).1.symm

section

variable (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)

/-- **[P4.h13.m6] The numerator of a chain with two quark–gluon vertices.** -/
theorem numerator_rev4 (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) (hcut : (cutReps (Γ := Γ)).length ≤ 2)
    (hpdf : k.pdf = none) (hG : k.gaugeParam = 1) (hH : H.dir = 0) (η : ℝ) (d : ℂ) {h0 h1 h2 h3 h4 : Fin Γ.g.nH}
    (hoc : openChain (Term.base k R) = some [h0, h1, h2, h3, h4]) (Q : QChain Γ f h0 [h1, h2, h3, h4])
    (hc : [code (Γ.g.kind (Γ.g.vtx h1)), code (Γ.g.kind (Γ.g.vtx h2)), code (Γ.g.kind (Γ.g.vtx h3)), code (Γ.g.kind (Γ.g.vtx h4))] ∈
      [[1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 0, 1], [0, 1, 1, 0]]) :
    quarkDISNumerator (Term.base k (revRouting R)) (revSplit H) η d = quarkDISNumerator (Term.base k R) H η d := by
  have S := revData_of hD hl Q
  have hst := vtx_step Q
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hst
  obtain ⟨e0, e1, e2, e3⟩ := hst
  have n := Q.inner
  have hk := Q.kinds
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n hk
  obtain ⟨n1, n2, n3, n4⟩ := n
  obtain ⟨k1, k2, k3, k4⟩ := hk
  have hlast : ([h0, h1, h2, h3, h4] : List (Fin Γ.g.nH)).getLast (by simp) = h4 := rfl
  rw [hlast] at S
  have s1 : Γ.side (Γ.g.vtx h1) = true := by rw [← e0]; exact S.sa
  have s4 : Γ.side (Γ.g.vtx h4) = false := by have := S.sb; rwa [Γ.g.pair_invol] at this
  have hnr := no_return4 hD S hcut e1 e2 e3 s1 s4
  have hloops := S.loops hD hl (t := Term.base k R) (t' := Term.base k (revRouting R)) rfl hpdf hoc (by
    intro h hh hT a b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · rw [s1] at a; cases a
    · exact hnr ⟨a, by rw [← e2]; exact b⟩
    · rw [e3, s4] at b; cases b
    · exact hT S.tb)
  have hoc' := openChain_rev hD.wf hD.no_pdfOp (target_unique hD) (t' := Term.base k (revRouting R)) rfl hpdf hoc
  -- the gluon line
  have hu0 : ∀ u g, Γ.g.kind u = .qqg g → (u = Γ.g.vtx h1 ∨ u = Γ.g.vtx h2 ∨ u = Γ.g.vtx h3 ∨ u = Γ.g.vtx h4) ∧ code (Γ.g.kind u) = 0 := by
    intro u g hg
    have := Q.cover u (by rw [hg]; simp)
    exact ⟨by simpa using this, by rw [hg]; rfl⟩
  obtain ⟨v, w, hv, hw, hu, hcv⟩ : ∃ v w, (∃ g, Γ.g.kind v = .qqg g) ∧ (∃ g, Γ.g.kind w = .qqg g) ∧
      (∀ u, (u = Γ.g.vtx h1 ∨ u = Γ.g.vtx h2 ∨ u = Γ.g.vtx h3 ∨ u = Γ.g.vtx h4) → code (Γ.g.kind u) = 0 → u = v ∨ u = w) ∧
      ∀ u, (u = Γ.g.vtx h1 ∨ u = Γ.g.vtx h2 ∨ u = Γ.g.vtx h3 ∨ u = Γ.g.vtx h4) → code (Γ.g.kind u) = 0 ∨ code (Γ.g.kind u) = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hc
    rcases hc with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exact ⟨_, _, (kind_of_code k3).1 a3, (kind_of_code k4).1 a4, by rintro u (rfl | rfl | rfl | rfl) <;> simp [*],
        by rintro u (rfl | rfl | rfl | rfl) <;> simp [*]⟩
    · exact ⟨_, _, (kind_of_code k1).1 a1, (kind_of_code k2).1 a2, by rintro u (rfl | rfl | rfl | rfl) <;> simp [*],
        by rintro u (rfl | rfl | rfl | rfl) <;> simp [*]⟩
    · exact ⟨_, _, (kind_of_code k2).1 a2, (kind_of_code k4).1 a4, by rintro u (rfl | rfl | rfl | rfl) <;> simp [*],
        by rintro u (rfl | rfl | rfl | rfl) <;> simp [*]⟩
    · exact ⟨_, _, (kind_of_code k1).1 a1, (kind_of_code k3).1 a3, by rintro u (rfl | rfl | rfl | rfl) <;> simp [*],
        by rintro u (rfl | rfl | rfl | rfl) <;> simp [*]⟩
    · exact ⟨_, _, (kind_of_code k2).1 a2, (kind_of_code k3).1 a3, by rintro u (rfl | rfl | rfl | rfl) <;> simp [*],
        by rintro u (rfl | rfl | rfl | rfl) <;> simp [*]⟩
    · exact ⟨_, _, (kind_of_code k1).1 a1, (kind_of_code k4).1 a4, by rintro u (rfl | rfl | rfl | rfl) <;> simp [*],
        by rintro u (rfl | rfl | rfl | rfl) <;> simp [*]⟩
  obtain ⟨r, hr, hK, hslot⟩ := gluon_data hD hl Q hv hw fun u g hg => hu u (hu0 u g hg).1 (hu0 u g hg).2
  obtain ⟨c, u, u', g1, g2, z1, z2⟩ := gluonTerms_rev k R H hG η r
  have hsl : ∀ o, (Γ.g.vtx o = Γ.g.vtx h1 ∨ Γ.g.vtx o = Γ.g.vtx h2 ∨ Γ.g.vtx o = Γ.g.vtx h3 ∨ Γ.g.vtx o = Γ.g.vtx h4) →
      chainKind (Γ.g.kind (Γ.g.vtx o)) = true → (∃ g, Γ.g.kind (Γ.g.vtx o) = .current g) ∨ (∃ g, Γ.g.kind (Γ.g.vtx o) = .qqg g) ∧ ∃ hg,
      findField Γ (Γ.g.vtx o) .gluon 0 = some hg ∧ (r == hg || Γ.g.pair r == hg) = true := by
    intro o ho hko
    rcases hcv _ ho with h | h
    · exact .inr ⟨(kind_of_code hko).1 h, hslot _ (hu _ ho h)⟩
    · exact .inl ((kind_of_code hko).2.1 h)
  obtain ⟨c1, V1, V1'⟩ := slot_rev k R H hD c (o := h1) (p' := Γ.g.pair h0) e0 (hsl h1 (by simp) k1)
  obtain ⟨c2, V2, V2'⟩ := slot_rev k R H hD c (o := h2) (p' := Γ.g.pair h1) e1 (hsl h2 (by simp) k2)
  obtain ⟨c3, V3, V3'⟩ := slot_rev k R H hD c (o := h3) (p' := Γ.g.pair h2) e2 (hsl h3 (by simp) k3)
  obtain ⟨c4, V4, V4'⟩ := slot_rev k R H hD c (o := h4) (p' := Γ.g.pair h3) e3 (hsl h4 (by simp) k4)
  obtain ⟨l1, x1, L1, L1'⟩ := line_rev k R H hH η n1 (by rw [e1]; exact n2)
  obtain ⟨l2, x2, L2, L2'⟩ := line_rev k R H hH η n2 (by rw [e2]; exact n3)
  obtain ⟨l3, x3, L3, L3'⟩ := line_rev k R H hH η n3 (by rw [e3]; exact n4)
  have T0 := lead_target (Term.base k R) (fun _ => rfl) H η (ho := h0) (by simp [Q.tgt])
  have T4 := lead_target (Term.base k R) (fun _ => rfl) H η (ho := h4) (by simp [S.tb])
  have T0' := lead_target (Term.base k (revRouting R)) (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair h4)
    (by change (Γ.g.kind (Γ.g.vtx (Γ.g.pair h4)) == .target || _) = true; simp [S.tb])
  have T4' := lead_target (Term.base k (revRouting R)) (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair h0)
    (by change (_ || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h0))) == .target) = true; rw [Γ.g.pair_invol]; simp [Q.tgt])
  have W := lead_numTerms _ H η _ hr g1 z1 (lead_chain5 (Term.base k R) H η r c T0 L1 L2 L3 T4 V1 V2 V3 V4)
  have hr' : gluonReps (Γ := Γ.rev) = [r] := by
    rw [← hr]
    refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).filter F) (funext fun h => ?_)
    exact congrArg (decide (h < Γ.g.pair h) && ·) (beq_dual (Γ.g.field h) .gluon)
  have W' := lead_numTerms _ (revSplit H) η _ hr' g2 z2
    (lead_chain5 (Term.base k (revRouting R)) (revSplit H) η r c T0' L3' L2' L1' T4' V4' V3' V2' V1')
  have hC : c * (c1 * l1 * c2 * l2 * c3 * l3 * c4) = c * (c4 * l3 * c3 * l2 * c2 * l1 * c1) := by ring
  rw [hC] at W'
  have hsg : lineSign Γ h1 * lineSign Γ h2 * lineSign Γ h3 = 1 := by
    rw [lineSign_eq n1 (by rw [e1]; exact n2), lineSign_eq n2 (by rw [e2]; exact n3), lineSign_eq n3 (by rw [e3]; exact n4), e1, e2, e3, s1, s4]
    cases Γ.side (Γ.g.vtx h2) <;> cases Γ.side (Γ.g.vtx h3) <;> norm_num
  have hrn : (r : ℕ) ≠ Γ.g.nH := r.2.ne
  refine numerator_rev_of_words hK (Term.base k R) (Term.base k (revRouting R)) rfl H η d hoc hoc' S.last (Γ.g.pair_invol h0) Q.tgt S.tb
    (Q.quark h0 (by simp)) S.fb hloops.1 hloops.2 W W' ((fun h => (h _).trans (one_mul _)) (?_ : RevTr H (revSplit H) d _ _ _ 1))
    ((fun h => (h _).trans (one_mul _)) (?_ : RevTr H (revSplit H) d _ _ _ 1))
  · rw [← hsg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hc
    rcases hc with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exact revTr4_metric H (revSplit H) d _ hrn.symm (.inl (by simp [slotAtom, a1, a2, a3, a4])) _ _ _ _ _ _
    · exact revTr4_metric H (revSplit H) d _ hrn (.inl (by simp [slotAtom, a1, a2, a3, a4])) _ _ _ _ _ _
    · exact revTr4_metric H (revSplit H) d _ hrn.symm (.inr (.inl (by simp [slotAtom, a1, a2, a3, a4]))) _ _ _ _ _ _
    · exact revTr4_metric H (revSplit H) d _ hrn (.inr (.inl (by simp [slotAtom, a1, a2, a3, a4]))) _ _ _ _ _ _
    · exact revTr4_metric H (revSplit H) d _ hrn.symm (.inr (.inr (by simp [slotAtom, a1, a2, a3, a4]))) _ _ _ _ _ _
    · exact revTr4_metric H (revSplit H) d _ hrn (.inr (.inr (by simp [slotAtom, a1, a2, a3, a4]))) _ _ _ _ _ _
  · rw [← hsg]
    simp only [List.map_cons, List.map_nil, photonSub]
    refine revTr4_momenta H (revSplit H) d _ (cvec (momentum 1)) (r : ℕ) ?_ _ _ _ _ _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hc
    rcases hc with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      simp [slotAtom, a1, a2, a3, a4, hrn]

/-- **[P4.h13.m7] The numerator of a chain with three vertices**, from its lines and vertices. -/
theorem numerator_rev3 (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) (hpdf : k.pdf = none) (η : ℝ) (d : ℂ)
    {h0 h1 h2 h3 : Fin Γ.g.nH} (ρ : Fin Γ.g.nH → Option (LineRes Γ)) (ρ' : Fin Γ.rev.g.nH → Option (LineRes Γ.rev))
    (hoc : openChain (Term.base k R) = some [h0, h1, h2, h3]) (Q : QChain Γ f h0 [h1, h2, h3])
    (hq : ∀ u g, Γ.g.kind u ≠ .qqg g) {l1 l2 l1' l2' v1 v2 v3 : ℂ} {u1 u2 u1' u2' : List (Chain.Atom (Fin 4 → ℂ))}
    {b1 b2 b3 b1' b2' b3' : Chain.Atom (Fin 4 → ℂ)}
    (L1 : Lead (quarkLineD ((Term.base k R).withRes ρ) H η h1) l1 u1)
    (L1' : Lead (quarkLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) η (Γ.g.pair h1)) l1' u1')
    (L2 : Lead (quarkLineD ((Term.base k R).withRes ρ) H η h2) l2 u2)
    (L2' : Lead (quarkLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) η (Γ.g.pair h2)) l2' u2')
    (V1 : Lead (vertexLineD ((Term.base k R).withRes ρ) .metric [] (Γ.g.vtx h1) ++ ctVertexLineD ((Term.base k R).withRes ρ) H .metric h1) v1 [b1])
    (V1' : Lead (vertexLineD ((Term.base k (revRouting R)).withRes ρ') .metric [] (Γ.rev.g.vtx (Γ.g.pair h0)) ++
      ctVertexLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) .metric (Γ.g.pair h0)) v1 [b1'])
    (V2 : Lead (vertexLineD ((Term.base k R).withRes ρ) .metric [] (Γ.g.vtx h2) ++ ctVertexLineD ((Term.base k R).withRes ρ) H .metric h2) v2 [b2])
    (V2' : Lead (vertexLineD ((Term.base k (revRouting R)).withRes ρ') .metric [] (Γ.rev.g.vtx (Γ.g.pair h1)) ++
      ctVertexLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) .metric (Γ.g.pair h1)) v2 [b2'])
    (V3 : Lead (vertexLineD ((Term.base k R).withRes ρ) .metric [] (Γ.g.vtx h3) ++ ctVertexLineD ((Term.base k R).withRes ρ) H .metric h3) v3 [b3])
    (V3' : Lead (vertexLineD ((Term.base k (revRouting R)).withRes ρ') .metric [] (Γ.rev.g.vtx (Γ.g.pair h2)) ++
      ctVertexLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) .metric (Γ.g.pair h2)) v3 [b3'])
    {s : ℂ} (hs : l1' * l2' * s = l1 * l2)
    (hM : ∃ M : Matrix (Fin 4) (Fin 4) ℂ, (∀ C, flatMatD H d [(C, b3 :: (u2 ++ b2 :: (u1 ++ [b1])))] = C • M) ∧
      RevTr H (revSplit H) d (cvec (momentum 1)) (b3 :: (u2 ++ b2 :: (u1 ++ [b1]))) (b1' :: (u1' ++ b2' :: (u2' ++ [b3']))) s)
    (hP : ∃ M : Matrix (Fin 4) (Fin 4) ℂ, (∀ C, flatMatD H d [(C, (b3 :: (u2 ++ b2 :: (u1 ++ [b1]))).map (photonSub Γ.g.nH))] = C • M) ∧
      RevTr H (revSplit H) d (cvec (momentum 1)) ((b3 :: (u2 ++ b2 :: (u1 ++ [b1]))).map (photonSub Γ.g.nH))
        ((b1' :: (u1' ++ b2' :: (u2' ++ [b3']))).map (photonSub Γ.g.nH)) s) :
    quarkDISNumerator ((Term.base k (revRouting R)).withRes ρ') (revSplit H) η d =
      quarkDISNumerator ((Term.base k R).withRes ρ) H η d := by
  have S := revData_of hD hl Q
  have hst := vtx_step Q
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hst
  obtain ⟨e0, e1, e2⟩ := hst
  have hlast : ([h0, h1, h2, h3] : List (Fin Γ.g.nH)).getLast (by simp) = h3 := rfl
  rw [hlast] at S
  have s1 : Γ.side (Γ.g.vtx h1) = true := by rw [← e0]; exact S.sa
  have s3 : Γ.side (Γ.g.vtx h3) = false := by have := S.sb; rwa [Γ.g.pair_invol] at this
  have hoc1 : openChain ((Term.base k R).withRes ρ) = some [h0, h1, h2, h3] := by
    rw [← hoc]; exact openChain_congr_kin rfl hpdf rfl hpdf
  have hloops := S.loops hD hl (t := (Term.base k R).withRes ρ) (t' := (Term.base k (revRouting R)).withRes ρ') rfl hpdf hoc1 (by
    intro h hh hT a b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · rw [s1] at a; cases a
    · rw [e2, s3] at b; cases b
    · exact hT S.tb)
  have hoc' := openChain_rev hD.wf hD.no_pdfOp (target_unique hD) (t' := (Term.base k (revRouting R)).withRes ρ') rfl hpdf hoc1
  have T0 := lead_target ((Term.base k R).withRes ρ) (fun _ => rfl) H η (ho := h0) (by simp [Q.tgt])
  have T3 := lead_target ((Term.base k R).withRes ρ) (fun _ => rfl) H η (ho := h3) (by simp [S.tb])
  have T0' := lead_target ((Term.base k (revRouting R)).withRes ρ') (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair h3)
    (by change (Γ.g.kind (Γ.g.vtx (Γ.g.pair h3)) == .target || _) = true; simp [S.tb])
  have T3' := lead_target ((Term.base k (revRouting R)).withRes ρ') (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair h0)
    (by change (_ || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h0))) == .target) = true; rw [Γ.g.pair_invol]; simp [Q.tgt])
  have g0 := gluonReps_nil hD hl Q hq
  have g0' : gluonReps (Γ := Γ.rev) = [] := by
    rw [← g0]
    refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).filter F) (funext fun h => ?_)
    exact congrArg (decide (h < Γ.g.pair h) && ·) (beq_dual (Γ.g.field h) .gluon)
  have W := lead_chain4 ((Term.base k R).withRes ρ) H η T0 L1 L2 T3 V1 V2 V3
  have W' := lead_chain4 ((Term.base k (revRouting R)).withRes ρ') (revSplit H) η T0' L2' L1' T3' V3' V2' V1'
  rw [← numTerms_nil _ _ _ _ g0] at W
  rw [← numTerms_nil _ _ _ _ g0'] at W'
  have fin : ∀ {w w' : List (Chain.Atom (Fin 4 → ℂ))} {M : Matrix (Fin 4) (Fin 4) ℂ}, (∀ C, flatMatD H d [(C, w)] = C • M) →
      RevTr H (revSplit H) d (cvec (momentum 1)) w w' s →
      (flatMatD (revSplit H) d [(v1 * l1' * v2 * l2' * v3, w')] * DiracModel4.γ (cvec (momentum 1))).trace =
        (flatMatD H d [(v3 * l2 * v2 * l1 * v1, w)] * DiracModel4.γ (cvec (momentum 1))).trace := by
    intro w w' M hM hR
    rw [hR, hM, hM]
    simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    linear_combination (v1 * v2 * v3 * (M * DiracModel4.γ (cvec (momentum 1))).trace) * hs
  obtain ⟨M, m1, m2⟩ := hM
  obtain ⟨N, n1, n2⟩ := hP
  exact numerator_rev_of_words ⟨Q.kinds4, .inl hq⟩ ((Term.base k R).withRes ρ) ((Term.base k (revRouting R)).withRes ρ') rfl H η d hoc1 hoc'
    S.last (Γ.g.pair_invol h0) Q.tgt S.tb (Q.quark h0 (by simp)) S.fb hloops.1 hloops.2 W W' (fin m1 m2) (fin n1 n2)

/-- **[P4.h13.m8] The numerator of a chain with a current and a current counterterm.** -/
theorem numerator_rev2 (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) (hpdf : k.pdf = none) (hH : H.dir = 0) (η : ℝ) (d : ℂ)
    {h0 h1 h2 : Fin Γ.g.nH} (hoc : openChain (Term.base k R) = some [h0, h1, h2]) (Q : QChain Γ f h0 [h1, h2])
    (hc : [code (Γ.g.kind (Γ.g.vtx h1)), code (Γ.g.kind (Γ.g.vtx h2))] ∈ ([[1, 3], [3, 1]] : List (List (Fin 4)))) :
    quarkDISNumerator (Term.base k (revRouting R)) (revSplit H) η d = quarkDISNumerator (Term.base k R) H η d := by
  have S := revData_of hD hl Q
  have hst := vtx_step Q
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hst
  obtain ⟨e0, e1⟩ := hst
  have n := Q.inner
  have hk := Q.kinds
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n hk
  obtain ⟨n1, n2⟩ := n
  obtain ⟨k1, k2⟩ := hk
  have hlast : ([h0, h1, h2] : List (Fin Γ.g.nH)).getLast (by simp) = h2 := rfl
  rw [hlast] at S
  have s1 : Γ.side (Γ.g.vtx h1) = true := by rw [← e0]; exact S.sa
  have s2 : Γ.side (Γ.g.vtx h2) = false := by have := S.sb; rwa [Γ.g.pair_invol] at this
  have hloops := S.loops hD hl (t := Term.base k R) (t' := Term.base k (revRouting R)) rfl hpdf hoc (by
    intro h hh hT a b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · rw [s1] at a; cases a
    · exact hT S.tb)
  have hoc' := openChain_rev hD.wf hD.no_pdfOp (target_unique hD) (t' := Term.base k (revRouting R)) rfl hpdf hoc
  have hcc : (code (Γ.g.kind (Γ.g.vtx h1)) = 1 ∨ code (Γ.g.kind (Γ.g.vtx h1)) = 3) ∧
      (code (Γ.g.kind (Γ.g.vtx h2)) = 1 ∨ code (Γ.g.kind (Γ.g.vtx h2)) = 3) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hc
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    exacts [⟨.inl a, .inr b⟩, ⟨.inr a, .inl b⟩]
  have hq : ∀ u g, Γ.g.kind u ≠ .qqg g := by
    intro u g hg
    have hu := Q.cover u (by rw [hg]; simp)
    have hz : code (Γ.g.kind u) = 0 := by rw [hg]; rfl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rcases hcc.1 with h | h <;> rw [hz] at h <;> cases h
    · rcases hcc.2 with h | h <;> rw [hz] at h <;> cases h
  obtain ⟨c1, V1, V1'⟩ := photon_rev k R H (o := h1) (p' := Γ.g.pair h0) e0 (fun _ => none) (fun _ => none)
    (hcc.1.imp (kind_of_code k1).2.1 (kind_of_code k1).2.2.2)
  obtain ⟨c2, V2, V2'⟩ := photon_rev k R H (o := h2) (p' := Γ.g.pair h1) e1 (fun _ => none) (fun _ => none)
    (hcc.2.imp (kind_of_code k2).2.1 (kind_of_code k2).2.2.2)
  obtain ⟨l1, x1, L1, L1'⟩ := line_rev k R H hH η n1 (by rw [e1]; exact n2)
  have hsg : lineSign Γ h1 = 1 := by rw [lineSign_eq n1 (by rw [e1]; exact n2), e1, s1, s2]; simp
  rw [hsg, one_smul] at L1'
  have T0 := lead_target (Term.base k R) (fun _ => rfl) H η (ho := h0) (by simp [Q.tgt])
  have T2 := lead_target (Term.base k R) (fun _ => rfl) H η (ho := h2) (by simp [S.tb])
  have T0' := lead_target (Term.base k (revRouting R)) (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair h2)
    (by change (Γ.g.kind (Γ.g.vtx (Γ.g.pair h2)) == .target || _) = true; simp [S.tb])
  have T2' := lead_target (Term.base k (revRouting R)) (fun _ => rfl) (revSplit H) η (ho := Γ.g.pair h0)
    (by change (_ || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h0))) == .target) = true; rw [Γ.g.pair_invol]; simp [Q.tgt])
  have g0 := gluonReps_nil hD hl Q hq
  have g0' : gluonReps (Γ := Γ.rev) = [] := by
    rw [← g0]
    refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).filter F) (funext fun h => ?_)
    exact congrArg (decide (h < Γ.g.pair h) && ·) (beq_dual (Γ.g.field h) .gluon)
  have W := lead_chain3 (Term.base k R) H η T0 L1 T2 V1 V2
  have W' := lead_chain3 (Term.base k (revRouting R)) (revSplit H) η T0' L1' T2' V2' V1'
  rw [← numTerms_nil _ _ _ _ g0] at W
  rw [← numTerms_nil _ _ _ _ g0', show c1 * l1 * c2 = c2 * l1 * c1 by ring] at W'
  refine numerator_rev_of_words ⟨Q.kinds4, .inl hq⟩ (Term.base k R) (Term.base k (revRouting R)) rfl H η d hoc hoc'
    S.last (Γ.g.pair_invol h0) Q.tgt S.tb (Q.quark h0 (by simp)) S.fb hloops.1 hloops.2 W W'
    ((fun h => (h _).trans (one_mul _)) (?_ : RevTr H (revSplit H) d _ _ _ 1))
    ((fun h => (h _).trans (one_mul _)) (?_ : RevTr H (revSplit H) d _ _ _ 1))
  · exact revTr_one H (revSplit H) d _ Γ.g.nH (L := []) (M := [x1]) (R := []) (L' := []) (M' := [x1]) (R' := []) (l := 1) (m := 1) (r := 1)
      ⟨0, rfl⟩ (by simp [sl]) (by simp [sl]) (by simp [sl]) (by ring)
  · simp only [List.map_cons, List.map_nil, photonSub, ite_true, List.cons_append, List.nil_append]
    exact revTr_av H (revSplit H) d _ (L := [cvec (momentum 1), x1, cvec (momentum 1)]) (L' := [cvec (momentum 1), x1, cvec (momentum 1)])
      ⟨1, rfl⟩ (by simp [sl])

end

end DISFact.GE
