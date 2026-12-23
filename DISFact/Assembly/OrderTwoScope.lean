import DISFact.Assembly.OrderTwoZeros
import DISFact.Graphs.LowOrderBubble

/-!
# [P4.h10.b] Vertices off the quark lines of the target

The dim-reg evaluator [GE.E26] is `0` on a DIS term with a non-target vertex that no quark line from
the target reaches (outside [GE.E24], [GE.E24n], [GE.E24u], [GE.E24g1]). At order two this covers the
quark tadpoles, whose true value is `0` by colour (`tr tᵃ = 0`), and the gluon-target graphs, which
are not in the evaluator's scope (B94 item 7).
-/

namespace DISFact

namespace OrderTwo

open CutGraph DISFact.GE

/-- **[P4.h10.b.2a]** The quark walk [GE.E12a] stays in a set `C` of vertices closed under the quark
flow (up to the target). -/
theorem walkQuark_mem {nf : ℕ} {Γ : CutGraph nf} (C : Fin Γ.g.nV → Prop)
    (hC : ∀ h f, Γ.g.field h = .quark f → (Γ.g.kind (Γ.g.vtx h) = .target ∨ C (Γ.g.vtx h)) →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨ C (Γ.g.vtx (Γ.g.pair h))) :
    ∀ (n : ℕ) (h : Fin Γ.g.nH), (Γ.g.kind (Γ.g.vtx h) = .target ∨ C (Γ.g.vtx h)) →
      ∀ e ∈ walkQuark n h, C (Γ.g.vtx e) := by
  intro n
  induction n with
  | zero => intro h _ e he; simp [walkQuark] at he
  | succ n ih =>
    intro h hh e he
    unfold walkQuark at he
    split at he
    · rename_i h' hn
      have hCh' : C (Γ.g.vtx h') := by
        unfold nextQuark at hn
        simp only at hn
        split at hn
        · cases hn
        · rename_i hnt
          split at hn
          · rename_i f hf
            rw [(findField_spec' _ _ _ hn).1]
            exact (hC h f hf hh).resolve_left hnt
          · cases hn
      rcases List.mem_cons.1 he with rfl | he
      · exact hCh'
      · exact ih h' (.inr hCh') e he
    · simp at he

/-- **[P4.h10.b.2] Off-chain vertices:** if the quark flow from the target stays in `C` and a
non-target vertex `v ∉ C` is no three-gluon vertex, the dim-reg value of the DIS graph and its
region sum are `0`: no chain construction of the evaluator accepts any of the terms. -/
theorem evalD_eq_zero_of_offChain {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (C : Fin Γ.g.nV → Prop)
    (hC : ∀ h f, Γ.g.field h = .quark f → (Γ.g.kind (Γ.g.vtx h) = .target ∨ C (Γ.g.vtx h)) →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨ C (Γ.g.vtx (Γ.g.pair h)))
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v ≠ .target) (hvg : Γ.g.kind v ≠ .ggg) (hvC : ¬ C v)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  have hoff : ∀ vT h0, ((Γ.g.kind vT == .target) = true) → h0 ∈ hList Γ vT →
      ¬ ∃ e ∈ walkQuark Γ.g.nH h0, Γ.g.vtx e = v := by
    rintro vT h0 hT h0m ⟨e, he, hev⟩
    have h0v : Γ.g.vtx h0 = vT := by simpa [hList] using h0m
    refine hvC (hev ▸ walkQuark_mem C hC _ h0 (.inl ?_) e he)
    rw [h0v]; exact eq_of_beq hT
  refine CtGraphs.evalD_disExpr_and_regions_of_routing ct T i x Q μr ε (fun _ => True) (by simp) ?_
  intro t _ hk hp
  have hc (u : Term Γ) : openChain u = none := by
    unfold openChain
    split
    · rfl
    · rename_i vT hvT
      split
      · rfl
      · rename_i h0 hh0
        rw [ite_eq_right_iff]
        intro hh
        exfalso
        have hall := (Bool.and_eq_true _ _ ▸ hh).2
        rw [List.all_eq_true] at hall
        have hval := hall v (List.mem_finRange v)
        rw [Bool.or_eq_true, Bool.and_eq_true] at hval
        rcases hval with h | ⟨h, -⟩
        · exact hv (eq_of_beq h)
        · obtain ⟨e, he, hev⟩ := List.any_eq_true.1 h
          exact hoff vT h0 (List.find?_some (p := fun v => Γ.g.kind v == .target) hvT) (List.mem_of_find?_eq_some hh0)
            ⟨e, he, eq_of_beq hev⟩
  have hm : openChains t = none := by
    unfold openChains
    split
    · rfl
    · rename_i vT hvT
      rw [ite_eq_right_iff]
      intro hh
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ hh).2
      rw [List.all_eq_true] at hall
      have hval := hall v (List.mem_finRange v)
      rw [Bool.or_eq_true, Bool.and_eq_true] at hval
      rcases hval with h | ⟨h, -⟩
      · exact hv (eq_of_beq h)
      · obtain ⟨hs, hhs, h⟩ := List.any_eq_true.1 h
        obtain ⟨h0, hh0, rfl⟩ := List.mem_map.1 hhs
        obtain ⟨e, he, hev⟩ := List.any_eq_true.1 h
        exact hoff vT h0 (List.find?_some (p := fun v => Γ.g.kind v == .target) hvT) (List.mem_filter.1 hh0).1 ⟨e, he, eq_of_beq hev⟩
  have hpair : pairChain t = none := by
    simp [pairChain, hc]
  have hg : openChainG t = none := by
    unfold openChainG
    split
    · rfl
    · rename_i vT hvT
      split
      · rfl
      · rename_i h0 hh0
        rw [ite_eq_right_iff]
        intro hh
        exfalso
        have hall := (Bool.and_eq_true _ _ ▸ hh).2
        rw [List.all_eq_true] at hall
        have hval := hall v (List.mem_finRange v)
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hval
        rcases hval with (h | ⟨h, -⟩) | h
        · exact hv (eq_of_beq h)
        · obtain ⟨e, he, hev⟩ := List.any_eq_true.1 h
          exact hoff vT h0 (List.find?_some (p := fun v => Γ.g.kind v == .target) hvT) (List.mem_of_find?_eq_some hh0)
            ⟨e, he, eq_of_beq hev⟩
        · simp [gggTargetFed, hvg] at h
  rw [termEvalD_of_pdfCt_none _ _ hp]
  refine CtGraphs.termEvalDBare_eq_zero_of_termEvalDAt t ?_ (fun hard dir lsq ℓ η e => by
    simp [termEvalDBlobAt, preIntegrandD, preIntegrandMCD, preIntegrandPPD, preIntegrandGD, hk, hc,
      hm, hpair, hg, LF.minusValue_zero]) ε
  intro r hard dir lsq ℓ η e
  replace hk : (t.withRes r).kin.pdf = none := hk
  replace hc : openChain (t.withRes r) = none := hc _
  replace hm : openChains (t.withRes r) = none := hm
  replace hpair : pairChain (t.withRes r) = none := hpair
  replace hg : openChainG (t.withRes r) = none := hg
  simp [termEvalDAt, preIntegrandD, preIntegrandMCD, preIntegrandPPD, preIntegrandGD, hk, hc, hm,
    hpair, hg, LF.minusValue_zero]

/-- **[P4.h10.b.3] Skeleton form of [P4.h10.b.2]:** `C` lists vertices of the skeleton that contain
every vertex after the target and are closed under the quark flow, and miss the `qqg` vertex `y`. -/
theorem evalD_eq_zero_of_skel {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hwf : Γ.g.WellFormed)
    {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin th.nf} {n : Fin 4 → Fin 5} {J : Bool}
    {s : Fin 5 → Bool} (H : HasSkel Γ V F n J s) (C : Fin 5 → Bool)
    (h1 : ∀ i : Fin 4, skelPrev n i = 0 → C i.succ = true)
    (h2 : ∀ i : Fin 4, C i.succ = true → n i = 0 ∨ C (n i) = true) (h0 : C 0 = false)
    (h4 : C 4 = false) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  have hVi := H.bij.injective
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  have hy : Γ.g.kind (V 4) = .qqg (F 3) := H.kind 4
  refine evalD_eq_zero_of_offChain ct T (fun w => ∃ k, w = V k ∧ C k = true) ?_ (V 4)
    (by rw [hy]; simp) (by rw [hy]; simp) ?_ i x Q μr ε
  · intro h f hf hh
    obtain ⟨k, hk⟩ := H.bij.surjective (Γ.g.vtx h)
    cases k using Fin.cases with
    | zero =>
      -- a quark leg of the target ends at the antiquark half-edge of a vertex after the target
      obtain ⟨w, hw⟩ := H.bij.surjective (Γ.g.vtx (Γ.g.pair h))
      cases w using Fin.cases with
      | zero => exact .inl (by rw [← hw]; exact hT)
      | succ j =>
        have hfp : Γ.g.field (Γ.g.pair h) = .antiquark f := by rw [hwf.dual, hf]; rfl
        obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F j
        have hm := field_mem hwf (v := V j.succ) (by rw [H.kind]; exact hs)
          (fun a => by rw [H.kind]; exact hp a) hw.symm
        have ha : Γ.g.field (Γ.g.pair h) = .antiquark (F j) := by
          rcases hall _ hm with h' | h' | ⟨h', -⟩
          · rw [hfp] at h'; cases h'
          · exact h'
          · rw [hfp] at h'; cases h'
        have hv := H.anti j _ hw.symm ha
        rw [Γ.g.pair_invol, ← hk] at hv
        exact .inr ⟨j.succ, hw.symm, h1 j (hVi hv).symm⟩
    | succ j =>
      have hCj : C j.succ = true := by
        rcases hh with hh | ⟨k', hk', hCk⟩
        · rw [← hk, H.kind] at hh; exact absurd hh (skelKind_succ_ne F j)
        · rw [hVi (hk.trans hk')]; exact hCk
      obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F j
      have hm := field_mem hwf (v := V j.succ) (by rw [H.kind]; exact hs)
        (fun a => by rw [H.kind]; exact hp a) hk.symm
      have hq : Γ.g.field h = .quark (F j) := by
        rcases hall _ hm with h' | h' | ⟨h', -⟩
        · exact h'
        · rw [hf] at h'; cases h'
        · rw [hf] at h'; cases h'
      have hv := H.quark j h hk.symm hq
      rcases h2 j hCj with h' | h'
      · exact .inl (by rw [hv, h']; exact hT)
      · exact .inr ⟨_, hv, h'⟩
  · rintro ⟨k, hk, hCk⟩
    rw [← hVi hk, h4] at hCk; cases hCk

/-- **[P4.h10.b.4] Quark tadpoles vanish.** The true reason is colour, `tr tᵃ = 0` on the loop with
one gluon; in the evaluator the loop is off the quark line of the target. -/
theorem evalD_tadpole {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin th.nf}
    {m anti J : Bool} {s : Fin 5 → Bool}
    (H : HasSkel Γ V F ((OrderTwoShape.tadpole m).next anti) J s)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  cases m
  · exact evalD_eq_zero_of_skel ct T hwf H ![false, true, false, true, false]
      (by cases anti <;> decide) (by cases anti <;> decide) rfl rfl i x Q μr ε
  · exact evalD_eq_zero_of_skel ct T hwf H ![false, false, true, true, false]
      (by cases anti <;> decide) (by cases anti <;> decide) rfl rfl i x Q μr ε

/-- **[P4.h10.b.5] Gluon-target graphs are outside the evaluator's scope** (B94 item 7): with gluon
target legs only, no quark line starts at the target, and the dim-reg value is `0`. This is not a
physical zero. -/
theorem evalD_gluonTarget {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin th.nf}
    {S : OrderTwoShape} (hS : S = .gluonLadder ∨ S = .gluonBox) {anti J : Bool}
    {s : Fin 5 → Bool} (H : HasSkel Γ V F (S.next anti) J s)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  rcases hS with rfl | rfl
  · exact evalD_eq_zero_of_skel ct T hwf H (fun _ => false)
      (by cases anti <;> decide) (by cases anti <;> decide) rfl rfl i x Q μr ε
  · exact evalD_eq_zero_of_skel ct T hwf H (fun _ => false)
      (by cases anti <;> decide) (by cases anti <;> decide) rfl rfl i x Q μr ε

/-- **[P4.h10.a.d14]** The shapes whose region terms the evaluator does not send to `0`. -/
def OrderTwoShape.live : OrderTwoShape → Bool
  | .ladder | .outer _ _ | .struck none | .wilson _ => true
  | _ => false

/-- **[P4.h10] Region sums of the order-two DIS graphs:** a graph `Γ ∈ disGraphs nf 2` either has a
vanishing region sum (no region, a quark tadpole [P4.h10.b.4], a virtual struck-line self-energy
[P4.h10.b.1], or a gluon-target graph, outside the evaluator's scope [P4.h10.b.5]), or is a
relabelling of a ladder, a vertex or interference graph, a real struck-line emission, a graph with
two target gluons, a current-counterterm triangle, or the struck line with a `ctQuark` insertion.
The PDF counterterms of `regionTermValue` are not included: they cancel in the sum over graphs
([P4.d1.2]). -/
theorem sum_regionTerm_two_eq_zero_or {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 2) :
    (∀ (i : StructFn) (x Q μr : ℝ) (ε : ℂ),
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0) ∨
    (∃ (S : OrderTwoShape) (f f' : Fin th.nf) (anti : Bool), S.live = true ∧
      Γ ∈ CtGraphs.labellings (S.graph f f' anti) ∧ ∃ V, HasSkel Γ V (S.flav f f') (S.next anti)
        S.joined ![true, true, false, S.sides.1, S.sides.2]) ∨
    (∃ f, Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.ctCurrentRight f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentLeft f) ∨
      Γ ∈ CtGraphs.labellings (CtGraphs.antiCtCurrentRight f)) ∨
    ∃ f left anti, Γ ∈ CtGraphs.labellings (ctStruck f left anti) := by
  have hD : Γ.IsDIS := ((Set.Finite.mem_toFinset _).mp hΓ).1
  rcases isEmpty_or_nonempty (Region Γ) with hR | ⟨⟨R⟩⟩
  · exact .inl fun _ _ _ _ _ => Fintype.sum_empty _
  rcases orderTwo_classification hΓ R with ⟨S, f, f', anti, hm, V, H, -⟩ | h | h
  · cases hS : S.live
    · left
      intro i x Q μr ε
      rcases S with _ | ⟨m, s⟩ | (_ | b) | c | m | _ | _
      · cases hS
      · cases hS
      · cases hS
      · exact (evalD_struck_virtual ct T hD.wf H i x Q μr ε).2
      · cases hS
      · exact (evalD_tadpole ct T hD.wf H i x Q μr ε).2
      · exact (evalD_gluonTarget ct T hD.wf (.inl rfl) H i x Q μr ε).2
      · exact (evalD_gluonTarget ct T hD.wf (.inr rfl) H i x Q μr ε).2
    · exact .inr (.inl ⟨S, f, f', anti, hS, hm, V, H⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end OrderTwo

end DISFact
