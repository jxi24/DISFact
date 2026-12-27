import DISFact.Assembly.OrderTwoRegions

/-!
# [P4.h10.b] Vanishing region terms at order two

The virtual struck-line self-energy: the uncut quark line next to the self-energy has the momentum
of the cut quark line, so the graph is an on-shell insertion [GE.E27b], for every routing.
-/

namespace DISFact

namespace OrderTwo

open CutGraph DISFact.GE

/-- **[P4.h10.b.1a]** Conservation at a trivalent vertex without photon. -/
theorem routing_trivalent {nf : ℕ} {Γ : CutGraph nf} (R : MomentumRouting Γ) {v : Fin Γ.g.nV}
    {a b c : Fin Γ.g.nH} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hat : ∀ z, Γ.g.vtx z = v ↔ z = a ∨ z = b ∨ z = c)
    (hv : (Γ.g.kind v).photonFlavor = none) :
    (∀ j, R.loopCoeff a j + R.loopCoeff b j + R.loopCoeff c j = 0) ∧
      R.qCoeff a + R.qCoeff b + R.qCoeff c = 0 := by
  have hset : Γ.g.halfEdgesAt v = {a, b, c} := by
    ext z; simp [FGraph.halfEdgesAt, hat z]
  constructor
  · intro j
    have h := congrFun (R.cons_loop v) j
    rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
    simp only [Pi.add_apply, Pi.zero_apply] at h
    omega
  · have h := R.cons_q v
    rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
    simp only [qSource, hv, Option.isSome_none] at h
    simp at h
    omega

/-- **[P4.h10.b.1b]** Two trivalent vertices joined by two lines `i – i'` and `g – g'`: the momentum
entering by `e` leaves by `e'`. -/
theorem routing_selfEnergy {nf : ℕ} {Γ : CutGraph nf} (R : MomentumRouting Γ) {x y : Fin Γ.g.nV}
    {e i g e' i' g' : Fin Γ.g.nH} (h1 : e ≠ i) (h2 : e ≠ g) (h3 : i ≠ g) (h1' : e' ≠ i')
    (h2' : e' ≠ g') (h3' : i' ≠ g') (hx : ∀ z, Γ.g.vtx z = x ↔ z = e ∨ z = i ∨ z = g)
    (hy : ∀ z, Γ.g.vtx z = y ↔ z = e' ∨ z = i' ∨ z = g')
    (hxk : (Γ.g.kind x).photonFlavor = none) (hyk : (Γ.g.kind y).photonFlavor = none)
    (hi : Γ.g.pair i = i') (hg : Γ.g.pair g = g') :
    (∀ j, R.loopCoeff e j = R.loopCoeff (Γ.g.pair e') j) ∧
      R.qCoeff e = R.qCoeff (Γ.g.pair e') := by
  obtain ⟨lx, qx⟩ := routing_trivalent R h1 h2 h3 hx hxk
  obtain ⟨ly, qy⟩ := routing_trivalent R h1' h2' h3' hy hyk
  constructor
  · intro j
    have a := lx j
    have b := ly j
    rw [← hi, ← hg, R.pair_loop, R.pair_loop] at b
    rw [R.pair_loop]
    simp only [Pi.neg_apply] at b ⊢
    omega
  · rw [← hi, ← hg, R.pair_q, R.pair_q] at qy
    rw [R.pair_q]
    omega

/-- **[P4.h10.b.1c]** Without `ctQuark` vertices there is no residue term [GE.E27r]. -/
theorem struckCt_eq_none {nf : ℕ} {Γ : CutGraph nf} (h : ∀ v f j, Γ.g.kind v ≠ .ctQuark f j)
    (t : Term Γ) : struckCt t = none := by
  unfold struckCt
  split
  · refine if_neg fun hc => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩ <;> split at hc <;>
      first
      | exact absurd (by assumption) (h _ _ _)
      | cases hc
  · rfl

/-- **[P4.h10.b.1d]** The virtual struck-line self-energy is an on-shell insertion [GE.E27b] for
every routing. -/
theorem onShellInsertion_of_struck {nf : ℕ} {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf} {b anti : Bool}
    (H : HasSkel Γ V F ((OrderTwoShape.struck (some b)).next anti) true ![true, true, false, b, b])
    (t : Term Γ) : onShellInsertion t = true := by
  have pinv := Γ.g.pair_invol
  have hVi := H.bij.injective
  have hx : Γ.g.kind (V 3) = .qqg (F 2) := H.kind 3
  have hy : Γ.g.kind (V 4) = .qqg (F 3) := H.kind 4
  have k1 : Γ.g.kind (V 1) = .current (F 0) := H.kind 1
  have k2 : Γ.g.kind (V 2) = .current (F 1) := H.kind 2
  have s1 : Γ.side (V 1) = true := H.side 1
  have s2 : Γ.side (V 2) = false := H.side 2
  have s3 : Γ.side (V 3) = b := H.side 3
  have s4 : Γ.side (V 4) = b := H.side 4
  obtain ⟨q, a, g, hqv, hav, hgv, hqf, haf, hgf, hat⟩ := orderOne_qqg_legs hwf hx
  obtain ⟨q', a', g', hqv', hav', hgv', hqf', haf', hgf', hat'⟩ := orderOne_qqg_legs hwf hy
  have hx' : ∀ z, Γ.g.vtx z = V 3 ↔ z = q ∨ z = a ∨ z = g := fun z =>
    ⟨hat z, by rintro (rfl | rfl | rfl) <;> assumption⟩
  have hy' : ∀ z, Γ.g.vtx z = V 4 ↔ z = q' ∨ z = a' ∨ z = g' := fun z =>
    ⟨hat' z, by rintro (rfl | rfl | rfl) <;> assumption⟩
  have e1 : q ≠ a := by rintro rfl; rw [hqf] at haf; cases haf
  have e2 : q ≠ g := by rintro rfl; rw [hqf] at hgf; cases hgf
  have e3 : a ≠ g := by rintro rfl; rw [haf] at hgf; cases hgf
  have e1' : q' ≠ a' := by rintro rfl; rw [hqf'] at haf'; cases haf'
  have e2' : q' ≠ g' := by rintro rfl; rw [hqf'] at hgf'; cases hgf'
  have e3' : a' ≠ g' := by rintro rfl; rw [haf'] at hgf'; cases hgf'
  have pq := H.quark 2 q hqv hqf
  have pa := H.anti 2 a hav haf
  have pg : Γ.g.vtx (Γ.g.pair g) = V 4 := H.gluX g hgv hgf
  have pq' := H.quark 3 q' hqv' hqf'
  have pa' := H.anti 3 a' hav' haf'
  have hgg : Γ.g.pair g = g' := by
    have hd := hwf.dual g
    rw [hgf] at hd
    rcases hat' _ pg with h | h | h
    · rw [h, hqf'] at hd; cases hd
    · rw [h, haf'] at hd; cases hd
    · exact h
  have hxk : (Γ.g.kind (V 3)).photonFlavor = none := by rw [hx]; rfl
  have hyk : (Γ.g.kind (V 4)).photonFlavor = none := by rw [hy]; rfl
  -- `e` at `x` from the current `V 1`, `e'` at `y` to the current `V 2`
  have key : ∀ e i e' i' : Fin Γ.g.nH, e ≠ i → e ≠ g → i ≠ g → e' ≠ i' → e' ≠ g' → i' ≠ g' →
      (∀ z, Γ.g.vtx z = V 3 ↔ z = e ∨ z = i ∨ z = g) →
      (∀ z, Γ.g.vtx z = V 4 ↔ z = e' ∨ z = i' ∨ z = g') → Γ.g.pair i = i' →
      Γ.g.field e ≠ .eikonal → Γ.g.field (Γ.g.pair e') ≠ .eikonal →
      Γ.g.vtx (Γ.g.pair e) = V 1 → Γ.g.vtx (Γ.g.pair e') = V 2 → onShellInsertion t = true := by
    intro e i e' i' h1 h2 h3 h1' h2' h3' hxe hye hii fe fe' p1 p2
    have hev : Γ.g.vtx e = V 3 := (hxe e).2 (.inl rfl)
    have hev' : Γ.g.vtx e' = V 4 := (hye e').2 (.inl rfl)
    obtain ⟨hl, hq⟩ := routing_selfEnergy t.route h1 h2 h3 h1' h2' h3' hxe hye hxk hyk hii hgg
    cases b
    · -- both vertices on the right: `e` is cut, the line to `V 2` is not
      exact CtGraphs.onShellInsertion_of_matching_quark_lines t (Γ.g.pair e') e
        (by simp [Canon.isCut, pinv, p2, hev', s2, s4]) (by simp [Canon.isCut, hev, p1, hx, k1, s3, s1])
        (by rw [p2, k2]; simp) (by rw [pinv, hev', hy]; simp) fe' fe (fun j => (hl j).symm) hq.symm
    · exact CtGraphs.onShellInsertion_of_matching_quark_lines t e (Γ.g.pair e')
        (by simp [Canon.isCut, hev, p1, s1, s3])
        (by simp [Canon.isCut, pinv, p2, hev', hy, k2, s2, s4])
        (by rw [hev, hx]; simp) (by rw [p1, k1]; simp) fe fe' hl hq
  cases anti
  · -- flow `V 1 → x → y → V 2`
    have pq4 : Γ.g.vtx (Γ.g.pair q) = V 4 := pq
    have hqa : Γ.g.pair q = a' := by
      have hd := hwf.dual q
      rw [hqf] at hd
      rcases hat' _ pq4 with h | h | h
      · rw [h, hqf'] at hd; cases hd
      · exact h
      · rw [h, hgf'] at hd; cases hd
    exact key a q q' a' e1.symm e3 e2 e1' e2' e3'
      (fun z => by rw [hx' z]; tauto) hy' hqa (by rw [haf]; simp)
      (by rw [hwf.dual, hqf']; simp [FieldKind.dual]) pa pq'
  · -- flow `V 2 → y → x → V 1`
    have pa4 : Γ.g.vtx (Γ.g.pair a) = V 4 := pa
    have haq : Γ.g.pair a = q' := by
      have hd := hwf.dual a
      rw [haf] at hd
      rcases hat' _ pa4 with h | h | h
      · exact h
      · rw [h, haf'] at hd; cases hd
      · rw [h, hgf'] at hd; cases hd
    exact key q a a' q' e1 e2 e3 e1'.symm e3' e2' hx' (fun z => by rw [hy' z]; tauto) haq
      (by rw [hqf]; simp) (by rw [hwf.dual, haf']; simp [FieldKind.dual]) pq pa'

/-- **[P4.h10.b.1] The virtual struck-line self-energy vanishes:** its dim-reg value and its region
sum are scaleless, hence `0` ([GE.E27b]), at every `Q` and `ε`. -/
theorem evalD_struck_virtual {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin th.nf}
    {b anti : Bool}
    (H : HasSkel Γ V F ((OrderTwoShape.struck (some b)).next anti) true ![true, true, false, b, b])
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T Γ i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μr A) ε) = 0 := by
  refine CtGraphs.evalD_disExpr_and_regions_of_onShellInsertion ct T i x Q μr ε
    (fun R _ => onShellInsertion_of_struck hwf H _) (struckCt_eq_none fun v f j => ?_)
  obtain ⟨k, rfl⟩ := H.bij.surjective v
  rw [H.kind]
  fin_cases k <;> simp [skelKind]

end OrderTwo

end DISFact
