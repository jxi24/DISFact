import DISFact.Assembly.HardKernelCtRelabel
import DISFact.Assembly.HardKernelQuark
import DISFact.Assembly.OrderTwoSum
import DISFact.Assembly.UVCtCurrentLimit
import DISFact.Assembly.UVStruckCtValue
import DISFact.Assembly.AssemblyBornClassify

/-!
# The partonic side at order two: counterterms, residue and the full quark kernel (P4.h13, P4.h14.d)

* `mem_labellings_ct`: an order-two DIS graph of a quark target with a counterterm is a labelling of `ctCurrentLeft`,
  `ctCurrentRight`, `ctCutLeft`, `ctCutRightG`, or its counterterm is gluonic;
* `sum_oneCut_ct`: the one-cut graphs with a counterterm sum to `e_f² (2 ct(ctCurrent) − ct(ctQuark))`;
* `pair_partonicDISOrderTwo`: with the residue [G.37.E22] the order-two coefficient [G.37.E35] is `e_f²` times real emission,
  both vertices and `2 (ct(ctCurrent) − ct(ctQuark))`, which is `0` near `ε = 0` by [H2.w];
* `eventually_pair_quarkKernel`: subtracting `ρ^{−2ε} Z¹` leaves `e_f²` times `HardKernel.quarkKernel` [P4.h14.d].
The counterterms cancel on the DIS side alone.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

-- as in `HardKernelVertexAgree.lean`: do not unfold the set of labellings of a concrete graph
attribute [local irreducible] CtGraphs.labellings

/-! ### Classification of the graphs with a counterterm -/

/-- **[P4.h13.y40]** The target legs of a quark target [G.37]. -/
theorem legs_cases {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h : Fin Γ.g.nH}
    (hh : Γ.g.kind (Γ.g.vtx h) = .target) :
    (Γ.g.field h = .quark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = true) ∨
      (Γ.g.field h = .antiquark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = false) := by
  unfold partonicTreeLegs at hl
  dsimp only at hl
  have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
      ({((Parton.quark f).toField, true), ((Parton.quark f).toField.dual, false)} :
        Multiset (FieldKind nf × Bool)) := by
    rw [← hl]
    exact Multiset.mem_coe.2 (List.mem_map.2 ⟨h, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hh⟩, rfl⟩)
  simpa [Parton.toField, FieldKind.dual, Prod.ext_iff] using hm

/-- **[P4.h13.y41]** The leg left of the cut is a quark of flavour `f`. -/
theorem field_of_legs {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h : Fin Γ.g.nH}
    (hh : Γ.g.kind (Γ.g.vtx h) = .target) (hs : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true) : Γ.g.field h = .quark f := by
  rcases legs_cases hl hh with ⟨a, -⟩ | ⟨-, b⟩
  · exact a
  · rw [hs] at b; cases b

/-- **[P4.h13.y42]** One leg per side. -/
theorem keep_of_legs {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) : Keep Γ := by
  rw [keep_iff]
  rintro s a ⟨⟨a1, a2⟩, -⟩ b ⟨⟨b1, b2⟩, -⟩
  have hnd : (((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).map
      fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))).Nodup := by
    have hl' := hl
    unfold partonicTreeLegs at hl'
    dsimp only at hl'
    rw [← Multiset.coe_nodup, hl']
    simp
  have hm : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      h ∈ (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target := fun h hh =>
    List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hh⟩
  refine List.inj_on_of_nodup_map hnd (hm a a1) (hm b b1) ?_
  rcases legs_cases hl a1 with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases legs_cases hl b1 with ⟨x', y'⟩ | ⟨x', y'⟩
  · rw [x, y, x', y']
  · rw [a2] at y; rw [b2, y] at y'; cases y'
  · rw [a2] at y; rw [b2, y] at y'; cases y'
  · rw [x, y, x', y']

/-- **[P4.h13.y43] Classification:** an order-two DIS graph of a quark target with a counterterm vertex is a labelling
of a `ctCurrent` or a cut-line `ctQuark` graph of the same flavour, or its counterterm is gluonic. -/
theorem mem_labellings_ct (hΓ : Γ ∈ disGraphs nf 2) {f : Fin nf} (hlegs : partonicTreeLegs Γ (.quark f))
    (hct : hasCt (Γ := Γ) = true) :
    (Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f) ∨ Γ ∈ labellings (ctCutLeft f) ∨
      Γ ∈ labellings (ctCutRightG f)) ∨
    ∃ v, (Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1) ∧ ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0 := by
  have hD : Γ.IsDIS := ((Set.Finite.mem_toFinset _).mp hΓ).1
  have hkeep := keep_of_legs hlegs
  have tr : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → partonicTreeLegs Γ₀ (.quark f) := by
    intro Γ₀ hm
    obtain ⟨σV, σH, e⟩ := exists_relabel_of_mem hm
    rw [e] at hlegs
    exact (partonicTreeLegs_relabel (.quark f) σV σH).1 hlegs
  obtain ⟨v, hv, hpow⟩ := ctVertex_of_mem_disGraphs_two hΓ hct
  rcases hv with ⟨g, hv | hv⟩ | hv
  · left
    rcases mem_labellings_of_ctCurrent hD hkeep v g hv hpow with h | h | h | h
    · have e : FieldKind.quark g = FieldKind.quark f := field_of_legs (tr h) (h := (0 : Fin 6)) rfl rfl
      rw [FieldKind.quark.inj e] at h
      exact .inl h
    · have e : FieldKind.quark g = FieldKind.quark f := field_of_legs (tr h) (h := (0 : Fin 6)) rfl rfl
      rw [FieldKind.quark.inj e] at h
      exact .inr (.inl h)
    · have e : FieldKind.antiquark g = FieldKind.quark f := field_of_legs (tr h) (h := (0 : Fin 6)) rfl rfl
      cases e
    · have e : FieldKind.antiquark g = FieldKind.quark f := field_of_legs (tr h) (h := (0 : Fin 6)) rfl rfl
      cases e
  · left
    obtain ⟨left, anti, h⟩ := mem_labellings_ctStruck hD hkeep v g hv hpow
    have e0 := field_of_legs (tr h) (h := (0 : Fin 8)) rfl rfl
    cases anti
    · have e : FieldKind.quark g = FieldKind.quark f := e0
      rw [FieldKind.quark.inj e] at h
      cases left
      · rw [(ctStruck_eq f).2] at h
        exact .inr (.inr (.inr h))
      · rw [(ctStruck_eq f).1] at h
        exact .inr (.inr (.inl h))
    · have e : FieldKind.antiquark g = FieldKind.quark f := e0
      cases e
  · exact .inr ⟨v, hv, hpow⟩

/-! ### Sum over the classes with a counterterm -/

/-- **[P4.h13.y44]** A kind and side of a vertex is the same for every labelling. -/
theorem hasSideVtx_of_mem {Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) (k : VertexKind nf) (s : Bool) :
    HasSideVtx Γ k s ↔ HasSideVtx Γ₀ k s := by
  obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem h
  exact hasSideVtx_relabel ..

/-- **[P4.h13.y44]** Classes told apart by a vertex. -/
theorem disjoint_of_side {Γ₁ Γ₂ : CutGraph nf} (k : VertexKind nf) (s : Bool) (h1 : HasSideVtx Γ₁ k s)
    (h2 : ¬ HasSideVtx Γ₂ k s) : Disjoint (labellings Γ₁) (labellings Γ₂) :=
  Finset.disjoint_left.2 fun _ a b => h2 ((hasSideVtx_of_mem b k s).1 ((hasSideVtx_of_mem a k s).2 h1))

/-- **[P4.h13.y45]** The four classes with a counterterm are disjoint. -/
theorem disjoint_ct (f : Fin nf) :
    (Disjoint (labellings (ctCurrentLeft f)) (labellings (ctCurrentRight f)) ∧
      Disjoint (labellings (ctCurrentLeft f)) (labellings (ctCutLeft f)) ∧
      Disjoint (labellings (ctCurrentLeft f)) (labellings (ctCutRightG f))) ∧
    (Disjoint (labellings (ctCurrentRight f)) (labellings (ctCutLeft f)) ∧
      Disjoint (labellings (ctCurrentRight f)) (labellings (ctCutRightG f))) ∧
    Disjoint (labellings (ctCutLeft f)) (labellings (ctCutRightG f)) := by
  have a1 : HasSideVtx (ctCurrentLeft f) (.ctCurrent f 1) true := ⟨(1 : Fin 3), rfl, rfl⟩
  have a2 : HasSideVtx (ctCurrentRight f) (.ctCurrent f 1) false := ⟨(2 : Fin 3), rfl, rfl⟩
  have a3 : HasSideVtx (ctCutLeft f) (.ctQuark f 1) true := ⟨(3 : Fin 4), rfl, rfl⟩
  refine ⟨⟨disjoint_of_side _ _ a1 ?_, disjoint_of_side _ _ a1 ?_, disjoint_of_side _ _ a1 ?_⟩,
    ⟨disjoint_of_side _ _ a2 ?_, disjoint_of_side _ _ a2 ?_⟩, disjoint_of_side _ _ a3 ?_⟩
  all_goals
    rintro ⟨v, h1, h2⟩
    fin_cases v <;> first | (cases h1; done) | (cases h2; done)

/-- **[P4.h13.y46]** The sum over a class whose members have the value `v ×` Born. -/
theorem sum_delta_class {Γ₀ : CutGraph nf} (hc : (labellings Γ₀).card = Nat.factorial Γ₀.g.nV * Nat.factorial Γ₀.g.nH)
    {g : CutGraph nf → ℂ} {v : ℂ} (h : ∀ Γ ∈ labellings Γ₀, g Γ = (partonicTreeDelta Γ v).delta) :
    ∑ Γ ∈ labellings Γ₀, g Γ = v := by
  have hF : ((Nat.factorial Γ₀.g.nV : ℂ) * (Nat.factorial Γ₀.g.nH : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast Nat.factorial_ne_zero _)
  have e : ∀ Γ ∈ labellings Γ₀, g Γ = v / ((Nat.factorial Γ₀.g.nV : ℂ) * (Nat.factorial Γ₀.g.nH : ℂ)) := by
    intro Γ hΓ
    rw [h Γ hΓ]
    obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
    rfl
  rw [Finset.sum_congr rfl e, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_mul]
  exact mul_div_cancel₀ _ hF

/-- **[P4.h13.y47.all]** A graph with a gluonic counterterm has the value `0`: it has no open chain and no `ctQuark`. -/
theorem disOneLoop_gluonCt_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ disGraphs th.nf 2) (hc : (cutReps (Γ := Γ)).length = 1) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1) (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0)
    (Q μ : ℝ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) : disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
  have hD : Γ.IsDIS := ((Set.Finite.mem_toFinset _).mp hΓ).1
  refine disOneLoop_oneCut_eq_zero_all sf ct f hc (fun w g n hw => ?_) (fun k R => ?_) Q μ h0 h1
  · by_cases e : w = v
    · rw [e] at hw
      rcases hv with h | h <;> rw [h] at hw <;> cases hw
    · have hp := hpow w e
      have h2 := hD.wf.ct_pos w n (by rw [hw]; rfl)
      rw [hw] at hp
      simp [VertexKind.gPower] at hp
      omega
  · rcases ho : openChain (Term.base k R) with _ | hs
    · rfl
    · exfalso
      obtain ⟨h0, g0, hT0, hg0, hcov⟩ := openChain_cover ho
      have hk := (hcov v (by rcases hv with h | h <;> rw [h] <;> simp)).2
      rcases hv with h | h <;> rw [h] at hk <;> simp at hk

/-- **[P4.h13.y47]** A graph with a gluonic counterterm has the value `0`: it has no open chain and no `ctQuark`. -/
theorem disOneLoop_gluonCt {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ disGraphs th.nf 2) (hc : (cutReps (Γ := Γ)).length = 1) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v = .ctGluon 1 ∨ Γ.g.kind v = .ctGhost 1) (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0)
    (Q μ : ℝ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) : disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = 0 :=
  disOneLoop_gluonCt_all .F2 ct f hΓ hc hv hpow Q μ h0 h1

set_option maxRecDepth 16384 in
/-- **[P4.h13.y48.all] The counterterm part of the partonic side:** the one-cut order-two DIS graphs of a quark target with a
counterterm vertex sum to `e_f² (2 ct(ctCurrent f 1) − ct(ctQuark f 1))` at the endpoint. -/
theorem sum_oneCut_ct_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 1 ∧ hasCt (Γ := Γ) = true),
      (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta) =
      bornFactor sf * ((th.charge f : ℂ) ^ 2 * (2 * ct (.ctCurrent f 1) ε - ct (.ctQuark f 1) ε)) := by
  classical
  let g : CutGraph th.nf → ℂ := fun Γ => (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta
  let s := (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 1 ∧ hasCt (Γ := Γ) = true)
  have hsub : ∀ {Γ₀ : CutGraph th.nf}, Γ₀.IsDIS → Γ₀.g.gPower = 2 → (cutReps (Γ := Γ₀)).length = 1 →
      ∀ {k : VertexKind th.nf} {b : Bool}, HasSideVtx Γ₀ k b → k.ctOrder.isSome = true → labellings Γ₀ ⊆ s := by
    intro Γ₀ hD hg hc k b hk hs Γ hΓ
    obtain ⟨v, hv, -⟩ := (hasSideVtx_of_mem hΓ k b).2 hk
    refine Finset.mem_filter.2 ⟨?_, (length_cutReps_of_mem hΓ).trans hc,
      List.any_eq_true.mpr ⟨v, List.mem_finRange v, by rw [hv]; exact hs⟩⟩
    obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hD.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans hg⟩
  have m1 := (Set.Finite.mem_toFinset _).1 (ctCurrentLeft_mem_disGraphs f)
  have m2 := (Set.Finite.mem_toFinset _).1 (ctCurrentRight_mem_disGraphs f)
  have s1 : labellings (ctCurrentLeft f) ⊆ s := hsub m1.1 m1.2
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (k := .ctCurrent f 1) (b := true) ⟨(1 : Fin 3), rfl, rfl⟩ rfl
  have s2 : labellings (ctCurrentRight f) ⊆ s := hsub m2.1 m2.2
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (k := .ctCurrent f 1) (b := false) ⟨(2 : Fin 3), rfl, rfl⟩ rfl
  have s3 : labellings (ctCutLeft f) ⊆ s := hsub (ctCutLeft_isDIS f)
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (k := .ctQuark f 1) (b := true) ⟨(3 : Fin 4), rfl, rfl⟩ rfl
  have s4 : labellings (ctCutRightG f) ⊆ s := hsub (ctCutRightG_isDIS f)
    (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (k := .ctQuark f 1) (b := false) ⟨(3 : Fin 4), rfl, rfl⟩ rfl
  obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := disjoint_ct f
  have hU : (∑ Γ ∈ s, g Γ) = ∑ Γ ∈ labellings (ctCurrentLeft f) ∪ (labellings (ctCurrentRight f) ∪
      (labellings (ctCutLeft f) ∪ labellings (ctCutRightG f))), g Γ := by
    symm
    refine Finset.sum_subset (Finset.union_subset s1 (Finset.union_subset s2 (Finset.union_subset s3 s4)))
      fun Γ hΓ hn => ?_
    obtain ⟨hΓ, hc, hct⟩ := Finset.mem_filter.1 hΓ
    have hz : disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
      by_cases hl : partonicTreeLegs Γ (.quark f)
      · rcases mem_labellings_ct hΓ hl hct with h | ⟨v, hv, hpow⟩
        · refine absurd ?_ hn
          simp only [Finset.mem_union]
          exact h
        · exact disOneLoop_gluonCt_all sf ct f hΓ hc hv hpow Q μ h0 h1
      · unfold disOneLoop
        rw [dite_eq_left hQ, ite_eq_right fun h => hl h.2]
    change CoeffFn.delta _ = 0
    rw [hz]
    rfl
  obtain ⟨c1, c2⟩ := card_labellings_ctCurrent f
  have c3 := CtStruck.card_labellings_ctStruck f true false
  have c4 := CtStruck.card_labellings_ctStruck f false false
  rw [(ctStruck_eq f).1] at c3
  rw [(ctStruck_eq f).2] at c4
  have v1 := sum_delta_class c1 (g := g) fun Γ hΓ =>
    congrArg CoeffFn.delta (disOneLoop_ctCurrent_relabel_all sf th ct f μ hQ h1 (.inl hΓ))
  have v2 := sum_delta_class c2 (g := g) fun Γ hΓ =>
    congrArg CoeffFn.delta (disOneLoop_ctCurrent_relabel_all sf th ct f μ hQ h1 (.inr hΓ))
  have v3 := sum_delta_class c3 (g := g) fun Γ hΓ =>
    congrArg CoeffFn.delta (disOneLoop_ctCut_relabel_all sf th ct f hG μ hQ h1 (.inl hΓ))
  have v4 := sum_delta_class c4 (g := g) fun Γ hΓ =>
    congrArg CoeffFn.delta (disOneLoop_ctCut_relabel_all sf th ct f hG μ hQ h1 (.inr hΓ))
  change (∑ Γ ∈ s, g Γ) = _
  rw [hU, Finset.sum_union (Finset.disjoint_union_right.2 ⟨d12, Finset.disjoint_union_right.2 ⟨d13, d14⟩⟩),
    Finset.sum_union (Finset.disjoint_union_right.2 ⟨d23, d24⟩), Finset.sum_union d34, v1, v2, v3, v4]
  ring

/-- **[P4.h13.y48] The counterterm part of the partonic side:** the one-cut order-two DIS graphs of a quark target with a
counterterm vertex sum to `e_f² (2 ct(ctCurrent f 1) − ct(ctQuark f 1))` at the endpoint. -/
theorem sum_oneCut_ct (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 1 ∧ hasCt (Γ := Γ) = true),
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).delta) =
      (th.charge f : ℂ) ^ 2 * (2 * ct (.ctCurrent f 1) ε - ct (.ctQuark f 1) ε) := by
  simpa only [bornFactor_F2, one_mul] using sum_oneCut_ct_all .F2 th ct f hG μ hQ h0 h1

/-! ### Values by the number of cut lines -/

/-- **[P4.h13.y49]** The cut-line branch [G.37.E32r] sits at the endpoint. -/
theorem disCutCt_flat (D : DimReg) (R : MomentumRouting Γ) (t : Term Γ) (ε : ℂ) :
    (disCutCt D R t ε).plus = 0 ∧ (disCutCt D R t ε).reg = 0 := by
  unfold disCutCt
  split_ifs
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨funext fun _ => mul_zero (1 / 2 : ℂ), funext fun _ => mul_zero (1 / 2 : ℂ)⟩
    · exact ⟨rfl, rfl⟩

/-- **[P4.h13.y49]** Without exactly two cut lines the value [G.37.E33] sits at the endpoint. -/
theorem disOneLoop_flat {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf) (a : Parton th.nf) {Γ : CutGraph th.nf}
    (hc : (cutReps (Γ := Γ)).length ≠ 2) (i : StructFn) (Q μ : ℝ) (ε : ℂ) :
    (disOneLoop th D ct a Γ i Q μ ε).plus = 0 ∧ (disOneLoop th D ct a Γ i Q μ ε).reg = 0 := by
  classical
  unfold disOneLoop
  split_ifs with hQ hcond
  · rcases hR : routing Γ with _ | R
    · exact ⟨rfl, rfl⟩
    · dsimp only
      split_ifs
      · exact disCutCt_flat _ _ _ _
      · rcases hr : cutReps (Γ := Γ) with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩
        · exact ⟨rfl, rfl⟩
        · dsimp only
          split <;> exact ⟨rfl, rfl⟩
        · exact absurd (congrArg List.length hr) hc
        · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **[P4.h13.y50]** Without one or two cut lines the value [G.37.E33] is `0`. -/
theorem disOneLoop_eq_zero_of_cuts {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf) (a : Parton th.nf)
    {Γ : CutGraph th.nf} (h1 : (cutReps (Γ := Γ)).length ≠ 1) (h2 : (cutReps (Γ := Γ)).length ≠ 2) (i : StructFn)
    (Q μ : ℝ) (ε : ℂ) : disOneLoop th D ct a Γ i Q μ ε = 0 := by
  classical
  unfold disOneLoop
  split_ifs with hQ hcond
  · rcases hR : routing Γ with _ | R
    · rfl
    · dsimp only
      split_ifs
      · unfold disCutCt
        split_ifs
        · rfl
        · split
          · rename_i _ e _
            exact absurd (congrArg List.length e) h1
          · rfl
      · rcases hr : cutReps (Γ := Γ) with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩
        · rfl
        · exact absurd (congrArg List.length hr) h1
        · exact absurd (congrArg List.length hr) h2
        · rfl
  · rfl
  · rfl

/-- **[P4.h13.y51]** For `Re ε < 0` the plus part of every order-two graph is integrable, and there is no regular part. -/
theorem parts_disOneLoop (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ}
    (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) {Γ : CutGraph th.nf} (hΓ : Γ ∈ disGraphs th.nf 2) :
    IntervalIntegrable (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).plus volume 0 1 ∧
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).reg = 0 := by
  have hzero : disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = 0 →
      IntervalIntegrable (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).plus volume 0 1 ∧
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).reg = 0 := by
    intro h
    rw [h]
    exact ⟨(intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 1), rfl⟩
  by_cases hc : (cutReps (Γ := Γ)).length = 2
  · by_cases hl : partonicTreeLegs Γ (.quark f)
    · by_cases ho : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), openChain (Term.base k R) = none
      · exact hzero (disOneLoop_eq_zero ct f hc ho Q μ ε)
      · push Not at ho
        obtain ⟨k, R, ho⟩ := ho
        obtain ⟨hs, ho⟩ := Option.ne_none_iff_exists'.1 ho
        rcases mem_labellings_twoCut hΓ hc hl ho with h | h | h | h <;>
          obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem h
        · obtain ⟨-, a, b, c⟩ := parts_relabel_ladder th ct f σV σH μ hQ h0 h1
          exact ⟨(pair_of_isPoly h1 hneg a b c).1, c⟩
        · obtain ⟨-, a, b, c⟩ := parts_relabel_outerLeft th ct f σV σH μ hQ h0 h1
          exact ⟨(pair_of_isPoly h1 hneg a b c).1, c⟩
        · obtain ⟨-, a, b, c⟩ := parts_relabel_outerRight th ct f σV σH μ hQ h0 h1
          exact ⟨(pair_of_isPoly h1 hneg a b c).1, c⟩
        · obtain ⟨-, a, b, c⟩ := parts_relabel_struck th ct f σV σH μ hQ h0 h1
          exact ⟨(pair_of_isPoly h1 hneg a b c).1, c⟩
    · refine hzero ?_
      unfold disOneLoop
      rw [dite_eq_left hQ, ite_eq_right fun h => hl h.2]
  · obtain ⟨a, b⟩ := disOneLoop_flat radialDimReg ct (.quark f) hc .F2 Q μ ε
    refine ⟨?_, b⟩
    rw [a]
    exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 1)

/-! ### The order-two coefficient -/

/-- **[P4.h13.y52]** The pairing [H.C1] of a finite sum of coefficient functions without regular part. -/
theorem pair_sum {ι : Type*} (s : Finset ι) (C : ι → CoeffFn) (r : ℂ) {φ : ℝ → ℂ} (hφ : ContinuousOn φ (uIcc 0 1))
    (hi : ∀ i ∈ s, IntervalIntegrable (C i).plus volume 0 1) (hr : ∀ i ∈ s, (C i).reg = 0) :
    FR.pair ⟨(∑ i ∈ s, (C i).delta) + r, fun z => ∑ i ∈ s, (C i).plus z, fun z => ∑ i ∈ s, (C i).reg z⟩ φ =
      ∑ i ∈ s, FR.pair (C i) φ + r * φ 1 := by
  have e1 : (∫ z in (0 : ℝ)..1, (∑ i ∈ s, (C i).plus z) * (φ z - φ 1)) =
      ∑ i ∈ s, ∫ z in (0 : ℝ)..1, (C i).plus z * (φ z - φ 1) := by
    simp only [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun i h => (hi i h).mul_continuousOn (hφ.sub continuousOn_const)
  have e2 : (∫ z in (0 : ℝ)..1, (∑ i ∈ s, (C i).reg z) * φ z) = 0 := by
    have h : (fun z : ℝ => (∑ i ∈ s, (C i).reg z) * φ z) = fun _ => 0 := by
      funext z
      rw [Finset.sum_eq_zero fun i h => by rw [hr i h]; rfl, zero_mul]
    rw [h, intervalIntegral.integral_zero]
  have e3 : ∀ i ∈ s, FR.pair (C i) φ = (C i).delta * φ 1 + ∫ z in (0 : ℝ)..1, (C i).plus z * (φ z - φ 1) := by
    intro i h
    have h' : (fun z : ℝ => (C i).reg z * φ z) = fun _ => 0 := by
      funext z
      rw [hr i h]
      exact zero_mul _
    rw [FR.pair, h', intervalIntegral.integral_zero, add_zero]
  rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, ← Finset.sum_mul, FR.pair]
  dsimp only
  rw [e1, e2]
  ring

/-- **[P4.h13.y53]** The residue [G.37.E22] of the two external legs: `−ct(ctQuark f 1) e_f²`. -/
theorem sum_treeResidue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf) (f : Fin th.nf) (Q μ : ℝ) (ε : ℂ) :
    (∑ Γ ∈ disGraphs th.nf 0,
      (treeResidue ct (.quark f) ε (partonicDISValue th D ct (.quark f) Γ .F2 Q μ ε)).delta) =
      -ct (.ctQuark f 1) ε * (th.charge f : ℂ) ^ 2 := by
  have hv : ∀ Γ ∈ disGraphs th.nf 0,
      (treeResidue ct (.quark f) ε (partonicDISValue th D ct (.quark f) Γ .F2 Q μ ε)).delta =
        -ct (.ctQuark f 1) ε * (disTree th (.quark f) Γ .F2).delta := by
    intro Γ hΓ
    rw [disTree_eq th D ct (.quark f) Γ .F2 Q μ ε ((Set.Finite.mem_toFinset _).mp hΓ).2]
    change 2 * (-ct (.ctQuark f 1) ε / 2) * _ = _
    ring
  rw [Finset.sum_congr rfl hv, ← Finset.mul_sum, sum_disTree_eq_sum_bornLabellings]
  have h := (sum_bornHandbagLabellings_delta th f .F2).1
  refine congrArg (-ct (.ctQuark f 1) ε * ·) (h.trans ?_)
  simp

/-- **[P4.h13.y54]** The `δ` part of the graphs without exactly two cut lines. -/
theorem sum_not_twoCut (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ (cutReps (Γ := Γ)).length = 2),
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).delta) =
      (th.charge f : ℂ) ^ 2 * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε +
        (2 * ct (.ctCurrent f 1) ε - ct (.ctQuark f 1) ε)) := by
  have a := sum_oneCut_noCt th ct f hG μ hQ h0 h1
  have b := sum_oneCut_ct th ct f hG μ hQ h0 h1
  rw [mul_add, ← b, show (th.charge f : ℂ) ^ 2 * (2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) =
    2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) by ring, ← a,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  by_cases c1 : (cutReps (Γ := Γ)).length = 1
  · have c2 : ¬ (cutReps (Γ := Γ)).length = 2 := by omega
    by_cases hc : hasCt (Γ := Γ) = true
    · rw [if_pos c2, if_neg fun h => h.2 hc, if_pos ⟨c1, hc⟩, zero_add]
    · rw [if_pos c2, if_pos ⟨c1, hc⟩, if_neg fun h => hc h.2, add_zero]
  · have a1 : ¬ ((cutReps (Γ := Γ)).length = 1 ∧ ¬ hasCt (Γ := Γ) = true) := fun h => c1 h.1
    have a2 : ¬ ((cutReps (Γ := Γ)).length = 1 ∧ hasCt (Γ := Γ) = true) := fun h => c1 h.1
    rw [if_neg a1, if_neg a2, add_zero]
    by_cases c2 : (cutReps (Γ := Γ)).length = 2
    · exact if_neg fun h => h c2
    · rw [if_pos c2, disOneLoop_eq_zero_of_cuts radialDimReg ct (.quark f) c1 c2]
      rfl

/-- **[P4.h13.y55] The order-two partonic coefficient [G.37.E35] of `F₂/x` for a quark target:** real emission [G.37.R14],
both vertices [G.37.V6], and `2 (ct(ctCurrent f 1) − ct(ctQuark f 1))` from the counterterm graphs and the residue
[G.37.E22], times `e_f²`. For `Re ε < 0`. -/
theorem pair_partonicDISOrderTwo (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) (φ : ℝ → ℂ)
    (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (partonicDISOrderTwo th radialDimReg ct (.quark f) .F2 Q μ ε) φ =
      (th.charge f : ℂ) ^ 2 * (FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) φ +
        2 * (PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε +
          (ct (.ctCurrent f 1) ε - ct (.ctQuark f 1) ε)) * φ 1) := by
  have h0 : ε ≠ 0 := by rintro rfl; simp at hneg
  have hval : ∀ Γ ∈ disGraphs th.nf 2, partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε := by
    intro Γ hΓ
    have hg : Γ.g.gPower = 2 := ((Set.Finite.mem_toFinset _).mp hΓ).2
    simp [partonicDISValue, hg]
  have hC : partonicDISOrderTwo th radialDimReg ct (.quark f) .F2 Q μ ε =
      ⟨(∑ Γ ∈ disGraphs th.nf 2, (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).delta) +
          -ct (.ctQuark f 1) ε * (th.charge f : ℂ) ^ 2,
        fun z => ∑ Γ ∈ disGraphs th.nf 2, (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).plus z,
        fun z => ∑ Γ ∈ disGraphs th.nf 2, (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).reg z⟩ := by
    unfold partonicDISOrderTwo sumWithResidue
    dsimp only
    rw [sum_treeResidue]
    congr 1
    · rw [Finset.sum_congr rfl fun Γ hΓ => by rw [hval Γ hΓ]]
    · funext z
      exact Finset.sum_congr rfl fun Γ hΓ => by rw [hval Γ hΓ]
    · funext z
      exact Finset.sum_congr rfl fun Γ hΓ => by rw [hval Γ hΓ]
  rw [hC, pair_sum _ _ _ hφ (fun Γ hΓ => (parts_disOneLoop th ct f μ hQ h0 h1 hneg hΓ).1)
    (fun Γ hΓ => (parts_disOneLoop th ct f μ hQ h0 h1 hneg hΓ).2),
    ← Finset.sum_filter_add_sum_filter_not (disGraphs th.nf 2) (fun Γ => (cutReps (Γ := Γ)).length = 2),
    realEmission_oneLoop th ct f μ hQ hneg h1 φ hφ]
  have hflat : ∀ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ (cutReps (Γ := Γ)).length = 2),
      FR.pair (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ =
        (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).delta * φ 1 := by
    intro Γ hΓ
    obtain ⟨a, b⟩ := disOneLoop_flat radialDimReg ct (.quark f) (Finset.mem_filter.1 hΓ).2 .F2 Q μ ε
    simp [FR.pair, a, b]
  rw [Finset.sum_congr rfl hflat, ← Finset.sum_mul, sum_not_twoCut th ct f hG μ hQ h0 h1]
  ring

/-! ### The full quark kernel -/

/-- **[P4.h13.y56]** Pairing with the kernel [P4.h14.d]: real emission plus both vertices minus `ρ^{−2ε} Z¹`. `φ` needs
an integrable difference quotient at `1`, as every test function for a plus distribution. -/
theorem pair_quarkKernel {μr μf Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (uIcc 0 1))
    (hφ1 : IntervalIntegrable (fun z => FR.P0qq.plus z * (φ z - φ 1)) volume 0 1) :
    FR.pair (HardKernel.quarkKernel μr μf Q2 ε) φ =
      FR.pair (PartonicR.realC2Coeff μr Q2 ε) φ + 2 * PartonicV.vertexFormFactor radialDimReg μr Q2 ε * φ 1 -
        ((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * FR.pair (FR.expectedZ1qq ε) φ := by
  have h0 : ε ≠ 0 := by rintro rfl; simp at hneg
  have iR : IntervalIntegrable (fun z => PartonicR.realC2 μr Q2 ε z * (φ z - φ 1)) volume 0 1 :=
    (PartonicR.realC2_intervalIntegrable μr hQ h0 h1 hneg).mul_continuousOn (hφ.sub continuousOn_const)
  set ρ : ℂ := ((μf / μr : ℝ) : ℂ) ^ (-2 * ε) with hρ
  have e1 : (∫ z in (0 : ℝ)..1, (HardKernel.quarkKernel μr μf Q2 ε).plus z * (φ z - φ 1)) =
      (∫ z in (0 : ℝ)..1, PartonicR.realC2 μr Q2 ε z * (φ z - φ 1)) -
        ρ * ∫ z in (0 : ℝ)..1, (FR.expectedZ1qq ε).plus z * (φ z - φ 1) := by
    have iZ : IntervalIntegrable (fun z => ρ * ((FR.expectedZ1qq ε).plus z * (φ z - φ 1))) volume 0 1 := by
      refine (hφ1.const_mul (ρ * (-msbarFactor ε / ε))).congr fun z _ => ?_
      simp only [FR.expectedZ1qq]
      ring
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iR iZ]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [HardKernel.quarkKernel]
    ring
  have r1 : ∀ z, (HardKernel.quarkKernel μr μf Q2 ε).reg z = 0 := fun _ => rfl
  have r2 : ∀ z, (FR.expectedZ1qq ε).reg z = 0 := fun z => by simp [FR.expectedZ1qq, FR.P0qq]
  have r3 : ∀ z, (PartonicR.realC2Coeff μr Q2 ε).reg z = 0 := fun _ => rfl
  simp only [FR.pair, r1, r2, r3, zero_mul, intervalIntegral.integral_zero, add_zero]
  rw [e1]
  simp only [HardKernel.quarkKernel, PartonicR.realC2Coeff]
  ring

/-- **[P4.h13.y57] The partonic side of P4 at `k = 2`, quark channel of `F₂/x`:** for a valid MS-bar scheme and `ε → 0`
from `Re ε < 0`, the order-two partonic coefficient [G.37.E35] minus `ρ^{−2ε} Z¹` [H.P2] times the Born weight is `e_f²`
times the kernel [P4.h14.d]. All counterterms cancel on the DIS side by [H2.w]. -/
theorem eventually_pair_quarkKernel {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (f : Fin th.nf) (hG : th.gaugeParam = 1) {Q : ℝ} (μr μf : ℝ) (hQ : 0 < Q) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (uIcc 0 1))
    (hφ1 : IntervalIntegrable (fun z => FR.P0qq.plus z * (φ z - φ 1)) volume 0 1) :
    ∀ᶠ ε in 𝓝[{ε : ℂ | ε.re < 0}] 0,
      FR.pair (partonicDISOrderTwo th radialDimReg ren.ct (.quark f) .F2 Q μr ε) φ -
          (th.charge f : ℂ) ^ 2 * (((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * FR.pair (FR.expectedZ1qq ε) φ) =
        (th.charge f : ℂ) ^ 2 * FR.pair (HardKernel.quarkKernel μr μf (Q ^ 2) ε) φ := by
  have hle : 𝓝[{ε : ℂ | ε.re < 0}] (0 : ℂ) ≤ 𝓝[≠] 0 := by
    refine nhdsWithin_mono _ fun ε hε h => ?_
    rw [Set.mem_singleton_iff] at h
    rw [h] at hε
    simp at hε
  filter_upwards [hle (hren.ct_ward f), hle (HardKernel.eventually_norm_lt one_pos), self_mem_nhdsWithin]
    with ε hw h1 hneg
  rw [pair_partonicDISOrderTwo th ren.ct f hG μr hQ h1 hneg φ hφ, hw, sub_self,
    pair_quarkKernel (μf := μf) (pow_pos hQ 2) h1 hneg hφ hφ1]
  ring

end DISFact.HardKernelReal
