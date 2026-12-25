import DISFact.Assembly.UVCancelCatEars
import DISFact.Assembly.UVCatEarsOrdinaryN4
import DISFact.Assembly.UVCatEarsClosedLoop
import DISFact.Assembly.WitnessTadpole

/-!
# [R.15a.3.E.h2n] Family split of the order-two sum failing `Keep`

Helpers for [R.15a.3.E.h2n] `tendsto_sum_notKeep_remainderUVValueD_two_catEars` (`Factorize.lean`;
plan in `NOTES/blockers/B67.md`, "E.h2 h2n plan"). The parts that do not depend on the definition
of `uvBarInput` [GE.E30a] only through [P5.V.d2] (PR #194, B87):
* the pre-integrand of every non-PDF term without pair projection vanishes on the N2 labellings
  (closed quark triangle, outside stage A; [R.15a.3.E.h2n1]–[R.15a.3.E.h2n3]);
* hence their UV value [R.15a.d1] is `0`, since `uvBarInput` of a vanishing pre-integrand is `0`
  ([P5.V.d2] `uvBarInput_eq_zero_of_preIntegrandD`; [R.15a.3.E.h2n4], [R.15a.3.E.h2n5]);
* the order-two sum is the `ctCurrent`/`ctQuark` counterterm part plus the N1/N4 ordinary part
  ([R.15a.3.E.h2n6], [R.15a.3.E.h2n7]);
* the `F2` projector split in terms of the `F1` one ([R.15a.3.E.h2n8]) and the `ε`-slopes of the
  `F1`/`F2` tree values ([R.15a.3.E.h2n10], [R.15a.3.E.h2n11]).
-/

namespace DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n1] The pre-integrand vanishes past a closed quark loop** (any term): the
version of [R.15a.3.E.h2m13g] for a term `t` without PDF kinematics and without pair chain (e.g.
the DIS term `{base with uvSub := …}` of [GE.19]). -/
theorem preIntegrandD_eq_zero_of_quarkClosed {Γ : CutGraph nf} (t : Term Γ)
    (hpdf : t.kin.pdf = none) (hpc : pairChain t = none)
    {L : Fin Γ.g.nV → Prop} (hC : QuarkClosed Γ L)
    (htgt : ∀ w, Γ.g.kind w = .target → ¬ L w) {v : Fin Γ.g.nV} (hv : L v)
    (hk : Γ.g.kind v ≠ .target) (hg : Γ.g.kind v ≠ .ggg) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = 0 := by
  have h1 := openChain_eq_none_of_quarkClosed t hC htgt hv hk
  have h2 := openChains_eq_none_of_quarkClosed t hC htgt hv hk
  have hp : t.kin.pdf.isSome = false := by simp [hpdf]
  unfold preIntegrandD
  rw [ite_eq_right_of_eq_false _ _ (by simp [hp]), h1]
  unfold preIntegrandMCD
  rw [h2]
  unfold preIntegrandPPD
  rw [hpc]
  simp only [preIntegrandGD, openChainG_eq_none_of_avoid t L hC htgt v hv hk hg]

open Classical in
/-- **[R.15a.3.E.h2n2]** [R.15a.3.E.h2n1] on every labelling of a graph `Γ₀` with a quark-closed
set containing a non-target vertex and no target vertex (as [R.15a.3.E.h2m13i]). -/
theorem preIntegrandD_eq_zero_of_mem_labellings {Γ₀ Γ : CutGraph nf}
    (hΓ : Γ ∈ CtGraphs.labellings Γ₀) {L : Fin Γ₀.g.nV → Prop} (hC : QuarkClosed Γ₀ L)
    (htgt : ∀ w, Γ₀.g.kind w = .target → ¬ L w) {v : Fin Γ₀.g.nV} (hv : L v)
    (hk : Γ₀.g.kind v ≠ .target) (hg : Γ₀.g.kind v ≠ .ggg) (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hpc : pairChain t = none) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = 0 := by
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.1 hΓ
  refine preIntegrandD_eq_zero_of_quarkClosed t hpdf hpc (hC.relabel σV σH) ?_
    (v := σV v) (by simpa using hv) (by rw [relabel_kind]; exact hk)
    (by rw [relabel_kind]; exact hg) H η d
  intro w hw
  obtain ⟨w, rfl⟩ := σV.surjective w
  rw [relabel_kind] at hw
  simpa using htgt w hw

/-- **[R.15a.3.E.h2n4a] No struck-line self-energy if every gluon touches the target** ([GE.E27s]):
a candidate gluon of [GE.E27s] joins the two ends of the struck pair [GE.E27q], which avoid the
target. -/
theorem struckSE_eq_none_of_gluon_target {Γ : CutGraph nf} (t : Term Γ)
    (hg : ∀ h, Γ.g.field h = .gluon →
      Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) :
    struckSE t = none := by
  unfold struckSE
  split
  next c u hcu =>
    have hmem : (c, u) ∈ struckLines t := by rw [hcu]; exact List.mem_singleton_self _
    have hcu' : (Γ.g.kind (Γ.g.vtx c) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target) ∧
        (Γ.g.kind (Γ.g.vtx u) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target) := by
      unfold struckLines at hmem
      split_ifs at hmem
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem
        obtain ⟨c', ⟨⟨-, hc1⟩, -⟩, u', ⟨⟨-, hu1⟩, -⟩, rfl, rfl⟩ := hmem
        simp_all
      · simp at hmem
    simp only []
    split
    next s g hsg =>
      exfalso
      have hm := hsg ▸ List.mem_singleton_self (s, g)
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq] at hm
      obtain ⟨s', g', hcond, rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨⟨⟨⟨-, hgl⟩, -⟩, -⟩, hv1⟩, hv2⟩, hor⟩ := hcond
      rcases hg g' hgl with h | h <;> rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    next => rfl
  next => rfl

end DISFact.GE

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n0] The N2 families** ([R.15a.3.E.h2j31]): labellings of the cat's-ears
graphs with a current-vertex triangle and both gluons at the target. -/
abbrev catEarsN2 (Γ : CutGraph nf) : Prop := ∃ f g : Fin nf,
  Γ ∈ labellings (catEarsTriangleLeftFG f g) ∨ Γ ∈ labellings (catEarsTriangleRightFG f g)

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.E.h2n3] The N2 pre-integrands vanish** (any term): on every N2 labelling, the
pre-integrand [GE.E26] of a term without PDF kinematics and without pair chain is `0` (closed
quark triangle; [R.15a.3.E.h2m13m] for general terms). -/
theorem preIntegrandD_catEarsN2 {Γ : CutGraph nf} (hΓ : catEarsN2 Γ) (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) (hpc : GE.pairChain t = none) (H : GE.HardSplit Γ) (η : ℝ)
    (d : ℂ) : GE.preIntegrandD t H η d = 0 := by
  obtain ⟨f, g, hΓ | hΓ⟩ := hΓ
  · have hC := quarkClosed_catEarsTriangleLeftFG f g
    obtain ⟨ht, hex⟩ := triangleLeft_target f g
    generalize catEarsTriangleLeftFG f g = S at hΓ hC ht hex
    obtain ⟨v, hv, hk, hg⟩ := hex
    exact GE.preIntegrandD_eq_zero_of_mem_labellings hΓ hC ht hv hk hg t hpdf hpc H η d
  · have hC := quarkClosed_catEarsTriangleRightFG f g
    obtain ⟨ht, hex⟩ := triangleRight_target f g
    generalize catEarsTriangleRightFG f g = S at hΓ hC ht hex
    obtain ⟨v, hv, hk, hg⟩ := hex
    exact GE.preIntegrandD_eq_zero_of_mem_labellings hΓ hC ht hv hk hg t hpdf hpc H η d

variable {th : QCDTheory}

/-- **[R.15a.3.E.h2n7] The ordinary non-N2 graphs are N1 or N4** ([R.15a.3.E.h2j37]): a graph
of the ordinary part of [R.15a.3.E.h2n6] is a labelling of an N1 family (vertex entry, gluon
line) or an N4 family (self-energy entry). -/
theorem catEarsN1_or_N4_of_not_catEarsN2 {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => GE.hasCt (Γ := Γ) = false ∧
        ((GE.routing Γ).any fun R => !(GE.uvSubsOf R).isEmpty) = true))
    (hN2 : ¬ catEarsN2 Γ) :
    (∃ f g, Γ ∈ labellings (catEarsVertexLeftFG f g) ∨
      Γ ∈ labellings (catEarsVertexRightFG f g)) ∨ catEarsN4 Γ := by
  obtain ⟨hΓ', hhas, hany⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hΓ2, hk⟩ := Finset.mem_filter.mp hΓ'
  cases hRo : GE.routing Γ with
  | none => simp [hRo] at hany
  | some R =>
    rw [hRo] at hany
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (GE.uvSubsOf R) (by
      intro h
      simp [h] at hany)
    rcases GE.catEars_ordinary_classify hΓ2 (GE.ctOrder_eq_none_of_hasCt hhas) hk R he with
      h | h | h
    · exact .inl h
    · exact absurd h hN2
    · exact .inr h

/-- **[R.15a.3.E.h2n9] The counterterm part of [R.15a.3.E.h2n6] is cat's ears** ([R.15a.3.E.h2h4],
[R.15a.3.E.h2h6]): a graph with a `ctCurrent f 1` or `ctQuark f 1` vertex in it is a labelling of a
`ctCurrent` cat's ears (left/right) or of one of the eight `ctQuark` cat's ears, for the flavor `g`
of the other photon vertex. -/
theorem catEarsCt_classify {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
      (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)) :
    ∃ f g, (Γ ∈ labellings (catEarsCtCurrentLeftFG f g) ∨
      Γ ∈ labellings (catEarsCtCurrentRightFG f g)) ∨
      (Γ ∈ labellings (catEarsCtQuarkLeftFG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkLeft'FG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRightFG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRight'FG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkLeftCut f g) ∨
      Γ ∈ labellings (catEarsCtQuarkLeft'Cut f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRightCut f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRight'Cut f g)) := by
  obtain ⟨hΓ', v, f, hv⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hΓ2, hk⟩ := Finset.mem_filter.mp hΓ'
  have hct : GE.hasCt (Γ := Γ) = true := by
    refine List.any_eq_true.mpr ⟨v, List.mem_finRange v, ?_⟩
    rcases hv with hv | hv <;> simp [hv, VertexKind.ctOrder]
  obtain ⟨v', -, hpow⟩ := ctVertex_of_mem_disGraphs_two hΓ2 hct
  have hvv : v = v' := by
    by_contra hne
    have := hpow v hne
    rcases hv with hv | hv <;> simp [hv, VertexKind.gPower] at this
  subst hvv
  have hD : Γ.IsDIS := ((Set.Finite.mem_toFinset _).mp hΓ2).1
  rcases hv with hv | hv
  · obtain ⟨g, h⟩ := mem_labellings_catEarsCtCurrent_of_not_keep hD hk v f hv hpow
    exact ⟨f, g, .inl h⟩
  · obtain ⟨g, h⟩ := mem_labellings_catEarsCtQuark_of_not_keep hD hk v f hv hpow
    exact ⟨f, g, .inr h⟩

/-- **[R.15a.3.E.h2n8] The `F2` projector split through the `F1` one** (the `photonSplit`
inversion of B67, "E.h2p route"): with `Pq = P·q` and `Pt2 = P² + Pq²/Q²`, the metric component
of [GE.E23b] for `F2` is `Pq/Pt2` times that for `F1`, the momenta component `(d − 1) Pq/Pt2`
times that for `F1`. -/
theorem photonSplit_F2_eq (d : ℂ) (P q : LC) (Q : ℝ) :
    DISFact.GE.photonSplit d P q Q .F2 =
      ((LC.dot P q : ℂ) / ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2) *
          (DISFact.GE.photonSplit d P q Q .F1).1,
        (LC.dot P q : ℂ) * (d - 1) /
            ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2) *
          (DISFact.GE.photonSplit d P q Q .F1).2) := by
  simp only [DISFact.GE.photonSplit]
  generalize (LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2 = S
  refine Prod.ext ?_ ?_ <;> simp only [div_eq_mul_inv, mul_inv, one_mul] <;> ring

open Filter Topology in
/-- **[R.15a.3.E.h2n10] `ε`-slope of an `F2` tree value** (B67, "E.h2 h2n plan", S8): for
`d = 4 − 2ε` and `d`-independent chain values `M` (metric) and `N` (momenta) ([GE.E26'] form
`−a M + b N`), the `F2` value has `ε`-derivative at `0` equal to `Pq/Pt2` times the `d = 4` `F1`
value: the `(d − 1)` of [R.15a.3.E.h2n8] drops out of the slope,
`(d − 1)/(d − 2) = 1 + 1/(d − 2)`. -/
theorem hasDerivAt_photonSplit_F2_value (P q : LC) (Q : ℝ) (M N : ℂ) :
    HasDerivAt (fun ε : ℂ => -(DISFact.GE.photonSplit (4 - 2 * ε) P q Q .F2).1 * M +
        (DISFact.GE.photonSplit (4 - 2 * ε) P q Q .F2).2 * N)
      ((LC.dot P q : ℂ) / ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2) *
        (-(DISFact.GE.photonSplit 4 P q Q .F1).1 * M +
          (DISFact.GE.photonSplit 4 P q Q .F1).2 * N)) 0 := by
  simp only [DISFact.GE.photonSplit]
  generalize (LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2 = S
  generalize (LC.dot P q : ℂ) = Pq
  have hu : HasDerivAt (fun ε : ℂ => (1 - ε)⁻¹) 1 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_sub 1).inv (by norm_num)
    convert this using 1
    all_goals first | (funext x; simp) | norm_num
  have h := (hu.const_mul (-(Pq * M) / (2 * S))).add
    ((hu.const_add 2).const_mul (Pq * N / (2 * S ^ 2)))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with ε hε
    have h1 : (1 : ℂ) - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
    have h2 : (4 : ℂ) - 2 * ε - 2 = 2 * (1 - ε) := by ring
    simp only [Pi.add_apply]
    rw [h2]
    by_cases hS : S = 0
    · subst hS; simp
    · field_simp
      ring
  · by_cases hS : S = 0
    · subst hS; simp
    · field_simp
      ring

open Filter Topology in
/-- **[R.15a.3.E.h2n11] `ε`-slope of an `F1` tree value** (B67, "E.h2 h2n plan", S8): for
`d = 4 − 2ε` and `d`-independent chain values `M`, `N`, the `F1` value `−a M + b N` has
`ε`-derivative at `0` equal to its `d = 4` value (the slope form of [R.15a.3.E.h2i11]). -/
theorem hasDerivAt_photonSplit_F1_value (P q : LC) (Q : ℝ) (M N : ℂ) :
    HasDerivAt (fun ε : ℂ => -(DISFact.GE.photonSplit (4 - 2 * ε) P q Q .F1).1 * M +
        (DISFact.GE.photonSplit (4 - 2 * ε) P q Q .F1).2 * N)
      (-(DISFact.GE.photonSplit 4 P q Q .F1).1 * M +
          (DISFact.GE.photonSplit 4 P q Q .F1).2 * N) 0 := by
  simp only [DISFact.GE.photonSplit]
  generalize (LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2 = S
  have hu : HasDerivAt (fun ε : ℂ => (1 - ε)⁻¹) 1 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_sub 1).inv (by norm_num)
    convert this using 1
    all_goals first | (funext x; simp) | norm_num
  have h := hu.const_mul (-M / 2 + N / (2 * S))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with ε hε
    have h1 : (1 : ℂ) - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
    have h2 : (4 : ℂ) - 2 * ε - 2 = 2 * (1 - ε) := by ring
    rw [h2]
    by_cases hS : S = 0
    · subst hS; norm_num; ring
    · field_simp
  · by_cases hS : S = 0
    · subst hS; norm_num; ring
    · field_simp
      ring

/-- **[R.15a.3.E.h2n4b]** "Every gluon line has an end at the target" holds on every labelling. -/
theorem gluon_target_of_mem_labellings {Γ₀ Γ : CutGraph nf} (hΓ : Γ ∈ labellings Γ₀)
    (h₀ : ∀ h, Γ₀.g.field h = .gluon →
      Γ₀.g.kind (Γ₀.g.vtx h) = .target ∨ Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair h)) = .target) :
    ∀ h, Γ.g.field h = .gluon →
      Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.1 hΓ
  intro h
  obtain ⟨h, rfl⟩ := σH.surjective h
  simpa only [GE.relabel_field, GE.relabel_vtx, GE.relabel_pair, GE.relabel_kind] using h₀ h

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.E.h2n4c]** Both gluons of `catEarsTriangleLeftFG f g` end at the target. -/
theorem gluon_target_catEarsTriangleLeftFG (f g : Fin nf) :
    ∀ h, (catEarsTriangleLeftFG f g).g.field h = .gluon →
      (catEarsTriangleLeftFG f g).g.kind ((catEarsTriangleLeftFG f g).g.vtx h) = .target ∨
        (catEarsTriangleLeftFG f g).g.kind
          ((catEarsTriangleLeftFG f g).g.vtx ((catEarsTriangleLeftFG f g).g.pair h)) = .target := by
  intro h hf
  fin_cases h <;> simp_all

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.E.h2n4d]** Both gluons of `catEarsTriangleRightFG f g` end at the target. -/
theorem gluon_target_catEarsTriangleRightFG (f g : Fin nf) :
    ∀ h, (catEarsTriangleRightFG f g).g.field h = .gluon →
      (catEarsTriangleRightFG f g).g.kind ((catEarsTriangleRightFG f g).g.vtx h) = .target ∨
        (catEarsTriangleRightFG f g).g.kind
          ((catEarsTriangleRightFG f g).g.vtx ((catEarsTriangleRightFG f g).g.pair h)) = .target := by
  intro h hf
  fin_cases h <;> simp_all

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.E.h2n4e] The N2 graphs have no struck-line self-energy** ([GE.E27s] is `none`, so the
[R.15a.d1r] summand of [R.15a.d1b] is `0`): both gluons end at the target. -/
theorem struckSE_eq_none_of_catEarsN2 {Γ : CutGraph nf} (hΓ : catEarsN2 Γ) (t : GE.Term Γ) :
    GE.struckSE t = none := by
  refine GE.struckSE_eq_none_of_gluon_target t ?_
  obtain ⟨f, g, hΓ | hΓ⟩ := hΓ
  · have h0 := gluon_target_catEarsTriangleLeftFG f g
    generalize catEarsTriangleLeftFG f g = S at hΓ h0
    exact gluon_target_of_mem_labellings hΓ h0
  · have h0 := gluon_target_catEarsTriangleRightFG f g
    generalize catEarsTriangleRightFG f g = S at hΓ h0
    exact gluon_target_of_mem_labellings hΓ h0

/-- **[R.15a.3.E.h2n4] A term with vanishing UV input has vanishing UV value** [R.15a.d1b]: for
a term without PDF counterterm, PDF kinematics or counterterm vertex, every [R.15a.d1a] summand
is `0` ([R.15a.3.E.h2m13l]); the [R.15a.d1r] summand is `0` without struck-line self-energy
(`hse`, added after #211: main's [R.15a.d1b] gained that summand, B93 (A)). -/
theorem termUVValueD_eq_zero_of_uvBarInput {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (hp : t.pdfCt = none) (hk : t.kin.pdf = none) (hhas : GE.hasCt (Γ := Γ) = false)
    (h0 : ∀ u ℓ ε s, GE.uvBarInput t u ℓ ε s = 0) (hse : GE.struckSE t = none) (ε : ℂ) :
    termUVValueD (th := th) radialDimReg t ε = 0 := by
  have hs : (t.uvSub.map fun u => uvSubValueD (th := th) radialDimReg t u.loop ε).sum = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    exact FurryUV.uvSubValueD_eq_zero_of t u.loop ε (h0 u.loop)
  have hz : struckUVValueD (th := th) radialDimReg t ε = 0 := by simp [struckUVValueD, hse]
  simp [termUVValueD, hp, hk, hhas, hs, hz]

/-- **[R.15a.3.E.h2n5] The N2 graphs give `0`** (the zero route, project lead 2026-12-22, B67):
an N2 labelling failing [R.15a.3.keep] without counterterm vertex has UV value [R.15a.d1] `0`,
since `uvBarInput` [GE.E30a] of a term with vanishing pre-integrand is `0` ([P5.V.d2]). -/
theorem remainderUVValueD_eq_zero_of_catEarsN2 (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hk : ¬ Keep Γ)
    (hhas : GE.hasCt (Γ := Γ) = false) (hN2 : catEarsN2 Γ)
    (i : StructFn) (x Q μr : ℝ) :
    remainderUVValueD radialDimReg th ct T Γ i x Q μr = 0 := by
  rw [remainderUVValueD_eq_of_not_keep radialDimReg ct T hk]
  unfold GE.disExpr
  cases hR : GE.routing Γ with
  | none => simp
  | some R =>
    simp only [Finsupp.linearCombination_single, one_smul]
    funext ε
    exact termUVValueD_eq_zero_of_uvBarInput _ rfl rfl hhas
      (fun u ℓ ε s => congrFun (congrFun (GE.uvBarInput_eq_zero_of_preIntegrandD _
        (fun H η d => preIntegrandD_catEarsN2 hN2 _ rfl
          (by simp [GE.pairChain, GE.Term.base]) H η d) u ℓ) ε) s)
      (struckSE_eq_none_of_catEarsN2 hN2 _) ε

open Classical in
/-- **[R.15a.3.E.h2n6] Family split of the order-two sum failing `Keep`** (B67, "E.h2 h2n
plan"): the UV values [R.15a.d1] summed over the DIS cut graphs with `gPower = 2` failing
[R.15a.3.keep] are the dim-reg values [GE.17] of the `ctCurrent`/`ctQuark` counterterm graphs
([R.15a.3.E.h2e], [R.15a.3.E.h2f]) plus the UV values of the ordinary graphs with a [GE.19a] entry
that are not N2 (the N2 ones give `0`, [R.15a.3.E.h2n5]; the rest are N1 or N4,
[R.15a.3.E.h2n7]). -/
theorem sum_notKeep_remainderUVValueD_two_families (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
        remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
          (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
          GE.evalD radialDimReg (GE.disExpr th ct T Γ i x Q μr) ε +
        ∑ Γ ∈ (((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
            (fun Γ => GE.hasCt (Γ := Γ) = false ∧
              ((GE.routing Γ).any fun R => !(GE.uvSubsOf R).isEmpty) = true)).filter
            (fun Γ => ¬ catEarsN2 Γ),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε := by
  rw [sum_notKeep_remainderUVValueD_two_split, sum_notKeep_ct_two_eq_sum_quarkCt]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun Γ => catEarsN2 Γ),
    Finset.sum_eq_zero (fun Γ hΓ => ?_), zero_add]
  obtain ⟨hΓ, hN2⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hΓ, hhas, -⟩ := Finset.mem_filter.mp hΓ
  exact congrFun (remainderUVValueD_eq_zero_of_catEarsN2 ct T (Finset.mem_filter.mp hΓ).2 hhas
    hN2 i x Q μr) ε

end DISFact.CtGraphs
