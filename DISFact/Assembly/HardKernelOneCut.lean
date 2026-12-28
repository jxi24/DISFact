import DISFact.Assembly.HardKernelVertexAgree
import DISFact.Assembly.HardKernelTwoCut
import DISFact.Assembly.UVCatEarsN1Regroup

/-!
# Virtual part of the partonic side: the one-cut order-two graphs without counterterm (P4.h13)

The one-cut DIS graphs of a quark target with an open chain and no counterterm vertex are the labellings of the vertex
corrections `vertexG`, `vertexRG` and of the self-energies `seG f s` of the struck line on the side `s`
(`mem_labellings_oneCut`; a self-energy on a target leg is no DIS graph [G.20c]). The self-energies are on-shell insertions with value
`0`. Hence `sum_oneCut_noCt`: the sum is `2 e_f² F_V` at the endpoint.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

-- as in `HardKernelVertexAgree.lean`: do not unfold the set of labellings of a concrete graph
attribute [local irreducible] CtGraphs.labellings

/-! ### Classification -/

/-- **[P4.h13.y3]** The self-energy of the struck line on the side `s` of the cut. -/
abbrev seG (f : Fin nf) (s : Bool) : CutGraph nf :=
  realG f ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] (by decide) s s

/-- **[P4.h13.y4]** No self-energy on a target leg [G.20c], in terms of the skeleton. -/
theorem skel_no_leg (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5}
    {s : Fin 5 → Bool} (H : HasSkel Γ V F n true s) (hn : ∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j)
    (h4 : n 2 = 4) : skelPrev n 2 ≠ 0 ∧ n 3 ≠ 0 := by
  have hx : Γ.g.kind (V 3) = .qqg (F 2) := H.kind 3
  have hy : Γ.g.kind (V 4) = .qqg (F 3) := H.kind 4
  obtain ⟨a, b, c, va, vb, vc, fa, fb, fc, hat⟩ := orderOne_qqg_legs hD.wf hx
  obtain ⟨a', b', c', va', vb', vc', fa', fb', fc', hat'⟩ := orderOne_qqg_legs hD.wf hy
  have qa : Γ.g.vtx (Γ.g.pair a) = V 4 := by rw [← h4]; exact H.quark 2 a va fa
  have qb : Γ.g.vtx (Γ.g.pair b) = V (skelPrev n 2) := H.anti 2 b vb fb
  have qc : Γ.g.vtx (Γ.g.pair c) = V 4 := H.gluX c vc fc
  have qa' : Γ.g.vtx (Γ.g.pair a') = V (n 3) := H.quark 3 a' va' fa'
  have qb' : Γ.g.vtx (Γ.g.pair b') = V 3 := by
    have h := H.anti 3 b' vb' fb'
    rw [skelPrev_eq hn (i := 3) (j := 2) h4] at h
    exact h
  have qc' : Γ.g.vtx (Γ.g.pair c') = V 3 := H.gluY c' vc' fc'
  have ix := legVertexOK_of_inner hD (x := V 3) ⟨by rw [hx]; simp, by rw [hx]; rfl⟩
  have iy := legVertexOK_of_inner hD (x := V 4) ⟨by rw [hy]; simp, by rw [hy]; rfl⟩
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  constructor
  · intro h0
    have hb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target := by rw [qb, h0]; exact hT
    refine hD.no_target_leg _ (OrderTwo.isTargetLegCorrection_pair ix iy a b a' va qa (.inl vb) hb ?_)
    rintro h (hh | hh)
    · rcases hat h hh with rfl | rfl | rfl
      exacts [.inr (.inl (.inr qa)), .inl hb, .inr (.inl (.inr qc))]
    · rcases hat' h hh with rfl | rfl | rfl
      exacts [.inr (.inr rfl), .inr (.inl (.inl qb')), .inr (.inl (.inl qc'))]
  · intro h0
    have ha : Γ.g.kind (Γ.g.vtx (Γ.g.pair a')) = .target := by rw [qa', h0]; exact hT
    refine hD.no_target_leg _ (OrderTwo.isTargetLegCorrection_pair ix iy a a' b va qa (.inr va') ha ?_)
    rintro h (hh | hh)
    · rcases hat h hh with rfl | rfl | rfl
      exacts [.inr (.inl (.inr qa)), .inr (.inr rfl), .inr (.inl (.inr qc))]
    · rcases hat' h hh with rfl | rfl | rfl
      exacts [.inl ha, .inr (.inl (.inl qb')), .inr (.inl (.inl qc'))]

/-- **[P4.h13.y5]** The four one-cut shapes. -/
def IsVirt (n : Fin 4 → Fin 5) (sx sy : Bool) : Prop :=
  ∃ S ∈ [OrderTwoShape.outer true true, .outer false false, .struck (some true), .struck (some false)],
    S.next false = n ∧ S.sides = (sx, sy)

instance (n : Fin 4 → Fin 5) (sx sy : Bool) : Decidable (IsVirt n sx sy) := by
  unfold IsVirt; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
/-- **[P4.h13.y5] Finite check:** as [P4.h13.x9], with one cut line and no self-energy on a leg. -/
theorem cutCount_shape_one : ∀ (a b c d w : Fin 5) (sx sy : Bool),
    (![true, true, false, sx, sy] : Fin 5 → Bool) w = true →
    (∀ i : Fin 4, w = i.succ → skelPrev ![a, b, c, d] i = 0) →
    (∀ i : Fin 4, (![a, b, c, d] : Fin 4 → Fin 5) i = 0 →
      (![true, true, false, sx, sy] : Fin 5 → Bool) i.succ = false) →
    (∀ i j : Fin 4, (![a, b, c, d] : Fin 4 → Fin 5) i = ![a, b, c, d] j → ![a, b, c, d] i ≠ 0 → i = j) →
    (∀ i : Fin 4, ∃ j : Fin 12, i.succ = stepn ![a, b, c, d] j w) →
    (c = 4 → skelPrev ![a, b, c, d] 2 ≠ 0 ∧ d ≠ 0) → (d = 3 → skelPrev ![a, b, c, d] 3 ≠ 0 ∧ c ≠ 0) →
    cutCount ![a, b, c, d] sx sy = 1 →
    IsVirt ![a, b, c, d] sx sy ∨ IsVirt (swapNext ![a, b, c, d]) sy sx := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- **[P4.h13.y6]** The representatives of the four one-cut shapes. -/
theorem graph_virt (f f' : Fin nf) :
    (OrderTwoShape.outer true true).graph f f' false = vertexG f ∧
    (OrderTwoShape.outer false false).graph f f' false = vertexRG f ∧
    (OrderTwoShape.struck (some true)).graph f f' false = seG f true ∧
    (OrderTwoShape.struck (some false)).graph f f' false = seG f false := by
  have hF : repField ![.quark f, .antiquark f] (fun _ => f) false =
      ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f, .antiquark f, .gluon] := by
    funext h; fin_cases h <;> rfl
  have key : ∀ (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (sx sy : Bool),
      repGraph p hp ![.quark f, .antiquark f] (fun _ => f) false sx sy = realG f p hp sx sy := fun p hp sx sy =>
    congrArg (fun F : Fin 12 → FieldKind nf => ({
      g :=
        { nV := 5
          nH := 12
          vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
          kind := ![.target, .current f, .current f, .qqg f, .qqg f]
          pair := p
          pair_invol := hp
          field := F }
      side := ![true, true, false, sx, sy] } : CutGraph nf)) hF
  exact ⟨key _ _ _ _, key _ _ _ _, key _ _ _ _, key _ _ _ _⟩

set_option maxRecDepth 16384 in
/-- **[P4.h13.y7]** A graph with the skeleton of a one-cut shape and a quark line of flavour `f`. -/
theorem mem_virt_of_skel (hD : Γ.IsDIS) {f : Fin nf} {V' : Fin 5 → Fin Γ.g.nV} {F' : Fin 4 → Fin nf}
    {n' : Fin 4 → Fin 5} {a b : Bool} (H' : HasSkel Γ V' F' n' true ![true, true, false, a, b])
    (hF' : ∀ i k : Fin 4, n' i = k.succ → F' i = F' k) (hi : ∃ i, F' i = f) (hR : IsVirt n' a b) :
    Γ ∈ labellings (vertexG f) ∨ Γ ∈ labellings (vertexRG f) ∨ Γ ∈ labellings (seG f true) ∨
      Γ ∈ labellings (seG f false) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨S, hS, rfl, hs⟩ := hR
  have hfl := flav_eq S false hF'
  have hS' : S = .outer true true ∨ S = .outer false false ∨ S = .struck (some true) ∨ S = .struck (some false) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hS
  have hj : S.joined = true := by rcases hS' with h | h | h | h <;> rw [h] <;> rfl
  have hconst : S.flav (F' 2) (F' 3) = fun _ => F' 2 := by
    rcases hS' with h | h | h | h <;> rw [h] <;> rfl
  have hF2 : F' 2 = f := by
    rw [hconst] at hfl
    rw [← hi, ← hfl]
  obtain ⟨hwf, V₀, H₀⟩ := S.graph_spec (F' 2) (F' 3) false
  have H'' : HasSkel Γ V' (S.flav (F' 2) (F' 3)) (S.next false) S.joined
      ![true, true, false, S.sides.1, S.sides.2] := by
    rw [hfl, hj, hs]; exact H'
  have hm := mem_labellings_of_hasSkel hwf hD.wf H₀ H''
  rw [hF2] at hm
  obtain ⟨e1, e2, e3, e4⟩ := graph_virt f (F' 3)
  refine mem_labellings_of_eq ?_ hm
  rcases hS' with rfl | rfl | rfl | rfl
  exacts [.inl e1, .inr (.inl e2), .inr (.inr (.inl e3)), .inr (.inr (.inr e4))]

/-- **[P4.h13.y8] One-cut graphs of a quark target with an open chain and no counterterm** are the labellings of the two
vertex corrections and the two self-energies of the struck line. -/
theorem mem_labellings_oneCut (hΓ : Γ ∈ disGraphs nf 2) (hc1 : (cutReps (Γ := Γ)).length = 1) {f : Fin nf}
    (hlegs : partonicTreeLegs Γ (.quark f)) {t : Term Γ} {hs : List (Fin Γ.g.nH)}
    (hoc : openChain t = some hs) (hct : ¬ hasCt (Γ := Γ) = true) :
    Γ ∈ labellings (vertexG f) ∨ Γ ∈ labellings (vertexRG f) ∨ Γ ∈ labellings (seG f true) ∨
      Γ ∈ labellings (seG f false) := by
  have hD : Γ.IsDIS := ((Set.Finite.mem_toFinset _).mp hΓ).1
  obtain ⟨V, F, n, a, b, w0, H, hn, hF, hflav, hside0, hstart, hend, hreach⟩ :=
    skel_of_openChain hΓ hlegs hoc hct
  rw [length_cutReps_skel hD H] at hc1
  have hs' : ∀ k : Fin 4, Equiv.swap (3 : Fin 5) 4 k.succ = (Equiv.swap (2 : Fin 4) 3 k).succ := by
    decide
  have hss : ∀ w : Fin 5, Equiv.swap (3 : Fin 5) 4 (Equiv.swap (3 : Fin 5) 4 w) = w := by decide
  have hnv : n = ![n 0, n 1, n 2, n 3] := by funext i; fin_cases i <;> rfl
  have hl1 : n 2 = 4 → skelPrev n 2 ≠ 0 ∧ n 3 ≠ 0 := skel_no_leg hD H hn
  have hl2 : n 3 = 3 → skelPrev n 3 ≠ 0 ∧ n 2 ≠ 0 := by
    intro h
    have hn' : ∀ i j : Fin 4, swapNext n i = swapNext n j → swapNext n i ≠ 0 → i = j := by
      intro i j hij h0
      have h1 : n (Equiv.swap 2 3 i) = n (Equiv.swap 2 3 j) := (Equiv.swap (3 : Fin 5) 4).injective hij
      have h2 : n (Equiv.swap 2 3 i) ≠ 0 := by
        intro h3
        apply h0
        change Equiv.swap (3 : Fin 5) 4 (n (Equiv.swap 2 3 i)) = 0
        rw [h3]; decide
      exact (Equiv.swap (2 : Fin 4) 3).injective (hn _ _ h1 h2)
    have e2 : swapNext n 2 = 4 := by
      change Equiv.swap (3 : Fin 5) 4 (n 3) = 4
      rw [h]; decide
    obtain ⟨h1, h2⟩ := skel_no_leg hD (H.swap hn) hn' e2
    constructor
    · intro h3
      apply h1
      refine skelPrev_eq_zero fun j hj => ?_
      have h4 : n (Equiv.swap 2 3 j) = 4 := by
        have h5 : Equiv.swap (3 : Fin 5) 4 (n (Equiv.swap 2 3 j)) = 3 := hj
        rw [← hss (n (Equiv.swap 2 3 j)), h5]; decide
      rw [skelPrev_eq hn (i := 3) (j := Equiv.swap 2 3 j) h4] at h3
      exact Fin.succ_ne_zero _ h3
    · intro h3
      apply h2
      change Equiv.swap (3 : Fin 5) 4 (n 2) = 0
      rw [h3]; decide
  have hfin : IsVirt n a b ∨ IsVirt (swapNext n) b a := by
    rw [hnv] at hstart hend hn hreach hc1 hl1 hl2 ⊢
    exact cutCount_shape_one _ _ _ _ w0 _ _ hside0 hstart hend hn hreach hl1 hl2 hc1
  rcases hfin with h | h
  · exact mem_virt_of_skel hD H hF hflav h
  · refine mem_virt_of_skel hD (H.swap hn) (fun i k hik => ?_) ?_ h
    · refine hF _ _ ?_
      rw [← hs', ← hik, swapNext, hss]
    · obtain ⟨i, hi⟩ := hflav
      exact ⟨Equiv.swap 2 3 i, by rw [Function.comp_apply, Equiv.swap_apply_self]; exact hi⟩

/-! ### Graphs with value zero -/

/-- **[P4.h13.y9]** No residue term [GE.E27r] without a `ctQuark` vertex. -/
theorem struckCt_eq_none (h : ∀ v g n, Γ.g.kind v ≠ .ctQuark g n) (t : Term Γ) : struckCt t = none := by
  unfold struckCt
  split
  · dsimp only
    rw [if_neg]
    intro hif
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hif
    rcases hif with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    · split at h'
      · rename_i hk
        exact h _ _ _ hk
      · cases h'
  · rfl

/-- **[P4.h13.y9]** Then the cut-line branch [G.37.E32r] is `0`. -/
theorem disCutCt_eq_zero (h : ∀ v g n, Γ.g.kind v ≠ .ctQuark g n) (D : DimReg) (R : MomentumRouting Γ) (t : Term Γ)
    (ε : ℂ) : disCutCt D R t ε = 0 := by
  unfold disCutCt
  split_ifs
  · rfl
  · rw [struckCt_eq_none h t]

/-- **[P4.h13.y10]** The endpoint value of `0` on any interval. -/
theorem endpointRegAny_zero' (L : ℝ) : DR.endpointRegAny (fun _ => (0 : ℂ)) L = 0 := by
  have h := DR.endpointRegAny_const_mul (c := (2 : ℂ)) two_ne_zero (fun _ => (0 : ℂ)) L
  simp only [mul_zero] at h
  linear_combination -h

/-- **[P4.h13.y11]** No numerator, no endpoint value [G.37.E32]. -/
theorem disEndpoint_eq_zero {t : Term Γ} (hn : ∀ (H : HardSplit Γ) (η : ℝ) (d : ℂ), quarkDISNumerator t H η d = 0)
    (L : FullLoop Γ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) : disEndpoint radialDimReg t L ε = 0 := by
  have hr : radialDimReg.integral (FR.transverseDim ε) 0 (fun _ _ => (0 : ℂ)) = 0 := by
    have h := radialDimReg_vertex one_pos h0 h1 0 0
    simp only [zero_div, zero_mul, add_zero] at h
    exact h
  have hl : limUnder (𝓝[>] (0 : ℝ)) (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  have hv : ∀ c, virtualLoop radialDimReg t L c (quarkDISNumerator t) ε = 0 := by
    intro c
    unfold virtualLoop
    simp only [hn, integral_zero, hl]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun x hx => ?_)
    obtain ⟨⟨lo, hi⟩, -, rfl⟩ := List.mem_map.1 hx
    change DR.endpointRegAny (fun _ => radialDimReg.integral (FR.transverseDim ε) 0 fun _ _ => (0 : ℂ)) (hi - lo) = 0
    rw [hr]
    exact endpointRegAny_zero' _
  have hz : oneParticleCut t.kin.Q 0 = 0 := by
    simp only [oneParticleCut, mul_zero, zero_div]; rfl
  unfold disEndpoint
  rcases hardShape t.route with _ | ⟨j, c⟩ | _
  · rw [hn, mul_zero, hz]
  · change oneParticleCut _ (_ * virtualLoop radialDimReg t L c (quarkDISNumerator t) ε) = 0
    rw [hv, mul_zero, hz]
  · change oneParticleCut _ (_ * 0) = 0
    rw [mul_zero, hz]

/-- **[P4.h13.y12.all]** A one-cut graph without an open chain and without `ctQuark` has the value `0`. -/
theorem disOneLoop_oneCut_eq_zero_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hc1 : (cutReps (Γ := Γ)).length = 1) (hk : ∀ v g n, Γ.g.kind v ≠ .ctQuark g n)
    (hchain : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), openChain (Term.base k R) = none)
    (Q μ : ℝ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) : disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
  classical
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hc1
  unfold disOneLoop
  split_ifs with hQ hcond
  · rcases hR : routing Γ with _ | R
    · rfl
    · dsimp only
      split_ifs
      · exact disCutCt_eq_zero hk _ _ _ _
      · rw [ha]
        dsimp only
        split
        · refine disEndpoint_eq_zero (fun H η d => ?_) _ h0 h1
          unfold quarkDISNumerator
          have h := hchain (disTerm th ct R sf Q μ 1 hQ one_pos).kin R
          change openChain (disTerm th ct R sf Q μ 1 hQ one_pos) = none at h
          rw [h]
        · rfl
  · rfl
  · rfl

/-- **[P4.h13.y12]** A one-cut graph without an open chain and without `ctQuark` has the value `0`. -/
theorem disOneLoop_oneCut_eq_zero {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hc1 : (cutReps (Γ := Γ)).length = 1) (hk : ∀ v g n, Γ.g.kind v ≠ .ctQuark g n)
    (hchain : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), openChain (Term.base k R) = none)
    (Q μ : ℝ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) : disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = 0 :=
  disOneLoop_oneCut_eq_zero_all .F2 ct f hc1 hk hchain Q μ h0 h1

/-- **[P4.h13.y13]** In the self-energy graphs the lines before and after the insertion have the same routing. -/
theorem se_same {f : Fin nf} {s : Bool} (R : MomentumRouting (seG f s)) :
    (∀ j, R.loopCoeff (2 : Fin 12) j = R.loopCoeff (9 : Fin 12) j) ∧ R.qCoeff (2 : Fin 12) = R.qCoeff (9 : Fin 12) := by
  constructor
  · intro j
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R j
    have p2 := pr 2
    have p6 := pr 6
    have p8 := pr 8
    simp at p2 p6 p8 v0 v1 v2 v3 v4
    omega
  · obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p2 := pr 2
    have p6 := pr 6
    have p8 := pr 8
    simp at p2 p6 p8 v0 v1 v2 v3 v4
    omega

/-- **[P4.h13.y14]** They are on-shell insertions [GE.E27b]. -/
theorem onShellInsertion_se {f : Fin nf} (s : Bool) (k : Kin nf) (R : MomentumRouting (seG f s)) :
    onShellInsertion (Term.base k R) = true := by
  obtain ⟨e1, e2⟩ := se_same R
  simp only [onShellInsertion, Bool.and_eq_true, List.any_eq_true]
  cases s
  · refine ⟨(9 : Fin 12), List.mem_finRange _, ?_, (2 : Fin 12), List.mem_finRange _, ?_, ?_⟩
    · simp [Canon.isCut]
    · simp [Canon.isCut]
    · simp [Term.base, e1, e2]
  · refine ⟨(2 : Fin 12), List.mem_finRange _, ?_, (9 : Fin 12), List.mem_finRange _, ?_, ?_⟩
    · simp [Canon.isCut]
    · simp [Canon.isCut]
    · simp [Term.base, e1, e2]

/-- **[P4.h13.y15.all]** Every labelling of the self-energy graphs of the struck line has the value `0`. -/
theorem disOneLoop_se_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (s : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (seG f s)) (Q μ : ℝ) (ε : ℂ) :
    disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
  classical
  obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  have hk : ∀ v g n, ((seG f s).relabel σV σH).g.kind v ≠ .ctQuark g n := by
    intro v g n
    change (seG f s).g.kind (σV.symm v) ≠ _
    generalize σV.symm v = w
    revert w
    intro w
    fin_cases w <;> simp
  unfold disOneLoop
  split_ifs with hQ hcond
  · rcases hR : routing ((seG f s).relabel σV σH) with _ | R
    · rfl
    · dsimp only
      have h : onShellInsertion (disTerm th ct R sf Q μ 1 hQ one_pos) = true :=
        (onShellInsertion_unrelabel (disTerm th ct R sf Q μ 1 hQ one_pos).kin R).trans
          (onShellInsertion_se s _ R.unrelabel)
      rw [if_pos (by rw [h, Bool.or_true])]
      exact disCutCt_eq_zero hk _ _ _ _
  · rfl
  · rfl

/-- **[P4.h13.y15]** Every labelling of the self-energy graphs of the struck line has the value `0`. -/
theorem disOneLoop_se {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (s : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (seG f s)) (Q μ : ℝ) (ε : ℂ) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = 0 :=
  disOneLoop_se_all .F2 ct f s hΓ Q μ ε

/-! ### The sum -/

set_option maxRecDepth 16384 in
/-- **[P4.h13.y16]** The two vertex classes have `5! 12!` labellings each and are disjoint. -/
theorem labellings_vertex (f : Fin nf) :
    (labellings (vertexG f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (vertexRG f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
    Disjoint (labellings (vertexG f)) (labellings (vertexRG f)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine card_labellings_of_rigid_legs _ (fun v => ?_) ?_
    · fin_cases v
      · exact ⟨(0 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(2 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(4 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(7 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(10 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp
  · refine card_labellings_of_rigid_legs _ (fun v => ?_) ?_
    · fin_cases v
      · exact ⟨(0 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(3 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(5 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(6 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
      · exact ⟨(9 : Fin 12), rfl, fun h' => by fin_cases h' <;> simp⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp
  · refine disjoint_of_nbKind (Γ₁ := vertexG f) (Γ₂ := vertexRG f) true false ?_ ?_
    · rintro ⟨h, h1, h2, h3, h4⟩; fin_cases h <;> simp at h1 h2 h3 h4
    · exact ⟨(3 : Fin 12), ⟨f, rfl⟩, rfl, ⟨f, rfl⟩, rfl⟩

set_option maxRecDepth 16384 in
/-- **[P4.h13.y17.all] The virtual part of the partonic side:** the one-cut order-two DIS graphs of a quark target without
counterterm vertex sum to `2 e_f² F_V` at the endpoint. -/
theorem sum_oneCut_noCt_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 1 ∧ ¬ hasCt (Γ := Γ) = true),
      (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta) =
      2 * (bornFactor sf * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
  classical
  obtain ⟨c1, c2, hd⟩ := labellings_vertex f
  let g : CutGraph th.nf → ℂ := fun Γ => (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta
  let s := (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 1 ∧ ¬ hasCt (Γ := Γ) = true)
  have hnct : ∀ {Γ : CutGraph th.nf}, ¬ hasCt (Γ := Γ) = true → ∀ v g n, Γ.g.kind v ≠ .ctQuark g n := by
    intro Γ h v g n hv
    exact h (List.any_eq_true.mpr ⟨v, List.mem_finRange v, by rw [hv]; rfl⟩)
  have hsub : ∀ {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {a b : Bool}, (realG f p hp a b).IsDIS →
      (cutReps (Γ := realG f p hp a b)).length = 1 → labellings (realG f p hp a b) ⊆ s := by
    intro p hp a b hD hc Γ hΓ
    have hl := (length_cutReps_of_mem hΓ).trans hc
    obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
    refine Finset.mem_filter.2 ⟨?_, hl, ?_⟩
    · simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hD.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans
        (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])⟩
    · intro h
      obtain ⟨v, -, hv⟩ := List.any_eq_true.mp h
      change ((realG f p hp a b).g.kind (σV.symm v)).ctOrder.isSome = true at hv
      generalize σV.symm v = w at hv
      revert w
      intro w
      fin_cases w <;> simp [VertexKind.ctOrder]
  have s1 := hsub (vertexG_isDIS f) (by obtain ⟨x, hx⟩ := (data_vertex f).cut; rw [hx]; rfl)
  have s2 := hsub (vertexRG_isDIS f) (by obtain ⟨x, hx⟩ := (data_vertexR f).cut; rw [hx]; rfl)
  have hU : (∑ Γ ∈ s, g Γ) = ∑ Γ ∈ labellings (vertexG f) ∪ labellings (vertexRG f), g Γ := by
    symm
    refine Finset.sum_subset (Finset.union_subset s1 s2) fun Γ hΓ hn => ?_
    obtain ⟨hΓ, hc, hct⟩ := Finset.mem_filter.1 hΓ
    have hz : disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
      by_cases hl : partonicTreeLegs Γ (.quark f)
      · by_cases ho : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), openChain (Term.base k R) = none
        · exact disOneLoop_oneCut_eq_zero_all sf ct f hc (hnct hct) ho Q μ h0 h1
        · push Not at ho
          obtain ⟨k, R, ho⟩ := ho
          obtain ⟨hs, ho⟩ := Option.ne_none_iff_exists'.1 ho
          rcases mem_labellings_oneCut hΓ hc hl ho hct with h | h | h | h
          · exact absurd (Finset.mem_union_left _ h) hn
          · exact absurd (Finset.mem_union_right _ h) hn
          · exact disOneLoop_se_all sf ct f true h Q μ ε
          · exact disOneLoop_se_all sf ct f false h Q μ ε
      · unfold disOneLoop
        rw [dite_eq_left hQ, ite_eq_right fun h => hl h.2]
    change CoeffFn.delta _ = 0
    rw [hz]
    rfl
  have hval : ∀ Γ₀ : CutGraph th.nf, (Γ₀ = vertexG f ∨ Γ₀ = vertexRG f) →
      (labellings Γ₀).card = Nat.factorial 5 * Nat.factorial 12 →
      (∑ Γ ∈ labellings Γ₀, g Γ) = (bornFactor sf * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
    intro Γ₀ h hc
    have hF : ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero 5) (by exact_mod_cast Nat.factorial_ne_zero 12)
    rw [Finset.sum_congr rfl fun Γ hΓ => (by
      have hm : Γ ∈ labellings (vertexG f) ∨ Γ ∈ labellings (vertexRG f) := by
        rcases h with rfl | rfl
        exacts [.inl hΓ, .inr hΓ]
      have hn : Γ.g.nV = 5 ∧ Γ.g.nH = 12 := by
        obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
        rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
      change (disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε).delta = _
      rw [disOneLoop_vertex_relabel_all sf th ct f hG μ hQ h0 h1 hm, partonicTreeDelta, hn.1, hn.2] :
        g Γ = ((bornFactor sf * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε))) /
          ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))), Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_mul]
    exact mul_div_cancel₀ _ hF
  change (∑ Γ ∈ s, g Γ) = _
  rw [hU, Finset.sum_union hd, hval _ (.inl rfl) c1, hval _ (.inr rfl) c2]
  ring

/-- **[P4.h13.y17] The virtual part of the partonic side:** the one-cut order-two DIS graphs of a quark target without
counterterm vertex sum to `2 e_f² F_V` at the endpoint. -/
theorem sum_oneCut_noCt (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 1 ∧ ¬ hasCt (Γ := Γ) = true),
      (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε).delta) =
      2 * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
  simpa only [bornFactor_F2, one_mul] using sum_oneCut_noCt_all .F2 th ct f hG μ hQ h0 h1

end DISFact.HardKernelReal
