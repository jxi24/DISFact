import DISFact.Assembly.OrderOnePdfClassify
import DISFact.Assembly.LowOrderChainDirac
import DISFact.Graphs.LowOrderBubbleColor

/-! # Colour trace of an order-one PDF graph

A closed fundamental colour line with a single generator gives `tr t^a = 0`. The colour sum of
[GE.E26a] is averaged over the simultaneous cyclic shift of the fundamental labels on the closed
line. The shift changes neither the target factor nor the Dirac matrix. Used in [P4.h8.s2.z5]
and [P4.h8.s2.z6]. -/

namespace DISFact

namespace GE

open _root_.DISFact CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h8.s2.z15]** Species with a fundamental colour label in the evaluator [GE.E1d]. -/
def IsFund (f : FieldKind nf) : Prop := CutGraph.isQuarkLike f ∨ f = .eikonal

/-- **[P4.h8.s2.z15]** Cyclic shift of a fundamental colour label (identity on other labels). -/
def shiftCol : (f : FieldKind nf) → Fin 3 → evColor f → evColor f
  | .quark _, k, i => @HAdd.hAdd (Fin 3) (Fin 3) (Fin 3) _ i k
  | .antiquark _, k, i => @HAdd.hAdd (Fin 3) (Fin 3) (Fin 3) _ i k
  | .eikonal, k, i => @HAdd.hAdd (Fin 3) (Fin 3) (Fin 3) _ i k
  | .gluon, _, i => i
  | .ghost, _, i => i
  | .antighost, _, i => i

/-- **[P4.h8.s2.z15]** The shift adds `k` to a fundamental label. -/
theorem col3_shiftCol {f : FieldKind nf} (hf : IsFund f) (k : Fin 3) (i : evColor f) :
    col3 f (shiftCol f k i) = col3 f i + k := by
  cases f <;> first | rfl | (simp [IsFund, CutGraph.isQuarkLike] at hf)

/-- **[P4.h8.s2.z15]** The shift does not change adjoint labels. -/
theorem adjOf_shiftCol (f : FieldKind nf) (k : Fin 3) (i : evColor f) :
    adjOf f (shiftCol f k i) = adjOf f i := by
  cases f <;> rfl

/-- **[P4.h8.s2.z15]** The shift by `-k` inverts the shift by `k`. -/
theorem shiftCol_neg (f : FieldKind nf) (k : Fin 3) (i : evColor f) :
    shiftCol f (-k) (shiftCol f k i) = i := by
  cases f
  case quark => exact add_neg_cancel_right (G := Fin 3) i k
  case antiquark => exact add_neg_cancel_right (G := Fin 3) i k
  case eikonal => exact add_neg_cancel_right (G := Fin 3) i k
  all_goals rfl

/-- **[P4.h8.s2.z16]** Simultaneous shift of the colour labels on the half-edges in `S`. -/
def shiftOn (S : Finset (Fin Γ.g.nH)) (k : Fin 3) (σ : Assign Γ) : Assign Γ :=
  fun h => ((σ h).1, if h ∈ S then shiftCol _ k (σ h).2 else (σ h).2)

/-- **[P4.h8.s2.z16]** The fundamental label of a shifted assignment. -/
theorem col3_shiftOn {S : Finset (Fin Γ.g.nH)} (hS : ∀ h ∈ S, IsFund (Γ.g.field h))
    (k : Fin 3) (σ : Assign Γ) (h : Fin Γ.g.nH) :
    col3 (Γ.g.field h) (shiftOn S k σ h).2 =
      if h ∈ S then col3 (Γ.g.field h) (σ h).2 + k else col3 (Γ.g.field h) (σ h).2 := by
  unfold shiftOn
  split_ifs with hh
  · simp only [ite_eq_left hh]; exact col3_shiftCol (hS h hh) k _
  · simp only [ite_eq_right hh]

/-- **[P4.h8.s2.z16]** The adjoint label of a shifted assignment. -/
theorem adjOf_shiftOn (S : Finset (Fin Γ.g.nH)) (k : Fin 3) (σ : Assign Γ) (h : Fin Γ.g.nH) :
    adjOf (Γ.g.field h) (shiftOn S k σ h).2 = adjOf (Γ.g.field h) (σ h).2 := by
  unfold shiftOn
  by_cases hh : h ∈ S
  · simp only [ite_eq_left hh]; exact adjOf_shiftCol _ k _
  · simp only [ite_eq_right hh]

/-- **[P4.h8.s2.z16]** The shift is a permutation of the assignments. -/
def shiftEquiv (S : Finset (Fin Γ.g.nH)) (k : Fin 3) : Assign Γ ≃ Assign Γ where
  toFun := shiftOn S k
  invFun := shiftOn S (-k)
  left_inv := by
    intro σ
    funext h
    refine Prod.ext rfl ?_
    by_cases hh : h ∈ S
    · simp only [shiftOn, ite_eq_left hh]; exact shiftCol_neg _ k _
    · simp only [shiftOn, ite_eq_right hh]
  right_inv := by
    intro σ
    funext h
    refine Prod.ext rfl ?_
    by_cases hh : h ∈ S
    · simp only [shiftOn, ite_eq_left hh]
      have := shiftCol_neg (Γ.g.field h) (-k) (σ h).2
      rwa [neg_neg] at this
    · simp only [shiftOn, ite_eq_right hh]

/-- **[P4.h8.s2.z17]** A sum over assignments vanishes if the sum over every shift orbit does. -/
theorem sum_assign_eq_zero_of_shift (S : Finset (Fin Γ.g.nH)) (F : Assign Γ → ℂ)
    (h : ∀ σ, ∑ k : Fin 3, F (shiftOn S k σ) = 0) : ∑ σ, F σ = 0 := by
  have h3 : ∑ _k : Fin 3, ∑ σ, F σ = 0 := by
    calc ∑ _k : Fin 3, ∑ σ, F σ = ∑ k : Fin 3, ∑ σ, F (shiftOn S k σ) :=
          Finset.sum_congr rfl fun k _ => (Equiv.sum_comp (shiftEquiv S k) F).symm
      _ = ∑ σ, ∑ k : Fin 3, F (shiftOn S k σ) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun σ _ => h σ
  simpa using h3

/-- **[P4.h8.s2.z18]** The target factor [GE.E11] reads only the labels at the target. -/
theorem targetFactor_congr_assign (t : Term Γ) {σ σ' : Assign Γ} (L : FullLoop Γ)
    (vT : Fin Γ.g.nV) (h : ∀ e, Γ.g.vtx e = vT → σ e = σ' e) :
    targetFactor t σ L vT = targetFactor t σ' L vT := by
  have hmem : ∀ e ∈ targetFactorEdges t vT, σ e = σ' e := by
    intro e he
    have h' := (mem_targetFactorEdges t vT e).mp he
    exact h e (by simpa [hList] using h')
  unfold targetFactor targetFactorOn
  refine congrArg (_ * ·) ?_
  dsimp only
  congr 1
  · funext j
    rw [hmem _ (List.get_mem _ _)]
  · funext j
    rw [hmem _ (List.get_mem _ _)]

/-- **[P4.h8.s2.z19]** The sum of a matrix over the cyclic shifts of a diagonal entry is its
trace. -/
theorem sum_shift_diag (M : Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3) :
    ∑ k : Fin 3, M (c + k) (c + k) = M.trace :=
  Equiv.sum_comp (Equiv.addLeft c) fun i => M i i

/-- **[P4.h8.s2.z19]** The Wilson generator [GE.E9e] is a sign times `t^a` in one of the two slot
orders, for every assignment. -/
theorem eikonalVertexColor_eq (e₁ e₂ hg : Fin Γ.g.nH) : ∃ s : ℂ,
    (∀ τ : Assign Γ, eikonalVertexColor τ e₁ e₂ hg = s * SU3.su3.t (adjOf (Γ.g.field hg) (τ hg).2)
      (col3 (Γ.g.field e₁) (τ e₁).2) (col3 (Γ.g.field e₂) (τ e₂).2)) ∨
    (∀ τ : Assign Γ, eikonalVertexColor τ e₁ e₂ hg = s * SU3.su3.t (adjOf (Γ.g.field hg) (τ hg).2)
      (col3 (Γ.g.field e₂) (τ e₂).2) (col3 (Γ.g.field e₁) (τ e₁).2)) := by
  rcases eikonalColorSlots_eq (Γ := Γ) e₁ e₂ with h | h
  · refine ⟨?s, .inl fun τ => ?h⟩
    case h =>
      unfold eikonalVertexColor
      rw [h]
      exact rfl
  · refine ⟨?s, .inr fun τ => ?h⟩
    case h =>
      unfold eikonalVertexColor
      rw [h]
      exact rfl

-- the colour factor is unfolded once per property
set_option maxHeartbeats 1600000 in
/-- **[P4.h8.s2.z20] `tr t^a = 0` on a closed colour line.** Let `S` be a set of fundamental
half-edges closed under pairing, containing the fundamental legs of the only interaction vertex
`x` (a `qqg` or `eikonalG` vertex) and both or none of the legs of each operator. If the colour
`δ`s of the lines and operators on `S` identify the fundamental labels at `x`, the colour factor
[GE.E25] sums to zero over the simultaneous shifts of the labels on `S`. -/
theorem sum_colorFactorD_shiftOn {a : Parton nf} (hP : Γ.IsPDF a) (ha : a ≠ .gluon)
    (S : Finset (Fin Γ.g.nH)) (x : Fin Γ.g.nV)
    (hx : (∃ f, Γ.g.kind x = .qqg f) ∨ Γ.g.kind x = .eikonalG)
    (hV : ∀ v, Γ.g.kind v = .target ∨ (∃ b, Γ.g.kind v = .pdfOp b) ∨ v = x)
    (hS : ∀ h ∈ S, IsFund (Γ.g.field h)) (hSp : ∀ h ∈ S, Γ.g.pair h ∈ S)
    (hSx : ∀ h, Γ.g.vtx h = x → IsFund (Γ.g.field h) → h ∈ S)
    (hSo : ∀ h h', Γ.g.vtx h = Γ.g.vtx h' → (∃ b, Γ.g.kind (Γ.g.vtx h) = .pdfOp b) →
      h ∈ S → h' ∈ S)
    (hconn : ∀ c : Fin Γ.g.nH → Fin 3, (∀ h ∈ S, c h = c (Γ.g.pair h)) →
      (∀ h ∈ S, ∀ h' ∈ S, (∃ b, Γ.g.kind (Γ.g.vtx h) = .pdfOp b) → Γ.g.vtx h = Γ.g.vtx h' →
        c h = c h') →
      ∀ h ∈ S, ∀ h' ∈ S, Γ.g.vtx h = x → Γ.g.vtx h' = x → c h = c h')
    (t : Term Γ) (σ : Assign Γ) :
    ∑ k : Fin 3, colorFactorD t (shiftOn S k σ) = 0 := by
  classical
  -- operators of `Γ` all carry the parton `a`
  have hopa : ∀ v b, Γ.g.kind v = .pdfOp b → Γ.g.kind v = .pdfOp a := by
    obtain ⟨p, q, -, kp, kq, -, -, hops⟩ := hP.ops
    intro v b hv
    rcases hops v b hv with e | e <;> rw [e] <;> assumption
  have hxt : Γ.g.kind x ≠ .target := by
    rcases hx with ⟨f, h⟩ | h <;> rw [h] <;> simp
  have hxo : isPdfOp x = false := by
    rcases hx with ⟨f, h⟩ | h <;> simp [isPdfOp, h]
  -- the factors of [GE.E25], with the properties used
  obtain ⟨V, L, hVL, hVt, hVo, hVo', hVx, hL, hL'⟩ :
      ∃ (V : Assign Γ → Fin Γ.g.nV → ℂ) (L : Assign Γ → Fin Γ.g.nH → ℂ),
        (∀ τ, colorFactorD t τ = (∏ v, V τ v) *
          ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), L τ h) ∧
        (∀ τ v, Γ.g.kind v = .target → V τ v = 1) ∧
        (∀ τ h h', (∃ b, Γ.g.kind (Γ.g.vtx h) = .pdfOp b) → Γ.g.vtx h = Γ.g.vtx h' →
          col3 (Γ.g.field h) (τ h).2 ≠ col3 (Γ.g.field h') (τ h').2 → V τ (Γ.g.vtx h) = 0) ∧
        (∀ k v, (∃ b, Γ.g.kind v = .pdfOp b) → V (shiftOn S k σ) v = V σ v) ∧
        ((∀ h ∈ S, ∀ h' ∈ S, Γ.g.vtx h = x → Γ.g.vtx h' = x →
            col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field h') (σ h').2) →
          ∑ k : Fin 3, V (shiftOn S k σ) x = 0) ∧
        (∀ τ, ∀ h ∈ S, col3 (Γ.g.field h) (τ h).2 ≠
          col3 (Γ.g.field (Γ.g.pair h)) (τ (Γ.g.pair h)).2 → L τ h = 0) ∧
        (∀ k h, L (shiftOn S k σ) h = L σ h) := by
    refine ⟨?V, ?L, fun τ => ?eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case eq => exact rfl
    · intro τ v hv
      simp only [hv, ite_true]
    · -- operator `δ`
      intro τ h h' hop hvv hne
      obtain ⟨b, hb⟩ := hop
      have hk := hopa _ b hb
      obtain ⟨y, e, hy, he, hfy, hfe, hat⟩ := pdf_op_legs hP hk
      have hye : Γ.g.field y ≠ .eikonal := by
        rw [hfy]; cases a <;> simp [Parton.toField, FieldKind.dual] at ha ⊢ <;> split <;> simp
      have hce : col3 (Γ.g.field e) (τ e).2 ≠ col3 (Γ.g.field y) (τ y).2 := by
        intro hc
        rcases hat h rfl with e1 | e1 <;> rcases hat h' hvv.symm with e2 | e2 <;>
          rw [e1, e2] at hne <;> first | exact hne rfl | exact hne hc | exact hne hc.symm
      have hkt : Γ.g.kind (Γ.g.vtx h) ≠ .target := by rw [hk]; simp
      have hio : isPdfOp (Γ.g.vtx h) = true := by simp [isPdfOp, hk]
      have h1 : findField Γ (Γ.g.vtx h) .eikonal 0 = some e := by
        refine findField_zero_of_unique he hfe fun z hz hfz => ?_
        rcases hat z hz with e1 | e1
        · rw [e1] at hfz; exact absurd hfz hye
        · exact e1
      simp only [ite_eq_right hkt, hio, ite_true, h1]
      split
      · next e' hp he' hp' =>
        have hm := List.mem_of_getElem? hp'
        simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hm
        cases he'
        rcases hat hp hm.1 with e1 | e1
        · subst e1; exact ite_eq_right hce
        · subst e1; exact absurd hfe hm.2
      · rfl
    · -- operator `δ`s are invariant
      intro k v hop
      obtain ⟨b, hb⟩ := hop
      have hkt : Γ.g.kind v ≠ .target := by rw [hb]; simp
      have hio : isPdfOp v = true := by simp [isPdfOp, hb]
      simp only [ite_eq_right hkt, hio, ite_true]
      split
      · next e hp he hp' =>
        have hm := List.mem_of_getElem? hp'
        have hm' := List.mem_of_getElem? he
        simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hm hm'
        have hiff : e ∈ S ↔ hp ∈ S :=
          ⟨hSo e hp (by rw [hm'.1, hm.1]) ⟨b, by rw [hm'.1, hb]⟩,
            hSo hp e (by rw [hm'.1, hm.1]) ⟨b, by rw [hm.1, hb]⟩⟩
        rw [col3_shiftOn hS, col3_shiftOn hS]
        by_cases hh : hp ∈ S
        · simp only [hiff.2 hh, hh, ite_true, add_left_inj]
        · simp only [mt hiff.1 hh, hh, ite_false]
      · rfl
    · -- the generator: `tr t^a = 0`
      intro hc
      rcases hx with ⟨f, hk⟩ | hk
      · simp only [ite_eq_right hxt, hxo, Bool.false_eq_true, ite_false, hk, reduceCtorEq,
          Model.SM.slotKinds, Model.SM.lineRule]
        cases h1 : slotHE Γ x [FieldKind.antiquark f, .quark f, .gluon] 1 with
        | none => simp
        | some hO =>
          cases h0 : slotHE Γ x [FieldKind.antiquark f, .quark f, .gluon] 0 with
          | none => simp
          | some hI =>
            have sO := slotHE_spec h1
            have sI := slotHE_spec h0
            have fO : IsFund (Γ.g.field hO) := by
              have := sO.2; simp at this; rw [← this]; exact .inl trivial
            have fI : IsFund (Γ.g.field hI) := by
              have := sI.2; simp at this; rw [← this]; exact .inl trivial
            have mO := hSx hO sO.1 fO
            have mI := hSx hI sI.1 fI
            simp only [col3_shiftOn hS, ite_eq_left mO, ite_eq_left mI, hc hO mO hI mI sO.1 sI.1,
              adjOf_shiftOn]
            refine (sum_shift_diag _ _).trans ?_
            exact SU3.su3.traceless _
      · simp only [ite_eq_right hxt, hxo, Bool.false_eq_true, ite_false, hk, ite_true, reduceCtorEq]
        cases h1 : findField Γ x .eikonal 0 with
        | none => simp
        | some e1 =>
          cases h2 : findField Γ x .eikonal 1 with
          | none => simp
          | some e2 =>
            cases h3 : findField Γ x .gluon 0 with
            | none => simp
            | some hg =>
              have spec : ∀ e n, findField Γ x .eikonal n = some e → e ∈ S ∧ Γ.g.vtx e = x := by
                intro e n he
                have hm := List.mem_of_getElem? he
                simp only [hList, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq] at hm
                exact ⟨hSx e hm.1 (.inr hm.2), hm.1⟩
              obtain ⟨m1, v1⟩ := spec e1 0 h1
              obtain ⟨m2, v2⟩ := spec e2 1 h2
              have hc12 := hc e1 m1 e2 m2 v1 v2
              obtain ⟨s, hs | hs⟩ := eikonalVertexColor_eq (Γ := Γ) e1 e2 hg
              all_goals
                rw [Finset.sum_congr rfl fun k _ => (hs (shiftOn S k σ)).trans
                    (congrArg (s * ·) (by rw [adjOf_shiftOn, col3_shiftOn hS, col3_shiftOn hS,
                      ite_eq_left m1, ite_eq_left m2, hc12])),
                  ← Finset.mul_sum, sum_shift_diag, SU3.su3.traceless, mul_zero]
    · -- line `δ`
      intro τ h hh hne
      have hf := hS h hh
      split <;> first
        | exact ite_eq_right hne
        | (rename_i h'; rw [h'] at hf; simp [IsFund, CutGraph.isQuarkLike] at hf)
    · -- line `δ`s are invariant
      intro k h
      have hiff : h ∈ S ↔ Γ.g.pair h ∈ S :=
        ⟨hSp h, fun h' => by have := hSp _ h'; rwa [Γ.g.pair_invol] at this⟩
      by_cases hh : h ∈ S
      · simp only [col3_shiftOn hS, adjOf_shiftOn, hiff.1 hh, hh, ite_true, add_left_inj]
      · simp only [col3_shiftOn hS, adjOf_shiftOn, mt hiff.2 hh, hh, ite_false]
  have hVk : ∀ k v, v ≠ x → V (shiftOn S k σ) v = V σ v := by
    intro k v hv
    rcases hV v with h | h | h
    · rw [hVt _ v h, hVt _ v h]
    · exact hVo' k v h
    · exact absurd h hv
  by_cases hA : ∀ h ∈ S, col3 (Γ.g.field h) (σ h).2 =
      col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2
  · by_cases hB : ∀ h ∈ S, ∀ h' ∈ S, (∃ b, Γ.g.kind (Γ.g.vtx h) = .pdfOp b) →
        Γ.g.vtx h = Γ.g.vtx h' → col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field h') (σ h').2
    · have h0 := hVx (hconn _ hA hB)
      have hfac : ∀ k, colorFactorD t (shiftOn S k σ) = V (shiftOn S k σ) x *
          ((∏ v ∈ Finset.univ.erase x, V σ v) *
            ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), L σ h) := by
        intro k
        rw [hVL, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), mul_assoc,
          Finset.prod_congr rfl fun v hv => hVk k v (Finset.ne_of_mem_erase hv),
          Finset.prod_congr (rfl : Finset.univ.filter _ = _) fun h _ => hL' k h]
      rw [Finset.sum_congr rfl fun k _ => hfac k, ← Finset.sum_mul, h0, zero_mul]
    · push_neg at hB
      obtain ⟨h, hh, h', hh', hop, hvv, hne⟩ := hB
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hVL]
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (Γ.g.vtx h)) ?_) _
      rw [hVo' k _ hop]
      exact hVo σ h h' hop hvv hne
  · push_neg at hA
    obtain ⟨h, hh, hne⟩ := hA
    have hno := hP.wf.no_external h
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hVL]
    refine mul_eq_zero_of_right _ ?_
    rcases lt_or_gt_of_ne hno with hlt | hlt
    · refine Finset.prod_eq_zero (i := Γ.g.pair h)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Γ.g.pair_invol]⟩) ?_
      rw [hL' k]
      refine hL σ _ (hSp h hh) ?_
      rw [Γ.g.pair_invol]
      exact hne.symm
    · refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ h, hlt⟩) ?_
      rw [hL' k]
      exact hL σ h hh hne

/-- **[P4.h8.s2.z21]** Under the hypotheses of [P4.h8.s2.z20], with `S` away from the target, the
`d`-dimensional pre-integrand of a PDF term [GE.E26a] vanishes for every target. -/
theorem pdfPreIntegrandD_eq_zero_of_shift (S : Finset (Fin Γ.g.nH))
    (hT : ∀ h ∈ S, Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (hcol : ∀ (t : Term Γ) (σ : Assign Γ), ∑ k : Fin 3, colorFactorD t (shiftOn S k σ) = 0)
    (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : pdfPreIntegrandD t H η d = 0 := by
  classical
  unfold pdfPreIntegrandD
  split
  · next hs₁ hs₂ s vT _ hvT =>
    have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    split
    · next h0 hk _ _ =>
      dsimp only
      refine mul_eq_zero_of_right _ ?_
      rw [Finset.sum_filter]
      refine sum_assign_eq_zero_of_shift S _ fun σ => ?_
      have hspin : ∀ k, tgtSpinOnly (shiftOn S k σ) ↔ tgtSpinOnly σ := fun _ => Iff.rfl
      by_cases hσ : tgtSpinOnly σ
      · have htf : ∀ k, targetFactor t (shiftOn S k σ) H.loops vT =
            targetFactor t σ H.loops vT := fun k =>
          targetFactor_congr_assign t _ vT fun e he => by
            have : e ∉ S := fun h => hT e h (by rw [he, hvT'])
            simp only [shiftOn, ite_eq_right this]
        have hc := hcol t.factorTerm σ
        simp only [(hspin _).2 hσ, ite_true, htf]
        simp only [show ∀ k h, (shiftOn S k σ h).1 = (σ h).1 from fun _ _ => rfl, mul_assoc]
        rw [← Finset.sum_mul, hc, zero_mul]
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hσ ((hspin k).1 h)
    · rfl
  · rfl

end GE

end DISFact
