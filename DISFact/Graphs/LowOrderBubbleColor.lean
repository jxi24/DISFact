import DISFact.Graphs.LowOrderBubble

/-!
# The photon bubble at `gPower ≤ 1`: the colour trace ([R.15c.1], B61)

The closed quark loop of a [R.15c.1.h44] bubble `P ⇉ N` carries the colour factor `Tr tᵃ = 0`.
We rotate the fundamental colour labels of the half-edges at `P` and `N` by `c ↦ c + 1`
([R.15c.1.h65], [R.15c.1.h66]). Every factor of the pre-integrand [GE.E13] other than the
vertex factor at `N` is invariant; the colour `δ`s at `P` and on the two loop lines force the
quark labels at `N` to agree; and the sum of the vertex factor at `N` over the three rotations is
`tᵃ_{cc} + tᵃ_{c+1,c+1} + tᵃ_{c+2,c+2} = Tr tᵃ = 0`.
-/

namespace DISFact

open Filter MeasureTheory Set

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15c.1.h65] Colour rotation** `c ↦ c + 1` of a fundamental quark or antiquark label; the
identity on the other species. -/
def rotC : (f : FieldKind nf) → evColor f → evColor f
  | .quark _, i => finRotate 3 i
  | .antiquark _, i => finRotate 3 i
  | _, i => i

/-- **[R.15c.1.h65]** The rotation does not change adjoint labels. -/
theorem adjOf_rotC (f : FieldKind nf) (c : evColor f) : adjOf f (rotC f c) = adjOf f c := by
  cases f <;> rfl

/-- **[R.15c.1.h65]** The rotation on the `Fin 3` label. -/
theorem col3_rotC (f : FieldKind nf) (c : evColor f) :
    col3 f (rotC f c) = (if f.quarkLike then finRotate 3 else 1 : Equiv.Perm (Fin 3)) (col3 f c) := by
  cases f <;> rfl

/-- **[R.15c.1.h66] Colour shift** of an index assignment on a set `B` of half-edges: the colour
labels of the half-edges in `B` are rotated by [R.15c.1.h65], all other labels are kept. -/
def colShift (B : Fin Γ.g.nH → Prop) [DecidablePred B] (σ : Assign Γ) : Assign Γ :=
  fun k => if B k then ((σ k).1, rotC (Γ.g.field k) (σ k).2) else σ k

/-- **[R.15c.1.h66]** The permutation of `Fin 3` labels induced at a half-edge. -/
def colPerm (B : Fin Γ.g.nH → Prop) [DecidablePred B] (k : Fin Γ.g.nH) : Equiv.Perm (Fin 3) :=
  if B k ∧ (Γ.g.field k).quarkLike = true then finRotate 3 else 1

variable (B : Fin Γ.g.nH → Prop) [DecidablePred B]

/-- **[R.15c.1.h66]** The shift keeps spin labels. -/
@[simp] theorem spin_colShift (σ : Assign Γ) (k : Fin Γ.g.nH) :
    spin4 (Γ.g.field k) (colShift B σ k).1 = spin4 (Γ.g.field k) (σ k).1 := by
  unfold colShift; split_ifs <;> rfl

/-- **[R.15c.1.h66]** The shift keeps adjoint labels. -/
@[simp] theorem adj_colShift (σ : Assign Γ) (k : Fin Γ.g.nH) :
    adjOf (Γ.g.field k) (colShift B σ k).2 = adjOf (Γ.g.field k) (σ k).2 := by
  unfold colShift; split_ifs
  · exact adjOf_rotC _ _
  · rfl

/-- **[R.15c.1.h66]** The shift on `Fin 3` labels. -/
theorem col_colShift (σ : Assign Γ) (k : Fin Γ.g.nH) :
    col3 (Γ.g.field k) (colShift B σ k).2 = colPerm B k (col3 (Γ.g.field k) (σ k).2) := by
  unfold colShift colPerm
  by_cases hB : B k
  · simp only [hB, if_true, true_and]
    rw [col3_rotC]
  · simp [hB]

/-- **[R.15c.1.h66]** Off `B` the shift does nothing. -/
theorem colShift_of_not (σ : Assign Γ) {k : Fin Γ.g.nH} (hk : ¬ B k) : colShift B σ k = σ k :=
  if_neg hk

/-- **[R.15c.1.h66]** If `B` is closed under `pair` on quark-like half-edges, the two ends of a
line carry the same permutation. -/
theorem colPerm_pair (hwf : Γ.g.WellFormed)
    (hB : ∀ k, (Γ.g.field k).quarkLike = true → (B (Γ.g.pair k) ↔ B k)) (k : Fin Γ.g.nH) :
    colPerm B (Γ.g.pair k) = colPerm B k := by
  have hq : (Γ.g.field (Γ.g.pair k)).quarkLike = (Γ.g.field k).quarkLike := by
    rw [hwf.dual, FieldKind.quarkLike_dual]
  unfold colPerm
  rw [hq]
  by_cases h : (Γ.g.field k).quarkLike = true
  · by_cases hb : B k
    · simp [h, hb, (hB k h).mpr hb]
    · have hb' : ¬ B (Γ.g.pair k) := fun h' => hb ((hB k h).mp h')
      simp [h, hb, hb']
  · simp [h]

/-- **[R.15c.1.h67] Line factors are shift-invariant** when `B` is closed under `pair` on
quark-like half-edges: the colour `δ` of a line sees the same rotation at both ends. -/
theorem lineFactor_colShift (hwf : Γ.g.WellFormed)
    (hB : ∀ k, (Γ.g.field k).quarkLike = true → (B (Γ.g.pair k) ↔ B k)) (t : Term Γ)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    lineFactor t (colShift B σ) ℓ η h = lineFactor t σ ℓ η h := by
  have hp := colPerm_pair B hwf hB
  unfold lineFactor
  simp only [spin_colShift, adj_colShift, col_colShift, hp, EmbeddingLike.apply_eq_iff_eq]

/-- **[R.15c.1.h67]** Pair-projection factors are shift-invariant, as [R.15c.1.h67]. -/
theorem pairFactor_colShift (hwf : Γ.g.WellFormed)
    (hB : ∀ k, (Γ.g.field k).quarkLike = true → (B (Γ.g.pair k) ↔ B k)) (t : Term Γ)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) (p : PairProj Γ) :
    pairFactor t (colShift B σ) ℓ η p = pairFactor t σ ℓ η p := by
  have hp := colPerm_pair B hwf hB
  unfold pairFactor quarkPairFactor
  cases p <;>
    simp only [spin_colShift, adj_colShift, col_colShift, hp, EmbeddingLike.apply_eq_iff_eq]

/-- **[R.15c.1.h68]** The target factor only reads the labels of its half-edges. -/
theorem targetFactorOn_congr (t : Term Γ) {σ σ' : Assign Γ} (ℓ : FullLoop Γ)
    (hs : List (Fin Γ.g.nH)) (h : ∀ k ∈ hs, σ' k = σ k) :
    targetFactorOn t σ' ℓ hs = targetFactorOn t σ ℓ hs := by
  unfold targetFactorOn
  dsimp only
  congr 1
  · funext j; rw [h _ (List.get_mem _ _)]
  · funext j; rw [h _ (List.get_mem _ _)]

/-- **[R.15c.1.h69] Vertex factors away from `B` are shift-invariant:** the vertex factor
[GE.E9] at `v` reads the labels of the half-edges at `v` only (spin and adjoint labels are
shift-invariant everywhere). -/
theorem vertexFactor_colShift_of_not (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (ρL ρR : Fin 4) (v : Fin Γ.g.nV) (hv : ∀ k, Γ.g.vtx k = v → ¬ B k) :
    vertexFactor t (colShift B σ) ℓ ρL ρR v = vertexFactor t σ ℓ ρL ρR v := by
  have hF : ∀ f n k, findField Γ v f n = some k → colShift B σ k = σ k := by
    intro f n k hk
    unfold findField at hk
    have hm := List.mem_of_getElem? hk
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    exact colShift_of_not B σ (hv k hm.1)
  have hS : ∀ l i k, slotHE Γ v l i = some k → colShift B σ k = σ k := by
    intro l i k hk
    unfold slotHE at hk
    split at hk
    · exact hF _ _ _ hk
    · simp at hk
  unfold vertexFactor
  simp only [spin_colShift, adj_colShift]
  split_ifs with h1 h2 h3
  · rfl
  · rcases e1 : findField Γ v .eikonal 0 with _ | e
    · rfl
    rcases e2 : ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with _ | hp
    · rfl
    have hm := List.mem_of_getElem? e2
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    dsimp only
    rw [hF _ _ _ e1, colShift_of_not B σ (hv hp hm.1)]
  · rcases e1 : findField Γ v .eikonal 0 with _ | e1'
    · rfl
    rcases e2 : findField Γ v .eikonal 1 with _ | e2'
    · rfl
    rcases e3 : findField Γ v .gluon 0 with _ | e3'
    · rfl
    dsimp only
    have h1' := hF _ _ _ e1
    have h2' := hF _ _ _ e2
    have h3' := hF _ _ _ e3
    have hslots : ∀ h, h = e1' ∨ h = e2' → colShift B σ h = σ h := by
      rintro h (rfl | rfl)
      exacts [h1', h2']
    have hs := eikonalColorSlots_eq (Γ := Γ) e1' e2'
    have hOut := hslots (eikonalColorSlots e1' e2').1
      (hs.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.fst h)))
    have hIn := hslots (eikonalColorSlots e1' e2').2
      (hs.elim (fun h => Or.inr (congrArg Prod.snd h)) (fun h => Or.inl (congrArg Prod.snd h)))
    unfold eikonalVertexColor
    dsimp only
    erw [hOut, hIn, h3']
  all_goals
    rcases hk : Model.SM.slotKinds (Γ.g.kind v) with _ | l
    · rfl
    dsimp only
    split
    · rcases e1 : slotHE Γ v l 1 with _ | hO
      · rfl
      rcases e0 : slotHE Γ v l 0 with _ | hI
      · rfl
      dsimp only
      rw [hS _ _ _ e1, hS _ _ _ e0]
    · rfl

/-- **[R.15c.1.h70]** The half-edge of a slot [GE.E6c] lies at the vertex and carries the slot's
species. -/
theorem slotHE_spec {v : Fin Γ.g.nV} {l : List (FieldKind nf)} {i : ℕ} {k : Fin Γ.g.nH}
    (hk : slotHE Γ v l i = some k) : Γ.g.vtx k = v ∧ l[i]? = some (Γ.g.field k) := by
  unfold slotHE at hk
  split at hk
  · next f hf =>
    unfold findField at hk
    have hm := List.mem_of_getElem? hk
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    refine ⟨hm.1, ?_⟩
    rw [hf, hm.2]
    rfl
  · simp at hk

/-- **[R.15c.1.h71] Kinds of a photon vertex:** the current or its counterterm. -/
theorem photon_kind {v : Fin Γ.g.nV} (hP : (Γ.g.kind v).photonFlavor.isSome) :
    ∃ f, Γ.g.kind v = .current f ∨ ∃ j, Γ.g.kind v = .ctCurrent f j := by
  cases hk : Γ.g.kind v <;> simp [hk] at hP ⊢

/-- **[R.15c.1.h72] Photon vertices are shift-invariant** when all their quark-like half-edges are
shifted: their colour factor is the `δ` between the two quark labels. -/
theorem vertexFactor_colShift_photon (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (ρL ρR : Fin 4) (v : Fin Γ.g.nV) (hP : (Γ.g.kind v).photonFlavor.isSome)
    (hv : ∀ k, Γ.g.vtx k = v → (Γ.g.field k).quarkLike = true → B k) :
    vertexFactor t (colShift B σ) ℓ ρL ρR v = vertexFactor t σ ℓ ρL ρR v := by
  obtain ⟨f, hk⟩ := photon_kind hP
  have hr : ∀ i k, slotHE Γ v [.antiquark f, .quark f] i = some k →
      colPerm B k = finRotate 3 := by
    intro i k hik
    obtain ⟨h1, h2⟩ := slotHE_spec hik
    have hq : (Γ.g.field k).quarkLike = true := by
      rcases i with _ | _ | i <;> simp at h2 <;> rw [← h2] <;> rfl
    simp [colPerm, hv k h1 hq, hq]
  unfold vertexFactor
  rcases hk with hk | ⟨j, hk⟩ <;>
  · simp only [hk, isPdfOp, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Model.SM.slotKinds,
      Model.SM.lineRule, spin_colShift, adj_colShift]
    rcases e1 : slotHE Γ v [.antiquark f, .quark f] 1 with _ | hO
    · rfl
    rcases e0 : slotHE Γ v [.antiquark f, .quark f] 0 with _ | hI
    · rfl
    dsimp only
    rw [col_colShift, col_colShift, hr _ _ e1, hr _ _ e0]
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **[R.15c.1.h73] The colour `δ` of a photon vertex:** a non-zero photon vertex factor has
its quark and antiquark half-edges at equal colour labels. -/
theorem vertexFactor_photon_ne_zero (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (ρL ρR : Fin 4) (v : Fin Γ.g.nV) (hP : (Γ.g.kind v).photonFlavor.isSome)
    (h0 : vertexFactor t σ ℓ ρL ρR v ≠ 0) :
    ∃ hO hI, Γ.g.vtx hO = v ∧ Γ.g.vtx hI = v ∧ (∃ f, Γ.g.field hO = .quark f ∧
      Γ.g.field hI = .antiquark f) ∧
      col3 (Γ.g.field hO) (σ hO).2 = col3 (Γ.g.field hI) (σ hI).2 := by
  obtain ⟨f, hk⟩ := photon_kind hP
  unfold vertexFactor at h0
  rcases hk with hk | ⟨j, hk⟩ <;>
  · simp only [hk, isPdfOp, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Model.SM.slotKinds,
      Model.SM.lineRule] at h0
    rcases e1 : slotHE Γ v [.antiquark f, .quark f] 1 with _ | hO
    · simp [e1] at h0
    rcases e0 : slotHE Γ v [.antiquark f, .quark f] 0 with _ | hI
    · simp [e1, e0] at h0
    obtain ⟨v1, f1⟩ := slotHE_spec e1
    obtain ⟨v0, f0⟩ := slotHE_spec e0
    refine ⟨hO, hI, v1, v0, ⟨f, ?_, ?_⟩, ?_⟩
    · simpa using f1.symm
    · simpa using f0.symm
    · by_contra hne
      simp [e1, e0, Matrix.one_apply, hne] at h0

/-- **[R.15c.1.h74]** The diagonal of a `3 × 3` matrix along a rotation orbit is its trace. -/
theorem diag_rot_sum (M : Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3) :
    M c c + M (finRotate 3 c) (finRotate 3 c) +
      M (finRotate 3 (finRotate 3 c)) (finRotate 3 (finRotate 3 c)) = M.trace := by
  have h0 : finRotate 3 0 = 1 := by decide
  have h1 : finRotate 3 1 = 2 := by decide
  have h2 : finRotate 3 2 = 0 := by decide
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rw [Matrix.trace, Fin.sum_univ_three]
  rcases hc with rfl | rfl | rfl <;> simp only [h0, h1, h2, Matrix.diag] <;> ring

/-- **[R.15c.1.h75] `Tr tᵃ = 0` at a quark–gluon vertex:** if the quark-like half-edges at a
`qqg` vertex `v` are in `B` and carry equal colour labels, the vertex factors at `σ` and its two
shifts add up to `0` (the sum is the spin factor times `Tr tᵃ`). -/
theorem vertexFactor_colShift_qqg_sum (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (ρL ρR : Fin 4) (v : Fin Γ.g.nV) {f : Fin nf} (hk : Γ.g.kind v = .qqg f)
    (hv : ∀ k, Γ.g.vtx k = v → (Γ.g.field k).quarkLike = true → B k)
    (hc : ∀ k k', Γ.g.vtx k = v → Γ.g.vtx k' = v → (Γ.g.field k).quarkLike = true →
      (Γ.g.field k').quarkLike = true → col3 (Γ.g.field k) (σ k).2 = col3 (Γ.g.field k') (σ k').2) :
    vertexFactor t σ ℓ ρL ρR v + vertexFactor t (colShift B σ) ℓ ρL ρR v +
      vertexFactor t (colShift B (colShift B σ)) ℓ ρL ρR v = 0 := by
  have hq : ∀ i k, slotHE Γ v [.antiquark f, .quark f, .gluon] i = some k → i ≤ 1 →
      Γ.g.vtx k = v ∧ (Γ.g.field k).quarkLike = true := by
    intro i k hik hi
    obtain ⟨h1, h2⟩ := slotHE_spec hik
    refine ⟨h1, ?_⟩
    rcases i with _ | _ | i
    · simp at h2; rw [← h2]; rfl
    · simp at h2; rw [← h2]; rfl
    · omega
  have hr : ∀ i k, slotHE Γ v [.antiquark f, .quark f, .gluon] i = some k → i ≤ 1 →
      colPerm B k = finRotate 3 := by
    intro i k hik hi
    obtain ⟨h1, h2⟩ := hq i k hik hi
    simp [colPerm, hv k h1 h2, h2]
  unfold vertexFactor
  simp only [hk, isPdfOp, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Model.SM.slotKinds,
    Model.SM.lineRule, spin_colShift, adj_colShift]
  rcases e1 : slotHE Γ v [.antiquark f, .quark f, .gluon] 1 with _ | hO
  · simp
  rcases e0 : slotHE Γ v [.antiquark f, .quark f, .gluon] 0 with _ | hI
  · simp
  dsimp only
  rw [col_colShift, col_colShift, col_colShift, col_colShift, col_colShift, col_colShift,
    hr _ _ e1 (by norm_num), hr _ _ e0 (by norm_num)]
  obtain ⟨vO, qO⟩ := hq _ _ e1 (by norm_num)
  obtain ⟨vI, qI⟩ := hq _ _ e0 (by norm_num)
  rw [← hc hO hI vO vI qO qI, ← mul_add, ← mul_add, diag_rot_sum]
  rw [show ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M = Model.SM.qqg_color _ → M.trace = 0 from
    fun M hM => hM ▸ SU3.su3.traceless _, mul_zero]
  rfl

/-- **[R.15c.1.h76]** The colour `δ` of a quark line through `k`, read at either end, vanishes when
the two ends of the line carry different labels. -/
theorem colDelta_ite_eq_zero (σ : Assign Γ) {k : Fin Γ.g.nH}
    (hne : col3 (Γ.g.field k) (σ k).2 ≠ col3 (Γ.g.field (Γ.g.pair k)) (σ (Γ.g.pair k)).2)
    (c : Prop) [Decidable c] :
    (if col3 (Γ.g.field (Γ.g.pair (if c then k else Γ.g.pair k)))
        (σ (Γ.g.pair (if c then k else Γ.g.pair k))).2 =
      col3 (Γ.g.field (if c then k else Γ.g.pair k)) (σ (if c then k else Γ.g.pair k)).2
      then (1 : ℂ) else 0) = 0 := by
  by_cases hc : c
  · rw [if_pos hc, if_neg (Ne.symm hne)]
  · rw [if_neg hc, Γ.g.pair_invol, if_neg hne]

/-- **[R.15c.1.h76] The colour `δ` of a quark line:** the line factor [GE.E10] of a quark-like
half-edge whose two ends carry different colour labels is `0`. -/
theorem lineFactor_eq_zero_of_col (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    {k : Fin Γ.g.nH} (hk : (Γ.g.field k).quarkLike = true)
    (hne : col3 (Γ.g.field k) (σ k).2 ≠ col3 (Γ.g.field (Γ.g.pair k)) (σ (Γ.g.pair k)).2) :
    lineFactor t σ ℓ η k = 0 := by
  unfold lineFactor
  dsimp only
  split
  all_goals first
    | (rw [colDelta_ite_eq_zero σ hne, mul_zero])
    | (exfalso; simp_all [FieldKind.quarkLike])

/-- **[R.15c.1.h77] The colour `δ` of a pair projection:** a quark pair projection [GE.E10c] one
of whose lines has ends with different colour labels gives `0`. -/
theorem pairFactor_quark_eq_zero (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (hL hR : Fin Γ.g.nH)
    (hne : col3 (Γ.g.field (Γ.g.pair hL)) (σ (Γ.g.pair hL)).2 ≠ col3 (Γ.g.field hL) (σ hL).2 ∨
      col3 (Γ.g.field (Γ.g.pair hR)) (σ (Γ.g.pair hR)).2 ≠ col3 (Γ.g.field hR) (σ hR).2) :
    pairFactor t σ ℓ η (.quark hL hR) = 0 := by
  unfold pairFactor quarkPairFactor
  dsimp only
  split <;> rcases hne with hne | hne <;> simp [hne]

/-- **[R.15c.1.h78] Lines and pair projections force the colour `δ`:** if the gluon pair
projections of `t` sit on non-quark lines, the product of the line factors and pair-projection
factors of [GE.E13] vanishes at every `σ` whose labels differ at the two ends of a quark line. -/
theorem linesPairs_eq_zero_of_col (hwf : Γ.g.WellFormed) (t : Term Γ) (σ : Assign Γ)
    (ℓ : FullLoop Γ) (η : ℝ)
    (hpp : ∀ hL hR, PairProj.gluon hL hR ∈ t.pairProj →
      (Γ.g.field hL).quarkLike = false ∧ (Γ.g.field hR).quarkLike = false)
    {k : Fin Γ.g.nH} (hk : (Γ.g.field k).quarkLike = true)
    (hne : col3 (Γ.g.field k) (σ k).2 ≠ col3 (Γ.g.field (Γ.g.pair k)) (σ (Γ.g.pair k)).2) :
    (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod = 0 := by
  have hql : ∀ x, (Γ.g.field (Γ.g.pair x)).quarkLike = (Γ.g.field x).quarkLike := fun x => by
    rw [hwf.dual, FieldKind.quarkLike_dual]
  have hpk : (Γ.g.field (Γ.g.pair k)).quarkLike = true := by rw [hql]; exact hk
  have hne' : col3 (Γ.g.field (Γ.g.pair k)) (σ (Γ.g.pair k)).2 ≠
      col3 (Γ.g.field (Γ.g.pair (Γ.g.pair k))) (σ (Γ.g.pair (Γ.g.pair k))).2 := by
    rw [Γ.g.pair_invol]; exact Ne.symm hne
  -- a pair projection containing a mismatched quark line vanishes
  have hP : ∀ x, (Γ.g.field x).quarkLike = true →
      col3 (Γ.g.field x) (σ x).2 ≠ col3 (Γ.g.field (Γ.g.pair x)) (σ (Γ.g.pair x)).2 →
      ∀ p ∈ t.pairProj, x ∈ (match p with
        | .quark hL hR => [hL, Γ.g.pair hL, hR, Γ.g.pair hR]
        | .gluon hL hR => [hL, Γ.g.pair hL, hR, Γ.g.pair hR]) → pairFactor t σ ℓ η p = 0 := by
    intro x hx hxne p hp hxp
    cases p with
    | quark hL hR =>
      apply pairFactor_quark_eq_zero
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl | rfl | rfl
      · exact Or.inl (Ne.symm hxne)
      · left; rw [Γ.g.pair_invol] at hxne; exact hxne
      · exact Or.inr (Ne.symm hxne)
      · right; rw [Γ.g.pair_invol] at hxne; exact hxne
    | gluon hL hR =>
      exfalso
      obtain ⟨h1, h2⟩ := hpp hL hR hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl | rfl | rfl
      · rw [h1] at hx; exact Bool.false_ne_true hx
      · rw [hql, h1] at hx; exact Bool.false_ne_true hx
      · rw [h2] at hx; exact Bool.false_ne_true hx
      · rw [hql, h2] at hx; exact Bool.false_ne_true hx
  by_cases hm : k ∈ pairEdges t ∨ Γ.g.pair k ∈ pairEdges t
  · apply mul_eq_zero_of_right
    apply List.prod_eq_zero
    simp only [pairEdges, List.mem_flatMap] at hm
    rcases hm with ⟨p, hp, hkp⟩ | ⟨p, hp, hkp⟩
    · exact List.mem_map.mpr ⟨p, hp, hP k hk hne p hp hkp⟩
    · exact List.mem_map.mpr ⟨p, hp, hP _ hpk hne' p hp hkp⟩
  · apply mul_eq_zero_of_left
    push_neg at hm
    have hkne : k ≠ Γ.g.pair k := by
      intro h
      have hd := hwf.dual k
      rw [← h] at hd
      revert hk hd
      generalize Γ.g.field k = F
      cases F <;> simp [FieldKind.dual, FieldKind.quarkLike]
    rcases lt_or_gt_of_ne hkne with hlt | hlt
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hm.1⟩)
        (lineFactor_eq_zero_of_col t σ ℓ η hk hne)
    · refine Finset.prod_eq_zero (i := Γ.g.pair k)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Γ.g.pair_invol]; exact hlt, hm.2⟩) ?_
      exact lineFactor_eq_zero_of_col t σ ℓ η hpk hne'

/-- **[R.15c.1.h79]** The colour shift has order three. -/
theorem colShift_three (σ : Assign Γ) : colShift B (colShift B (colShift B σ)) = σ := by
  have hr : ∀ (f : FieldKind nf) (c : evColor f), rotC f (rotC f (rotC f c)) = c := by
    have hq : ∀ c : Fin 3, finRotate 3 (finRotate 3 (finRotate 3 c)) = c := by decide
    intro f c
    cases f <;> first | exact hq c | rfl
  funext k
  unfold colShift
  by_cases hk : B k <;> simp [hk, hr]

/-- **[R.15c.1.h79]** The colour shift is a bijection of the index assignments. -/
theorem colShift_bijective : Function.Bijective (colShift (Γ := Γ) B) :=
  ⟨fun x y h => by rw [← colShift_three B x, ← colShift_three B y, h],
    fun y => ⟨colShift B (colShift B y), colShift_three B y⟩⟩

/-- **[R.15c.1.h80] The sum over index assignments of a bubble vanishes** (abstract form): let
`P` be a photon vertex with exactly the legs `a`, `b`, whose lines end on the `qqg` vertex `N`,
the quark-like legs of `N` being `pair a`, `pair b`; let `B` be the half-edges at `P` or `N`, the
gluon pair projections of `t` sit on non-quark lines, and `T` be shift-invariant. Then the sum over
`σ` of the product of the factors of [GE.E13] (with `T` for the target factor) is `0`: summed over
the orbit `σ, sσ, s²σ` of the colour shift it is either `0` term by term (colour `δ`s,
[R.15c.1.h73], [R.15c.1.h78]) or `Tr tᵃ = 0` times an invariant ([R.15c.1.h75]). -/
theorem sum_bubble_eq_zero (hwf : Γ.g.WellFormed) (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (ρL ρR : Fin 4) {a b : Fin Γ.g.nH} {P N : Fin Γ.g.nV} {f : Fin nf}
    (hBdef : ∀ k, B k ↔ Γ.g.vtx k = P ∨ Γ.g.vtx k = N)
    (hP : (Γ.g.kind P).photonFlavor.isSome) (hN : Γ.g.kind N = .qqg f)
    (hlegP : ∀ k, Γ.g.vtx k = P → k = a ∨ k = b)
    (hNq : ∀ k, Γ.g.vtx k = N → (Γ.g.field k).quarkLike = true → k = Γ.g.pair a ∨ k = Γ.g.pair b)
    (ha : Γ.g.vtx a = P) (hb : Γ.g.vtx b = P) (hpa : Γ.g.vtx (Γ.g.pair a) = N)
    (hpb : Γ.g.vtx (Γ.g.pair b) = N) (hqa : (Γ.g.field a).quarkLike = true)
    (hqb : (Γ.g.field b).quarkLike = true)
    (hB : ∀ k, (Γ.g.field k).quarkLike = true → (B (Γ.g.pair k) ↔ B k))
    (hpp : ∀ hL hR, PairProj.gluon hL hR ∈ t.pairProj →
      (Γ.g.field hL).quarkLike = false ∧ (Γ.g.field hR).quarkLike = false)
    (T : Assign Γ → ℂ) (hT : ∀ σ, T (colShift B σ) = T σ) :
    ∑ σ : Assign Γ, (∏ v, vertexFactor t σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod * T σ = 0 := by
  set body : Assign Γ → ℂ := fun σ => (∏ v, vertexFactor t σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod * T σ with hbody
  set X : Assign Γ → ℂ := fun σ => (∏ v ∈ Finset.univ.erase N, vertexFactor t σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod * T σ with hXdef
  have hsplit : ∀ σ, body σ = vertexFactor t σ ℓ ρL ρR N * X σ := by
    intro σ
    simp only [hbody, hXdef, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ N)]
    ring
  have hX : ∀ σ, X (colShift B σ) = X σ := by
    intro σ
    simp only [hXdef]
    have h1 : ∀ v ∈ Finset.univ.erase N,
        vertexFactor t (colShift B σ) ℓ ρL ρR v = vertexFactor t σ ℓ ρL ρR v := by
      intro v hv
      have hvN := Finset.ne_of_mem_erase hv
      by_cases hvP : v = P
      · subst hvP
        exact vertexFactor_colShift_photon B t σ ℓ ρL ρR v hP
          (fun k hk _ => (hBdef k).2 (Or.inl hk))
      · exact vertexFactor_colShift_of_not B t σ ℓ ρL ρR v
          (fun k hk hBk => by
            rcases (hBdef k).1 hBk with h | h
            · exact hvP (hk ▸ h)
            · exact hvN (hk ▸ h))
    have h2 : pairFactor t (colShift B σ) ℓ η = pairFactor t σ ℓ η :=
      funext fun p => pairFactor_colShift B hwf hB t σ ℓ η p
    rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl
      (fun h _ => lineFactor_colShift B hwf hB t σ ℓ η h), h2, hT]
  have hrot : ∀ k, (Γ.g.vtx k = P ∨ Γ.g.vtx k = N) → (Γ.g.field k).quarkLike = true →
      colPerm B k = finRotate 3 := by
    intro k hk hq
    simp [colPerm, (hBdef k).2 hk, hq]
  have hqpa : (Γ.g.field (Γ.g.pair a)).quarkLike = true := by
    rw [hwf.dual, FieldKind.quarkLike_dual]; exact hqa
  have hqpb : (Γ.g.field (Γ.g.pair b)).quarkLike = true := by
    rw [hwf.dual, FieldKind.quarkLike_dual]; exact hqb
  have hpres : ∀ σ, col3 (Γ.g.field (Γ.g.pair a)) (σ (Γ.g.pair a)).2 ≠
      col3 (Γ.g.field (Γ.g.pair b)) (σ (Γ.g.pair b)).2 →
      col3 (Γ.g.field (Γ.g.pair a)) (colShift B σ (Γ.g.pair a)).2 ≠
      col3 (Γ.g.field (Γ.g.pair b)) (colShift B σ (Γ.g.pair b)).2 := by
    intro σ hne
    rw [col_colShift, col_colShift, hrot _ (Or.inr hpa) hqpa, hrot _ (Or.inr hpb) hqpb]
    exact fun h => hne ((finRotate 3).injective h)
  -- the colour `δ`s force equal labels at `N`
  have hz : ∀ σ, col3 (Γ.g.field (Γ.g.pair a)) (σ (Γ.g.pair a)).2 ≠
      col3 (Γ.g.field (Γ.g.pair b)) (σ (Γ.g.pair b)).2 → body σ = 0 := by
    intro σ hne
    simp only [hbody]
    by_cases h1 : col3 (Γ.g.field a) (σ a).2 = col3 (Γ.g.field (Γ.g.pair a)) (σ (Γ.g.pair a)).2
    · by_cases h2 : col3 (Γ.g.field b) (σ b).2 =
          col3 (Γ.g.field (Γ.g.pair b)) (σ (Γ.g.pair b)).2
      · have hPz : vertexFactor t σ ℓ ρL ρR P = 0 := by
          by_contra h0
          obtain ⟨hO, hI, vO, vI, ⟨g, fO, fI⟩, hcol⟩ :=
            vertexFactor_photon_ne_zero t σ ℓ ρL ρR P hP h0
          have hOI : hO ≠ hI := fun h => by rw [h, fI] at fO; exact absurd fO (by simp)
          apply hne
          rw [← h1, ← h2]
          rcases hlegP hO vO with rfl | rfl <;> rcases hlegP hI vI with rfl | rfl
          · exact absurd rfl hOI
          · exact hcol
          · exact hcol.symm
          · exact absurd rfl hOI
        rw [Finset.prod_eq_zero (Finset.mem_univ P) hPz]
        ring
      · rw [mul_assoc (∏ v, _), linesPairs_eq_zero_of_col hwf t σ ℓ η hpp hqb h2]
        ring
    · rw [mul_assoc (∏ v, _), linesPairs_eq_zero_of_col hwf t σ ℓ η hpp hqa h1]
      ring
  have horbit : ∀ σ, body σ + body (colShift B σ) + body (colShift B (colShift B σ)) = 0 := by
    intro σ
    by_cases hc : col3 (Γ.g.field (Γ.g.pair a)) (σ (Γ.g.pair a)).2 =
        col3 (Γ.g.field (Γ.g.pair b)) (σ (Γ.g.pair b)).2
    · rw [hsplit, hsplit, hsplit]
      simp only [hX]
      rw [← add_mul, ← add_mul]
      rw [vertexFactor_colShift_qqg_sum B t σ ℓ ρL ρR N hN
        (fun k hk _ => (hBdef k).2 (Or.inr hk)) ?_, zero_mul]
      intro k k' hk hk' hq hq'
      rcases hNq k hk hq with rfl | rfl <;> rcases hNq k' hk' hq' with rfl | rfl
      exacts [rfl, hc, hc.symm, rfl]
    · rw [hz σ hc, hz _ (hpres σ hc), hz _ (hpres _ (hpres σ hc))]
      ring
  have hsum : ∀ g : Assign Γ → ℂ, ∑ σ, g (colShift B σ) = ∑ σ, g σ := fun g =>
    Function.Bijective.sum_comp (colShift_bijective B) g
  have h3 : (3 : ℂ) * ∑ σ, body σ = 0 := by
    calc (3 : ℂ) * ∑ σ, body σ
        = ∑ σ, body σ + ∑ σ, body (colShift B σ) + ∑ σ, body (colShift B (colShift B σ)) := by
          rw [hsum body, hsum (fun σ => body (colShift B σ)), hsum body]; ring
      _ = 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun σ _ => horbit σ
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- **[R.15c.1.h81] The `g_s` vertex of a bubble is `qqg`:** a vertex kind (counterterm orders
`≥ 1`, no PDF operator) with at most one power of `g_s`, three legs and two quark-like legs is a
quark–gluon vertex. -/
theorem VertexKind.eq_qqg_of_legs (k : VertexKind nf) {sig : Multiset (FieldKind nf)}
    (hsig : k.signature = some sig) (hct : ∀ j, k.ctOrder = some j → 1 ≤ j)
    (hpdf : ∀ a, k ≠ .pdfOp a) (hg : k.gPower ≤ 1) (hc : Multiset.card sig = 3)
    (hq : sig.countP (fun x => x.quarkLike = true) = 2) : ∃ f, k = .qqg f := by
  cases k with
  | qqg f => exact ⟨f, rfl⟩
  | pdfOp a => exact absurd rfl (hpdf a)
  | target => simp [VertexKind.signature] at hsig
  | _ =>
    simp only [VertexKind.signature, Option.some.injEq] at hsig
    subst hsig
    simp only [VertexKind.ctOrder, Option.some.injEq, forall_eq'] at hct
    simp only [Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero,
      Multiset.countP_zero, Multiset.card_cons, Multiset.card_zero] at hq hc
    simp [FieldKind.quarkLike, VertexKind.gPower] at hq hc hg hct ⊢ <;> omega

/-- **[R.15c.1.h82] The 4-d pre-integrand of a bubble is `0`** (`Tr tᵃ = 0`): in a DIS cut graph
with `gPower ≤ 1` and a [R.15c.1.h44] bubble `P ⇉ N`, a DIS term whose gluon pair projections sit
on non-quark lines has pre-integrand [GE.E13] `0`: [R.15c.1.h80] with `B` the half-edges at `P`
and `N` ([R.15c.1.h50]: `P` has the legs `a`, `b`, `N` the legs `pair a`, `pair b` and a non-quark
leg; `N` is `qqg` by [R.15c.1.h81]) and the target factor, which reads the target's half-edges
only ([R.15c.1.h68]). -/
theorem preIntegrand_eq_zero_of_photonBubble (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : Γ.g.PhotonBubble) (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hpp : ∀ hL hR, PairProj.gluon hL hR ∈ t.pairProj →
      (Γ.g.field hL).quarkLike = false ∧ (Γ.g.field hR).quarkLike = false)
    (L : FullLoop Γ) (η : ℝ) : preIntegrand t L η = 0 := by
  classical
  obtain ⟨a, b, hab, hv, hP, hN, hNT⟩ := hbub
  obtain ⟨hlegP, e, hlegN, he⟩ := photonBubble_legs hdis hk hab hv hP hN hNT
  have hwf := hdis.wf
  have hpdfK : ∀ v a, Γ.g.kind v ≠ .pdfOp a := hdis.no_pdfOp
  have hmemL : ∀ z v, z ∈ Γ.g.halfEdgesAt v ↔ Γ.g.vtx z = v := fun z v => by
    simp [FGraph.halfEdgesAt]
  have hql : ∀ x, (Γ.g.field (Γ.g.pair x)).quarkLike = (Γ.g.field x).quarkLike := fun x => by
    rw [hwf.dual, FieldKind.quarkLike_dual]
  have hfacts : ∀ v, Γ.g.kind v ≠ .target → ∃ sig, (Γ.g.kind v).signature = some sig ∧
      (Γ.g.halfEdgesAt v).card = Multiset.card sig := by
    intro v hv
    obtain ⟨sig, hs, -⟩ := VertexKind.signature_card_le _ hv
    refine ⟨sig, hs, ?_⟩
    rcases hwf.signature v sig hs with h | ⟨c, hc, -⟩
    · rw [← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdfK _ c)
  have hPT : Γ.g.kind (Γ.g.vtx a) ≠ .target := by
    intro h; rw [h] at hP; simp at hP
  -- the legs of `P` are quark-like
  obtain ⟨sigP, hsP, hcP⟩ := hfacts _ hPT
  have hqP : ∀ z, Γ.g.vtx z = Γ.g.vtx a → (Γ.g.field z).quarkLike = true := by
    intro z hz
    have Q := VertexKind.quarkLike_facts _ hsP (hwf.ct_pos _) (hpdfK _)
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset
      (fun h => (Γ.g.field h).quarkLike = true) (Γ.g.halfEdgesAt (Γ.g.vtx a)))
      (by rw [FGraph.card_filter_quarkLike hwf hsP (hpdfK _), Q.2.1 hP, hcP])
    have : z ∈ (Γ.g.halfEdgesAt (Γ.g.vtx a)).filter
        (fun h => (Γ.g.field h).quarkLike = true) := by
      rw [heq, hmemL]; exact hz
    exact (Finset.mem_filter.mp this).2
  have hqa := hqP a rfl
  have hqb := hqP b hv.symm
  have hlegP' : ∀ k, Γ.g.vtx k = Γ.g.vtx a → k = a ∨ k = b := by
    intro k hk
    have hm := (hmemL k _).2 hk
    rw [hlegP] at hm
    simpa using hm
  have hlegN' : ∀ k, Γ.g.vtx k = Γ.g.vtx (Γ.g.pair a) →
      k = Γ.g.pair a ∨ k = Γ.g.pair b ∨ k = e := by
    intro k hk
    have hm := (hmemL k _).2 hk
    rw [hlegN] at hm
    simpa using hm
  have hNq : ∀ k, Γ.g.vtx k = Γ.g.vtx (Γ.g.pair a) → (Γ.g.field k).quarkLike = true →
      k = Γ.g.pair a ∨ k = Γ.g.pair b := by
    intro k hk hq
    rcases hlegN' k hk with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, he] at hq; exact absurd hq Bool.false_ne_true
  -- `N` is a `qqg` vertex
  obtain ⟨sigN, hsN, hcN⟩ := hfacts _ hNT
  have hpab : Γ.g.pair a ≠ Γ.g.pair b := fun h => hab (by
    rw [← Γ.g.pair_invol a, h, Γ.g.pair_invol])
  have hqpa : (Γ.g.field (Γ.g.pair a)).quarkLike = true := by rw [hql]; exact hqa
  have hqpb : (Γ.g.field (Γ.g.pair b)).quarkLike = true := by rw [hql]; exact hqb
  have hea : e ≠ Γ.g.pair a := fun h => by rw [h, hqpa] at he; simp at he
  have heb : e ≠ Γ.g.pair b := fun h => by rw [h, hqpb] at he; simp at he
  have hc3 : Multiset.card sigN = 3 := by
    rw [← hcN, hlegN]
    exact Finset.card_eq_three.mpr ⟨_, _, _, hpab, hea.symm, heb.symm, rfl⟩
  have hq2 : sigN.countP (fun x => x.quarkLike = true) = 2 := by
    rw [← FGraph.card_filter_quarkLike hwf hsN (hpdfK _), hlegN]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [hqpa, hqpb, he, hpab]
  obtain ⟨f, hNf⟩ := VertexKind.eq_qqg_of_legs _ hsN (hwf.ct_pos _) (hpdfK _)
    ((Γ.g.gPower_kind_le _).trans hk) hc3 hq2
  -- the shifted set: the half-edges at `P` and `N`
  set B : Fin Γ.g.nH → Prop := fun k =>
    Γ.g.vtx k = Γ.g.vtx a ∨ Γ.g.vtx k = Γ.g.vtx (Γ.g.pair a) with hBdef
  have hc1 : ∀ k, (Γ.g.field k).quarkLike = true → B k → B (Γ.g.pair k) := by
    intro k hq hk
    rcases hk with hk | hk
    · rcases hlegP' k hk with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr hN.symm
    · rcases hNq k hk hq with rfl | rfl
      · exact Or.inl (by rw [Γ.g.pair_invol])
      · exact Or.inl (by rw [Γ.g.pair_invol, hv])
  have hB : ∀ k, (Γ.g.field k).quarkLike = true → (B (Γ.g.pair k) ↔ B k) := by
    intro k hq
    refine ⟨fun h => ?_, hc1 k hq⟩
    have := hc1 _ (by rw [hql]; exact hq) h
    rwa [Γ.g.pair_invol] at this
  -- the pre-integrand
  have hpdf' : t.factorTerm.kin.pdf = none := hpdf
  have hpp' : ∀ hL hR, PairProj.gluon hL hR ∈ t.factorTerm.pairProj →
      (Γ.g.field hL).quarkLike = false ∧ (Γ.g.field hR).quarkLike = false := hpp
  unfold preIntegrand
  generalize t.factorTerm = s at hpdf' hpp' ⊢
  simp only [hpdf']
  rcases hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · have h0 : ∀ ρL ρR, ∑ σ : Assign Γ, (∏ v, vertexFactor s σ L ρL ρR v) *
        (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges s),
          lineFactor s σ L η h) * (s.pairProj.map (pairFactor s σ L η)).prod = 0 :=
      fun ρL ρR => by
        simpa using sum_bubble_eq_zero B hwf s L η ρL ρR (fun _ => Iff.rfl) hP hNf hlegP' hNq rfl
          hv.symm rfl hN.symm hqa hqb hB hpp' (fun _ => 1) (fun _ => rfl)
    simp [h0]
  · have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    have hT : ∀ σ, targetFactor t (colShift B σ) L vT = targetFactor t σ L vT := by
      intro σ
      unfold targetFactor
      refine congrArg (_ * ·) (targetFactorOn_congr t L _ fun k hk => colShift_of_not B σ ?_)
      have hk' : Γ.g.vtx k = vT := by
        have hmem := (mem_targetFactorEdges t vT k).mp hk
        simpa [hList] using hmem
      rintro (h | h)
      · exact hPT (h ▸ hk' ▸ hvT')
      · exact hNT (h ▸ hk' ▸ hvT')
    have h0 : ∀ ρL ρR, ∑ σ : Assign Γ, (∏ v, vertexFactor s σ L ρL ρR v) *
        (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges s),
          lineFactor s σ L η h) * (s.pairProj.map (pairFactor s σ L η)).prod *
          targetFactor t σ L vT = 0 :=
      fun ρL ρR => sum_bubble_eq_zero B hwf s L η ρL ρR (fun _ => Iff.rfl) hP hNf hlegP' hNq rfl
        hv.symm rfl hN.symm hqa hqb hB hpp' (fun σ => targetFactor t σ L vT) hT
    simp [h0]

end GE

end DISFact
