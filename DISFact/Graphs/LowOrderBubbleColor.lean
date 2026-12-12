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
    generalize hx : (if eikNear e1' = true then e1' else e2') = x
    generalize hy : (if eikNear e1' = true then e2' else e1') = y
    have hz : ∀ z, z = e1' ∨ z = e2' → colShift B σ z = σ z := by
      rintro z (rfl | rfl)
      exacts [h1', h2']
    have hx' : colShift B σ x = σ x := hz x (by rw [← hx]; split_ifs <;> simp)
    have hy' : colShift B σ y = σ y := hz y (by rw [← hy]; split_ifs <;> simp)
    rw [hx', hy']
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

end GE

end DISFact
