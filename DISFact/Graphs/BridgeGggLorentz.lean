import DISFact.Graphs.BridgeGgg

/-!
# The three-gluon Lorentz part in the `d = 4` bridge (B85 (A), [GE.15.g5])

Contraction of `GC_10 · VVV1` with the inner gluon line: the tensor of the gluon terms [GE.E23a]
at the tree split is the four-dimensional numerator [GE.E10b], for every `ξ` (B89 (A)),
and [GE.E24g2] `gggEntryD` is its contraction with the vertex.
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

/-- **[GE.15.g5] The three-gluon vertex as a function of its inner slot vector** `y` at `gV`: the
target slots carry the target labels `μT` at the paired target half-edges. -/
noncomputable def gggX (t : Term Γ) (L : FullLoop Γ) (μT : Fin Γ.g.nH → Fin 4) (v : Fin Γ.g.nV)
    (gV : Fin Γ.g.nH) (y : Fin 4 → ℂ) : ℂ :=
  gggLorentzD t ⟨0, L, 0, true⟩ v (fun h => Chain.basisSlot (μT (Γ.g.pair h))) gV y

/-- **[GE.15.g5] Slots of a target-fed three-gluon vertex:** the slots `e 0, e 1, e 2` are distinct,
one is the inner half-edge `gV`. -/
def GggSlots (v : Fin Γ.g.nV) (gV : Fin Γ.g.nH) (e : Fin 3 → Fin Γ.g.nH) : Prop :=
  Function.Injective e ∧
    (∀ i : Fin 3, slotHE Γ v [.gluon, .gluon, .gluon] (i : ℕ) = some (e i)) ∧ ∃ j, e j = gV

/-- **[GE.15.g5]** The vertex is linear in its inner slot vector. -/
theorem gggX_linear (t : Term Γ) (L : FullLoop Γ) (μT : Fin Γ.g.nH → Fin 4) {v : Fin Γ.g.nV}
    {gV : Fin Γ.g.nH} {e : Fin 3 → Fin Γ.g.nH} (he : GggSlots v gV e) :
    ∃ φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ, ∀ y, gggX t L μT v gV y = φ y := by
  obtain ⟨hinj, hs, j, rfl⟩ := he
  have hne (i : Fin 3) (hi : i ≠ j) : e i ≠ e j := fun h => hi (hinj h)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (if Γ.side v then 1 else -1 : ℂ) * Model.SM.GC_10 (4 * Real.pi) 1 :=
    ⟨_, rfl⟩
  have hx (y : Fin 4 → ℂ) : gggX t L μT v (e j) y =
      c * Model.SM.VVV1 DiracModel4.g
        (fun i => if i = j then y else Chain.basisSlot (μT (Γ.g.pair (e i))))
        (fun i => cvec (t.vertexMom (e i) L)) := by
    rw [hc]
    unfold gggX gggLorentzD
    dsimp only
    congr 2
    · funext i
      rw [hs i]
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi, hne i hi]
    · funext i
      rw [hs i]
  refine ⟨IsLinearMap.mk' (gggX t L μT v (e j)) ⟨fun a b => ?_, fun r a => ?_⟩, fun y => rfl⟩ <;>
    simp only [hx] <;> fin_cases j <;>
    simp [Model.SM.VVV1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] <;> ring

/-- **[GE.15.g5]** Basis expansion of a linear form on slot vectors. -/
theorem linForm_expand (φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) (y : Fin 4 → ℂ) :
    φ y = ∑ μ : Fin 4, φ (Chain.basisSlot μ) * y μ := by
  have hy : y = ∑ μ : Fin 4, y μ • (Chain.basisSlot μ : Fin 4 → ℂ) := by
    ext i
    simp [Chain.basisSlot, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum, mul_comm]

/-- **[GE.15.g5]** At spin labels that agree with the target labels on the target slots, the
four-dimensional vertex [GE.15.g4] is [GE.15.g5] at the basis slot of the inner label. -/
theorem gggLorentz4_eq (t : Term Γ) (L : FullLoop Γ) (μT : Fin Γ.g.nH → Fin 4) {v : Fin Γ.g.nV}
    {gV : Fin Γ.g.nH} {e : Fin 3 → Fin Γ.g.nH} (he : GggSlots v gV e) (σ : Assign Γ)
    (hσ : ∀ i, e i ≠ gV → spinOf σ (e i) = μT (Γ.g.pair (e i))) :
    gggLorentz4 t σ L v = gggX t L μT v gV (Chain.basisSlot (spinOf σ gV)) := by
  obtain ⟨-, hs, -⟩ := he
  unfold gggLorentz4 gggX gggLorentzD
  dsimp only
  congr 2
  funext i
  rw [hs i]
  by_cases hi : e i = gV
  · simp [hi]
  · simp [hi, hσ i hi]

open Chain in
/-- **[GE.15.g5] Flat lines of single slashed vectors** at the tree split: every term is a slashed
vector, or an `l̸_T` with coefficient `0`. -/
def GoodEnd (ts : List (FTerm (Fin 4 → ℂ))) : Prop :=
  ∀ w ∈ ts, (∃ y, w.2 = [Atom.vec y]) ∨ (w.2 = [Atom.lT] ∧ w.1 = 0)

open Chain in
/-- **[GE.15.g5]** The value at `l = 0` of such a line is the slash of its vector [GE.E24g2]. -/
theorem fval0_goodEnd (y : ℕ → Fin 4 → ℂ) {ts : List (FTerm (Fin 4 → ℂ))} (h : GoodEnd ts) :
    fval0 y ts = DiracModel4.γ (ftVecD ts) := by
  induction ts with
  | nil => simp [fval0, fsum, ftVecD]
  | cons w ts ih =>
    have ih' := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    unfold fval0 fsum ftVecD at ih' ⊢
    rw [List.map_cons, List.sum_cons, ih', List.map_cons, List.sum_cons, map_add]
    congr 1
    rcases h w List.mem_cons_self with ⟨v, hv⟩ | ⟨hv, hc⟩
    · simp [hv, wordEnv, Atom.vecOf, rules_γ]
    · simp [hv, hc]

open Chain in
/-- **[GE.15.g5]** A linear form on the terms of such a line is the form at its vector. -/
theorem linForm_goodEnd (φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    (ts.map fun x => match x.2 with
      | [Atom.vec y] => x.1 * φ y
      | _ => 0).sum = φ (ftVecD ts) := by
  unfold ftVecD
  induction ts with
  | nil => simp
  | cons w ts ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, map_add]
    congr 1
    obtain ⟨c, l⟩ := w
    rcases l with _ | ⟨x, _ | ⟨x', l⟩⟩ <;> (try cases x) <;> simp

/-- **[GE.15.g5] Tensor of a gluon term** `(c, end, end)` [GE.E23a]: `c η_μμ δ_μν` for a label
pair, `c a_μ b_ν` for two slashed vectors. -/
noncomputable def endTensor (x : ℂ × GEnd × GEnd) (μ ν : Fin 4) : ℂ :=
  match x with
  | (c, .label, .label) => c * (if μ = ν then DiracModel4.η μ else 0)
  | (c, .lin a, .lin b) => c * (ftVecD a μ * ftVecD b ν)
  | _ => 0

/-- **[GE.15.g5]** Shape of the gluon terms at the tree split. -/
def GoodTerm (x : ℂ × GEnd × GEnd) : Prop :=
  (∃ c, x = (c, .label, .label)) ∨ ∃ c a b, x = (c, .lin a, .lin b) ∧ GoodEnd a ∧ GoodEnd b

set_option maxHeartbeats 1600000 in
/-- **[GE.15.g5]** Every gluon term [GE.E23a] at the tree split has this shape. -/
theorem goodTerm_gluonTermsD (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    ∀ x ∈ gluonTermsD t ⟨0, L, 0, true⟩ η h, GoodTerm x := by
  have hk (v : LC) : GoodEnd (momLine t ⟨0, L, 0, true⟩ h v) := by
    intro w hw
    simp only [momLine, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨rfl, ltCoeff_dir_zero t h⟩
  have hc0 (h' : Fin Γ.g.nH) : vtxLtCoeff t 0 h' = 0 := by simp [vtxLtCoeff]
  have hw (h' : Fin Γ.g.nH) : GoodEnd (vtxLine t ⟨0, L, 0, true⟩ h') := by
    intro w hw
    simp only [vtxLine, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨rfl, hc0 h'⟩
  have hw' (h' : Fin Γ.g.nH) : GoodEnd (vtxLineRev t ⟨0, L, 0, true⟩ h') := by
    intro w hw
    simp only [vtxLineRev, fsmul, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨rfl, by simp [hc0 h']⟩
  have hv (y : Fin 4 → ℂ) : GoodEnd [(1, [Chain.Atom.vec y])] := by
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    exact Or.inl ⟨y, rfl⟩
  intro x hx
  unfold gluonTermsD at hx
  dsimp only at hx
  split_ifs at hx <;> split at hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl <;>
    first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, _, _, rfl, hw h, hv _⟩
    | exact Or.inr ⟨_, _, _, rfl, hv _, hw' (Γ.g.pair h)⟩
    | exact Or.inr ⟨_, _, _, rfl, hv _, hv _⟩
    | exact Or.inr ⟨_, _, _, rfl, hk (t.propMom h L), hk (t.propMom h L)⟩

/-- **[GE.15.g5]** Transverse numerator: `g_T = g − n n̄ − n̄ n` in covariant components. -/
theorem transverse_tensor (μ ν : Fin 4) :
    (if μ = ν then DiracModel4.η μ else 0) - cvec wilsonDir μ * cvec ⟨1, 0, 0⟩ ν -
        cvec ⟨1, 0, 0⟩ μ * cvec wilsonDir ν =
      if μ = ν ∧ (μ = 1 ∨ μ = 2) then -1 else 0 := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  have hi : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2]; norm_num
  fin_cases μ <;> fin_cases ν <;>
    simp [cvec, LC.toMink, wilsonDir, DiracModel4.η] <;>
    (try simp only [hi]) <;> norm_num <;>
    first
    | linear_combination (-1 : ℂ) * hi
    | linear_combination (2 : ℂ) * hi

/-- **[GE.15.g5] The gluon terms [GE.E23a] at the tree split sum to the four-dimensional line
numerator [GE.E10b]**, on every inner line and for every gauge parameter `ξ` (B89 (A)). -/
theorem sum_endTensor_gluonTermsD (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (ht : Γ.g.kind (Γ.g.vtx h) ≠ .target) (ht' : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target)
    (μ ν : Fin 4) :
    ((gluonTermsD t ⟨0, L, 0, true⟩ η h).map fun x => endTensor x μ ν).sum =
      gluonLineNum t L η h μ ν := by
  have hsq := sqD_dir_zero t (H := ⟨0, L, 0, true⟩) rfl h
  have hkl (v : LC) (ρ : Fin 4) : ftVecD (momLine t ⟨0, L, 0, true⟩ h v) ρ = cvec v ρ := by
    simp [momLine, ftVecD]
  have hw (h' : Fin Γ.g.nH) (ρ : Fin 4) :
      ftVecD (vtxLine t ⟨0, L, 0, true⟩ h') ρ = cvec (t.vertexMom h' L) ρ := by
    simp [vtxLine, ftVecD]
  have hkn (h' : Fin Γ.g.nH) (ρ : Fin 4) :
      ftVecD (vtxLineRev t ⟨0, L, 0, true⟩ h') ρ = cvec (t.vertexMom h' L) ρ := by
    simp only [vtxLineRev, fsmul, ftVecD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    fin_cases ρ <;> simp [cvec, lcNeg, LC.toMink] <;> ring
  have hv (y : Fin 4 → ℂ) (ρ : Fin 4) : ftVecD [(1, [Chain.Atom.vec y])] ρ = y ρ := by
    simp [ftVecD]
  have hT := transverse_tensor μ ν
  have hg : DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot ν) =
      if μ = ν then DiracModel4.η μ else 0 := by
    fin_cases μ <;> fin_cases ν <;> simp [DiracModel4.g, DiracModel4.η, Chain.basisSlot, Fin.sum_univ_four]
  unfold gluonTermsD gluonLineNum
  simp only [hsq, ht, ht', beq_iff_eq, Bool.or_eq_true, or_self, ite_false]
  by_cases hc : Canon.isCut Γ h = true
  · simp only [hc, ite_true]
    cases h1 : t.gnum h <;> cases h2 : t.gnum (Γ.g.pair h) <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, endTensor, hkl, hw, hkn, hv]
        <;> first | (split_ifs <;> ring) | ring
  · have hc' : Canon.isCut Γ h = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ite_false]
    cases h1 : t.gnum h <;> cases h2 : t.gnum (Γ.g.pair h) <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, endTensor, hkl, hw, hkn, hv,
        ← hT]
    case feynman.feynman =>
      simp only [hg]
      ring
    all_goals ring

end GE

end DISFact
