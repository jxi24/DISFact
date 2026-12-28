import DISFact.Assembly.HardKernelAntiRoute
import DISFact.Assembly.UVCancelAntiLeftTarget
import DISFact.Assembly.OrderTwoLadderIndex

/-!
# Colour and spin of the external quark on the reversed graph (P4.h13.i)

The contraction [G.37.E27] is a colour sum times the trace of the chain with the external slash. The colour sum is the same for a graph of
quark lines with no or one gluon line and for the reversed graph.
-/

namespace DISFact.GE

open _root_.DISFact.PartonicEval _root_.DISFact.CutGraph

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Trace form of the contraction -/

/-- **[P4.h13.i1]** A permutation of the four spin labels of a quark-like species. -/
def spinPerm : (k : FieldKind nf) → Equiv.Perm (Fin 4) → Equiv.Perm k.spinIdx
  | .quark _, π => π
  | .antiquark _, π => π
  | .gluon, _ => Equiv.refl _
  | .ghost, _ => Equiv.refl _
  | .antighost, _ => Equiv.refl _
  | .eikonal, _ => Equiv.refl _

/-- **[P4.h13.i1]** The spinor index after a permutation of the spins. -/
theorem spin4_spinPerm {k : FieldKind nf} (hk : isQuarkLike k) (π : Equiv.Perm (Fin 4)) (i : k.spinIdx) :
    spin4 k (spinPerm k π i) = π (spin4 k i) := by
  cases k <;> first | rfl | exact absurd hk (by simp [isQuarkLike])

/-- **[P4.h13.i2]** Permute the spin labels of two half-edges. -/
def spinShift (a b : Fin Γ.g.nH) (π ρ : Equiv.Perm (Fin 4)) : Equiv.Perm (Assign Γ) :=
  Equiv.piCongrRight fun h =>
    (if h = a then spinPerm (Γ.g.field h) π else if h = b then spinPerm (Γ.g.field h) ρ else Equiv.refl _).prodCongr (Equiv.refl _)

/-- **[P4.h13.i3]** The colour sum of the contraction [G.37.E27], at spin labels `s`, `r` of the two legs. -/
noncomputable def colSum (t : Term Γ) (a b : Fin Γ.g.nH) (s r : Fin 4) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ ∧ spin4 (Γ.g.field a) (σ a).1 = s ∧ spin4 (Γ.g.field b) (σ b).1 = r),
    colorFactorD t σ * if col3 (Γ.g.field a) (σ a).2 = col3 (Γ.g.field b) (σ b).2 then 1 / 6 else 0

/-- **[P4.h13.i4]** The colour sum does not depend on the spin labels. -/
theorem colSum_eq (t : Term Γ) {a b : Fin Γ.g.nH} (hab : a ≠ b) (ha : isQuarkLike (Γ.g.field a)) (hb : isQuarkLike (Γ.g.field b))
    (hTa : Γ.g.kind (Γ.g.vtx a) = .target) (hTb : Γ.g.kind (Γ.g.vtx b) = .target) (s r : Fin 4) :
    colSum t a b s r = colSum t a b 0 0 := by
  unfold colSum
  refine Finset.sum_equiv (spinShift a b (Equiv.swap s 0) (Equiv.swap r 0)) (fun σ => ?_) fun σ _ => rfl
  have ea : spin4 (Γ.g.field a) (spinShift a b (Equiv.swap s 0) (Equiv.swap r 0) σ a).1 = Equiv.swap s 0 (spin4 (Γ.g.field a) (σ a).1) := by
    simp [spinShift, spin4_spinPerm ha]
  have eb : spin4 (Γ.g.field b) (spinShift a b (Equiv.swap s 0) (Equiv.swap r 0) σ b).1 = Equiv.swap r 0 (spin4 (Γ.g.field b) (σ b).1) := by
    simp [spinShift, spin4_spinPerm hb, hab.symm]
  have et : tgtSpinOnly (spinShift a b (Equiv.swap s 0) (Equiv.swap r 0) σ) ↔ tgtSpinOnly σ := by
    refine forall_congr' fun h => imp_congr_right fun hT => ?_
    have h1 : h ≠ a := by rintro rfl; exact hT hTa
    have h2 : h ≠ b := by rintro rfl; exact hT hTb
    simp [spinShift, h1, h2]
  have e0 : ∀ x y : Fin 4, Equiv.swap x 0 y = 0 ↔ y = x := fun x y => by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, et, ea, eb, e0]

/-- **[P4.h13.i5] The contraction [G.37.E27] is a colour sum times a trace.** -/
theorem quarkContraction_eq_trace (t : Term Γ) {a b : Fin Γ.g.nH} (hab : a ≠ b) (ha : isQuarkLike (Γ.g.field a))
    (hb : isQuarkLike (Γ.g.field b)) (hTa : Γ.g.kind (Γ.g.vtx a) = .target) (hTb : Γ.g.kind (Γ.g.vtx b) = .target)
    (M : Matrix (Fin 4) (Fin 4) ℂ) :
    quarkContraction t a b M = colSum t a b 0 0 * (M * DiracModel4.γ (cvec (momentum 1))).trace := by
  have h1 : quarkContraction t a b M =
      ∑ x : Fin 4 × Fin 4, colSum t a b x.1 x.2 * (DiracModel4.slashM (cvec (momentum 1)) x.1 x.2 * M x.2 x.1) := by
    unfold quarkContraction colSum
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun σ : Assign Γ => tgtSpinOnly σ)
      (fun σ => (spin4 (Γ.g.field a) (σ a).1, spin4 (Γ.g.field b) (σ b).1))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun σ _ => by simp [Prod.ext_iff]) fun σ hσ => ?_
    obtain ⟨-, -, h2, h3⟩ := Finset.mem_filter.1 hσ
    simp only [h2, h3, quarkDensity]
    split_ifs <;> ring
  have hT : (M * DiracModel4.γ (cvec (momentum 1))).trace =
      ∑ x : Fin 4 × Fin 4, DiracModel4.slashM (cvec (momentum 1)) x.1 x.2 * M x.2 x.1 := by
    rw [Matrix.trace_mul_comm, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rfl
  rw [h1, hT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [colSum_eq t hab ha hb hTa hTb]

/-! ### Reversal -/

/-- **[P4.h13.i6]** The half-edges of a species on the reversed graph. -/
theorem findField_rev (v : Fin Γ.g.nV) (k : FieldKind nf) (n : ℕ) : findField Γ.rev v k n = findField Γ v k.dual n := by
  have hdd : ∀ k : FieldKind nf, k.dual.dual = k := fun k => by cases k <;> rfl
  change ((hList Γ v).filter fun h => (Γ.g.field h).dual = k)[n]? = ((hList Γ v).filter fun h => Γ.g.field h = k.dual)[n]?
  congr 2
  funext h
  exact decide_eq_decide.2 ⟨fun e => by rw [← e, hdd], fun e => by rw [e, hdd]⟩

/-- **[P4.h13.i7]** The assignments of the reversed graph. -/
def revAssign (Γ : CutGraph nf) : Assign Γ ≃ Assign Γ.rev := Equiv.piCongrRight fun h => dualIdx (Γ.g.field h)

/-- **[P4.h13.i8]** Every generator is symmetric or antisymmetric. -/
theorem su3_transpose_sign : ∃ e : Model.SM.Adj → ℂ, (∀ a, e a * e a = 1) ∧
    ∀ a i j, SU3.su3.t a j i = e a * SU3.su3.t a i j := by
  have h : ∀ a : Model.SM.Adj, ∃ e : ℂ, e * e = 1 ∧ ∀ i j, SU3.su3.t a j i = e * SU3.su3.t a i j := by
    intro a
    by_cases hs : ∀ i j, SU3.su3.t a j i = SU3.su3.t a i j
    · exact ⟨1, by norm_num, fun i j => by rw [hs, one_mul]⟩
    · push Not at hs
      obtain ⟨i, j, hij⟩ := hs
      have hsq := su3_mul_transpose a i j i j
      have hn : SU3.su3.t a j i = -SU3.su3.t a i j := by
        have : (SU3.su3.t a j i - SU3.su3.t a i j) * (SU3.su3.t a j i + SU3.su3.t a i j) = 0 := by linear_combination -hsq
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) hij
        · exact eq_neg_of_add_eq_zero_left h
      have h0 : SU3.su3.t a i j ≠ 0 := by
        intro h0; rw [h0, neg_zero] at hn; exact hij (hn.trans h0.symm)
      refine ⟨-1, by norm_num, fun k l => ?_⟩
      have h2 := su3_mul_transpose a i j k l
      rw [hn] at h2
      exact mul_left_cancel₀ h0 (by linear_combination h2)
  choose e h1 h2 using h
  exact ⟨e, h1, h2⟩

/-- **[P4.h13.i9]** The vertices are the target, quark–gluon vertices, currents and their counterterms, and all gluon lines, at most one,
join two different quark–gluon vertices. -/
structure QuarkLineKinds (Γ : CutGraph nf) : Prop where
  kinds : ∀ v, Γ.g.kind v = .target ∨ (∃ f, Γ.g.kind v = .qqg f) ∨ (∃ f, Γ.g.kind v = .current f) ∨ (∃ f j, Γ.g.kind v = .ctQuark f j) ∨
    ∃ f j, Γ.g.kind v = .ctCurrent f j
  gluon : (∀ v f, Γ.g.kind v ≠ .qqg f) ∨ ∃ r, Γ.g.field r = .gluon ∧ r < Γ.g.pair r ∧ Γ.g.vtx r ≠ Γ.g.vtx (Γ.g.pair r) ∧
    findField Γ (Γ.g.vtx r) .gluon 0 = some r ∧ findField Γ (Γ.g.vtx (Γ.g.pair r)) .gluon 0 = some (Γ.g.pair r) ∧
    (∃ f, Γ.g.kind (Γ.g.vtx r) = .qqg f) ∧ (∃ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) = .qqg f) ∧
    ∀ v f, Γ.g.kind v = .qqg f → v = Γ.g.vtx r ∨ v = Γ.g.vtx (Γ.g.pair r)

/-- **[P4.h13.i10]** The colour factor [GE.E25] agrees assignment by assignment. -/
theorem colorFactorD_rev (hG : QuarkLineKinds Γ) (t : Term Γ) (t' : Term Γ.rev) (σ : Assign Γ) :
    colorFactorD t' (revAssign Γ σ) = colorFactorD t σ := by
  classical
  obtain ⟨e, he1, he2⟩ := su3_transpose_sign
  let b : Fin Γ.g.nH → Model.SM.Adj := fun h => adjOf (Γ.g.field h) (σ h).2
  let w : Fin Γ.g.nV → ℂ := fun v => match findField Γ v .gluon 0 with | some g => e (b g) | none => e 0
  have hw : ∀ v, w v * w v = 1 := fun v => by simp only [w]; split <;> exact he1 _
  have hc : ∀ h, col3 (Γ.rev.g.field h) (revAssign Γ σ h).2 = col3 (Γ.g.field h) (σ h).2 := fun h => (dualIdx_labels _ (σ h)).2.1
  have hb : ∀ h, adjOf (Γ.rev.g.field h) (revAssign Γ σ h).2 = b h := fun h => (dualIdx_labels _ (σ h)).2.2
  have hline : ∀ h, pairColorFactor (revAssign Γ σ) h = pairColorFactor σ h := by
    intro h
    have c1 := hc h
    have c2 := hc (Γ.g.pair h)
    have b1 := hb h
    have b2 := hb (Γ.g.pair h)
    unfold pairColorFactor
    simp only [b] at b1 b2
    erw [c1, c2, b1, b2]
    have key : ∀ (k : FieldKind nf) (x y : ℂ), (match k.dual with
        | .quark _ | .antiquark _ => x | .gluon | .ghost | .antighost => y | .eikonal => x) =
        (match k with | .quark _ | .antiquark _ => x | .gluon | .ghost | .antighost => y | .eikonal => x) := by
      intro k x y; cases k <;> rfl
    exact key (Γ.g.field h) _ _
  have hqq : ∀ {Δ : CutGraph nf} (u : Term Δ) (τ : Assign Δ) (v : Fin Δ.g.nV) (f : Fin nf), Δ.g.kind v = .qqg f →
      vertexColorFactor u τ v = match findField Δ v (.quark f) 0, findField Δ v (.antiquark f) 0 with
        | some o, some i => SU3.su3.t (match findField Δ v .gluon 0 with | some h => adjOf (Δ.g.field h) (τ h).2 | none => 0)
            (col3 (Δ.g.field o) (τ o).2) (col3 (Δ.g.field i) (τ i).2)
        | _, _ => 0 := by
    intro Δ u τ v f h
    cases h1 : findField Δ v (.quark f) 0 <;> cases h2 : findField Δ v (.antiquark f) 0 <;>
      simp [vertexColorFactor, isPdfOp, h, Model.SM.slotKinds, slotHE, slotField, Model.SM.lineRule, h1, h2,
        Model.SM.qqg_color, Model.SM.V_74_color]; rfl
  have hone : ∀ {Δ : CutGraph nf} (u : Term Δ) (τ : Assign Δ) (v : Fin Δ.g.nV) (f : Fin nf),
      (Δ.g.kind v = .current f ∨ (∃ j, Δ.g.kind v = .ctQuark f j) ∨ ∃ j, Δ.g.kind v = .ctCurrent f j) →
      vertexColorFactor u τ v = match findField Δ v (.quark f) 0, findField Δ v (.antiquark f) 0 with
        | some o, some i => if col3 (Δ.g.field o) (τ o).2 = col3 (Δ.g.field i) (τ i).2 then 1 else 0
        | _, _ => 0 := by
    intro Δ u τ v f h
    rcases h with h | ⟨j, h⟩ | ⟨j, h⟩ <;>
    cases h1 : findField Δ v (.quark f) 0 <;> cases h2 : findField Δ v (.antiquark f) 0 <;>
      simp [vertexColorFactor, isPdfOp, h, Model.SM.slotKinds, slotHE, slotField, Model.SM.lineRule, h1, h2,
        Matrix.one_apply]
  have hv : ∀ v, vertexColorFactor t' (revAssign Γ σ) v =
      (if ∃ f, Γ.g.kind v = .qqg f then w v else 1) * vertexColorFactor t σ v := by
    intro v
    have hq1 : ∀ f, findField Γ.rev v (.quark f) 0 = findField Γ v (.antiquark f) 0 := fun f => findField_rev (Γ := Γ) v _ 0
    have hq2 : ∀ f, findField Γ.rev v (.antiquark f) 0 = findField Γ v (.quark f) 0 := fun f => findField_rev (Γ := Γ) v _ 0
    have hq3 : findField Γ.rev v .gluon 0 = findField Γ v .gluon 0 := findField_rev (Γ := Γ) v _ 0
    have hrest : ∀ f, (Γ.g.kind v = .current f ∨ (∃ j, Γ.g.kind v = .ctQuark f j) ∨ ∃ j, Γ.g.kind v = .ctCurrent f j) →
        vertexColorFactor t' (revAssign Γ σ) v = vertexColorFactor t σ v := by
      intro f h
      rw [hone t σ v f h]
      refine (hone t' (revAssign Γ σ) v f h).trans ?_
      rw [hq1, hq2]
      cases findField Γ v (.quark f) 0 <;> cases findField Γ v (.antiquark f) 0 <;> try rfl
      dsimp only
      erw [hc, hc]
      simp only [eq_comm]
    rcases hG.kinds v with h | ⟨f, h⟩ | ⟨f, h⟩ | ⟨f, j, h⟩ | ⟨f, j, h⟩
    · simp [vertexColorFactor, h]
    · rw [ite_eq_left ⟨f, h⟩, hqq t σ v f h]
      refine (hqq t' (revAssign Γ σ) v f h).trans ?_
      rw [hq1, hq2, hq3]
      cases findField Γ v (.quark f) 0 <;> cases findField Γ v (.antiquark f) 0 <;>
        try exact (mul_zero _).symm
      simp only [w]
      cases findField Γ v .gluon 0 <;> dsimp only <;> erw [hc, hc]
      · exact he2 _ _ _
      · erw [hb]; exact he2 _ _ _
    · rw [ite_eq_right (by simp [h]), one_mul]; exact hrest f (.inl h)
    · rw [ite_eq_right (by simp [h]), one_mul]; exact hrest f (.inr (.inl ⟨j, h⟩))
    · rw [ite_eq_right (by simp [h]), one_mul]; exact hrest f (.inr (.inr ⟨j, h⟩))
  rw [colorFactorD_eq_prod t σ]
  refine (colorFactorD_eq_prod t' _).trans ?_
  have e1 : (∏ v, vertexColorFactor t' (revAssign Γ σ) v) =
      (∏ v, if ∃ f, Γ.g.kind v = .qqg f then w v else 1) * ∏ v, vertexColorFactor t σ v := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun v _ => hv v
  have e2 : (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.rev.g.nH => h < Γ.rev.g.pair h), pairColorFactor (revAssign Γ σ) h) =
      ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), pairColorFactor σ h :=
    Finset.prod_congr rfl fun h _ => hline h
  refine (congrArg₂ (· * ·) e1 e2).trans ?_
  rcases hG.gluon with hn | ⟨r, hrf, hrl, hne, g1, g2, k1, k2, hall⟩
  · rw [Finset.prod_eq_one fun v _ => ite_eq_right fun ⟨f, h⟩ => hn v f h, one_mul]
  · by_cases hbr : b r = b (Γ.g.pair r)
    · have e3 : (∏ v, if ∃ f, Γ.g.kind v = .qqg f then w v else 1) = 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        have : (Finset.univ.filter fun v => ∃ f, Γ.g.kind v = .qqg f) = {Γ.g.vtx r, Γ.g.vtx (Γ.g.pair r)} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨f, h⟩ => hall v f h, fun h => by rcases h with rfl | rfl <;> assumption⟩
        rw [this, Finset.prod_pair hne]
        simp only [w, g1, g2, ← hbr]
        exact he1 _
      rw [e3, one_mul]
    · have e4 : pairColorFactor σ r = 0 := by
        unfold pairColorFactor
        have key : ∀ (k : FieldKind nf) (x y : ℂ), k = .gluon → (match k with
            | .quark _ | .antiquark _ => x | .gluon | .ghost | .antighost => y | .eikonal => x) = y := by
          rintro _ x y rfl; rfl
        exact (key (Γ.g.field r) _ _ hrf).trans (ite_eq_right fun h => hbr h)
      rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ r, hrl⟩) e4, mul_zero, mul_zero]

/-- **[P4.h13.i11]** The colour sums agree, with the legs exchanged. -/
theorem colSum_rev (hG : QuarkLineKinds Γ) (t : Term Γ) (t' : Term Γ.rev) (a b : Fin Γ.g.nH) :
    colSum t' b a 0 0 = colSum t a b 0 0 := by
  unfold colSum
  refine (Finset.sum_equiv (revAssign Γ) (fun σ => ?_) fun σ _ => ?_).symm
  · have hs : ∀ h, spin4 (Γ.rev.g.field h) (revAssign Γ σ h).1 = spin4 (Γ.g.field h) (σ h).1 := fun h => (dualIdx_labels _ (σ h)).1
    have ht : tgtSpinOnly (revAssign Γ σ) ↔ tgtSpinOnly σ :=
      forall_congr' fun h => imp_congr Iff.rfl (Eq.congr_left (hs h))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    erw [ht, hs a, hs b]
    exact and_congr_right fun _ => and_comm
  · rw [colorFactorD_rev hG t t' σ]
    have hc : ∀ h, col3 (Γ.rev.g.field h) (revAssign Γ σ h).2 = col3 (Γ.g.field h) (σ h).2 := fun h => (dualIdx_labels _ (σ h)).2.1
    erw [hc a, hc b]
    simp only [eq_comm]

end DISFact.GE
