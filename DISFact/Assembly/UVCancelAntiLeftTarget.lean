import DISFact.Assembly.UVCrossedRev
import DISFact.Assembly.UVCancelVertexLeftFourTotal
import DISFact.Graphs.BridgeColor

/-!
# [R.15a.3.p2] The conjugate target and the assignment sum of `antiVertexLeft` (B62 V9.5, step a1)

`T' = C T C`: the quark pair of `T'` reads the antiquark pair of `T`. The mirror of a term on `vertexLeftQ true f`
is the same data on `vertexLeft f` with `kin.T := T'`. The sum over the assignments [GE.E25a] of one is the sum of
the other with the image [R.15a.3.p2.v140] of the matrix.
-/

namespace DISFact

open Chain _root_.DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.p2.v142]** The amplitude `C T C`: on `[(quark g, left), (antiquark g', right)]` the antiquark pair of
`T`, `0` on every other leg list. -/
noncomputable def cjAmp (A : TargetLegAmplitude nf) : TargetLegAmplitude nf
  | [(.quark g, true), (.antiquark g', false)], ks, spins, colors =>
      ∑ a : Fin 4, ∑ b : Fin 4, DiracModel4.C a (spins 0) * DiracModel4.C (spins 1) b *
        A [(.antiquark g, true), (.quark g', false)] ks (Fin.cons a (Fin.cons b finZeroElim))
          (Fin.cons (colors 0) (Fin.cons (colors 1) finZeroElim))
  | _, _, _, _ => 0

/-- **[R.15a.3.p2.v142a]** The exchange law of [R.15a.3.p2.v142]: no two legs of the list are identical. -/
theorem cjAmp_exchange (A : TargetLegAmplitude nf) :
    (cjAmp A).ExchangeLaw FieldKind.exchangeSign := by
  intro legs s ks spins colors
  by_cases h : ∃ g g', legs = [(.quark g, true), (.antiquark g', false)]
  · obtain ⟨g, g', rfl⟩ := h
    exfalso
    obtain ⟨i, j, hd, hi⟩ := s
    revert hd hi
    fin_cases i <;> fin_cases j <;> simp
  · have h0 : ∀ ks spins colors, cjAmp A legs ks spins colors = 0 := by
      intro ks spins colors
      unfold cjAmp
      split
      · exact absurd ⟨_, _, rfl⟩ h
      · rfl
    rw [h0, h0, mul_zero]

/-- **[R.15a.3.p2.v142b]** The target `T' = C T C` (same `P⁺`, `m`). -/
noncomputable def cjTarget (T : TargetSubgraph nf) : TargetSubgraph nf :=
  { T with amp := cjAmp T.amp, amp_exchange := cjAmp_exchange T.amp }

/-- **[R.15a.3.p2.v142c]** The mirror on `vertexLeft f` of a term on `vertexLeftQ true f`. The PDF counterterm, the UV
subtractions and the residue rules are dropped (not read by [GE.E30b] on the terms used here). -/
noncomputable def antiMirror (f : Fin nf) (t : Term (CtGraphs.vertexLeftQ true f)) : Term (CtGraphs.vertexLeft f) where
  kin := { t.kin with T := cjTarget t.kin.T }
  route := CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ t.route
  vsub := t.vsub
  lsub := t.lsub
  ins := t.ins
  gnum := t.gnum
  pdfCt := none
  pairProj := t.pairProj.map fun
    | .quark a b => .quark a b
    | .gluon a b => .gluon a b
  uvSub := []
  blobMap := t.blobMap
  hardPlus := t.hardPlus
  leadingPower := t.leadingPower

/-- **[R.15a.3.p2.v143]** The labels of a species as labels of its dual. -/
def dualIdx : (k : FieldKind nf) → (k.spinIdx × evColor k) ≃ (k.dual.spinIdx × evColor k.dual)
  | .quark _ => Equiv.refl (Fin 4 × Fin 3)
  | .antiquark _ => Equiv.refl (Fin 4 × Fin 3)
  | .gluon => Equiv.refl _
  | .ghost => Equiv.refl (Unit × Fin 8)
  | .antighost => Equiv.refl (Unit × Fin 8)
  | .eikonal => Equiv.refl _

/-- **[R.15a.3.p2.v143a]** Assignments of `vertexLeft f` as assignments of `vertexLeftQ true f`. -/
def dualAssign (f : Fin nf) : Assign (CtGraphs.vertexLeft f) ≃ Assign (CtGraphs.vertexLeftQ true f) :=
  Equiv.piCongrRight fun h => dualIdx ((CtGraphs.vertexLeft f).g.field h)

/-- **[R.15a.3.p2.v143b]** Labels are kept. -/
theorem dualIdx_labels (k : FieldKind nf) (x : k.spinIdx × evColor k) :
    spin4 k.dual (dualIdx k x).1 = spin4 k x.1 ∧ col3 k.dual (dualIdx k x).2 = col3 k x.2 ∧
      adjOf k.dual (dualIdx k x).2 = adjOf k x.2 := by
  cases k <;> exact ⟨rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v143c]** The spin restriction [GE.E25a] is kept. -/
theorem tgtSpinOnly_dualAssign (f : Fin nf) (σ : Assign (CtGraphs.vertexLeft f)) :
    tgtSpinOnly (dualAssign f σ) ↔ tgtSpinOnly σ := by
  refine forall_congr' fun h => imp_congr Iff.rfl ?_
  exact Eq.congr_left (dualIdx_labels ((CtGraphs.vertexLeft f).g.field h) (σ h)).1

/-- **[R.15a.3.p2.v143d]** The generators are symmetric or antisymmetric, so a product of two entries of the same
generator is unchanged when both are transposed. -/
theorem su3_mul_transpose (a : Model.SM.Adj) (i j k l : Fin 3) :
    SU3.su3.t a i j * SU3.su3.t a k l = SU3.su3.t a j i * SU3.su3.t a l k := by
  have h : ∀ a : Fin 8, (SU3.T a).transpose = SU3.T a ∨ (SU3.T a).transpose = -SU3.T a := by
    intro a
    fin_cases a
    all_goals first
      | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [SU3.T, SU3.gellMann]; done)
      | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [SU3.T, SU3.gellMann]; done)
  have e : ∀ i j, SU3.su3.t a i j = (SU3.T (Fin.cast (by norm_num) a)).transpose j i := fun _ _ => rfl
  have e' : ∀ i j, SU3.su3.t a i j = SU3.T (Fin.cast (by norm_num) a) i j := fun _ _ => rfl
  rw [e i j, e k l, e' j i, e' l k]
  rcases h (Fin.cast (by norm_num) a) with h | h <;> rw [h] <;> simp

/-- **[R.15a.3.p2.v143e]** The colour factors [GE.E25] agree assignment by assignment. -/
theorem colorFactorD_dualAssign (f : Fin nf) (t : Term (CtGraphs.vertexLeftQ true f)) (t' : Term (CtGraphs.vertexLeft f))
    (σ : Assign (CtGraphs.vertexLeft f)) : colorFactorD t (dualAssign f σ) = colorFactorD t' σ := by
  let c : Fin 12 → Fin 3 := fun h => col3 ((CtGraphs.vertexLeft f).g.field h) (σ h).2
  let a : Fin 12 → Model.SM.Adj := fun h => adjOf ((CtGraphs.vertexLeft f).g.field h) (σ h).2
  have hl : ∀ h, lineColor (dualAssign f σ) h = lineColor σ h := by
    intro h
    fin_cases h <;> rfl
  have L3 : vertexColor t' σ 3 = SU3.su3.t (a 4) (c 2) (c 3) := by
    simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, Model.SM.qqg_color, Model.SM.V_74_color, a, c]
  have L4 : vertexColor t' σ 4 = SU3.su3.t (a 9) (c 7) (c 8) := by
    simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, Model.SM.qqg_color, Model.SM.V_74_color, a, c]
  have A3 : vertexColor t (dualAssign f σ) 3 = SU3.su3.t (a 4) (c 3) (c 2) := by
    simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, Model.SM.qqg_color, Model.SM.V_74_color, a, c, FieldKind.dual]
    rfl
  have A4 : vertexColor t (dualAssign f σ) 4 = SU3.su3.t (a 9) (c 8) (c 7) := by
    simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, Model.SM.qqg_color, Model.SM.V_74_color, a, c, FieldKind.dual]
    rfl
  have h1 : vertexColor t (dualAssign f σ) 1 = vertexColor t' σ 1 := by
    simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, FieldKind.dual, Matrix.one_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  have h2 : vertexColor t (dualAssign f σ) 2 = vertexColor t' σ 2 := by
    simp (config := {decide := true}) [vertexColor, isPdfOp, findField, hList, List.finRange_succ, slotHE,
      Model.SM.slotKinds, Model.SM.lineRule, slotField, FieldKind.dual, Matrix.one_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  have h0 : vertexColor t (dualAssign f σ) 0 = vertexColor t' σ 0 := rfl
  rw [colorFactorD_eq_vertexLine, colorFactorD_eq_vertexLine]
  refine Eq.trans (congrArg₂ (· * ·) (Fin.prod_univ_five _) (Finset.prod_congr rfl fun h _ => hl h)) ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·) (Fin.prod_univ_five _) rfl).symm
  rw [h0, h1, h2, L3, L4, A3, A4]
  by_cases h49 : a 4 = a 9
  · have e : SU3.su3.t (a 4) (c 3) (c 2) * SU3.su3.t (a 9) (c 8) (c 7) =
        SU3.su3.t (a 4) (c 2) (c 3) * SU3.su3.t (a 9) (c 7) (c 8) := by
      rw [← h49]; exact su3_mul_transpose _ _ _ _ _
    rw [mul_assoc (_ * _) (SU3.su3.t (a 4) (c 3) (c 2)), e, ← mul_assoc]
  · have hz : ∏ h ∈ Finset.univ.filter (fun h : Fin (CtGraphs.vertexLeft f).g.nH =>
        h < (CtGraphs.vertexLeft f).g.pair h), lineColor σ h = 0 := by
      refine Finset.prod_eq_zero (i := (4 : Fin 12)) (by simp) ?_
      exact ite_eq_right h49
    rw [hz, mul_zero, mul_zero]

/-! ### The spin sum -/

/-- **[R.15a.3.p2.v144]** Averaging a sum over one spin label, for an update `u` of the label `p`. -/
theorem four_mul_sum_update {ι : Type*} [Fintype ι] (p : ι → Fin 4) (u : ι → Fin 4 → ι)
    (h1 : ∀ σ i, p (u σ i) = i) (h2 : ∀ σ i j, u (u σ i) j = u σ j) (h3 : ∀ σ, u σ (p σ) = σ) (F : ι → ℂ) :
    4 * ∑ σ, F σ = ∑ σ, ∑ i, F (u σ i) := by
  let e : (ι × Fin 4) ≃ (ι × Fin 4) :=
    { toFun := fun x => (u x.1 x.2, p x.1)
      invFun := fun x => (u x.1 x.2, p x.1)
      left_inv := fun x => by simp [h1, h2, h3]
      right_inv := fun x => by simp [h1, h2, h3] }
  have h : ∑ x : ι × Fin 4, F (e x).1 = ∑ x : ι × Fin 4, F x.1 := e.sum_comp fun x => F x.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h.symm
  simp [Finset.mul_sum]

/-- **[R.15a.3.p2.v144b]** Averaging a weighted sum over two free spins `p`, `q`. -/
theorem sum_two_spins {ι : Type*} [Fintype ι] (p q : ι → Fin 4) (u v : ι → Fin 4 → ι)
    (h1 : ∀ σ i, p (u σ i) = i) (h2 : ∀ σ i j, u (u σ i) j = u σ j) (h3 : ∀ σ, u σ (p σ) = σ)
    (k1 : ∀ σ i, q (v σ i) = i) (k2 : ∀ σ i j, v (v σ i) j = v σ j) (k3 : ∀ σ, v σ (q σ) = σ)
    (hq : ∀ σ i, q (u σ i) = q σ) (S : ι → Prop) [DecidablePred S] (hS : ∀ σ i, S (u σ i) ↔ S σ)
    (kS : ∀ σ i, S (v σ i) ↔ S σ) (G : ι → Fin 4 → Fin 4 → ℂ) (hG : ∀ σ i, G (u σ i) = G σ)
    (kG : ∀ σ i, G (v σ i) = G σ) :
    4 * (4 * ∑ σ, if S σ then G σ (p σ) (q σ) else 0) = ∑ σ, if S σ then ∑ j, ∑ i, G σ i j else 0 := by
  rw [four_mul_sum_update p u h1 h2 h3, four_mul_sum_update q v k1 k2 k3]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : S σ
  · simp only [hS, kS, h, if_true, hG, kG, h1, hq, k1]
  · simp only [hS, kS, h, if_false, Finset.sum_const_zero]

/-- **[R.15a.3.p2.v144a]** The exchange `Φ ↔ C Φ C` under a weighted sum over labels with two free spins; `N` against
`Φ` is `M` against `D Φ D`. -/
theorem sum_spin_exchange {ι : Type*} [Fintype ι] (p q : ι → Fin 4) (u v : ι → Fin 4 → ι)
    (h1 : ∀ σ i, p (u σ i) = i) (h2 : ∀ σ i j, u (u σ i) j = u σ j) (h3 : ∀ σ, u σ (p σ) = σ)
    (k1 : ∀ σ i, q (v σ i) = i) (k2 : ∀ σ i j, v (v σ i) j = v σ j) (k3 : ∀ σ, v σ (q σ) = σ)
    (hq : ∀ σ i, q (u σ i) = q σ) (S : ι → Prop) [DecidablePred S] (hS : ∀ σ i, S (u σ i) ↔ S σ)
    (kS : ∀ σ i, S (v σ i) ↔ S σ) (c : ι → ℂ) (hc : ∀ σ i, c (u σ i) = c σ) (kc : ∀ σ i, c (v σ i) = c σ)
    (A : ι → Matrix (Fin 4) (Fin 4) ℂ) (hA : ∀ σ i, A (u σ i) = A σ) (kA : ∀ σ i, A (v σ i) = A σ)
    (N M : Matrix (Fin 4) (Fin 4) ℂ) (Y : Matrix (Fin 4) (Fin 4) ℂ → Fin 4 → Fin 4 → ℂ)
    (hN : ∀ Φ : Matrix (Fin 4) (Fin 4) ℂ, ∑ a, ∑ b, Φ a b * N a b = ∑ i, ∑ j, Y Φ i j * M j i) :
    ∑ σ ∈ Finset.univ.filter S, c σ * A σ (p σ) (q σ) * N (p σ) (q σ) =
      ∑ σ ∈ Finset.univ.filter S, c σ * Y (A σ) (p σ) (q σ) * M (q σ) (p σ) := by
  have e1 := sum_two_spins p q u v h1 h2 h3 k1 k2 k3 hq S hS kS (fun σ i j => c σ * A σ i j * N i j)
    (fun σ i => by beta_reduce; rw [hc, hA]) (fun σ i => by beta_reduce; rw [kc, kA])
  have e2 := sum_two_spins p q u v h1 h2 h3 k1 k2 k3 hq S hS kS (fun σ i j => c σ * Y (A σ) i j * M j i)
    (fun σ i => by beta_reduce; rw [hc, hA]) (fun σ i => by beta_reduce; rw [kc, kA])
  have e : ∀ σ, ∑ j, ∑ i, c σ * A σ i j * N i j = ∑ j, ∑ i, c σ * Y (A σ) i j * M j i := fun σ => by
    have h : c σ * ∑ j, ∑ i, A σ i j * N i j = c σ * ∑ j, ∑ i, Y (A σ) i j * M j i := by
      rw [Finset.sum_comm, hN (A σ), Finset.sum_comm]
    simpa only [Finset.mul_sum, mul_assoc] using h
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  rw [Finset.sum_filter, Finset.sum_filter]
  refine mul_left_cancel₀ h4 (mul_left_cancel₀ h4 (e1.trans (Eq.trans ?_ e2.symm)))
  exact Finset.sum_congr rfl fun σ _ => if_congr Iff.rfl (e σ) rfl

/-- **[R.15a.3.p2.v145f]** `C Φ C` (`C` antisymmetric, so `Σ C_{ai} C_{jb} Φ_{ab}`). -/
noncomputable def cjBlob (Φ : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : ℂ :=
  ∑ a, ∑ b, DiracModel4.C a i * DiracModel4.C j b * Φ a b

/-- **[R.15a.3.p2.v145g]** [R.15a.3.p2.v140f] with [R.15a.3.p2.v145f]. -/
theorem sum_mul_cjBlob (Φ M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ a, ∑ b, Φ a b * cjM M a b = ∑ i, ∑ j, cjBlob Φ i j * M j i := by
  rw [sum_mul_cjM]
  simp only [cjBlob]

/-- **[R.15a.3.p2.v145]** Replace the spin label of the target half-edge `0`. -/
def setSpinL (f : Fin nf) (σ : Assign (CtGraphs.vertexLeft f)) (i : Fin 4) : Assign (CtGraphs.vertexLeft f) :=
  Function.update σ (0 : Fin 12) ((i, (σ (0 : Fin 12)).2) : Fin 4 × Fin 3)

/-- **[R.15a.3.p2.v145]** Replace the spin label of the target half-edge `1`. -/
def setSpinR (f : Fin nf) (σ : Assign (CtGraphs.vertexLeft f)) (i : Fin 4) : Assign (CtGraphs.vertexLeft f) :=
  Function.update σ (1 : Fin 12) ((i, (σ (1 : Fin 12)).2) : Fin 4 × Fin 3)

/-- **[R.15a.3.p2.v145a]** The facts on the two updates used in [R.15a.3.p2.v144a]. -/
theorem setSpin_facts (f : Fin nf) (σ : Assign (CtGraphs.vertexLeft f)) (i : Fin 4) :
    (setSpinL f σ i 0 = ((i, (σ (0 : Fin 12)).2) : Fin 4 × Fin 3) ∧ ∀ h : Fin 12, h ≠ 0 → setSpinL f σ i h = σ h) ∧
      (setSpinR f σ i 1 = ((i, (σ (1 : Fin 12)).2) : Fin 4 × Fin 3) ∧ ∀ h : Fin 12, h ≠ 1 → setSpinR f σ i h = σ h) :=
  ⟨⟨Function.update_self _ _ _, fun _ hh => Function.update_of_ne hh _ _⟩,
    ⟨Function.update_self _ _ _, fun _ hh => Function.update_of_ne hh _ _⟩⟩

/-- **[R.15a.3.p2.v145b]** Leg momentum at the target half-edge `h` of [GE.E11] (left: out of `T`, right: into `T`). -/
noncomputable def legMom {Γ : CutGraph nf} (t : Term Γ) (L : FullLoop Γ) (left : Bool) (h : Fin Γ.g.nH) : LC :=
  let k := if left then t.vertexMom h L else lcNeg (t.vertexMom h L)
  if t.blobMap = some h then blobMapMom t.kin.q k else k

/-- **[R.15a.3.p2.v145c]** The blob of the antiquark pair as a matrix in the two spin labels. -/
noncomputable def antiBlob (f : Fin nf) (t : Term (CtGraphs.vertexLeftQ true f)) (L : FullLoop (CtGraphs.vertexLeftQ true f))
    (σ : Assign (CtGraphs.vertexLeft f)) : Matrix (Fin 4) (Fin 4) ℂ := fun a b =>
  t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![legMom t L true (0 : Fin 12), legMom t L false (1 : Fin 12)]
    (Fin.cons a (Fin.cons b finZeroElim))
    (Fin.cons (toColorIdx (.quark f) (σ (0 : Fin 12)).2) (Fin.cons (toColorIdx (.antiquark f) (σ (1 : Fin 12)).2) finZeroElim))

/-- **[R.15a.3.p2.v145e]** The target amplitude [GE.E11] on two half-edges. -/
theorem targetFactorOn_two {Γ : CutGraph nf} (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (a b : Fin Γ.g.nH) :
    targetFactorOn t σ L [a, b] =
      t.kin.T.amp [(Γ.g.field a, Γ.side (Γ.g.vtx (Γ.g.pair a))), (Γ.g.field b, Γ.side (Γ.g.vtx (Γ.g.pair b)))]
        ![legMom t L (Γ.side (Γ.g.vtx (Γ.g.pair a))) a, legMom t L (Γ.side (Γ.g.vtx (Γ.g.pair b))) b]
        (Fin.cons (σ a).1 (Fin.cons (σ b).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ b).2) finZeroElim)) := by
  change t.kin.T.amp _ _ _ _ = t.kin.T.amp _ _ _ _
  congr 1
  all_goals funext j; fin_cases j <;> rfl

/-- **[R.15a.3.p2.v145d]** The target factors [GE.E11] of a term and of its mirror through [R.15a.3.p2.v145c]. -/
theorem targetFactor_antiMirror (f : Fin nf) (t : Term (CtGraphs.vertexLeftQ true f))
    (L : FullLoop (CtGraphs.vertexLeftQ true f)) (σ : Assign (CtGraphs.vertexLeft f)) :
    targetFactor t (dualAssign f σ) L 0 = antiBlob f t L σ (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 ∧
      targetFactor (antiMirror f t) σ L 0 =
        cjBlob (antiBlob f t L σ) (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 := by
  have ht : targetFactorEdges t 0 = [0, 1] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  have hu : targetFactorEdges (antiMirror f t) 0 = [0, 1] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  constructor
  · rw [targetFactor_eq_on_of_edges ht (by simp)]
    exact (targetFactorOn_two t _ L _ _).trans rfl
  · refine (targetFactor_eq_on_of_edges hu (Nat.le_succ 2) σ L).trans ?_
    exact (targetFactorOn_two (antiMirror f t) σ L _ _).trans rfl

/-- **[R.15a.3.p2.v146a]** The spin exchange [R.15a.3.p2.v144a] for the blob of `antiVertexLeft`. -/
theorem antiBlob_exchange (f : Fin nf) (t : Term (CtGraphs.vertexLeftQ true f)) (s' : Term (CtGraphs.vertexLeft f))
    (L : FullLoop (CtGraphs.vertexLeftQ true f)) (N M : Matrix (Fin 4) (Fin 4) ℂ)
    (hN : ∀ Φ : Matrix (Fin 4) (Fin 4) ℂ, ∑ a, ∑ b, Φ a b * N a b = ∑ i, ∑ j, cjBlob Φ i j * M j i) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (CtGraphs.vertexLeft f) => tgtSpinOnly σ),
        colorFactorD s' σ * antiBlob f t L σ (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 * N (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (CtGraphs.vertexLeft f) => tgtSpinOnly σ),
        colorFactorD s' σ * cjBlob (antiBlob f t L σ) (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 *
          M (σ (1 : Fin 12)).1 (σ (0 : Fin 12)).1 := by
  have F := setSpin_facts f
  have cL : ∀ σ i k, (setSpinL f σ i k).2 = (σ k).2 := fun σ i k => by
    by_cases hk : k = (0 : Fin 12)
    · subst hk; rw [(F σ i).1.1]
    · rw [(F σ i).1.2 k hk]
  have cR : ∀ σ i k, (setSpinR f σ i k).2 = (σ k).2 := fun σ i k => by
    by_cases hk : k = (1 : Fin 12)
    · subst hk; rw [(F σ i).2.1]
    · rw [(F σ i).2.2 k hk]
  have t0 : ∀ h, (CtGraphs.vertexLeft f).g.kind ((CtGraphs.vertexLeft f).g.vtx h) ≠ .target → h ≠ (0 : Fin 12) ∧ h ≠ (1 : Fin 12) := by
    intro h hh
    constructor <;> rintro rfl <;> exact hh rfl
  exact sum_spin_exchange (fun σ : Assign (CtGraphs.vertexLeft f) => ((σ (0 : Fin 12)).1 : Fin 4))
    (fun σ => ((σ (1 : Fin 12)).1 : Fin 4)) (setSpinL f) (setSpinR f)
    (fun σ i => by rw [(F σ i).1.1]) (fun σ i j => by
      funext h
      by_cases hk : h = (0 : Fin 12)
      · subst hk; rw [(F _ j).1.1, (F _ j).1.1, cL]
      · rw [(F _ j).1.2 h hk, (F _ i).1.2 h hk, (F _ j).1.2 h hk])
    (fun σ => Function.update_eq_self (0 : Fin 12) σ)
    (fun σ i => by rw [(F σ i).2.1]) (fun σ i j => by
      funext h
      by_cases hk : h = (1 : Fin 12)
      · subst hk; rw [(F _ j).2.1, (F _ j).2.1, cR]
      · rw [(F _ j).2.2 h hk, (F _ i).2.2 h hk, (F _ j).2.2 h hk])
    (fun σ => Function.update_eq_self (1 : Fin 12) σ)
    (fun σ i => by rw [(F σ i).1.2 1 (by decide)])
    (fun σ : Assign (CtGraphs.vertexLeft f) => tgtSpinOnly σ)
    (fun σ i => by
      exact forall_congr' fun h => forall_congr' fun hh => by rw [(F σ i).1.2 h (t0 h hh).1])
    (fun σ i => by
      exact forall_congr' fun h => forall_congr' fun hh => by rw [(F σ i).2.2 h (t0 h hh).2])
    (colorFactorD s') (fun σ i => colorFactorD_congr s' (cL σ i)) (fun σ i => colorFactorD_congr s' (cR σ i))
    (antiBlob f t L) (fun σ i => by unfold antiBlob; rw [cL, cL]) (fun σ i => by unfold antiBlob; rw [cR, cR])
    N M cjBlob hN

/-- **[R.15a.3.p2.v146b]** The assignment sum of `antiVertexLeft` over the assignments of `vertexLeft`. -/
theorem antiVertexLeft_sum_dual (f : Fin nf) (t s : Term (CtGraphs.vertexLeftQ true f)) (s' : Term (CtGraphs.vertexLeft f))
    (L : FullLoop (CtGraphs.vertexLeftQ true f)) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (CtGraphs.vertexLeftQ true f) => tgtSpinOnly σ),
        colorFactorD s σ * targetFactor t σ L 0 *
          N (spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1) (spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (CtGraphs.vertexLeft f) => tgtSpinOnly σ),
        colorFactorD s' σ * antiBlob f t L σ (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 * N (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 := by
  symm
  refine Finset.sum_equiv (dualAssign f) (fun σ => ?_) fun σ _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (tgtSpinOnly_dualAssign f σ).symm
  · rw [colorFactorD_dualAssign f s s' σ, (targetFactor_antiMirror f t L σ).1]
    exact congrArg₂ (fun i j => colorFactorD s' σ * antiBlob f t L σ (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 * N i j) rfl rfl

/-- **[R.15a.3.p2.v146] The assignment sum** [GE.E26] of `vertexLeftQ true f` with the matrix `C Mᵀ C` is the sum of
the mirror [R.15a.3.p2.v142c] on `vertexLeft f` with `M`. -/
theorem antiVertexLeft_sum_assign (f : Fin nf) (t s : Term (CtGraphs.vertexLeftQ true f)) (s' : Term (CtGraphs.vertexLeft f))
    (L : FullLoop (CtGraphs.vertexLeftQ true f)) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (CtGraphs.vertexLeftQ true f) => tgtSpinOnly σ),
        colorFactorD s σ * targetFactor t σ L 0 *
          cjM M (spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1) (spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (CtGraphs.vertexLeft f) => tgtSpinOnly σ),
        colorFactorD s' σ * targetFactor (antiMirror f t) σ L 0 *
          M (spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1) (spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1) := by
  refine (antiVertexLeft_sum_dual f t s s' L (cjM M)).trans ((antiBlob_exchange f t s' L (cjM M) M fun Φ => sum_mul_cjBlob Φ M).trans ?_)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(targetFactor_antiMirror f t L σ).2]
  exact congrArg₂ (fun i j => colorFactorD s' σ * cjBlob (antiBlob f t L σ) (σ (0 : Fin 12)).1 (σ (1 : Fin 12)).1 * M i j) rfl rfl

/-! ### The mirror and the region terms -/

/-- **[R.15a.3.p2.v147]** The shell centre passes to the mirror. -/
theorem centre_antiMirror {f : Fin nf} {t : Term (CtGraphs.vertexLeftQ true f)} {κ : ℤ}
    {o u : Fin (CtGraphs.vertexLeftQ true f).g.loops} (h : Centre (CtGraphs.vertexLeftQFrame true f) t.route κ o u) :
    Centre (CtGraphs.vertexLeftQFrame false f) (antiMirror f t).route κ o u :=
  ⟨h.ne, h.all, h.co, h.cu, h.tu, h.tout⟩

/-- **[R.15a.3.p2.v147a]** Terms with equal fields. -/
theorem term_eq_of_fields {Γ : CutGraph nf} : ∀ {t s : Term Γ}, t.kin = s.kin → t.route = s.route → t.vsub = s.vsub →
    t.lsub = s.lsub → t.ins = s.ins → t.gnum = s.gnum → t.pdfCt = s.pdfCt → t.pairProj = s.pairProj →
    t.uvSub = s.uvSub → t.blobMap = s.blobMap → t.hardPlus = s.hardPlus → t.leadingPower = s.leadingPower →
    t.res = s.res → t = s
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

/-- **[R.15a.3.p2.v147b]** The mirror of a region term [R.15a.3.p2.v92a] is the region term of the mirror. -/
theorem antiMirror_region (f : Fin nf) (t : Term (CtGraphs.vertexLeftQ true f)) (x y : Fin 12) (A : Finset (Fin 5))
    {o u : Fin (CtGraphs.vertexLeftQ true f).g.loops} (h : OneCut t (7 : Fin 12) o u)
    (h' : OneCut (antiMirror f t) (7 : Fin 12) o u) :
    antiMirror f (pairRegionTerm (.quark x y) A t) = pairRegionTerm (.quark x y) A (antiMirror f t) := by
  refine term_eq_of_fields rfl rfl rfl rfl rfl ?_ rfl ?_ rfl rfl ?_ rfl rfl
  · funext e
    change (kGluonsExcept A ∅ (onShellHard (momProj A t))).gnum e = (kGluonsExcept A ∅ (onShellHard (momProj A (antiMirror f t)))).gnum e
    unfold kGluonsExcept
    refine if_congr (and_congr Iff.rfl (and_congr ?_ Iff.rfl)) rfl rfl
    change ((CtGraphs.vertexLeft f).g.field e).dual = _ ↔ (CtGraphs.vertexLeft f).g.field e = _
    cases (CtGraphs.vertexLeft f).g.field e <;> simp [FieldKind.dual]
  · change (addPair _ _).pairProj.map _ = (addPair _ _).pairProj
    unfold addPair
    change (if t.pairProj.any (sharesEnd (.quark x y)) then t.pairProj else .quark x y :: t.pairProj).map _ =
      if (antiMirror f t).pairProj.any (sharesEnd (.quark x y)) then (antiMirror f t).pairProj
      else .quark x y :: (antiMirror f t).pairProj
    have k : (antiMirror f t).pairProj.any (sharesEnd (.quark x y)) = t.pairProj.any (sharesEnd (.quark x y)) := by
      unfold antiMirror
      dsimp only
      rw [List.any_map]
      exact congrArg (fun g => t.pairProj.any g) (funext fun q => by cases q <;> rfl)
    rw [k]
    split_ifs <;> rfl
  · exact (h.region_hardPlus (.quark x y) A).trans (h'.region_hardPlus (.quark x y) A).symm

end DISFact
