import DISFact.Assembly.WilsonTwoRoute
import DISFact.Assembly.OrderOneWardDis

/-!
# [P4.h12.b] Loop integrals of the graphs with two target K gluons, any routing

At fixed `η > 0` the loop integral of the target-projected DIS graph `wilD` is the Born factor times the two-pole integral of the
target amplitude [P4.h12.b.d13] at `η/(2q̂⁻)`, and that of the PDF graph `wilG` is the same integral at `η`. Models:
[P4.h8.w.h53], [P4.h8.w.h48].
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne MeasureTheory

variable {nf : ℕ}

/-! ### Loop momenta from the three rows -/

section Rows

variable {Γ : CutGraph nf} {R : MomentumRouting Γ} {rows : Fin 3 → Fin Γ.g.nH} {tab : Fin Γ.g.nH → Fin 3 → ℤ}

/-- **[P4.h12.b.v.d1]** The loop momenta with given momenta of the three rows. -/
noncomputable def loopsOf (R : MomentumRouting Γ) (tab : Fin Γ.g.nH → Fin 3 → ℤ) (X : Fin 3 → LC) : FullLoop Γ :=
  fun j => lc3 (tab (R.coord j)) 0 X ⟨0, 0, 0⟩

/-- **[P4.h12.b.v1]** A coordinate line carries its loop. -/
theorem zcomb_coord {M : Type} [AddCommGroup M] [Module ℝ M] (R : MomentumRouting Γ) (j : Fin Γ.g.loops) (X : Fin Γ.g.loops → M) :
    zcomb R (R.coord j) X = X j := by
  unfold zcomb
  rw [R.coord_loop]
  simp [Pi.single_apply]

/-- **[P4.h12.b.v2]** Loop momenta are determined by the three rows. -/
theorem RowData.eq_loopsOf (H : RowData R rows tab) (L : FullLoop Γ) {X : Fin 3 → LC} (hX : ∀ i, zlc R (rows i) L = X i) :
    L = loopsOf R tab X := by
  funext j
  have h1 := H.zcomb (R.coord j) fun x => (L x).plus
  have h2 := H.zcomb (R.coord j) fun x => (L x).minus
  have h3 := H.zcomb (R.coord j) fun x => (L x).perp
  rw [zcomb_coord] at h1 h2 h3
  have e : L j = ⟨(L j).plus, (L j).minus, (L j).perp⟩ := rfl
  rw [e, h1, h2, h3]
  simp only [loopsOf, lc3, ← hX, zlc, smul_eq_mul, Int.cast_zero, zero_mul, add_zero, zero_smul]

/-- **[P4.h12.b.v3]** The coordinate lines give the inverse of the matrix of the rows. -/
theorem RowData.inv (H : RowData R rows tab) (hL : Γ.g.loops = 3) (i k : Fin 3) :
    ∑ x, R.loopCoeff (rows i) x * tab (R.coord x) k = if i = k then 1 else 0 := by
  let P : Matrix (Fin Γ.g.loops) (Fin 3) ℤ := Matrix.of fun x k => tab (R.coord x) k
  let A : Matrix (Fin 3) (Fin Γ.g.loops) ℤ := Matrix.of fun i x => R.loopCoeff (rows i) x
  have hPA : P * A = 1 := by
    ext x y
    have h := H (R.coord x) y
    rw [R.coord_loop] at h
    simp only [Matrix.mul_apply, Matrix.of_apply, P, A, ← h, Matrix.one_apply, Pi.single_apply, eq_comm (a := y)]
  have hAP : A * P = 1 := (Matrix.mul_eq_one_comm_of_equiv (finCongr hL)).1 hPA
  have := congrFun (congrFun hAP i) k
  simpa only [Matrix.mul_apply, Matrix.of_apply, P, A, Matrix.one_apply] using this

/-- **[P4.h12.b.v4]** The rows of [P4.h12.b.v.d1]. -/
theorem RowData.zlc_loopsOf (H : RowData R rows tab) (hL : Γ.g.loops = 3) (X : Fin 3 → LC) (i : Fin 3) :
    zlc R (rows i) (loopsOf R tab X) = X i := by
  have key : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (Y : Fin 3 → M),
      OrderOne.zcomb R (rows i) (fun x => (tab (R.coord x) 0 : ℝ) • Y 0 + (tab (R.coord x) 1 : ℝ) • Y 1 + (tab (R.coord x) 2 : ℝ) • Y 2) =
        Y i := by
    intro M _ _ Y
    have e : ∀ k, ∑ x, ((R.loopCoeff (rows i) x : ℝ) * (tab (R.coord x) k : ℝ)) = if i = k then 1 else 0 := by
      intro k
      have := H.inv hL i k
      have h' := congrArg (fun z : ℤ => (z : ℝ)) this
      push_cast at h'
      exact h'
    have h1 : OrderOne.zcomb R (rows i) (fun x => (tab (R.coord x) 0 : ℝ) • Y 0 + (tab (R.coord x) 1 : ℝ) • Y 1 +
        (tab (R.coord x) 2 : ℝ) • Y 2) = (∑ x, ((R.loopCoeff (rows i) x : ℝ) * (tab (R.coord x) 0 : ℝ))) • Y 0 +
          (∑ x, ((R.loopCoeff (rows i) x : ℝ) * (tab (R.coord x) 1 : ℝ))) • Y 1 +
          (∑ x, ((R.loopCoeff (rows i) x : ℝ) * (tab (R.coord x) 2 : ℝ))) • Y 2 := by
      unfold OrderOne.zcomb
      simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [h1, e, e, e]
    fin_cases i <;> simp
  refine lc_ext' ?_ ?_ ?_
  · refine Eq.trans (congrArg (OrderOne.zcomb R (rows i)) (funext fun x => ?_)) (key fun k => (X k).plus)
    simp [loopsOf, lc3]
  · refine Eq.trans (congrArg (OrderOne.zcomb R (rows i)) (funext fun x => ?_)) (key fun k => (X k).minus)
    simp [loopsOf, lc3]
  · refine Eq.trans (congrArg (OrderOne.zcomb R (rows i)) (funext fun x => ?_)) (key fun k => (X k).perp)
    simp [loopsOf, lc3]

/-- **[P4.h12.b.v5]** The coefficients of the first row are `0`, `±1` when the minors of the other two columns are. -/
theorem RowData.first_unit (H : RowData R rows tab) (hL : Γ.g.loops = 3)
    (hm : ∀ h h', tab h 1 * tab h' 2 - tab h 2 * tab h' 1 ∈ ({-1, 0, 1} : Finset ℤ)) (x : Fin Γ.g.loops) :
    R.loopCoeff (rows 0) x = 0 ∨ R.loopCoeff (rows 0) x = 1 ∨ R.loopCoeff (rows 0) x = -1 := by
  let e : Fin 3 ≃ Fin Γ.g.loops := finCongr hL.symm
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun y k => tab (R.coord (e y)) k
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i y => R.loopCoeff (rows i) (e y)
  have hPA : P * A = 1 := by
    ext y z
    have h := H (R.coord (e y)) (e z)
    rw [R.coord_loop] at h
    simp only [Matrix.mul_apply, Matrix.of_apply, P, A, ← h, Matrix.one_apply, Pi.single_apply, e.injective.eq_iff, eq_comm (a := z)]
  have hd : IsUnit P.det := by
    refine IsUnit.of_mul_eq_one A.det ?_
    rw [← Matrix.det_mul, hPA, Matrix.det_one]
  have hadj : P.adjugate = P.det • A := by
    calc P.adjugate = P.adjugate * (P * A) := by rw [hPA, mul_one]
      _ = P.det • A := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  obtain ⟨y, rfl⟩ := e.surjective x
  have h0 : P.adjugate 0 y = P.det * R.loopCoeff (rows 0) (e y) := by rw [hadj]; rfl
  have hmin : P.adjugate 0 y ∈ ({-1, 0, 1} : Finset ℤ) := by
    rw [Matrix.adjugate_fin_three]
    have a0 := hm (R.coord (e 1)) (R.coord (e 2))
    have a1 := hm (R.coord (e 0)) (R.coord (e 2))
    have a2 := hm (R.coord (e 0)) (R.coord (e 1))
    simp only [Finset.mem_insert, Finset.mem_singleton] at a0 a1 a2 ⊢
    fin_cases y <;> simp [P] <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmin
  rcases Int.isUnit_iff.1 hd with h | h <;> rw [h] at h0 <;> omega

end Rows

/-! ### The projected term of the DIS graph -/

/-- **[P4.h12.b.v5a]** The quark flow of `wilD` is its open chain. -/
theorem openChain_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) : openChain (Term.base k R) = some (wilChain anti) := by
  cases anti <;>
    simp (config := {decide := true}) [wilChain, openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, FieldKind.dual, hk]

/-- **[P4.h12.b.v.d2]** `T_{T}` of the DIS graph with two target K gluons, for a routing `R`. -/
noncomputable abbrev wilTerm (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) : Term (wilD f anti (c.getD true) (c.getD false)) :=
  projTerm (.quark (0 : Fin 14) (1 : Fin 14)) ({0} : Finset (Fin 5)) k R

/-- **[P4.h12.b.v6]** All loops flow into the hard part. -/
theorem inflow_wilD (f : Fin nf) (anti : Bool) (c : Option Bool) (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) :
    ∀ x, x ∈ inflowLoops R ({0} : Finset (Fin 5)) :=
  mem_inflowLoops_of_spans (targetSpans_wilD f anti c R) (A := ({0} : Finset (Fin 5))) (by intro e; fin_cases e <;> simp)

/-- **[P4.h12.b.v7]** Momenta of [P4.h12.b.v.d2]: exact at the target, collinear in the hard part. -/
theorem wilTerm_momenta (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false))) (L : FullLoop (wilD f anti (c.getD true) (c.getD false)))
    (e : Fin 14) :
    ((wilD f anti (c.getD true) (c.getD false)).g.vtx e = (0 : Fin 5) →
      (wilTerm f anti c k R).vertexMom e L = lc3 (tabD c e) (R.qCoeff e) (fun i => zlc R (rowsD c i) L) k.q) ∧
    ((wilD f anti (c.getD true) (c.getD false)).g.vtx e ≠ (0 : Fin 5) →
      (wilTerm f anti c k R).factorTerm.vertexMom e L =
        lc3 (tabD c e) (R.qCoeff e) (fun i => ⟨(zlc R (rowsD c i) L).plus, 0, 0⟩) (factorKin k).q) ∧
    ((wilD f anti (c.getD true) (c.getD false)).g.vtx e ≠ (0 : Fin 5) →
      (wilD f anti (c.getD true) (c.getD false)).g.vtx ((wilD f anti (c.getD true) (c.getD false)).g.pair e) ≠ (0 : Fin 5) →
      (wilTerm f anti c k R).factorTerm.propMom e L =
        lc3 (tabD c e) (R.qCoeff e) (fun i => ⟨(zlc R (rowsD c i) L).plus, 0, 0⟩) (factorKin k).q) := by
  have H := rowData_wilD f anti c R
  have hin := inflow_wilD f anti c R
  have hq : ({ k with leadingPower := k.leadingPower || true } : Kin nf).q = (factorKin k).q := by
    cases h : k.leadingPower <;> simp [factorKin, Kin.q, h]
  have hm := fun (k' : Kin nf) => projTerm_momenta (Γ := wilD f anti (c.getD true) (c.getD false))
    (.quark (0 : Fin 14) (1 : Fin 14)) ({0} : Finset (Fin 5)) k' R hin e L
  have hpr : ∀ q : LC, lineMomentum R q e (projLoops L) =
      lc3 (tabD c e) (R.qCoeff e) (fun i => ⟨(zlc R (rowsD c i) L).plus, 0, 0⟩) q := fun q => by
    rw [H.lineMomentum q e]
    exact congrArg (fun X => lc3 (tabD c e) (R.qCoeff e) X q) (funext fun i => zlc_projLoops R _ L)
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · refine (hm k).2.trans ?_
    rw [ite_eq_left (Finset.mem_singleton.2 h)]
    exact H.lineMomentum _ e L
  · refine (hm { k with leadingPower := k.leadingPower || true }).2.trans ?_
    rw [ite_eq_right (fun h2 => h (Finset.mem_singleton.1 h2)), hq]
    exact hpr _
  · refine (hm { k with leadingPower := k.leadingPower || true }).1.trans ?_
    rw [ite_eq_left ⟨fun h2 => h (Finset.mem_singleton.1 h2), fun h2 => h' (Finset.mem_singleton.1 h2)⟩, hq]
    exact hpr _

/-- **[P4.h12.b.v8]** The minors of the gluon columns. -/
theorem tabD_minors (c : Option Bool) (h h' : Fin 14) :
    tabD c h 1 * tabD c h' 2 - tabD c h 2 * tabD c h' 1 ∈ ({-1, 0, 1} : Finset ℤ) := by
  revert h h'
  rcases c with _ | _ | _ <;> decide +kernel

/-- **[P4.h12.b.v9]** The data of [P4.h12.b.r15] for [P4.h12.b.v.d2]. -/
theorem wilTerm_cut (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false)))
    (hq : ∀ h, (wilD f anti (c.getD true) (c.getD false)).g.vtx h = (0 : Fin 5) → R.qCoeff h = 0)
    (hqm : 0 < (factorKin k).q.minus) :
    ∃ j, (R.loopCoeff (cutD c) j = 1 ∨ R.loopCoeff (cutD c) j = -1) ∧
      ∃ Λ : LoopMomenta (wilD f anti (c.getD true) (c.getD false)) →
          ({x : Fin (wilD f anti (c.getD true) (c.getD false)).g.loops // x ≠ j} → ℝ) →
          FullLoop (wilD f anti (c.getD true) (c.getD false)),
        (∀ ℓ m, (∀ x : {x : Fin (wilD f anti (c.getD true) (c.getD false)).g.loops // x ≠ j},
            Λ ℓ m x.1 = ⟨(ℓ x.1).1, m x, (ℓ x.1).2⟩) ∧
          zlc R (cutD c) (Λ ℓ m) = cutHat k.q (factorKin k).q (zcomb R (cutD c) ℓ)) ∧
        ∀ (ℓ : LoopMomenta (wilD f anti (c.getD true) (c.getD false))) (η : ℝ) (ε : ℂ),
          termEvalDAt (wilTerm f anti c k R) false 0 0 ℓ η ε =
            ((2 * Real.pi : ℂ) ^ (4 * (wilD f anti (c.getD true) (c.getD false)).g.loops))⁻¹ *
              ∫ m, (cutWeight k.q (factorKin k).q (zcomb R (cutD c) ℓ) : ℂ) *
                preIntegrandD (wilTerm f anti c k R) ⟨0, Λ ℓ m, 0, true⟩ η (4 - 2 * ε) := by
  have H := rowData_wilD f anti c R
  have hL := (loops_two f anti c).1
  have hcr := (cutReps_two f anti c).1
  have hin := inflow_wilD f anti c R
  have heik : ∀ x, eikCoord R x = false := by
    intro x
    unfold eikCoord
    generalize R.coord x = e
    have : ((wilD f anti (c.getD true) (c.getD false)).g.field e == .eikonal) = false := by
      cases anti <;> fin_cases e <;> rfl
    rw [this, Bool.and_false]
  have hex : ∃ x, (Term.base k R).route.loopCoeff (cutD c) x ≠ 0 := by
    by_contra hn
    push_neg at hn
    have h := H.inv hL 0 0
    have h0 : ∀ x, R.loopCoeff (rowsD c 0) x = 0 := hn
    simp [h0] at h
  obtain ⟨j, hsl, hj⟩ := exists_solveLoops_single (Term.base k R) hcr heik hex
  have hs : R.loopCoeff (cutD c) j = 1 ∨ R.loopCoeff (cutD c) j = -1 :=
    (H.first_unit hL (tabD_minors c) j).resolve_left hj
  have hoff : (wilD f anti (c.getD true) (c.getD false)).g.vtx (cutD c) ∉ ({0} : Finset (Fin 5)) ∧
      (wilD f anti (c.getD true) (c.getD false)).g.vtx ((wilD f anti (c.getD true) (c.getD false)).g.pair (cutD c)) ∉
        ({0} : Finset (Fin 5)) := by
    rcases c with _ | _ | _ <;> constructor <;> simp [cutD]
  have hmom := fun (k' : Kin nf) L => (projTerm_momenta (Γ := wilD f anti (c.getD true) (c.getD false))
    (.quark (0 : Fin 14) (1 : Fin 14)) ({0} : Finset (Fin 5)) k' R hin (cutD c) L).1
  have hF : ∀ L, (wilTerm f anti c k R).factorTerm.propMom (cutD c) L =
      lineMomentum R (factorKin k).q (cutD c) (fun x => ⟨(L x).plus, 0, 0⟩) := by
    intro L
    refine (hmom { k with leadingPower := k.leadingPower || true } L).trans ?_
    rw [ite_eq_left hoff]
    have : ({ k with leadingPower := k.leadingPower || true } : Kin nf).q = (factorKin k).q := by
      cases h : k.leadingPower <;> simp [factorKin, Kin.q, h]
    rw [this]
    rfl
  have hα : plusCoeff (wilTerm f anti c k R) j (cutD c) = R.loopCoeff (cutD c) j := by
    have hP : ∀ L, (wilTerm f anti c k R).propMom (cutD c) L = lineMomentum R k.q (cutD c) (projLoops L) := by
      intro L
      refine (hmom k L).trans ?_
      rw [ite_eq_left hoff]
    unfold plusCoeff
    simp only [hP, lineMomentum, lcAdd, zlin, projLoops, apply_ite LC.plus, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add]
    ring
  refine ⟨j, hs, termEvalDAt_cut_free (wilTerm f anti c k R) hcr hsl ?_
    (fun x => tgtLoop_of_spans _ (targetSpans_wilD f anti c R) x) hs
    ((qCoeff_wilD f anti c R hq (cutD c)).trans (by rcases c with _ | _ | _ <;> rfl)) hqm (by simp [Kin.q, photonMom]) hF hα⟩
  change targetLoop (Term.base k R) = some j
  unfold targetLoop
  rw [ite_eq_left (by rw [hcr]; rfl), hsl]
  rfl

/-- **[P4.h12.b.v.d3]** Arguments of the two poles [P4.h12.b.d5] from the plus momenta of the gluons. -/
noncomputable def polesAt (c : Option Bool) (η a b : ℝ) : ℂ :=
  twoPoles c η (if c = none then a else a + b) (if c = some true then b else a) (if c = none then b else a + b)

/-- **[P4.h12.b.v10]** The poles in the pole variables. -/
theorem polesAt_eq (c : Option Bool) (η : ℝ) (z : ℝ × ℝ) :
    polesAt c η z.1 z.2 = wardKernel (c.getD true) η (poleVars c z).1 * wardKernel (c.getD false) η (poleVars c z).2 := by
  rcases c with _ | _ | _
  · simp [polesAt, twoPoles, poleVars]
  · simp [polesAt, twoPoles, poleVars, mul_comm]
  · simp [polesAt, twoPoles, poleVars]

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.v11]** Pre-integrand of [P4.h12.b.v.d2] at total momentum `K` with `K⁺ = −q̂⁺` and gluon momenta `g₁`, `g₂` off
`gᵢ⁺ = 0`. -/
theorem preIntegrandD_wilTerm (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf) (hk : k.pdf = none)
    (hqm : 0 < (factorKin k).q.minus) (hqT : (factorKin k).q.perp = 0)
    (R : MomentumRouting (wilD f anti (c.getD true) (c.getD false)))
    (hq : ∀ h, (wilD f anti (c.getD true) (c.getD false)).g.vtx h = (0 : Fin 5) → R.qCoeff h = 0)
    (L : FullLoop (wilD f anti (c.getD true) (c.getD false))) {K g₁ g₂ : LC} (hK : zlc R (rowsD c 0) L = K)
    (hg₁ : zlc R (rowsD c 1) L = g₁) (hg₂ : zlc R (rowsD c 2) L = g₂) (hKp : K.plus = -(factorKin k).q.plus) (h1 : g₁.plus ≠ 0)
    (h2 : g₂.plus ≠ 0) (η : ℝ) (d : ℂ) :
    preIntegrandD (wilTerm f anti c k R) ⟨0, L, 0, true⟩ η d =
      (1 / (4 * Real.pi : ℂ) * Matrix.trace (wardBorn (factorKin k) f d * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) *
        (twoConst * (polesAt c (η / (2 * (factorKin k).q.minus)) g₁.plus g₂.plus * twoSum k.T f anti c K g₁ g₂)) := by
  have hm := wilTerm_momenta f anti c k R L
  have hQ := qCoeff_wilD f anti c R hq
  have hX : (fun i => zlc R (rowsD c i) L) = ![K, g₁, g₂] := by
    funext i; fin_cases i
    · exact hK
    · exact hg₁
    · exact hg₂
  have hXp : (fun i => (⟨(zlc R (rowsD c i) L).plus, 0, 0⟩ : LC)) = ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] := by
    funext i; fin_cases i
    · exact congrArg (fun z : LC => (⟨z.plus, 0, 0⟩ : LC)) hK
    · exact congrArg (fun z : LC => (⟨z.plus, 0, 0⟩ : LC)) hg₁
    · exact congrArg (fun z : LC => (⟨z.plus, 0, 0⟩ : LC)) hg₂
  have hopen := openChain_wilD f anti c k hk R
  have hch : pairChain (wilTerm f anti c k R) = some (wilChain anti) := by
    refine (pairChain_of_single rfl ((openChain_congr _ (Term.base k R) rfl rfl).trans hopen)).trans ?_
    cases anti <;> rfl
  -- values of a table entry
  have ev : ∀ (a : Fin 3 → ℤ) (b : ℤ) (X Y Z q v : LC), a 0 * X.plus + a 1 * Y.plus + a 2 * Z.plus + b * q.plus = v.plus →
      a 0 * X.minus + a 1 * Y.minus + a 2 * Z.minus + b * q.minus = v.minus →
      (a 0 : ℝ) • X.perp + (a 1 : ℝ) • Y.perp + (a 2 : ℝ) • Z.perp + (b : ℝ) • q.perp = v.perp → lc3 a b ![X, Y, Z] q = v := by
    intro a b X Y Z q v e1 e2 e3
    exact lc_ext' e1 e2 e3
  set qh := (factorKin k).q with hqh
  have full : ∀ e : Fin 14, (wilD f anti (c.getD true) (c.getD false)).g.vtx e = (0 : Fin 5) →
      (wilTerm f anti c k R).vertexMom e L = lc3 (tabD c e) 0 ![K, g₁, g₂] k.q := fun e he => by
    rw [(hm e).1 he, hq e he, hX]
  have coll : ∀ (e : Fin 14) (b : ℤ), R.qCoeff e = b → (wilD f anti (c.getD true) (c.getD false)).g.vtx e ≠ (0 : Fin 5) →
      (wilD f anti (c.getD true) (c.getD false)).g.vtx ((wilD f anti (c.getD true) (c.getD false)).g.pair e) ≠ (0 : Fin 5) →
      (wilTerm f anti c k R).factorTerm.propMom e L =
        lc3 (tabD c e) b ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh := fun e b hb h h' => by
    rw [(hm e).2.2 h h', hb, hXp]
  have collV : ∀ (e : Fin 14) (b : ℤ), R.qCoeff e = b → (wilD f anti (c.getD true) (c.getD false)).g.vtx e ≠ (0 : Fin 5) →
      (wilTerm f anti c k R).factorTerm.vertexMom e L =
        lc3 (tabD c e) b ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh := fun e b hb h => by
    rw [(hm e).2.1 h, hb, hXp]
  have c2 := coll (2 : Fin 14) 1 (hQ 2) (by simp) (by simp)
  have c7 := coll (7 : Fin 14) (-1) (hQ 7) (by simp) (by simp)
  have c6 := coll (6 : Fin 14) 1 (hQ 6) (by simp) (by simp)
  have c10 := coll (10 : Fin 14) (-1) (hQ 10) (by simp) (by simp)
  have c9 := coll (9 : Fin 14) 1 (hQ 9) (by simp) (by simp)
  have c5 := coll (5 : Fin 14) (-1) (hQ 5) (by simp) (by simp)
  have w8 := collV (8 : Fin 14) 0 (hQ 8) (by simp)
  have w11 := collV (11 : Fin 14) 0 (hQ 11) (by simp)
  have u0 := full (0 : Fin 14) rfl
  have u1 := full (1 : Fin 14) rfl
  have u12 := full (12 : Fin 14) rfl
  have u13 := full (13 : Fin 14) rfl
  have hA8 : (8 : Fin 14) ∈ hardAttach (wilD f anti (c.getD true) (c.getD false)) ({0} : Finset (Fin 5)) := by simp [hardAttach]
  have hA11 : (11 : Fin 14) ∈ hardAttach (wilD f anti (c.getD true) (c.getD false)) ({0} : Finset (Fin 5)) := by simp [hardAttach]
  have G8 : (wilTerm f anti c k R).factorTerm.gnum (8 : Fin 14) = .kGluon := by
    change (if _ then _ else _) = _
    exact ite_eq_left ⟨hA8, by cases anti <;> rfl, Finset.notMem_empty _⟩
  have G11 : (wilTerm f anti c k R).factorTerm.gnum (11 : Fin 14) = .kGluon := by
    change (if _ then _ else _) = _
    exact ite_eq_left ⟨hA11, by cases anti <;> rfl, Finset.notMem_empty _⟩
  -- the three placements
  have main : ∀ {r₁ r₂ p₁ p₂ p₃ : ℝ}, r₁ ≠ 0 → r₂ ≠ 0 →
      lc3 (tabD c 8) 0 ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨r₁, 0, 0⟩ →
      lc3 (tabD c 11) 0 ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨r₂, 0, 0⟩ →
      lc3 (tabD c 2) 1 ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨-p₁, qh.minus, 0⟩ →
      lc3 (tabD c 7) (-1) ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨p₁, -qh.minus, 0⟩ →
      lc3 (tabD c 6) 1 ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨-p₂, qh.minus, 0⟩ →
      lc3 (tabD c 10) (-1) ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨p₂, -qh.minus, 0⟩ →
      lc3 (tabD c 9) 1 ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨-p₃, qh.minus, 0⟩ →
      lc3 (tabD c 5) (-1) ![⟨K.plus, 0, 0⟩, ⟨g₁.plus, 0, 0⟩, ⟨g₂.plus, 0, 0⟩] qh = ⟨p₃, -qh.minus, 0⟩ →
      lc3 (tabD c 0) 0 ![K, g₁, g₂] k.q = (twoLegs c K g₁ g₂).1 →
      lcNeg (lc3 (tabD c 1) 0 ![K, g₁, g₂] k.q) = (twoLegs c K g₁ g₂).2 →
      (if c.getD true then lc3 (tabD c 12) 0 ![K, g₁, g₂] k.q else lcNeg (lc3 (tabD c 12) 0 ![K, g₁, g₂] k.q)) = g₁ →
      (if c.getD false then lc3 (tabD c 13) 0 ![K, g₁, g₂] k.q else lcNeg (lc3 (tabD c 13) 0 ![K, g₁, g₂] k.q)) = g₂ →
      twoPoles c (η / (2 * qh.minus)) p₁ p₂ p₃ = polesAt c (η / (2 * qh.minus)) g₁.plus g₂.plus →
      preIntegrandD (wilTerm f anti c k R) ⟨0, L, 0, true⟩ η d =
        (1 / (4 * Real.pi : ℂ) * Matrix.trace (wardBorn (factorKin k) f d * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) *
          (twoConst * (polesAt c (η / (2 * qh.minus)) g₁.plus g₂.plus * twoSum k.T f anti c K g₁ g₂)) := by
    intro r₁ r₂ p₁ p₂ p₃ hr₁ hr₂ e8 e11 e2 e7 e6 e10 e9 e5 e0 e1 e12 e13 hp
    rw [← hp]
    exact preIntegrandD_wilD f anti c (wilTerm f anti c k R) hk rfl rfl (fun _ => rfl) hch rfl (fun _ => rfl) G8 G11 L hqm hr₁ hr₂
      (w8.trans e8) (w11.trans e11) (c2.trans e2) (c7.trans e7) (c6.trans e6) (c10.trans e10) (c9.trans e9) (c5.trans e5)
      (u0.trans e0) ((congrArg lcNeg u1).trans e1) (by rw [u12]; exact e12) (by rw [u13]; exact e13) η d
  clear hm hQ hX hXp hopen hch full coll collV c2 c7 c6 c10 c9 c5 w8 w11 u0 u1 u12 u13 G8 G11 hA8 hA11
  obtain ⟨Kp, Km, KT⟩ := K
  obtain ⟨ap, am, aT⟩ := g₁
  obtain ⟨bp, bm, bT⟩ := g₂
  simp only at hKp h1 h2
  rcases c with _ | _ | _
  · refine main (r₁ := -ap) (r₂ := bp) (p₁ := ap) (p₂ := 0) (p₃ := bp) (neg_ne_zero.2 h1) h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | exact rfl
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; done)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; ring1)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; refine ⟨by ring1, by ring1, by module⟩)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; module)
  · refine main (r₁ := ap) (r₂ := bp) (p₁ := 0) (p₂ := ap) (p₃ := ap + bp) h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | exact rfl
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; done)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; ring1)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; refine ⟨by ring1, by ring1, by module⟩)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; module)
  · refine main (r₁ := -ap) (r₂ := -bp) (p₁ := ap + bp) (p₂ := bp) (p₃ := 0) (neg_ne_zero.2 h1) (neg_ne_zero.2 h2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | exact rfl
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; done)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; ring1)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; refine ⟨by ring1, by ring1, by module⟩)
      | (simp [lc3, tabD, legTab, twoLegs, lcSub, lcNeg, hKp, hqT]; module)

end OrderTwo

end DISFact
