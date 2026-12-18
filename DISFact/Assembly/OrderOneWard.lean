import DISFact.Assembly.PartnerIdentity
import DISFact.Assembly.PartnerIdentityMomenta
import DISFact.Ward.Eikonal

/-! # Colour, cuts and labellings for the order-one Ward comparison -/

namespace DISFact

open _root_.DISFact.GE Filter Topology

variable {nf : ℕ}

/-- **[P4.h8.d1]** The DIS representative with the longitudinal insertion between
the two currents. The emission vertex is on side `left` and the quark flow
is reversed for an antiquark target. -/
abbrev orderOneAdjacentGraph (f : Fin nf) (left anti : Bool) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := ![.target, .current f, .current f, .qqg f]
      pair := ![3, 6, 9, 0, 7, 8, 1, 4, 5, 2]
      pair_invol := by decide
      field := fun h =>
        let fields : Fin 10 → FieldKind nf :=
          ![.quark f, .antiquark f, .gluon, .antiquark f, .quark f, .antiquark f,
            .quark f, .antiquark f, .quark f, .gluon]
        if anti then (fields h).dual else fields h }
  side := ![true, true, false, left]

/-- **[P4.h8.d2]** The associated PDF representative with a single Wilson emission.
The uncut eikonal segment connects the operator and emission on the same
side of the cut. -/
abbrev orderOneWilsonGraph (f : Fin nf) (left anti : Bool) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := let a := if anti then Parton.antiquark f else Parton.quark f
        ![.target, .pdfOp a, .pdfOp a, .eikonalG]
      pair := ![3, 5, 9, 0, 7, 1, 8, 4, 6, 2]
      pair_invol := by decide
      field := fun h =>
        let fields : Fin 10 → FieldKind nf :=
          ![.quark f, .antiquark f, .gluon, .antiquark f, .eikonal, .quark f,
            .eikonal, .eikonal, .eikonal, .gluon]
        if anti then (fields h).dual else fields h }
  side := ![true, true, false, left]

/-- **[P4.h8.h4]** Each cut-adjacent DIS representative has the full labelling
orbit, for either cut placement and either fermion orientation. -/
theorem card_orderOneAdjacentLabellings (f : Fin nf) (left anti : Bool) :
    (CtGraphs.labellings (orderOneAdjacentGraph f left anti)).card =
      Nat.factorial 4 * Nat.factorial 10 := by
  apply CtGraphs.card_labellings_of_rigid_incidence
  · intro v w
    fin_cases v <;> fin_cases w <;> simp [orderOneAdjacentGraph]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [orderOneAdjacentGraph]

/-- **[P4.h8.h5]** The distinct partner vertices distinguish the two Wilson slots
at the emission. Each one-emission PDF representative has the full labelling orbit. -/
theorem card_orderOneWilsonLabellings (f : Fin nf) (left anti : Bool) :
    (CtGraphs.labellings (orderOneWilsonGraph f left anti)).card =
      Nat.factorial 4 * Nat.factorial 10 := by
  apply CtGraphs.card_labellings_of_rigid_incidence
  · intro v w
    cases anti <;> fin_cases v <;> fin_cases w <;> simp [orderOneWilsonGraph]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [orderOneWilsonGraph]

/-- **[P4.h8.h6]** A valid region of a cut-adjacent graph consists of the target alone.
Adding the emission would give a cut quark attachment. -/
theorem orderOneAdjacent_region_eq_target (f : Fin nf) (left anti : Bool)
    (R : Region (orderOneAdjacentGraph f left anti)) : R.A = {0} := by
  let Γ := orderOneAdjacentGraph f left anti
  have h0 : (0 : Fin Γ.g.nV) ∈ R.A := R.2.target_mem 0 rfl
  have h1 : (1 : Fin Γ.g.nV) ∉ R.A := R.2.current_not_mem 1 f rfl
  have h2 : (2 : Fin Γ.g.nV) ∉ R.A := R.2.current_not_mem 2 f rfl
  have h3 : (3 : Fin Γ.g.nV) ∉ R.A := by
    intro hv
    cases left
    · have hatt : (7 : Fin Γ.g.nH) ∈ Γ.attachments R.A true := by
        simp [CutGraph.attachments, Γ, orderOneAdjacentGraph, hv, h1]
      have hq : CutGraph.isQuarkLike (Γ.g.field (7 : Fin Γ.g.nH)) := by
        cases anti <;> trivial
      apply R.2.attach_not_cut true 7 hatt hq
      simp [CutGraph.IsCut, Γ, orderOneAdjacentGraph]
    · have hatt : (8 : Fin Γ.g.nH) ∈ Γ.attachments R.A false := by
        simp [CutGraph.attachments, Γ, orderOneAdjacentGraph, hv, h2]
      have hq : CutGraph.isQuarkLike (Γ.g.field (8 : Fin Γ.g.nH)) := by
        cases anti <;> trivial
      apply R.2.attach_not_cut false 8 hatt hq
      simp [CutGraph.IsCut, Γ, orderOneAdjacentGraph]
  ext v
  fin_cases v <;> simp [h0, h1, h2, h3]

/-- **[P4.h8.h7]** One ordinary quark cut on the DIS side. The Wilson side
has only its Fourier cut, which is excluded from the ordinary cut list. -/
theorem orderOneWard_cutReps (f : Fin nf) (left anti : Bool) :
    cutReps (Γ := orderOneAdjacentGraph f left anti) = [if left then 8 else 4] ∧
      cutReps (Γ := orderOneWilsonGraph f left anti) = [] := by
  cases left <;> cases anti <;> exact ⟨rfl, rfl⟩

/-- **[P4.h8.h8]** The two Wilson slots are ordered by quark flow. Here the
colour on slot 7 is the left colour and that on slot 8 is the right colour. -/
theorem orderOneWard_wilsonSlots (f : Fin nf) (left anti : Bool) :
    eikonalColorSlots (Γ := orderOneWilsonGraph f left anti) 7 8 =
      (if anti then (7, 8) else (8, 7)) := by
  cases left <;> cases anti <;> rfl

set_option maxHeartbeats 800000 in
/-- **[P4.h8.h9]** At a Wilson emission the generator agrees with the
cut-adjacent fermion-flow order, with Q7's charge-conjugation sign. -/
theorem orderOneWard_wilsonColor (f : Fin nf) (left anti : Bool)
    (σ : Assign (orderOneWilsonGraph f left anti)) :
    eikonalVertexColor σ 7 8 9 =
      let a := adjOf ((orderOneWilsonGraph f left anti).g.field 9) (σ 9).2
      let cL := col3 ((orderOneWilsonGraph f left anti).g.field 7) (σ 7).2
      let cR := col3 ((orderOneWilsonGraph f left anti).g.field 8) (σ 8).2
      if anti then -Model.SM.eikonalColor a cL cR else Model.SM.eikonalColor a cR cL := by
  cases left <;> cases anti <;>
    simp only [eikonalVertexColor, Bool.false_eq_true, ite_false,
      ite_true] <;>
    first
    | change 1 * _ = _
      exact one_mul _
    | change (-1 : ℂ) * _ = _
      exact neg_one_mul _

set_option maxHeartbeats 800000 in
/-- **[P4.h8.h10]** On an assignment transporting each of the target colours
through the adjacent DIS graph, the two currents and the line deltas give
one. The remaining generator is read in quark-flow order. -/
theorem orderOneWard_adjacentColor (f : Fin nf) (left anti : Bool)
    (t : Term (orderOneAdjacentGraph f left anti)) (σ : Assign (orderOneAdjacentGraph f left anti))
    (cL cR : Fin 3) (a : Model.SM.Adj)
    (hL : ∀ h ∈ ({0, 3, 4, 7} : Finset (Fin 10)),
      col3 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).2 = cL)
    (hR : ∀ h ∈ ({1, 5, 6, 8} : Finset (Fin 10)),
      col3 ((orderOneAdjacentGraph f left anti).g.field h) (σ h).2 = cR)
    (h2 : adjOf ((orderOneAdjacentGraph f left anti).g.field 2) (σ 2).2 = a)
    (h9 : adjOf ((orderOneAdjacentGraph f left anti).g.field 9) (σ 9).2 = a) :
    colorFactorD t σ =
      if anti then Model.SM.eikonalColor a cL cR else Model.SM.eikonalColor a cR cL := by
  let G := orderOneAdjacentGraph f left anti
  have hrep : (Finset.univ.filter fun h : Fin 10 => h < G.g.pair h) = {0, 1, 2, 4, 5} := by
    change (Finset.univ.filter fun h : Fin 10 =>
      h < (![3, 6, 9, 0, 7, 8, 1, 4, 5, 2] : Fin 10 → Fin 10) h) = {0, 1, 2, 4, 5}
    decide
  have h0 := hL 0 (by decide)
  have h3 := hL 3 (by decide)
  have h4 := hL 4 (by decide)
  have h7 := hL 7 (by decide)
  have h1 := hR 1 (by decide)
  have h5 := hR 5 (by decide)
  have h6 := hR 6 (by decide)
  have h8 := hR 8 (by decide)
  unfold colorFactorD
  rw [hrep]
  cases anti <;>
    simp (config := {decide := true}) [Fin.prod_univ_succ, Fin.prod_univ_zero,
      Finset.prod_insert, Finset.prod_singleton, orderOneAdjacentGraph, FieldKind.dual,
      isPdfOp, findField, hList, List.finRange_succ, slotHE, slotField, Model.SM.slotKinds,
      Model.SM.lineRule, Model.SM.V_74_color, Model.SM.eikonalColor, Matrix.one_apply]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- **[P4.h8.h11]** With a single cut, the cut determinant cancels the exact
coefficient in the hard-map weight. The remaining factors are the hard
mass-shell Jacobian and the derivative of the exact cut solve. The formula
holds for any number of loops. -/
theorem cutWeight_orderOneWard {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.nH)
    (j : Fin Γ.g.loops) (i : Fin (cutReps (Γ := Γ)).length)
    (hc : cutReps (Γ := Γ) = [c]) (hs : solveLoops t = [j])
    (ha : t.route.loopCoeff c j ≠ 0) (hj : t.hardPlus = some j)
    (hi : hardCut t j = some i) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ)
    (b : ℝ) (hb : 0 < b)
    (hminus : (t.factorTerm.propMom c
      (Function.update (assembleD t 0 0 ℓ m) j ⟨0, (assembleD t 0 0 ℓ m j).minus,
        (assembleD t 0 0 ℓ m j).perp⟩)).minus = b) :
    cutJac t ℓ * (hardMap t 0 0 ℓ m).2 =
      Real.pi * |cutTarget t 0 0 (assembleD t 0 0 ℓ m) c /
        (lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ m)).plus| /
        (|plusCoeff t j c| * b) := by
  letI : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := i
      uniq := fun k => Fin.ext ((cutIdx_val_eq_zero c hc k).trans
        (cutIdx_val_eq_zero c hc i).symm) }
  let a : ℝ := t.route.loopCoeff c j
  have hane : a ≠ 0 := by
    dsimp only [a]
    exact_mod_cast ha
  have hmat (k l : Fin (cutReps (Γ := Γ)).length) : cutMat t k l = a := by
    simp only [cutMat, hs, cutIdx_val_eq_zero c hc l, cutReps_get_of_oneCut c hc k]
    rfl
  have hcut : hardCutOf t = some i := by simp [hardCutOf, hj, hi]
  have hJac : cutJac t ℓ = |a|⁻¹ := by
    rw [cutJac, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ i]
    simp [hcut]
  have hidx : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hidx' : (⟨(solveLoops t).idxOf j, hidx⟩ : Fin (cutReps (Γ := Γ)).length) = i :=
    Subsingleton.elim _ _
  have hcl : cutLoop t j = true := by simp [cutLoop, hs]
  have hSlope : cutSlope t 0 0 (assembleD t 0 0 ℓ m) j i =
      -(cutTarget t 0 0 (assembleD t 0 0 ℓ m) c /
        (lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ m)).plus) := by
    unfold cutSlope
    rw [inv_mulVec_of_subsingleton _ _ (by rw [hmat]; exact hane), hmat,
      cutReps_get_of_oneCut c hc i]
    change (_ * -a) / a = _
    rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hane]
  rw [hJac]
  simp only [hardMap, hj, hi, cutReps_get_of_oneCut c hc i, hminus, hcl, ite_true,
    hidx, dite_eq_left, hidx', hSlope, abs_neg, hb, mul_one, abs_of_pos hb]
  change |a|⁻¹ * (|a| * Real.pi * _ / _) = _
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hane),
    one_mul]

/-- **[P4.h8.h12]** The ordinary cut weight is one when the graph has only its
Wilson Fourier constraint. -/
theorem cutJac_orderOneWilson {Γ : CutGraph nf} (t : Term Γ) (ℓ : LoopMomenta Γ)
    (hc : cutReps (Γ := Γ) = []) : cutJac t ℓ = 1 := by
  have : IsEmpty (Fin (cutReps (Γ := Γ)).length) :=
    ⟨fun j => by simpa [hc] using j.isLt⟩
  simp [cutJac, Matrix.det_isEmpty]

/-- **[P4.h8.h13]** Reversing the matrix product in the one-gluon Ward identity
gives the same on-shell numerator factor in the opposite fermion orientation. -/
theorem DiracTraceRules.ward_one_gluon_onShell_reverse
    {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
    (D : DiracTraceRules d V A) (p k : V) (hp : D.g p p = 0) :
    D.γ p * D.γ k * D.γ (p + k) = D.g (p + k) (p + k) • D.γ p := by
  rw [D.slash_eq_sub p k, mul_sub, sub_mul, mul_assoc (D.γ p) (D.γ (p + k)),
    D.slash_mul_self, D.slash_mul_self, hp, map_zero, zero_mul, sub_zero]
  rw [← Algebra.commutes, ← Algebra.smul_def]

/-- **[P4.h8.h14]** Factoring `λ = 2p⁻` from each adjacent propagator gives the
Wilson denominator at `η / λ`. The numerator includes the on-shell Ward
contraction and the two vertex/propagator phases. -/
theorem orderOneWard_prescription (G g scale η : ℂ) (hscale : scale ≠ 0) :
    -(G * scale) / (-(scale * g) + η * Complex.I) = G / (g - η / scale * Complex.I) ∧
      -(G * scale) / (scale * g - η * Complex.I) = -G / (g - η / scale * Complex.I) := by
  have h : scale * (g - η / scale * Complex.I) = scale * g - η * Complex.I := by
    rw [mul_sub, ← mul_assoc, mul_comm scale (η / scale), div_mul_cancel₀ _ hscale]
  constructor
  · rw [show -(scale * g) + η * Complex.I = - (scale * (g - η / scale * Complex.I)) by rw [h]; ring,
      neg_div_neg_eq, mul_comm G scale, mul_div_mul_left _ _ hscale]
  · rw [← h, mul_comm G scale, ← mul_neg, mul_div_mul_left _ _ hscale]

/-- **[P4.h8.h15]** Positive rescaling of the imaginary regulator preserves the
right-hand limit used by both graph evaluators. -/
theorem limUnder_orderOneWard_rescale (F : ℝ → ℂ) {c : ℝ} (hc : 0 < c) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η => F (η / c)) = limUnder (𝓝[>] (0 : ℝ)) F := by
  have hpos : 0 < c⁻¹ := inv_pos.mpr hc
  have hm : map (c⁻¹ * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
    calc
      map (c⁻¹ * ·) (𝓝[>] (0 : ℝ)) =
          map (c⁻¹ * ·) (comap (c⁻¹ * ·) (𝓝[>] (0 : ℝ))) :=
        congrArg _ (comap_mulLeft_nhdsGT_zero hpos).symm
      _ = 𝓝[>] (0 : ℝ) :=
        map_comap_of_surjective (Homeomorph.mulLeft₀ c⁻¹ hpos.ne').surjective _
  simp only [div_eq_inv_mul, limUnder]
  change lim (map (F ∘ (c⁻¹ * ·)) (𝓝[>] (0 : ℝ))) = _
  rw [← map_map, hm]

end DISFact
