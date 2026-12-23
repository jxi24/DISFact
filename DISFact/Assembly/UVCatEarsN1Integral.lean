import DISFact.Assembly.UVCatEarsN1Tree

/-!
# [R.15a.3.E.h2n14] N1f: the integral of the Born value of the N1 graphs over the outer point

On every labelling and for every routing with a loop `u` off the target, `∫_b shellBorn` is a constant times
`C_F ·` tree cut 1 ([R.15a.3.E.h2n13h], [R.15a.3.E.h2n13e]); with [R.15a.3.E.h2y38h], [R.15a.3.E.h2k3] this is the
dim-reg UV value of the loop `u` near `ε = 0`. No choice of routing [GE.7a'] enters.
-/

namespace DISFact.GE

open Chain MeasureTheory Filter Topology

variable {nf : ℕ} {Γ : CutGraph nf}

local notation "γ" => DiracModel4.γ

/-- **[R.15a.3.E.h2n14a]** Reindexing a finite product of lines along `e : ι' ≃ ι` under the integral. -/
theorem integral_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) {M : Type*} [MeasureSpace M]
    [SigmaFinite (volume : Measure M)] (G : (ι' → M) → ℂ) :
    ∫ x : ι → M, G (fun i => x (e i)) = ∫ y : ι' → M, G y := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι => M) e).symm.integral_comp' G
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg G ?_)
  funext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

/-- **[R.15a.3.E.h2n14b]** `loopK` is linear in the constant. -/
theorem loopK_eq_mul (k : Kin nf) (R : MomentumRouting Γ) (K : ℂ) (h0' b' : Fin Γ.g.nH)
    (i : Assign Γ × Option (Fin 4)) : loopK k R K h0' b' i = K * loopK k R 1 h0' b' i := by
  simp only [loopK]; ring

/-- **[R.15a.3.E.h2n14c] `∫_b shellBorn`, abstract in the graph:** if the summed Born integrand is `C · F` with `F` a
function of the loops `≠ u`, indexed through `ι`, then `∫_b shellBorn` is `(2π)^{-4L} C` times the double integral
of `F` over `(ℓ⁻, ℓ_T)` and `ℓ⁺`. -/
theorem integral_shellBorn {k : Kin nf} {R : MomentumRouting Γ} {hc : ∀ j, cutLoop (Term.base k R) j = false}
    {u p q : Fin Γ.g.loops} {vT : Fin Γ.g.nV} {e0 e1 e2 e3 : Fin Γ.g.nH} {s s' : ℤ}
    (T : TwoLegs k R vT u p q e0 e1 e2 e3 s s') (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0)
    (htot : -k.q.plus ≠ k.T.Pplus) {K C : ℂ} {h0 c h0' b' : Fin Γ.g.nH} {n : ℕ} (ι : Fin n ≃ {j // j ≠ u})
    (F : (Fin n → LC) → ℂ)
    (hF : ∀ L : FullLoop Γ, ∑ i ∈ mcdIdx Γ,
        γ (chainPhotonVec k i.2) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 *
          (loopK k R K h0' b' i * targetFactor (Term.base k R) i.1 L vT) = C * F fun i => L (ι i).1) :
    ∫ b, shellBorn k R hc u vT K h0 c h0' b' b = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (C *
      ∫ ℓ : Fin n → LF.Momentum, ∫ m : Fin n → ℝ, F fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩) := by
  let e : Fin n ≃ {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} := ι.trans
    { toFun := fun j => ⟨⟨j.1, hc j.1⟩, fun h => j.2 (congrArg Subtype.val h)⟩
      invFun := fun j => ⟨j.1.1, fun h => j.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hb : ∀ᵐ b : {j // j ≠ u} → LF.Momentum, shellBorn k R hc u vT K h0 c h0' b' b =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (C *
        ∫ m : Fin n → ℝ, F fun j => ⟨m j, (b (ι j)).1, (b (ι j)).2⟩) := by
    filter_upwards [T.ae_integrable hc hT hq htot] with b h1
    have h2 : ∀ i : Assign Γ × Option (Fin 4), Integrable fun a : {j : FreeLoop (Term.base k R) // j ≠ ⟨u, hc u⟩} → ℝ =>
        γ (chainPhotonVec k i.2) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 *
          blobWeight k R (withHard u b 0 0) u vT K h0' b' i (extPlus hc u a) :=
      fun i => ((h1 0 0 i.1).const_mul _).const_mul _
    rw [shellBorn]
    congr 1
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => h2 i, ← integral_reindex e]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    refine (hF _).trans (congrArg (fun L => C * F L) (funext fun j => ?_))
    have hj : (ι j).1 ≠ u := (ι j).2
    simp only [plusLoops, extPlus, dite_eq_right hj, Function.update_of_ne hj, withHard]
    rfl
  rw [integral_congr_ae hb, integral_const_mul, integral_const_mul]
  exact congrArg (fun z => ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (C * z))
    (integral_reindex ι fun ℓ : Fin n → LF.Momentum => ∫ m : Fin n → ℝ, F fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩)

/-- **[R.15a.3.E.h2n14c]** [R.15a.3.E.h2n14c] with the constant split as `K = m · P` and the pointwise identity in the
form of [R.15a.3.E.h2n13h] at `K = 1`; `P` may vanish. -/
theorem integral_shellBorn_of_split {k : Kin nf} {R : MomentumRouting Γ}
    {hc : ∀ j, cutLoop (Term.base k R) j = false}
    {u p q : Fin Γ.g.loops} {vT : Fin Γ.g.nV} {e0 e1 e2 e3 : Fin Γ.g.nH} {s s' : ℤ}
    (T : TwoLegs k R vT u p q e0 e1 e2 e3 s s') (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0)
    (htot : -k.q.plus ≠ k.T.Pplus) {K P m w : ℂ} {h0 c h0' b' : Fin Γ.g.nH} {n : ℕ} (ι : Fin n ≃ {j // j ≠ u})
    (F : (Fin n → LC) → ℂ) (hK : K = m * P)
    (hF : ∀ L : FullLoop Γ, P * ∑ i ∈ mcdIdx Γ,
        γ (chainPhotonVec k i.2) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 *
          (loopK k R 1 h0' b' i * targetFactor (Term.base k R) i.1 L vT) = 1 * w * F fun i => L (ι i).1) :
    ∫ b, shellBorn k R hc u vT K h0 c h0' b' b = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (m * w *
      ∫ ℓ : Fin n → LF.Momentum, ∫ m : Fin n → ℝ, F fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩) := by
  refine integral_shellBorn T hT hq htot ι F fun L => ?_
  have e : ∑ i ∈ mcdIdx Γ, γ (chainPhotonVec k i.2) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 *
      (loopK k R K h0' b' i * targetFactor (Term.base k R) i.1 L vT) =
      K * ∑ i ∈ mcdIdx Γ, γ (chainPhotonVec k i.2) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 *
        (loopK k R 1 h0' b' i * targetFactor (Term.base k R) i.1 L vT) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [loopK_eq_mul k R K]
    ring
  rw [e, hK, mul_assoc, hF L]
  ring

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE DISFact.CatEarsResidue MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n14d]** The value of an N1 loop without its pole factor, `π⁻¹ C_F · 3!8!/(5!14!) · cut₁(f, g)`:
`cut₁` is the integral of tree cut 1 [G.35] at the structure function `i`. -/
noncomputable def n1Residue (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * (FR.CF * ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) /
    ((Nat.factorial 5 * Nat.factorial 14 : ℕ) : ℂ)) *
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) i x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g

/-- **[R.15a.3.E.h2n14d]** The tree cut has two loops. -/
theorem loops_catEarsFGCut1 (f g : Fin nf) : (catEarsFGCut1 f g).g.loops = 2 := by simp [FGraph.loops]

/-- **[R.15a.3.E.h2n14d]** N1, vertex `L`, has three loops. -/
theorem loops_n1L (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) :
    ((catEarsVertexLeftFG f g).relabel σV σH).g.loops = 3 := by
  change (catEarsVertexLeftFG f g).g.loops = 3
  simp [FGraph.loops]

/-- **[R.15a.3.E.h2n14d]** N1, vertex `R`, has three loops. -/
theorem loops_n1R (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) :
    ((catEarsVertexRightFG f g).relabel σV σH).g.loops = 3 := by
  change (catEarsVertexRightFG f g).g.loops = 3
  simp [FGraph.loops]

/-- **[R.15a.3.E.h2n14d]** The constants of [R.15a.3.E.h2n13i], [R.15a.3.E.h2n13e] combined. -/
theorem born_const {a b : ℕ} (ha : a = 3) (hb : b = 2) (w c : ℂ) :
    Real.pi * Complex.I * (((2 * Real.pi : ℂ) ^ (4 * a))⁻¹ * (-(16 * (Real.pi : ℂ) ^ 2 * Complex.I) * w *
      ((2 * Real.pi : ℂ) ^ (4 * b) * c))) = (Real.pi : ℂ)⁻¹ * w * c := by
  subst ha hb
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp
  linear_combination (-(4096 : ℂ) * (Real.pi : ℂ) ^ 12) * w * c * hI

/-- **[R.15a.3.E.h2n14e] N1f for N1, vertex `L`:** on every labelling and for every routing with a loop `u` off the
target, `iπ ∫_b shellBorn = π⁻¹ C_F · 3!8!/(5!14!) · cut₁(f, g)`, for `F₁` and `F₂`. -/
theorem n1L_integral_shellBorn (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH))
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base (disKin th ct T i x Q μr) R) j = false)
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    Real.pi * Complex.I * ∫ b, shellBorn (disKin th ct T i x Q μr) R hc u (σV 0)
        (n1LConst f g σV σH (disKin th ct T i x Q μr)) (σH 0) (σH 11) (σH 2) (σH 6) b =
      n1Residue th ct T f g i x Q μr := by
  obtain ⟨p, q, s, s', W⟩ := n1L_twoLegs f g σV σH (disKin th ct T i x Q μr) R u hu
  obtain ⟨hq, htot⟩ := kin_q_plus_ne (disKin th ct T i x Q μr) hx0 hx1
  have hcard : Fintype.card (Fin (catEarsFGCut1 f g).g.loops) = Fintype.card {j // j ≠ u} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin,
      loops_n1L, loops_catEarsFGCut1]
  let ι : Fin (catEarsFGCut1 f g).g.loops ≃ {j // j ≠ u} := Fintype.equivOfCardEq hcard
  have z : ∀ h : Fin 14, (catEarsVertexLeftFG f g).g.kind ((catEarsVertexLeftFG f g).g.vtx h) = .target →
      R.loopCoeff (σH h) u = 0 := fun h hh => hu _ (by simpa [CutGraph.relabel] using hh)
  obtain ⟨R', hR'⟩ := n1L_exists_treeRouting f g R.unrelabel u (z 0 rfl) (z 2 rfl) ι
  rw [integral_shellBorn_of_split W hT hq htot ι
    (fun L => preIntegrandD (Term.base (disKin th ct T i x Q μr) R') ⟨0, L, 0, true⟩ 0 4)
    (n1LConst_eq f g σV σH (disKin th ct T i x Q μr))
    (fun L => n1L_born_eq_tree f g σV σH (disKin th ct T i x Q μr) rfl R R' L (fun j => L (ι j).1)
      (propMom_contract _ R R' (σH 0) 0 ι (hR' 0).1 (hR' 0).2 (z 0 rfl) L)
      (propMom_contract _ R R' (σH 1) 1 ι (hR' 1).1 (hR' 1).2 (z 1 rfl) L)
      (propMom_contract _ R R' (σH 2) 2 ι (hR' 2).1 (hR' 2).2 (z 2 rfl) L)
      (propMom_contract _ R R' (σH 3) 3 ι (hR' 3).1 (hR' 3).2 (z 3 rfl) L) 1)]
  have h2 : ∫ ℓ : Fin (catEarsFGCut1 f g).g.loops → LF.Momentum, ∫ m : Fin (catEarsFGCut1 f g).g.loops → ℝ,
      preIntegrandD (Term.base (disKin th ct T i x Q μr) R')
        ⟨0, fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩, 0, true⟩ 0 4 = _ :=
    integral_preIntegrandD_tree th ct T hT f g i hx0 hx1 Q μr R'
  rw [h2]
  exact born_const (loops_n1L f g σV σH) (loops_catEarsFGCut1 f g) _ _

/-- **[R.15a.3.E.h2n14f] The dim-reg UV value of the loop `u`** of N1, vertex `L`, on every labelling and for every
routing with `u` off the target: near `ε = 0`, `μ^{2ε}` times [R.15a.d1a] is `P̃(ε)/ε · π⁻¹ C_F · 3!8!/(5!14!) · cut₁`
([R.15a.3.E.h2y38h], [R.15a.3.E.h2k3], [R.15a.3.E.h2n14e]). -/
theorem n1L_uvSubValueD_eventually {th : QCDTheory} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH))
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), FR.couplingSqFactor μr ε *
        uvSubValueD radialDimReg (Term.base (disKin th ct T i x Q μr) R) u ε =
      poleFactor ε / ε * n1Residue th ct T f g i x Q μr := by
  have hc := cutLoop_eq_false_of_noCut (Term.base (disKin th ct T i x Q μr) R) (n1L_cutReps_relabel f g σV σH)
  have h := uvSubValueD_coupling_eventually_eq (Term.base (disKin th ct T i x Q μr) R) u hμ _ _
    (n1L_integral_uvLogCoeff f g σV σH (disKin th ct T i x Q μr) rfl hξ hT hx0 hx1 hQ R hc u hu)
  rw [pinMeasure_of_none _ fun j => pinPlus_dis _ rfl _,
    n1L_integral_shellBorn th ct T hT f g i hx0 hx1 Q μr σV σH R hc u hu] at h
  exact h

/-- **[R.15a.3.E.h2n14e] N1f for N1, vertex `R`:** on every labelling and for every routing with a loop `u` off the
target, `iπ ∫_b shellBorn = π⁻¹ C_F · 3!8!/(5!14!) · cut₁(g, f)`, for `F₁` and `F₂`. -/
theorem n1R_integral_shellBorn (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH))
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (hc : ∀ j, cutLoop (Term.base (disKin th ct T i x Q μr) R) j = false)
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    Real.pi * Complex.I * ∫ b, shellBorn (disKin th ct T i x Q μr) R hc u (σV 0)
        (n1RConst f g σV σH (disKin th ct T i x Q μr)) (σH 2) (σH 11) (σH 0) (σH 4) b =
      n1Residue th ct T g f i x Q μr := by
  obtain ⟨p, q, s, s', W⟩ := n1R_twoLegs f g σV σH (disKin th ct T i x Q μr) R u hu
  obtain ⟨hq, htot⟩ := kin_q_plus_ne (disKin th ct T i x Q μr) hx0 hx1
  have hcard : Fintype.card (Fin (catEarsFGCut1 g f).g.loops) = Fintype.card {j // j ≠ u} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin,
      loops_n1R, loops_catEarsFGCut1]
  let ι : Fin (catEarsFGCut1 g f).g.loops ≃ {j // j ≠ u} := Fintype.equivOfCardEq hcard
  have z : ∀ h : Fin 14, (catEarsVertexRightFG f g).g.kind ((catEarsVertexRightFG f g).g.vtx h) = .target →
      R.loopCoeff (σH h) u = 0 := fun h hh => hu _ (by simpa [CutGraph.relabel] using hh)
  obtain ⟨R', hR'⟩ := n1R_exists_treeRouting f g R.unrelabel u (z 0 rfl) (z 2 rfl) ι
  rw [integral_shellBorn_of_split W hT hq htot ι
    (fun L => preIntegrandD (Term.base (disKin th ct T i x Q μr) R') ⟨0, L, 0, true⟩ 0 4)
    (n1RConst_eq f g σV σH (disKin th ct T i x Q μr))
    (fun L => n1R_born_eq_tree f g σV σH (disKin th ct T i x Q μr) rfl R R' L (fun j => L (ι j).1)
      (propMom_contract _ R R' (σH 0) 0 ι (hR' 0).1 (hR' 0).2 (z 0 rfl) L)
      (propMom_contract _ R R' (σH 1) 1 ι (hR' 1).1 (hR' 1).2 (z 1 rfl) L)
      (propMom_contract _ R R' (σH 2) 2 ι (hR' 2).1 (hR' 2).2 (z 2 rfl) L)
      (propMom_contract _ R R' (σH 3) 3 ι (hR' 3).1 (hR' 3).2 (z 3 rfl) L) 1)]
  have h2 : ∫ ℓ : Fin (catEarsFGCut1 g f).g.loops → LF.Momentum, ∫ m : Fin (catEarsFGCut1 g f).g.loops → ℝ,
      preIntegrandD (Term.base (disKin th ct T i x Q μr) R')
        ⟨0, fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩, 0, true⟩ 0 4 = _ :=
    integral_preIntegrandD_tree th ct T hT g f i hx0 hx1 Q μr R'
  rw [h2]
  exact born_const (loops_n1R f g σV σH) (loops_catEarsFGCut1 g f) _ _

/-- **[R.15a.3.E.h2n14f] The dim-reg UV value of the loop `u`** of N1, vertex `R`, on every labelling and for every
routing with `u` off the target: near `ε = 0`, `μ^{2ε}` times [R.15a.d1a] is `P̃(ε)/ε · π⁻¹ C_F · 3!8!/(5!14!) · cut₁`
([R.15a.3.E.h2y38h], [R.15a.3.E.h2k3], [R.15a.3.E.h2n14e]). -/
theorem n1R_uvSubValueD_eventually {th : QCDTheory} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH))
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), FR.couplingSqFactor μr ε *
        uvSubValueD radialDimReg (Term.base (disKin th ct T i x Q μr) R) u ε =
      poleFactor ε / ε * n1Residue th ct T g f i x Q μr := by
  have hc := cutLoop_eq_false_of_noCut (Term.base (disKin th ct T i x Q μr) R) (n1R_cutReps_relabel f g σV σH)
  have h := uvSubValueD_coupling_eventually_eq (Term.base (disKin th ct T i x Q μr) R) u hμ _ _
    (n1R_integral_uvLogCoeff f g σV σH (disKin th ct T i x Q μr) rfl hξ hT hx0 hx1 hQ R hc u hu)
  rw [pinMeasure_of_none _ fun j => pinPlus_dis _ rfl _,
    n1R_integral_shellBorn th ct T hT f g i hx0 hx1 Q μr σV σH R hc u hu] at h
  exact h

/-- **[R.15a.3.E.h2n14g]** The value [R.15a.d1a] of a loop does not see the list of UV entries. -/
theorem uvSubValueD_withUvSub {th : QCDTheory} (D : DimReg) {Γ : CutGraph th.nf} (t : Term Γ) (l : List (UVSub Γ))
    (u : Fin Γ.g.loops) (ε : ℂ) : uvSubValueD D { t with uvSub := l } u ε = uvSubValueD D t u ε := by
  have hp : ∀ H η d, preIntegrandD { t with uvSub := l } H η d = preIntegrandD t H η d := fun H η d => by
    unfold preIntegrandD; rfl
  have hP : ∀ ℓ ε lsq v η, uvBarPoint { t with uvSub := l } u ℓ ε lsq v η = uvBarPoint t u ℓ ε lsq v η :=
    fun ℓ ε lsq v η => by
      unfold uvBarPoint
      simp only [hp]
      rfl
  have h3 : ∀ ℓ, uvBarInput { t with uvSub := l } u ℓ = uvBarInput t u ℓ := fun ℓ => by
    unfold uvBarInput uvBarShell
    simp only [hP]
  have h2 : ∀ k, pinPlus { t with uvSub := l } k = pinPlus t k := fun k => rfl
  have h1 : ({ t with uvSub := l } : Term Γ).kin.μ = t.kin.μ := rfl
  exact uvSubValueD_congr (t := { t with uvSub := l }) (t' := t) D u h1 h2 h3 ε

/-- **[R.15a.3.E.h2n14g]** The UV value [R.15a.d1] of the remainder of an ordinary order-two graph failing `Keep`,
without cut lines, whose routing has one [GE.19a] entry, on `u`: `μ^{2ε}` times the value [R.15a.d1a] of `u`. -/
theorem remainderUVValueD_of_entry {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hk : ¬ Keep Γ) (hg : Γ.g.gPower = 2) (hhas : GE.hasCt (Γ := Γ) = false)
    (hcut : ∀ h, Canon.isCut Γ h = false) (i : StructFn) (x Q μr : ℝ) {R : MomentumRouting Γ}
    (hR : GE.routing Γ = some R) {u : Fin Γ.g.loops} (huv : GE.uvSubsOf R = [⟨u, .vertex⟩]) (ε : ℂ) :
    remainderUVValueD D th ct T Γ i x Q μr ε =
      FR.couplingSqFactor μr ε * uvSubValueD D (Term.base (disKin th ct T i x Q μr) R) u ε := by
  obtain ⟨t, ht⟩ : ∃ t : Term Γ, t = { Term.base (disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R } := ⟨_, rfl⟩
  have hon : GE.onShellInsertion t = false := onShellInsertion_eq_false_of_target _ fun h _ => .inr (.inr hcut)
  have hco := GE.ctCoeff_mul_couplingFactor_of_hasCt t hhas ε
  have h2 : FR.couplingFactor μr ε 2 = FR.couplingSqFactor μr ε := by
    simpa using FR.couplingFactor_two_mul μr ε 1
  have hμ : t.kin.μ = μr := by rw [ht]; rfl
  have hp : t.pdfCt = none := by rw [ht]; rfl
  have hp' : t.kin.pdf = none := by rw [ht]; rfl
  have hs : t.uvSub = [⟨u, .vertex⟩] := by rw [ht]; exact huv
  have hv : uvSubValueD D t u ε = uvSubValueD D (Term.base (disKin th ct T i x Q μr) R) u ε := by
    rw [ht]; exact uvSubValueD_withUvSub D _ _ u ε
  have hE : GE.disExpr th ct T Γ i x Q μr = Finsupp.single t 1 := by rw [ht, GE.disExpr, hR]
  rw [remainderUVValueD_eq_of_not_keep D ct T hk, hE, Finsupp.linearCombination_single, one_smul]
  simp only [termUVValueD, hp, hp', hhas, hon, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ite_false]
  rw [hco, hg, hμ, h2, hs, ← hv]
  simp

/-- **[R.15a.3.E.h2n14h] The dim-reg UV value of an N1 graph, vertex `L`, for a routing with a [GE.19a] entry on `u`:**
near `ε = 0`, `P̃(ε)/ε · π⁻¹ C_F · 3!8!/(5!14!) · cut₁(f, g)`. The entry is a hypothesis: with the present root rule
[GE.7a'] it fails on `19/60` of the labellings (B67). -/
theorem n1L_remainderUVValueD_eventually {th : QCDTheory} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH))
    {R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)}
    (hR : GE.routing ((catEarsVertexLeftFG f g).relabel σV σH) = some R)
    {u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops} (huv : GE.uvSubsOf R = [⟨u, .vertex⟩]) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T ((catEarsVertexLeftFG f g).relabel σV σH) i x Q μr ε =
        poleFactor ε / ε * n1Residue th ct T f g i x Q μr := by
  obtain ⟨hD, hk⟩ := catEarsVertexLeftFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hhas : GE.hasCt (Γ := (catEarsVertexLeftFG f g).relabel σV σH) = false := by
    rw [hasCt_relabel, GE.hasCt, List.any_eq_false]
    intro v _
    fin_cases v <;> simp [VertexKind.ctOrder]
  filter_upwards [n1L_uvSubValueD_eventually hξ ct T hT f g i hx0 hx1 hQ hμ σV σH R u fun e he =>
    loopCoeff_target_eq_zero_of_uvSub hD.1.wf σV σH R (e := ⟨u, .vertex⟩) (by rw [huv]; simp) e he] with ε hε
  rw [remainderUVValueD_of_entry radialDimReg ct T (by rwa [keep_relabel])
    (by rw [CutGraph.gPower_relabel]; exact hD.2) hhas (n1L_isCut f g σV σH) i x Q μr hR huv, hε]

/-- **[R.15a.3.E.h2n14h] The dim-reg UV value of an N1 graph, vertex `R`, for a routing with a [GE.19a] entry on `u`:**
near `ε = 0`, `P̃(ε)/ε · π⁻¹ C_F · 3!8!/(5!14!) · cut₁(g, f)`. The entry is a hypothesis: with the present root rule
[GE.7a'] it fails on `19/60` of the labellings (B67). -/
theorem n1R_remainderUVValueD_eventually {th : QCDTheory} (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q μr : ℝ} (hQ : Q ≠ 0) (hμ : 0 < μr)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH))
    {R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)}
    (hR : GE.routing ((catEarsVertexRightFG f g).relabel σV σH) = some R)
    {u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops} (huv : GE.uvSubsOf R = [⟨u, .vertex⟩]) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T ((catEarsVertexRightFG f g).relabel σV σH) i x Q μr ε =
        poleFactor ε / ε * n1Residue th ct T g f i x Q μr := by
  obtain ⟨hD, hk⟩ := catEarsVertexRightFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hhas : GE.hasCt (Γ := (catEarsVertexRightFG f g).relabel σV σH) = false := by
    rw [hasCt_relabel, GE.hasCt, List.any_eq_false]
    intro v _
    fin_cases v <;> simp [VertexKind.ctOrder]
  filter_upwards [n1R_uvSubValueD_eventually hξ ct T hT f g i hx0 hx1 hQ hμ σV σH R u fun e he =>
    loopCoeff_target_eq_zero_of_uvSub hD.1.wf σV σH R (e := ⟨u, .vertex⟩) (by rw [huv]; simp) e he] with ε hε
  rw [remainderUVValueD_of_entry radialDimReg ct T (by rwa [keep_relabel])
    (by rw [CutGraph.gPower_relabel]; exact hD.2) hhas (n1R_isCut f g σV σH) i x Q μr hR huv, hε]

end DISFact.CtGraphs
