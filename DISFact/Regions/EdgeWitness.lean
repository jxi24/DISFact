import DISFact.Regions.SpacelikeWitness

/-!
# Chapter 5: the witness target of [P5.V.1], with density `(1 - ξ)²`

`NOTES/plan-nonvacuity.md`, section 2, witness (b) (project lead, 2026-12-29). The target
`spacelikeQuarkTarget` [H3.1.d4] has a parton density that is not zero at `k⁺ = P⁺`; then the bare PDF at
`ξ = 1` has a double pole and H1 fails. Here each leg gets the further factor `1 - k⁺/P⁺` (`P⁺ = 1`).
It is a special target (one quark pair, only `γ⁻`, colour singlet): it shows that the assumptions
are consistent, not that they hold for a realistic hadron.
-/

namespace DISFact

/-- **[P5.V.1.W1] Edge weight:** `∏ⱼ ψ(kⱼ⁺ - 1)` over all legs, with the ramp [H3.1.d5]. For `0 ≤ k⁺ ≤ 1` the
factor of a leg is `1 - k⁺` ([P5.V.1.W2]). -/
noncomputable def edgeWeight {nf : ℕ} (legs : List (FieldKind nf × Bool))
    (ks : Fin legs.length → LC) (_s : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (_c : (j : Fin legs.length) → (legs.get j).1.colorIdx) : ℂ :=
  ((∏ j, spacelikeCutoff ((ks j).plus - 1) : ℝ) : ℂ)

/-- **[P5.V.1.W2]** `ψ(u - 1) = 1 - u` for `0 ≤ u ≤ 1`. -/
theorem spacelikeCutoff_sub_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : spacelikeCutoff (u - 1) = 1 - u := by
  unfold spacelikeCutoff
  rw [neg_sub, max_eq_right (by linarith), min_eq_right (by linarith)]

/-- **[P5.V.1.W3]** The edge weight does not change when two identical legs are exchanged. -/
theorem edgeWeight_exchange {nf : ℕ} :
    TargetLegAmplitude.ExchangeLaw (edgeWeight (nf := nf)) (fun _ => 1) := by
  intro legs s ks spins colors
  simp only [edgeWeight, one_mul, Function.comp_apply]
  rw [Equiv.prod_comp s.perm (fun j => spacelikeCutoff ((ks j).plus - 1))]

/-- **[P5.V.1.W4] Witness target of [P5.V.1]** for flavor `f`: `spacelikeQuarkTarget` [H3.1.d4] times the edge
weight. Its quark density is `(1 - k⁺)²` times the one of `spacelikeQuarkTarget` (`P⁺ = m = 1`). -/
noncomputable def edgeQuarkTarget (nf : ℕ) (f : Fin nf) : TargetSubgraph nf :=
  (spacelikeQuarkTarget nf f).mulMomWeight edgeWeight edgeWeight_exchange

/-- **[P5.V.1.W5]** The edge weight is Lipschitz with constant 1 in `collinearDist`. -/
theorem edgeWeight_lip {nf : ℕ} (f : Fin nf) (legs : List (FieldKind nf × Bool)) (ks ks' : Fin legs.length → LC) (s c) :
    ‖edgeWeight legs ks s c - edgeWeight legs ks' s c‖ ≤ 1 * (spacelikeQuarkTarget nf f).collinearDist ks ks' ^ (1 : ℝ) := by
  rw [edgeWeight, edgeWeight, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, one_mul]
  refine (abs_prod_sub_prod_le_sum _ _ (fun j => abs_spacelikeCutoff_le _) (fun j => abs_spacelikeCutoff_le _)).trans ?_
  simp only [TargetSubgraph.collinearDist, spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, gaussQuarkTarget,
    TargetSubgraph.mulWeight, gaussTarget, one_pow, div_one, mul_one]
  exact Finset.sum_le_sum fun j _ => (abs_spacelikeCutoff_sub_le _ _).trans (by
    rw [sub_sub_sub_cancel_right]
    linarith [abs_nonneg ((ks j).minus - (ks' j).minus), norm_nonneg ((ks j).perp - (ks' j).perp)])

/-- **[P5.V.1.W6] The witness obeys H3**, with all its clauses. -/
theorem edgeQuarkTarget_collinearScaling (nf : ℕ) (f : Fin nf) : (edgeQuarkTarget nf f).CollinearScaling := by
  refine TargetSubgraph.CollinearScalingBase.toCollinearScaling
    ((spacelikeQuarkTarget_collinearScalingBase nf f).mulMomWeight edgeWeight edgeWeight_exchange zero_le_one
      (fun legs ks s c => ?_) one_pos (L := 1) (fun legs s c δ _ ks ks' _ _ => edgeWeight_lip f legs ks ks' s c)
      (fun legs s c δ _ S ks ks' _ _ => edgeWeight_lip f legs ks ks' s c)) fun legs ks s c h =>
        (spacelikeQuarkTarget_collinearScaling nf f).spacelike legs ks s c (right_ne_zero_of_mul h)
  rw [edgeWeight, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => abs_spacelikeCutoff_le _

/-- **[P5.V.1.W8] Support:** if the amplitude is not 0, the legs are the pair (quark on the left, antiquark on the
right), and every leg has `0 < k⁺ < 1`, `k⁻ < 0` and `k² < 0`. -/
theorem edgeQuarkTarget_support (nf : ℕ) (f : Fin nf) (legs : List (FieldKind nf × Bool))
    (ks : Fin legs.length → LC) (s : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (c : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (h : (edgeQuarkTarget nf f).amp legs ks s c ≠ 0) :
    legs = [(.quark f, true), (.antiquark f, false)] ∧
      ∀ j, 0 < (ks j).plus ∧ (ks j).plus < 1 ∧ (ks j).minus < 0 ∧ LC.dot (ks j) (ks j) < 0 := by
  have hw : edgeWeight legs ks s c ≠ 0 := left_ne_zero_of_mul h
  have hg : (spacelikeQuarkTarget nf f).amp legs ks s c ≠ 0 := right_ne_zero_of_mul h
  refine ⟨eq_of_quarkPairWeight_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hg)), fun j => ?_⟩
  rw [edgeWeight, Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff] at hw
  obtain ⟨h1, h2, h3⟩ := spacelikeQuarkTarget_leg_spacelike nf f legs ks s c hg j
  exact ⟨h1, by linarith [neg_of_spacelikeCutoff_ne_zero (hw j (Finset.mem_univ j))], h2, h3⟩

/-- **[P5.V.1.W7] Tree density, relative form:** `ψ(k⁺ - 1)²` times the density of `spacelikeQuarkTarget`. -/
theorem edgeQuarkTarget_density (nf : ℕ) (f : Fin nf) (k : LC) :
    (edgeQuarkTarget nf f).treeQuarkDensity f k =
      ((spacelikeCutoff (k.plus - 1) ^ 2 : ℝ) : ℂ) * (spacelikeQuarkTarget nf f).treeQuarkDensity f k := by
  unfold TargetSubgraph.treeQuarkDensity
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : edgeWeight [(.quark f, true), (.antiquark f, false)] ![k, k] (Fin.cons i (Fin.cons j finZeroElim))
      (Fin.cons c (Fin.cons c finZeroElim)) = ((spacelikeCutoff (k.plus - 1) ^ 2 : ℝ) : ℂ) := by
    simp [edgeWeight, Fin.prod_univ_two, sq]
  simp only [edgeQuarkTarget, TargetSubgraph.mulMomWeight] at h ⊢
  rw [h]; ring

/-- **[P5.V.1.W9] Tree density in closed form:** on `0 < k⁺ ≤ 1` it is
`6 (1 - k⁺)² ψ(k⁻)² exp(-2(|k⁻| + |k_T|²))`. -/
theorem edgeQuarkTarget_density_eq (nf : ℕ) (f : Fin nf) (k : LC) (h0 : 0 < k.plus) (h1 : k.plus ≤ 1) :
    (edgeQuarkTarget nf f).treeQuarkDensity f k = ((6 * (1 - k.plus) ^ 2 * spacelikeCutoff k.minus ^ 2 *
      Real.exp (-2 * (|k.minus| + ‖k.perp‖ ^ 2)) : ℝ) : ℂ) := by
  have hamp : ∀ (i j : Fin 4) (c : Fin 3),
      (spacelikeQuarkTarget nf f).amp [(.quark f, true), (.antiquark f, false)]
        ![k, k] (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) =
        ((spacelikeCutoff k.minus ^ 2 * Real.exp (-2 * (|k.minus| + ‖k.perp‖ ^ 2)) : ℝ) : ℂ) * gammaMinus i j := by
    intro i j c
    simp only [spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, spacelikeWeight,
      gaussQuarkTarget, TargetSubgraph.mulWeight, quarkPairWeight, gaussTarget, and_self,
      ite_true]
    split_ifs with hc hg
    · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, one_pow, div_one, mul_one]
      have e : Real.exp (-2 * (|k.minus| + ‖k.perp‖ ^ 2)) =
          Real.exp (-(|k.minus| + ‖k.perp‖ ^ 2)) * Real.exp (-(|k.minus| + ‖k.perp‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      push_cast
      ring_nf
      rw [mul_right_comm]
      congr 1
    · exact absurd (by
        simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two, gaussLegs_quarkPair, h0, h1]
        exact abs_le.2 ⟨by linarith, h1⟩) hg
    · exact absurd rfl hc
    · exact absurd rfl hc
  rw [edgeQuarkTarget_density, spacelikeCutoff_sub_one h0.le h1]
  simp only [TargetSubgraph.treeQuarkDensity, hamp, mul_left_comm _ (((_ : ℝ) : ℂ)) (gammaMinus _ _),
    ← Finset.mul_sum, trace_half_gammaPlus_mul_gammaMinus, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **[P5.V.1.W10]** The tree density is not 0 at `k = (1/2, -1, 0_T)`. -/
theorem edgeQuarkTarget_density_ne (nf : ℕ) (f : Fin nf) :
    (edgeQuarkTarget nf f).treeQuarkDensity f ⟨1 / 2, -1, 0⟩ ≠ 0 := by
  rw [edgeQuarkTarget_density, spacelikeQuarkTarget_treeQuarkDensity]
  refine mul_ne_zero ?_ (mul_ne_zero (by norm_num) (by exact_mod_cast (Real.exp_pos _).ne'))
  norm_num [spacelikeCutoff]

end DISFact
