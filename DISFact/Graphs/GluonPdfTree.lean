import DISFact.Graphs.GluonPdfSpin
import DISFact.Graphs.TreePdfCollins
import DISFact.Assembly.PartnerIdentityProjectedDecay

/-!
# [G2.g1] Tree gluon PDF on an interior slice (N5)

The analytic input to the order-zero gluon operator, under the transverse
restriction D1 of B145. At fixed `0 < ξ < 1` the large-x margin of H3
permits decay power 2. No endpoint measurability, evaluator switch or
identification with the currently inactive gluon channel is assumed.
-/

namespace DISFact

open MeasureTheory Filter Topology CtGraphs

variable {nf : ℕ}

namespace TargetSubgraph

/-- **[G2.g1]** The two physical transverse slots of a four-vector. -/
def gluonTransverseIndex (j : Fin 2) : Fin 4 := ⟨j.val + 1, by omega⟩

/-- **[G2.g1]** Diagonal entry of the unamputated gluon pair in adjoint
colour `c` and transverse index `j`, with both legs carrying the same k. -/
noncomputable def treeGluonEntry (T : TargetSubgraph nf) (k : LC)
    (c : Fin 8) (j : Fin 2) : ℂ :=
  T.amp [(.gluon, true), (.gluon, false)] ![k, k]
    (Fin.cons (gluonTransverseIndex j) (Fin.cons (gluonTransverseIndex j) finZeroElim))
    (Fin.cons c (Fin.cons c finZeroElim))

/-- **[G2.g1]** Tree gluon density under D1. The two field strengths and
the operator normalization give `(k⁺)²/k⁺ = k⁺`. No polarization average
is inserted in the target matrix element. -/
noncomputable def treeGluonDensity (T : TargetSubgraph nf) (k : LC) : ℂ :=
  (k.plus : ℂ) * ∑ c : Fin 8, ∑ j : Fin 2, T.treeGluonEntry k c j

/-- **[G2.g1]** The diagonal momentum assignment has both entries equal. -/
private theorem gluonPair_apply (k : LC) (i : Fin 2) :
    (![k, k] : Fin 2 → LC) i = k := by
  fin_cases i <;> rfl

variable {T : TargetSubgraph nf}

/-- **[G2.g1]** The transverse gluon trace has the same plus-momentum
support as the unamputated pair. -/
theorem treeGluonDensity_support (hT : T.CollinearScaling) (k : LC)
    (hk : k.plus ≤ 0 ∨ T.Pplus < k.plus) : T.treeGluonDensity k = 0 := by
  unfold treeGluonDensity
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_)
  unfold treeGluonEntry
  by_contra hne
  have h := hT.support _ _ _ _ hne
  rw [sum_left_two_leg, div_le_one T.Pplus_pos] at h
  rcases hk with hk | hk
  · exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hk T.Pplus_pos.le)) h.1
  · exact (not_lt_of_ge h.2) hk

/-- **[G2.g1]** H3 Hölder continuity on a fixed interior gluon slice.
The same margin works for every minus and transverse momentum. -/
theorem continuous_treeGluonEntry (hT : T.CollinearScaling) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) (c : Fin 8) (j : Fin 2) :
    Continuous (fun z : LF.Momentum => T.treeGluonEntry ⟨A, z.1, z.2⟩ c j) := by
  have ht : 0 < A / T.Pplus := div_pos hA T.Pplus_pos
  have hu : 0 < 1 - A / T.Pplus := T.margin_pos hAP
  let δ := min (A / T.Pplus) (1 - A / T.Pplus)
  have hδ : 0 < δ := lt_min ht hu
  have hδ1 : δ ≤ A / T.Pplus := min_le_left _ _
  have hδ2 : A / T.Pplus ≤ 1 - δ := by
    have : δ ≤ 1 - A / T.Pplus := min_le_right _ _
    linarith
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  unfold treeGluonEntry
  refine continuousAt_amp_of_holder hT [(.gluon, true), (.gluon, false)] _ _
    (fun z : LF.Momentum => ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩]) z0 ?_ hδ
    (Eventually.of_forall fun z =>
      interiorConserving_two_leg_handbag T .gluon .gluon ⟨A, z.1, z.2⟩ hδ1 hδ2 hA)
  have hd : Continuous (fun z : LF.Momentum =>
      T.collinearDist (legs := [(.gluon, true), (.gluon, false)])
        ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩]
        ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩]) := by
    simp only [collinearDist, gluonPair_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, List.length_cons, List.length_nil]
    fun_prop
  have h0 : T.collinearDist (legs := [(.gluon, true), (.gluon, false)])
      ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩]
      ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩] = 0 := by
    simp [collinearDist]
  have := hd.tendsto z0
  rwa [h0] at this

/-- **[G2.g1]** Bound each gluon component by two powers of the single-leg
weight at exponent 2. The H3 margin is `1 − A/P⁺`. -/
theorem treeGluonEntry_bound (hT : T.CollinearScaling) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) (c : Fin 8) (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ‖T.treeGluonEntry ⟨A, m, v⟩ c j‖ ≤
        C * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
  obtain ⟨η, -, -, hdec⟩ := hT.decayMargin.margin
  obtain ⟨C, hC0, hC⟩ := hdec [(.gluon, true), (.gluon, false)]
    (Fin.cons (gluonTransverseIndex j) (Fin.cons (gluonTransverseIndex j) finZeroElim))
    (Fin.cons c (Fin.cons c finZeroElim)) _ (T.margin_pos hAP) 2
  have hpos : 0 < (|A / T.Pplus| ^ (1 - η)) ^ 2 :=
    pow_pos (Real.rpow_pos_of_pos (abs_pos.2 (div_pos hA T.Pplus_pos).ne') _) 2
  refine ⟨C / (|A / T.Pplus| ^ (1 - η)) ^ 2, div_nonneg hC0 hpos.le, fun m v => ?_⟩
  have h := hC ![⟨A, m, v⟩, ⟨A, m, v⟩] (T.two_leg_margin _ _ _ le_rfl)
  simp only [decayWeight, gluonPair_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, List.length_cons, List.length_nil] at h
  have hdot : LC.dot ⟨A, m, v⟩ ⟨A, m, v⟩ = 2 * A * m - ‖v‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]
    ring
  rw [hdot] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact h

end TargetSubgraph

namespace GE

/-- **[G2.g1]** Covariant two-gluon target matrix at common momentum k. -/
noncomputable def treePairMatrix (T : TargetSubgraph nf) (k : LC) (c : Fin 8)
    (a b : Fin 4) : ℂ :=
  T.amp [(.gluon, true), (.gluon, false)] ![k,k]
    (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))

/-- **[G2.g1]** The two-gluon specialization of [GE.E11] on the tree routing. -/
theorem treeTarget_base (k : Kin nf) (R : MomentumRouting (pdfTree (.gluon : Parton nf)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0)
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (c : Fin 8) (a b : Fin 4) :
    treeTarget (Term.base k R) H c a b = treePairMatrix k.T (H.loops default) c a b := by
  unfold treeTarget treePairMatrix
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_pdfTree .gluon (Term.base k R)) (by simp)]
  dsimp only [targetFactorOn]
  have hm : ∀ h, (Term.base k R).vertexMom h H.loops = lineMomentum R k.q h H.loops := fun h => by
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  congr 1
  · funext j
    fin_cases j
    · change (Term.base k R).vertexMom 0 H.loops = H.loops default
      rw [hm, lineMomentum_pdfTree _ R hc hq]
      simp
    · change lcNeg ((Term.base k R).vertexMom 1 H.loops) = H.loops default
      rw [hm, lineMomentum_pdfTree _ R hc hq]
      simp [lcNeg]
  all_goals funext j; fin_cases j <;> rfl

/-- **[G2.g1]** On the measured plus slice the staged evaluator on the
representative graph gives the Collins density times the labelling weight.
D1 here is precisely the equality of covariant components 0 and 3 in
each of the two slots, restricted to the diagonal colour and momentum. -/
theorem gluonOpPre_tree_density (k : Kin nf) (R : MomentumRouting (pdfTree (.gluon : Parton nf)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0)
    (H : HardSplit (pdfTree (.gluon : Parton nf))) (η ξ : ℝ) (d : ℂ)
    (pdf : k.pdf = some (.gluon, ξ)) (gauge : k.gaugeParam = 1)
    (splitH : H.extra = true ∨ ∀ j, H.dir j = 0)
    (slice : (H.loops default).plus = ξ * k.T.Pplus)
    (left : ∀ c b, treePairMatrix k.T (H.loops default) c 0 b =
      treePairMatrix k.T (H.loops default) c 3 b)
    (right : ∀ c a, treePairMatrix k.T (H.loops default) c a 0 =
      treePairMatrix k.T (H.loops default) c a 3) :
    gluonOpPre (Term.base k R) H η d =
      some (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        k.T.treeGluonDensity (H.loops default)) := by
  have ht := treeTarget_base k R hc hq H
  rw [gluonOpPre_tree_trace _ _ _ ξ _ pdf gauge splitH
    (fun c b => by rw [ht, ht, left]) (fun c a => by rw [ht, ht, right])]
  simp only [ht, TargetSubgraph.treeGluonDensity, slice, Fin.sum_univ_two]
  rfl

/-- **[G2.g1]** At tree level under D1, the six-term operator [GE.E23a]
contracts to the transverse density. The pairing already sums the target
colours and spins. The metric gives the negative transverse trace, and
either slot contracted with the Wilson direction gives zero. These are
explicit hypotheses on the pairing pending the target-side restriction.
The equality does not require dividing by the measured plus momentum. -/
theorem gluonOpTerms_tree_transverse {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ)
    (hL hR : Fin Γ.g.nH) (T : TargetSubgraph nf) (k : LC) (pair : GEnd → GEnd → ℂ)
    (metric : pair .label .label = -(∑ c : Fin 8, ∑ j : Fin 2, T.treeGluonEntry k c j))
    (left : ∀ e, pair (.lin [(1, [Chain.Atom.vec (cvec wilsonDir)])]) e = 0)
    (right : ∀ e, pair e (.lin [(1, [Chain.Atom.vec (cvec wilsonDir)])]) = 0) :
    ((gluonOpTerms t H k.plus hL hR).map fun x => x.1 * pair x.2.1 x.2.2).sum =
      T.treeGluonDensity k := by
  simp only [gluonOpTerms, gluonOpExpansion, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, metric, left, right, TargetSubgraph.treeGluonDensity]
  ring

end GE

variable {T : TargetSubgraph nf}

/-- **[G2.g1]** Absolute integrability of the transverse gluon trace in
`(k⁻, k_T)`. The two-leg majorant separates into a Cauchy weight and an
integrable radial weight in two transverse dimensions. -/
theorem integrable_treeGluonDensity_slice (hT : T.CollinearScaling) {A : ℝ}
    (hA : 0 < A) (hAP : A < T.Pplus) :
    Integrable fun p : LF.Momentum => T.treeGluonDensity ⟨A, p.1, p.2⟩ := by
  have hM := T.m_pos.ne'
  have hM2 : 0 < T.m ^ 2 := by positivity
  have hD : Integrable fun m : ℝ => (1 + (2 * A / T.m ^ 2 * m) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' (by positivity)
  have hE : Integrable fun v : EuclideanSpace ℝ (Fin 2) =>
      (1 + ‖T.m⁻¹ • v‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    (integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)).comp_smul (inv_ne_zero hM)
  unfold TargetSubgraph.treeGluonDensity
  refine Integrable.const_mul ?_ (A : ℂ)
  refine integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun j _ => ?_
  obtain ⟨C, hC, hb⟩ := TargetSubgraph.treeGluonEntry_bound hT hA hAP c j
  refine ((hD.mul_prod hE).const_mul C).mono'
    (TargetSubgraph.continuous_treeGluonEntry hT hA hAP c j).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  exact (hb p.1 p.2).trans (mul_le_mul_of_nonneg_left (decay_two_le_prod hA hM p.1 p.2) hC)

/-- **[G2.g1]** Collins's tree integral on the slice `k⁺ = ξP⁺`, with
the transverse gluon density, written as a single integral over the
three remaining components in light-front order. -/
theorem collinsTreePdf_gluon_eq_integral (hT : T.CollinearScaling) {ξ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    collinsTreePdf T T.treeGluonDensity ξ =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p : LF.Momentum,
        T.treeGluonDensity ⟨ξ * T.Pplus, p.1, p.2⟩ := by
  unfold collinsTreePdf
  refine congrArg _ (Eq.symm ?_)
  exact integral_prod_symm _ (integrable_treeGluonDensity_slice hT (mul_pos hξ T.Pplus_pos)
    (by simpa using mul_lt_mul_of_pos_right hξ1 T.Pplus_pos))

end DISFact
