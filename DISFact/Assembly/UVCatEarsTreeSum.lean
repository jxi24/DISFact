import DISFact.Assembly.UVCatEarsCtCurrentRegroup
import DISFact.Assembly.UVCatEarsTreeSwap
import DISFact.Assembly.UVCatEarsTreeTransport
import DISFact.Assembly.UVCatEarsCtFGSplitF2

/-!
# [R.15a.3.E.h2x15]–[R.15a.3.E.h2x19], [R.15a.3.E.h2z1]–[R.15a.3.E.h2z3] S9 and the `ctCurrent` part of h2n (B67)

S9: at `ε = 0` the tree values of the `ctCurrent` skeletons CL(`f, g`), CR(`f, g`) are the integrals of
the tree cuts `cut₁(f, g)`, `cut₁(g, f) = cut₂(f, g)`, so their sum is `V_fg` [R.15a.3.E.h2v7] and, with
the label counts, `+3!·8!·V_fg`. With S8 and S3(c) this gives the `ctCurrent` part of the h2n sum.
Nothing here uses the ordinary (N1) graphs or the gauge parameter.
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2x15a]** If every line ends on the target, [GE.19a] detects nothing. -/
theorem uvSubsOf_eq_nil_of_tgtAdj {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) :
    uvSubsOf R = [] := by
  have hat : ∀ h, (Γ.g.kind (Γ.g.vtx h) == .target ||
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) = true := fun h => by
    rcases htgt h with hh | hh <;> simp [hh]
  unfold uvSubsOf
  rw [List.filterMap_eq_nil_iff]
  intro u _
  dsimp only
  generalize List.filter _ (List.finRange _) = L
  cases L with
  | nil => simp
  | cons a L => simp [hat a]

/-- **[R.15a.3.E.h2x15b]** If every line ends on the target, the `η → 0⁺` limit of [GE.E29] of a term
without PDF is its value at `η = 0`. -/
theorem limUnder_termEvalDAt_of_tgtAdj {Γ : CutGraph nf} (t : Term Γ) (hpdf : t.kin.pdf = none)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hggg : ∀ v, Γ.g.kind v ≠ .ggg) (ℓ : LoopMomenta Γ) (ε : ℂ) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalDAt t false 0 0 ℓ η ε) =
      termEvalDAt t false 0 0 ℓ 0 ε := by
  have he : (fun η : ℝ => termEvalDAt t false 0 0 ℓ η ε) =
      fun _ => termEvalDAt t false 0 0 ℓ 0 ε := by
    funext η
    simp only [termEvalDAt, preIntegrandD_eta_indep_of_tgtAdj t hpdf htgt hggg _ η 0]
  rw [he]
  exact tendsto_const_nhds.limUnder_eq

/-- **[R.15a.3.E.h2x15c]** Every line of tree cut 1 ends on the target; no `ggg` vertex. -/
theorem tgtAdj_catEarsFGCut1 (f g : Fin nf) :
    (∀ h, (catEarsFGCut1 f g).g.kind ((catEarsFGCut1 f g).g.vtx h) = .target ∨
      (catEarsFGCut1 f g).g.kind ((catEarsFGCut1 f g).g.vtx ((catEarsFGCut1 f g).g.pair h)) =
        .target) ∧ ∀ v, (catEarsFGCut1 f g).g.kind v ≠ .ggg :=
  ⟨fun h => by fin_cases h <;> simp, fun v => by fin_cases v <;> simp⟩

/-- **[R.15a.3.E.h2x15c]** Tree cut 1 is target-covered. -/
theorem tgtCover_catEarsFGCut1 (f g : Fin nf) : TgtCover (catEarsFGCut1 f g) := by
  intro h; fin_cases h <;> simp

/-- **[R.15a.3.E.h2x15d]** The routing of tree cut 1 copied to `catEarsCtCurrentLeftFG f g` (inverse of
[R.15a.3.E.h2x8b]). -/
def routingTreeToCL (f g : Fin nf) (R : MomentumRouting (catEarsFGCut1 f g)) :
    MomentumRouting (catEarsCtCurrentLeftFG f g) where
  loopCoeff := R.loopCoeff
  qCoeff := R.qCoeff
  pair_loop := R.pair_loop
  pair_q := R.pair_q
  cons_loop := R.cons_loop
  cons_q := fun v => (R.cons_q v).trans (by fin_cases v <;> rfl)
  coord := R.coord
  coord_loop := R.coord_loop

/-- **[R.15a.3.E.h2x16a]** [R.15a.3.E.h2x8] for the values [GE.E29] at fixed light-front variables. -/
theorem termEvalDAt_catEarsCtCurrentLeftFG_eq_tree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) (ℓ : LoopMomenta (catEarsCtCurrentLeftFG f g))
    (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k (routingCLtoTree f g R)) false 0 0 ℓ η ε := by
  refine (termEvalDAt_base_of_noCut k R (cutReps_catEarsCtFG f g).1
    (virtFree_base_of_tgtCover (tgtCover_catEarsCtCurrentLeftFG f g) k R) ℓ η ε).trans ?_
  refine Eq.trans ?_ (termEvalDAt_base_of_noCut k (routingCLtoTree f g R) (cutReps_catEarsFG f g)
    (virtFree_base_of_tgtCover (tgtCover_catEarsFGCut1 f g) k _) ℓ η ε).symm
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun m =>
    preIntegrandD_catEarsCtCurrentLeftFG_eq_tree f g k hk R (freeAll ℓ m) η _))

/-- **[R.15a.3.E.h2x16b]** [R.15a.3.E.h2x9] for the values [GE.E29] at fixed light-front variables. -/
theorem termEvalDAt_catEarsCtCurrentRightFG_eq_tree (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsCtCurrentRightFG f g))
    (ℓ : LoopMomenta (catEarsCtCurrentRightFG f g)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k (routingCRtoTree f g R)) false 0 0 ℓ η ε := by
  refine (termEvalDAt_base_of_noCut k R (cutReps_catEarsCtFG f g).2.1
    (virtFree_base_of_tgtCover (tgtCover_catEarsCtCurrentRightFG f g) k R) ℓ η ε).trans ?_
  refine Eq.trans ?_ (termEvalDAt_base_of_noCut k (routingCRtoTree f g R) (cutReps_catEarsFG g f)
    (virtFree_base_of_tgtCover (tgtCover_catEarsFGCut1 g f) k _) ℓ η ε).symm
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun m =>
    preIntegrandD_catEarsCtCurrentRightFG_eq_tree f g k hk R (freeAll ℓ m) η _))

/-- **[R.15a.3.E.h2x17a]** The value [GE.E29] of `catEarsCtCurrentLeftFG` at `η = 0`, `ε = 0` is integrable
([R.15a.3.E.h2w85]). -/
theorem integrable_termEvalDAt_catEarsCtCurrentLeftFG (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) :
    Integrable (fun ℓ : LoopMomenta (catEarsCtCurrentLeftFG f g) =>
      termEvalDAt (Term.base k R) false 0 0 ℓ 0 0) := by
  have hc := (cutReps_catEarsCtFG f g).1
  have h := (integrable_preIntegrandD_catEarsCtCurrentLeftFG f g (Equiv.refl _) (Equiv.refl _) k hk R
    hc hT hx0 hx1).integral_prod_left.const_mul
      (((2 * Real.pi : ℂ) ^ (4 * (catEarsCtCurrentLeftFG f g).g.loops))⁻¹)
  refine h.congr (ae_of_all _ fun ℓ => ?_)
  have e := termEvalDAt_base_of_nil k R hc
    (virtFree_base_of_tgtCover (tgtCover_catEarsCtCurrentLeftFG f g) k R) ℓ 0
  rw [mul_zero, sub_zero] at e
  exact e.symm

/-- **[R.15a.3.E.h2x17b]** The value [GE.E29] of tree cut 1 at `η = 0`, `ε = 0` is integrable, for every
routing. -/
theorem integrable_termEvalDAt_catEarsFGCut1 (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1)
    (R : MomentumRouting (catEarsFGCut1 f g)) :
    Integrable (fun ℓ : LoopMomenta (catEarsFGCut1 f g) =>
      termEvalDAt (Term.base k R) false 0 0 ℓ 0 0) :=
  (integrable_termEvalDAt_catEarsCtCurrentLeftFG f g k hk hT hx0 hx1 (routingTreeToCL f g R)).congr
    (ae_of_all _ fun ℓ =>
      termEvalDAt_catEarsCtCurrentLeftFG_eq_tree f g k hk (routingTreeToCL f g R) ℓ 0 0)

/-- **[R.15a.3.E.h2x17c]** [R.15a.3.E.h2x17b] on every labelling of the tree cut ([R.15a.3.E.h2x14d]). -/
theorem integrable_termEvalDAt_catEarsFG_relabel (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hx0 : 0 < k.x) (hx1 : k.x < 1)
    (σV : Equiv.Perm (Fin (catEarsFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsFG f g).g.nH))
    {Γ : CutGraph nf} (hΓ : Γ = (catEarsFG f g).relabel σV σH) (R : MomentumRouting Γ) :
    Integrable (fun ℓ : LoopMomenta Γ => termEvalDAt (Term.base k R) false 0 0 ℓ 0 0) := by
  subst hΓ
  have hcov := tgtCover_catEarsFGCut1 f g
  refine (integrable_termEvalDAt_catEarsFGCut1 f g k hk hT hx0 hx1 R.unrelabel).congr
    (ae_of_all _ fun ℓ => ?_)
  exact (termEvalDAt_unrelabel_noCut k R (cutReps_catEarsFG f g)
    (virtFree_base_of_tgtCover (tgtCover_relabel hcov σV σH) k R)
    (virtFree_base_of_tgtCover hcov k R.unrelabel) ℓ 0 0
    (fun L => preIntegrandD_catEarsFG_unrelabel f g σV σH k hk R L 0 _)).symm

/-- **[R.15a.3.E.h2x18a]** Some routing is chosen for each of the two tree cuts. -/
theorem exists_routing_catEarsFG_cuts (f g : Fin nf) :
    (∃ R, routing (catEarsFGCut1 f g) = some R) ∧
      ∃ R, routing (⟨(catEarsFG f g).g, ![true, false, true]⟩ : CutGraph nf) = some R := by
  have hD := catEarsFG_mem_disGraphs f g
  have hD' := catEarsFG_mem_disGraphs g f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD hD'
  have hq : ∀ a b : Fin nf, ∑ v, qSource (catEarsFG a b) v = 0 := fun a b => by
    simp [qSource, Fin.sum_univ_succ]
  refine ⟨exists_routing_of_canonical (catEarsFG f g) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ _) (hq f g)), ?_⟩
  rw [catEarsFG_cut_swap]
  exact exists_routing_relabel hD'.1.wf (Nat.zero_lt_succ _) (hq g f) rfl catEarsSwapV catEarsSwapH

/-- **[R.15a.3.E.h2x18b]** The integral of tree cut 1 [G.35] is that of [GE.E29] at `η = 0`, `ε = 0` for
every routing ([R.15a.3.E.h2x7], [R.15a.3.E.h2x14a]). -/
theorem integral_termEvalDAt_catEarsFGCut1 (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    (R : MomentumRouting (catEarsFGCut1 f g)) :
    ∫ ℓ : LoopMomenta (catEarsFGCut1 f g),
        termEvalDAt (Term.base (disKin th ct T i x Q μr) R) false 0 0 ℓ 0 0 =
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) i x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g := by
  obtain ⟨⟨R1, hR1⟩, -⟩ := exists_routing_catEarsFG_cuts f g
  have hadj := tgtAdj_catEarsFGCut1 f g
  have h := integral_limUnder_termEvalDAt_eq_noCut_of_comb_two (disKin th ct T i x Q μr) R R1
    (cutReps_catEarsFG f g) (by simp [FGraph.loops]) (![0, 2] : Fin 2 → Fin 8)
    (fun i => by fin_cases i <;> rfl) catEarsCombA8 catEarsCombB8 (comb_catEarsFG f g)
    fun η L L' hL' => preIntegrandD_base_route _ R R1 L L' 0 true η _ hL'
      (fun v => by fin_cases v <;> simp)
  have hl := disIntegrand_catEarsFG_eq th ct T f g _ (Or.inl rfl) i x Q μr R1 hR1
  refine Eq.trans ?_ (h.trans (integral_congr_ae (ae_of_all _ fun ℓ => (hl ℓ).symm)))
  exact integral_congr_ae (ae_of_all _ fun ℓ =>
    (limUnder_termEvalDAt_of_tgtAdj _ rfl hadj.1 hadj.2 ℓ 0).symm)

/-- **[R.15a.3.E.h2x17d]** The integrand [G.35] of a cut graph is integrable if it is the `η → 0⁺` limit of
an integrable [GE.E29] value of a term whose lines all end on the target. -/
theorem integrable_disIntegrand_of_limUnder {th : QCDTheory} {ct : CounterTerms th.nf}
    {T : TargetSubgraph th.nf} {i : StructFn} {x Q μr : ℝ} {Γ : CutGraph th.nf} (t : Term Γ)
    (hpdf : t.kin.pdf = none)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hggg : ∀ v, Γ.g.kind v ≠ .ggg)
    (hI : Integrable (fun ℓ : LoopMomenta Γ => termEvalDAt t false 0 0 ℓ 0 0))
    (hl : ∀ ℓ, disIntegrand th ct T Γ i x Q μr ℓ =
      limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalDAt t false 0 0 ℓ η 0)) :
    Integrable (disIntegrand th ct T Γ i x Q μr) (cutMeasure Γ) :=
  hI.congr (ae_of_all _ fun ℓ =>
    ((hl ℓ).trans (limUnder_termEvalDAt_of_tgtAdj t hpdf htgt hggg ℓ 0)).symm)

/-- **[R.15a.3.E.h2x17e]** The integrand [G.35] of tree cut 1 is integrable. -/
theorem integrable_disIntegrand_catEarsFGCut1 (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) :
    Integrable (disIntegrand th ct T (catEarsFGCut1 f g) i x Q μr)
      (cutMeasure (catEarsFGCut1 f g)) := by
  obtain ⟨⟨R1, hR1⟩, -⟩ := exists_routing_catEarsFG_cuts f g
  have hadj := tgtAdj_catEarsFGCut1 f g
  exact integrable_disIntegrand_of_limUnder (Term.base (disKin th ct T i x Q μr) R1) rfl
    hadj.1 hadj.2 (integrable_termEvalDAt_catEarsFGCut1 f g _ rfl hT hx0 hx1 R1)
    (disIntegrand_catEarsFG_eq th ct T f g _ (Or.inl rfl) i x Q μr R1 hR1)

/-- **[R.15a.3.E.h2x17f]** The integrand [G.35] of tree cut 2 is integrable. -/
theorem integrable_disIntegrand_catEarsFGCut2 (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) :
    Integrable (disIntegrand th ct T ⟨(catEarsFG f g).g, ![true, false, true]⟩ i x Q μr)
      (cutMeasure (⟨(catEarsFG f g).g, ![true, false, true]⟩ : CutGraph th.nf)) := by
  obtain ⟨-, ⟨R2, hR2⟩⟩ := exists_routing_catEarsFG_cuts f g
  have hI := integrable_termEvalDAt_catEarsFG_relabel g f (disKin th ct T i x Q μr) rfl hT hx0 hx1
    catEarsSwapV catEarsSwapH (catEarsFG_cut_swap f g) R2
  exact integrable_disIntegrand_of_limUnder (Term.base (disKin th ct T i x Q μr) R2) rfl
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) hI
    (disIntegrand_catEarsFG_eq th ct T f g _ (Or.inr rfl) i x Q μr R2 hR2)

/-- **[R.15a.3.E.h2x18] The two-flavour tree value as `cut₁(f, g) + cut₁(g, f)`** ([R.15a.3.E.h2x4],
[R.15a.3.E.h2x14]; the split of the integral uses [H3] collinear scaling and `0 < x < 1`). -/
theorem catEarsTreeValueFG_eq_cut_add_cut (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) :
    catEarsTreeValueFG th ct T f g i x Q μr =
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) i x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g +
        ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 g f) i x Q μr ℓ ∂fwdMeasure (catEarsFG g f).g :=
  (catEarsTreeValueFG_eq_two_cuts th ct T f g i x Q μr).trans
    ((integral_add (integrable_disIntegrand_catEarsFGCut1 th ct T hT f g i hx0 hx1 Q μr)
      (integrable_disIntegrand_catEarsFGCut2 th ct T hT f g i hx0 hx1 Q μr)).trans
      (congrArg _ (integral_disIntegrand_catEarsFG_cut_swap th ct T f g i x Q μr)))

/-- **[R.15a.3.E.h2z1a] The S8 value at `ε`** of a `ctCurrent` tree from its `ε = 0` values `V₁` (`F1`), `V₂` (`F2`),
`d = 4 − 2ε`, `r = f2Ratio k` ([R.15a.3.E.h2w17], [R.15a.3.E.h2w86]): `2/(d−2) V₁` for `F1`,
`r (2/(d−2) − 1) V₁ + V₂` for `F2`. -/
noncomputable def s8Value (i : StructFn) (r ε V₁ V₂ : ℂ) : ℂ :=
  match i with
  | .F1 => 2 / ((4 - 2 * ε) - 2) * V₁
  | .F2 => r * (2 / ((4 - 2 * ε) - 2) - 1) * V₁ + V₂

/-- **[R.15a.3.E.h2z1b]** The S8 value is additive in the tree values. -/
theorem s8Value_add (i : StructFn) (r ε V₁ V₂ W₁ W₂ : ℂ) :
    s8Value i r ε V₁ V₂ + s8Value i r ε W₁ W₂ = s8Value i r ε (V₁ + W₁) (V₂ + W₂) := by
  cases i <;> simp only [s8Value] <;> ring

/-- **[R.15a.3.E.h2x19a]** The `ε = 0` tree value of `catEarsCtCurrentLeftFG f g` is the integral of tree cut 1
of `catEarsFG f g` (S9 T3, ratio `1`). -/
theorem treeValue_zero_catEarsCtCurrentLeftFG (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base (disKin th ct T i x Q μr) R)
        false 0 0 ℓ η 0 ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μr) R))) =
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) i x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g := by
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  refine (tendsto_integral_termEvalDAt_of_tgtAdj (Term.base (disKin th ct T i x Q μr) R) rfl
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) volume 0).limUnder_eq.trans ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ℓ =>
    termEvalDAt_catEarsCtCurrentLeftFG_eq_tree f g (disKin th ct T i x Q μr) rfl R ℓ 0 0)) ?_
  exact integral_termEvalDAt_catEarsFGCut1 th ct T f g i x Q μr (routingCLtoTree f g R)

/-- **[R.15a.3.E.h2z1c] The dim-reg value of `catEarsCtCurrentLeftFG f g`** (S8 with S9): the counterterm
coefficient times the S8 value [R.15a.3.E.h2z1a] of the integrals of tree cut 1 of `catEarsFG f g`. -/
theorem evalD_catEarsCtCurrentLeftFG_eq_s8Value {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    evalD D (disExpr th ct T (catEarsCtCurrentLeftFG f g) i x Q μr) ε =
      ct (.ctCurrent f 1) ε * s8Value i (f2Ratio (disKin th ct T .F1 x Q μr)) ε
        (∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) .F1 x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g)
        (∫ ℓ, disIntegrand th ct T (catEarsFGCut1 f g) .F2 x Q μr ℓ ∂fwdMeasure (catEarsFG f g).g) := by
  obtain ⟨R, -, h⟩ := evalD_disExpr_catEarsCtCurrentLeftFG D ct T f g i x Q μr
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_tgtAdj R fun h => by fin_cases h <;> simp
  have hn : (catEarsCtCurrentLeftFG f g).g.gPower -
      2 * ctOrderSum (Γ := catEarsCtCurrentLeftFG f g) = 0 := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_three, VertexKind.gPower, VertexKind.ctOrder]
  have hb : ({ Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R } : Term _) =
      Term.base (disKin th ct T i x Q μr) R := by rw [hu]; rfl
  have hcf : FR.couplingFactor μr ε 0 = 1 := by simp [FR.couplingFactor]
  rw [h ε, hn, hcf, one_mul, hb]
  refine congrArg _ ?_
  have z1 := treeValue_zero_catEarsCtCurrentLeftFG th ct T f g .F1 x Q μr R
  have z2 := treeValue_zero_catEarsCtCurrentLeftFG th ct T f g .F2 x Q μr R
  match i with
  | .F1 =>
    have h8 := treeValue_catEarsCtCurrentLeftFG_F1' f g (Equiv.refl _) (Equiv.refl _)
      (disKin th ct T .F1 x Q μr) rfl rfl R
      (pinMeasure (pinPlus (Term.base (disKin th ct T .F1 x Q μr) R))) ε
    exact h8.trans (congrArg _ z1)
  | .F2 =>
    have h8 := treeValue_catEarsCtCurrentLeftFG_F2 f g (Equiv.refl _) (Equiv.refl _)
      (disKin th ct T .F1 x Q μr) rfl R hT hx0 hx1 hε
    exact h8.trans (congrArg₂ (· + ·) (congrArg _ z1) z2)

/-- **[R.15a.3.E.h2x19b]** The `ε = 0` tree value of `catEarsCtCurrentRightFG f g` is the integral of tree cut 1
of `catEarsFG g f` (S9 T3, ratio `1`). -/
theorem treeValue_zero_catEarsCtCurrentRightFG (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ)
    (R : MomentumRouting (catEarsCtCurrentRightFG f g)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base (disKin th ct T i x Q μr) R)
        false 0 0 ℓ η 0 ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μr) R))) =
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 g f) i x Q μr ℓ ∂fwdMeasure (catEarsFG g f).g := by
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  refine (tendsto_integral_termEvalDAt_of_tgtAdj (Term.base (disKin th ct T i x Q μr) R) rfl
    (fun h => by fin_cases h <;> simp) (fun v => by fin_cases v <;> simp) volume 0).limUnder_eq.trans ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ℓ =>
    termEvalDAt_catEarsCtCurrentRightFG_eq_tree f g (disKin th ct T i x Q μr) rfl R ℓ 0 0)) ?_
  exact integral_termEvalDAt_catEarsFGCut1 th ct T g f i x Q μr (routingCRtoTree f g R)

/-- **[R.15a.3.E.h2z1d] The dim-reg value of `catEarsCtCurrentRightFG f g`** (S8 with S9): the counterterm
coefficient times the S8 value [R.15a.3.E.h2z1a] of the integrals of tree cut 1 of `catEarsFG g f`. -/
theorem evalD_catEarsCtCurrentRightFG_eq_s8Value {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    evalD D (disExpr th ct T (catEarsCtCurrentRightFG f g) i x Q μr) ε =
      ct (.ctCurrent f 1) ε * s8Value i (f2Ratio (disKin th ct T .F1 x Q μr)) ε
        (∫ ℓ, disIntegrand th ct T (catEarsFGCut1 g f) .F1 x Q μr ℓ ∂fwdMeasure (catEarsFG g f).g)
        (∫ ℓ, disIntegrand th ct T (catEarsFGCut1 g f) .F2 x Q μr ℓ ∂fwdMeasure (catEarsFG g f).g) := by
  obtain ⟨R, -, h⟩ := evalD_disExpr_catEarsCtCurrentRightFG D ct T f g i x Q μr
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_tgtAdj R fun h => by fin_cases h <;> simp
  have hn : (catEarsCtCurrentRightFG f g).g.gPower -
      2 * ctOrderSum (Γ := catEarsCtCurrentRightFG f g) = 0 := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_three, VertexKind.gPower, VertexKind.ctOrder]
  have hb : ({ Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R } : Term _) =
      Term.base (disKin th ct T i x Q μr) R := by rw [hu]; rfl
  have hcf : FR.couplingFactor μr ε 0 = 1 := by simp [FR.couplingFactor]
  rw [h ε, hn, hcf, one_mul, hb]
  refine congrArg _ ?_
  have z1 := treeValue_zero_catEarsCtCurrentRightFG th ct T f g .F1 x Q μr R
  have z2 := treeValue_zero_catEarsCtCurrentRightFG th ct T f g .F2 x Q μr R
  match i with
  | .F1 =>
    have h8 := treeValue_catEarsCtCurrentRightFG_F1' f g (Equiv.refl _) (Equiv.refl _)
      (disKin th ct T .F1 x Q μr) rfl rfl R
      (pinMeasure (pinPlus (Term.base (disKin th ct T .F1 x Q μr) R))) ε
    exact h8.trans (congrArg _ z1)
  | .F2 =>
    have h8 := treeValue_catEarsCtCurrentRightFG_F2 f g (Equiv.refl _) (Equiv.refl _)
      (disKin th ct T .F1 x Q μr) rfl R hT hx0 hx1 hε
    exact h8.trans (congrArg₂ (· + ·) (congrArg _ z1) z2)

/-- **[R.15a.3.E.h2x19] S9** (B67): with the `3!·8!` labellings of each class ([R.15a.3.E.h2s13]), the
`ε = 0` tree values of the two `ctCurrent` skeletons of the ordered flavour pair `(f, g)` sum to
`+3!·8!·V_fg` ([R.15a.3.E.h2v7]; `f = g` included). -/
theorem card_mul_treeValue_zero_add_eq (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g))
    (R' : MomentumRouting (catEarsCtCurrentRightFG f g)) :
    ((labellings (catEarsCtCurrentLeftFG f g)).card : ℂ) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt
          (Term.base (disKin th ct T i x Q μr) R) false 0 0 ℓ η 0
            ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μr) R))) +
      ((labellings (catEarsCtCurrentRightFG f g)).card : ℂ) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt
          (Term.base (disKin th ct T i x Q μr) R') false 0 0 ℓ η 0
            ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μr) R'))) =
      ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) * catEarsTreeValueFG th ct T f g i x Q μr := by
  have hL : (labellings (catEarsCtCurrentLeftFG f g)).card = Nat.factorial 3 * Nat.factorial 8 :=
    card_labellings_catEarsCtRep f g 0
  have hR : (labellings (catEarsCtCurrentRightFG f g)).card = Nat.factorial 3 * Nat.factorial 8 :=
    card_labellings_catEarsCtRep f g 1
  rw [hL, hR, treeValue_zero_catEarsCtCurrentLeftFG, treeValue_zero_catEarsCtCurrentRightFG,
    ← mul_add, ← catEarsTreeValueFG_eq_cut_add_cut th ct T hT f g i hx0 hx1 Q μr]

/-- **[R.15a.3.E.h2z2] The `ctCurrent` part of the h2n sum** (S3(c), S8, S9; B67): for `ε ≠ 1`, the
counterterm part of the non-`Keep` `k = 2` sum is
`Σ_{f,g} ct(ctCurrent f 1)(ε) · 3!·8! · S8_i(ε; V_fg)`: for `F1` the S8 value is `2/(d−2) V_fg^{F1}`, for
`F2` it is `r (2/(d−2) − 1) V_fg^{F1} + V_fg^{F2}` ([R.15a.3.E.h2z1a]). No ordinary (N1) graph enters. -/
theorem sum_evalD_catEarsCt_eq_s8Value {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        evalD D (disExpr th ct T Γ i x Q μr) ε =
      ∑ f : Fin th.nf, ∑ g : Fin th.nf, ct (.ctCurrent f 1) ε *
        (((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
          s8Value i (f2Ratio (disKin th ct T .F1 x Q μr)) ε
            (catEarsTreeValueFG th ct T f g .F1 x Q μr) (catEarsTreeValueFG th ct T f g .F2 x Q μr)) := by
  rw [sum_evalD_catEarsCtCurrent_eq]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  rw [evalD_catEarsCtCurrentLeftFG_eq_s8Value D ct T hT f g i hx0 hx1 Q μr hε,
    evalD_catEarsCtCurrentRightFG_eq_s8Value D ct T hT f g i hx0 hx1 Q μr hε, ← mul_add, s8Value_add,
    ← catEarsTreeValueFG_eq_cut_add_cut th ct T hT f g .F1 hx0 hx1 Q μr,
    ← catEarsTreeValueFG_eq_cut_add_cut th ct T hT f g .F2 hx0 hx1 Q μr]
  ring

open Classical in
/-- **[R.15a.3.E.h2z3] The h2n sum near `ε = 0`** ([R.15a.3.E.h2n6] with [R.15a.3.E.h2z2]): for `ε ≠ 0` near
`0` the sum of [R.15a.3.E.h2n] is the explicit `ctCurrent` part plus the UV values of the ordinary
non-N2 graphs, on which nothing is assumed. -/
theorem eventually_sum_notKeep_remainderUVValueD_two_eq {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (Q μr : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
        ∑ f : Fin th.nf, ∑ g : Fin th.nf, ct (.ctCurrent f 1) ε *
          (((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
            s8Value i (f2Ratio (disKin th ct T .F1 x Q μr)) ε
              (catEarsTreeValueFG th ct T f g .F1 x Q μr)
              (catEarsTreeValueFG th ct T f g .F2 x Q μr)) +
        ∑ Γ ∈ (((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
            (fun Γ => GE.hasCt (Γ := Γ) = false ∧
              ((GE.routing Γ).any fun R => !(GE.uvSubsOf R).isEmpty) = true)).filter
            (fun Γ => ¬ catEarsN2 Γ),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε := by
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds zero_ne_one)
  filter_upwards [h1] with ε hε
  rw [sum_notKeep_remainderUVValueD_two_families,
    sum_evalD_catEarsCt_eq_s8Value radialDimReg ct T hT i hx0 hx1 Q μr hε]

end DISFact.CtGraphs
