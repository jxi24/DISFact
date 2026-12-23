import DISFact.Assembly.UVCatEarsRelabelFG
import DISFact.Assembly.UVCatEarsCtChainD

/-!
# [R.15a.3.E.h2w] `d`-dependence of the six two-flavour counterterm cat's ears trees

B67, E.h2 S8 for the skeletons `catEarsCt…FG`: the inputs of [R.15a.3.E.h2u16] decided on each
skeleton (no gluon, no single open chain, open chains with at most one photon vertex each, target at
`0`), transported to every labelling by [R.15a.3.E.h2p14]. Results per skeleton: the `F1`
pre-integrand at `d` is `2/(d − 2)` times its value at `4`; the general pre-integrand is
`−a(d) M + b(d) N` with `M`, `N` independent of `d`; and (given the `ε = 0` limits) the `η → 0⁺`
tree
value at `ε` is `2/(2 − 2ε)` times the one at `ε = 0`.
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w1] [R.15a.3.E.h2t6] with the pre-integrand ratio only at the hard splits the
tree reads** (`⟨dir, L, lsq, true⟩`), which is what [R.15a.3.E.h2p14] provides. -/
theorem limUnder_termEvalDAt_eq_mul' {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (μ : MeasureTheory.Measure (LoopMomenta Γ)) (ε c : ℂ)
    (hpre : ∀ L η, preIntegrandD t ⟨dir, L, lsq, true⟩ η (4 - 2 * ε) =
      c * preIntegrandD t ⟨dir, L, lsq, true⟩ η 4)
    (hex : ∀ ℓ η, ∃ L, Tendsto (fun e => ∫ m, LF.lfDamp (virtFree t) e m *
        (((hardMap t dir lsq ℓ m).2 : ℂ) *
          preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4))
        (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt t false dir lsq ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt t false dir lsq ℓ η ε ∂μ) =
      c * limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt t false dir lsq ℓ η 0 ∂μ) := by
  have hpt : ∀ ℓ η, termEvalDAt t false dir lsq ℓ η ε = c * termEvalDAt t false dir lsq ℓ η 0 := by
    intro ℓ η
    obtain ⟨L, hL⟩ := hex ℓ η
    have hm := minusValue_const_mul_of_tendsto (virtFree t) (fun m =>
      ((hardMap t dir lsq ℓ m).2 : ℂ) *
        preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4) c hL
    simp only [termEvalDAt, hpre, mul_zero, sub_zero, Bool.false_eq_true, ↓reduceIte]
    rw [show (fun m : FreeLoop t → ℝ => ((hardMap t dir lsq ℓ m).2 : ℂ) *
        (c * preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4)) =
        fun m => c * (((hardMap t dir lsq ℓ m).2 : ℂ) *
          preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η 4) from
      funext fun m => by ring, hm]
    ring
  obtain ⟨L, hL⟩ := hex0
  simp only [hpt, MeasureTheory.integral_const_mul]
  exact limUnder_const_mul_of_tendsto c hL

/-- **[R.15a.3.E.h2w2] `F1` scaling of a relabelled base term** (B67, S8): if its pre-integrand at
`H` equals that of the unrelabelled term at `H₀` (`dir = 0`) for every `d` ([R.15a.3.E.h2p14]) and
the skeleton satisfies the inputs of [R.15a.3.E.h2u16], then the `F1` pre-integrand at `d` is
`2/(d − 2)` times its value at `4`. -/
theorem preIntegrandD_relabel_F1_smul {Γ₀ : CutGraph nf} {σV : Equiv.Perm (Fin Γ₀.g.nV)}
    {σH : Equiv.Perm (Fin Γ₀.g.nH)} (k : Kin nf) (R : MomentumRouting (Γ₀.relabel σV σH))
    (H : HardSplit (Γ₀.relabel σV σH)) (H₀ : HardSplit Γ₀) (η : ℝ) (vT : Fin Γ₀.g.nV)
    (hun : ∀ d, preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R.unrelabel) H₀ η d)
    (hdir : H₀.dir = 0) (hk : k.pdf = none) (hi : k.i = .F1) (hg : ∀ h, Γ₀.g.field h ≠ .gluon)
    (hoc : openChain (Term.base k R.unrelabel) = none)
    (hch : (openChains (Term.base k R.unrelabel)).map
      (fun hss => hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ₀) hs)) = some false)
    (hT : (List.finRange Γ₀.g.nV).find? (fun v => Γ₀.g.kind v == .target) = some vT) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d = 2 / (d - 2) * preIntegrandD (Term.base k R) H η 4 := by
  rw [hun d, hun 4]
  cases hc : openChains (Term.base k R.unrelabel) with
  | none => simp [hc] at hch
  | some hss =>
    have hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ₀) hs)) = false := by
      simpa [hc] using hch
    exact preIntegrandD_F1_eq_smul_of_dir_zero _ hdir η d hg hss vT (by simpa [Term.base] using hk)
      hoc hc hT (by rw [Term.factorTerm_base]; exact hi) hp

/-- **[R.15a.3.E.h2w3] Projector form of a relabelled base term** (B67, S8, the `F2` input): under
the hypotheses of [R.15a.3.E.h2w2] without `F1`, the pre-integrand is `−a(d) M + b(d) N` with
`M`, `N` independent of `d` (`a`, `b` the photon-projector split of [GE.E24t]). -/
theorem preIntegrandD_relabel_split {Γ₀ : CutGraph nf} {σV : Equiv.Perm (Fin Γ₀.g.nV)}
    {σH : Equiv.Perm (Fin Γ₀.g.nH)} (k : Kin nf) (R : MomentumRouting (Γ₀.relabel σV σH))
    (H : HardSplit (Γ₀.relabel σV σH)) (H₀ : HardSplit Γ₀) (η : ℝ) (vT : Fin Γ₀.g.nV)
    (hun : ∀ d, preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R.unrelabel) H₀ η d)
    (hdir : H₀.dir = 0) (hk : k.pdf = none) (hg : ∀ h, Γ₀.g.field h ≠ .gluon)
    (hoc : openChain (Term.base k R.unrelabel) = none)
    (hch : (openChains (Term.base k R.unrelabel)).map
      (fun hss => hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ₀) hs)) = some false)
    (hT : (List.finRange Γ₀.g.nV).find? (fun v => Γ₀.g.kind v == .target) = some vT) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) H η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  cases hc : openChains (Term.base k R.unrelabel) with
  | none => simp [hc] at hch
  | some hss =>
    have hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ₀) hs)) = false := by
      simpa [hc] using hch
    obtain ⟨M, N, hMN⟩ := preIntegrandMCD_split (Term.base k R.unrelabel) H₀ η hss vT hc hT
    refine ⟨M, N, fun d => ?_⟩
    rw [hun d, preIntegrandD_eq_MCD _ _ _ _ (by simpa [Term.base] using hk) hoc,
      hMN d (chainMatMD_eq_four_of_dir_zero _ hdir η d hg hss hp), Term.factorTerm_base]
    rfl
/-- **[R.15a.3.E.h2w10] Target cover** (B67, S8): every line ends on the target, or ends at a
two-valent vertex whose other line ends on the target. Then every loop momentum flows through a
target leg. -/
def TgtCover (Γ : CutGraph nf) : Prop :=
  ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
    ∃ h', h' ≠ Γ.g.pair h ∧ Γ.g.vtx h' = Γ.g.vtx (Γ.g.pair h) ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h')) = .target ∧
      ∀ x, Γ.g.vtx x = Γ.g.vtx (Γ.g.pair h) → x = Γ.g.pair h ∨ x = h'

/-- **[R.15a.3.E.h2w11]** On a target-covered graph no loop of a base term is a virtual free loop
([GE.E29g]): the coordinate half-edge of each loop, or its partner through the two-valent vertex,
is a target leg. -/
theorem virtFree_base_of_tgtCover {Γ : CutGraph nf} (hT : TgtCover Γ) (k : Kin nf)
    (R : MomentumRouting Γ) (j : FreeLoop (Term.base k R)) :
    virtFree (Term.base k R) j = false := by
  have hc := congrFun (R.coord_loop j.1) j.1
  simp only [Pi.single_eq_same] at hc
  have ht : tgtLoop (Term.base k R) j.1 = true := by
    simp only [tgtLoop, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    change ∃ x, Γ.g.kind (Γ.g.vtx x) = .target ∧ ¬ R.loopCoeff x j.1 = 0
    rcases hT (R.coord j.1) with h | h | ⟨h', hne, hv, ht', hall⟩
    · exact ⟨_, h, by rw [hc]; decide⟩
    · exact ⟨_, h, by rw [R.pair_loop]; simp [hc]⟩
    · have hset : Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair (R.coord j.1))) =
          {Γ.g.pair (R.coord j.1), h'} := by
        ext x
        simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hall x, by rintro (rfl | rfl) <;> simp [hv]⟩
      have hs := congrFun (R.cons_loop (Γ.g.vtx (Γ.g.pair (R.coord j.1)))) j.1
      rw [hset, Finset.sum_pair (Ne.symm hne)] at hs
      simp only [Pi.add_apply, Pi.zero_apply, R.pair_loop, Pi.neg_apply, hc] at hs
      refine ⟨_, ht', ?_⟩
      rw [R.pair_loop]; simp only [Pi.neg_apply]; omega
  simp [virtFree, ht]

/-- **[R.15a.3.E.h2w12]** Target cover is invariant under relabelling ([GE.E33y]). -/
theorem tgtCover_relabel {Γ : CutGraph nf} (hT : TgtCover Γ) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : TgtCover (Γ.relabel σV σH) := by
  intro h
  rcases hT (σH.symm h) with h1 | h1 | ⟨h', hne, hv, ht', hall⟩
  · exact .inl (by simpa [CutGraph.relabel] using h1)
  · exact .inr (.inl (by simpa [CutGraph.relabel] using h1))
  · refine .inr (.inr ⟨σH h', ?_, ?_, ?_, fun x hx => ?_⟩)
    · simpa [CutGraph.relabel] using hne
    · simp [CutGraph.relabel, hv]
    · simpa [CutGraph.relabel] using ht'
    · simp only [CutGraph.relabel, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hx
      rcases hall _ hx with h2 | h2
      · exact .inl (by simp only [CutGraph.relabel, ← h2]; exact (σH.apply_symm_apply x).symm)
      · exact .inr (by rw [← h2]; exact (σH.apply_symm_apply x).symm)

/-- **[R.15a.3.E.h2w13]** Without virtual free loops the damping factor is `1`, so the `l⁻` limit of
[R.15a.3.E.h2t6] (`hex`) exists. -/
theorem hex_of_virtFree {Γ : CutGraph nf} (t : Term Γ) (hv : ∀ j, virtFree t j = false)
    (F : (FreeLoop t → ℝ) → ℂ) :
    ∃ L, Tendsto (fun e => ∫ m, LF.lfDamp (virtFree t) e m * F m) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  ⟨_, by simp only [LF.lfDamp, hv, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one,
    one_mul]; exact tendsto_const_nhds⟩


/-- **[R.15a.3.E.h2w4a] Inputs of [R.15a.3.E.h2u16] for `catEarsCtCurrentLeftFG`**: no gluon line,
target at
`0`, and for every routing no single open chain and open chains with at most one photon vertex
each. -/
theorem catEarsCtCurrentLeftFG_ctInputs (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none) :
    (∀ h, (catEarsCtCurrentLeftFG f g).g.field h ≠ .gluon) ∧
      (List.finRange (catEarsCtCurrentLeftFG f g).g.nV).find?
        (fun v => (catEarsCtCurrentLeftFG f g).g.kind v == .target) = some 0 ∧
      ∀ R : MomentumRouting (catEarsCtCurrentLeftFG f g), openChain (Term.base k R) = none ∧
        (openChains (Term.base k R)).map (fun hss => hss.any fun hs =>
          decide (2 ≤ photonCount (Γ := catEarsCtCurrentLeftFG f g) hs)) = some false := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨fun h => by fin_cases h <;> simp, by simp [List.finRange_succ], fun R => ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  · simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4,
      photonCount]

/-- **[R.15a.3.E.h2w4b] `F1` scaling for `catEarsCtCurrentLeftFG`** (B67, S8): for every labelling,
the `F1`
pre-integrand at the tree's hard split is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_catEarsCtCurrentLeftFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtCurrentLeftFG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      2 / (d - 2) * preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtCurrentLeftFG_ctInputs f g k hk
  exact preIntegrandD_relabel_F1_smul k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtCurrentLeftFG_unrelabel f g σV σH k hk R L η) rfl hk hi hg (hR _).1 (hR
      _).2 hT d

/-- **[R.15a.3.E.h2w4c] Projector form for `catEarsCtCurrentLeftFG`** (B67, S8, `F2` input): for
every
labelling the pre-integrand at the tree's hard split is `−a(d) M + b(d) N`, `M`, `N` free of `d`. -/
theorem preIntegrandD_catEarsCtCurrentLeftFG_split (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtCurrentLeftFG f g)) (η : ℝ) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtCurrentLeftFG_ctInputs f g k hk
  exact preIntegrandD_relabel_split k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtCurrentLeftFG_unrelabel f g σV σH k hk R L η) rfl hk hg (hR _).1 (hR
      _).2 hT

/-- **[R.15a.3.E.h2w4e] `catEarsCtCurrentLeftFG` is target-covered** ([R.15a.3.E.h2w10]). -/
theorem tgtCover_catEarsCtCurrentLeftFG (f g : Fin nf) : TgtCover (catEarsCtCurrentLeftFG f g) := by
  intro h; fin_cases h <;> simp

/-- **[R.15a.3.E.h2w4d] `F1` tree value of `catEarsCtCurrentLeftFG` at `ε`** (B67, S8): given the
`η → 0⁺`
limit at `ε = 0` (`hex0`; the `l⁻` limits exist by [R.15a.3.E.h2w13]), the `η → 0⁺` tree value at
`ε` is `2/(2 − 2ε)` times the
one at `ε = 0`, for every labelling. -/
theorem treeValue_catEarsCtCurrentLeftFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtCurrentLeftFG f g).relabel σV σH))) (ε : ℂ)
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          :=
  limUnder_termEvalDAt_eq_mul' (Term.base k R) 0 0 μ ε _
    (fun L η => preIntegrandD_catEarsCtCurrentLeftFG_F1 f g σV σH k hk hi R L η _)
    (fun _ _ => hex_of_virtFree _ (virtFree_base_of_tgtCover
      (tgtCover_relabel (tgtCover_catEarsCtCurrentLeftFG f g) σV σH) k R) _) hex0

/-- **[R.15a.3.E.h2w5a] Inputs of [R.15a.3.E.h2u16] for `catEarsCtCurrentRightFG`**: no gluon line,
target at
`0`, and for every routing no single open chain and open chains with at most one photon vertex
each. -/
theorem catEarsCtCurrentRightFG_ctInputs (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none) :
    (∀ h, (catEarsCtCurrentRightFG f g).g.field h ≠ .gluon) ∧
      (List.finRange (catEarsCtCurrentRightFG f g).g.nV).find?
        (fun v => (catEarsCtCurrentRightFG f g).g.kind v == .target) = some 0 ∧
      ∀ R : MomentumRouting (catEarsCtCurrentRightFG f g), openChain (Term.base k R) = none ∧
        (openChains (Term.base k R)).map (fun hss => hss.any fun hs =>
          decide (2 ≤ photonCount (Γ := catEarsCtCurrentRightFG f g) hs)) = some false := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨fun h => by fin_cases h <;> simp, by simp [List.finRange_succ], fun R => ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  · simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4,
      photonCount]

/-- **[R.15a.3.E.h2w5b] `F1` scaling for `catEarsCtCurrentRightFG`** (B67, S8): for every
labelling, the `F1`
pre-integrand at the tree's hard split is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_catEarsCtCurrentRightFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtCurrentRightFG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      2 / (d - 2) * preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtCurrentRightFG_ctInputs f g k hk
  exact preIntegrandD_relabel_F1_smul k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtCurrentRightFG_unrelabel f g σV σH k hk R L η) rfl hk hi hg (hR _).1
      (hR _).2 hT d

/-- **[R.15a.3.E.h2w5c] Projector form for `catEarsCtCurrentRightFG`** (B67, S8, `F2` input): for
every
labelling the pre-integrand at the tree's hard split is `−a(d) M + b(d) N`, `M`, `N` free of `d`. -/
theorem preIntegrandD_catEarsCtCurrentRightFG_split (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtCurrentRightFG f g)) (η : ℝ) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtCurrentRightFG_ctInputs f g k hk
  exact preIntegrandD_relabel_split k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtCurrentRightFG_unrelabel f g σV σH k hk R L η) rfl hk hg (hR _).1 (hR
      _).2 hT

/-- **[R.15a.3.E.h2w5e] `catEarsCtCurrentRightFG` is target-covered** ([R.15a.3.E.h2w10]). -/
theorem tgtCover_catEarsCtCurrentRightFG (f g : Fin nf) : TgtCover (catEarsCtCurrentRightFG f g) :=
  by
  intro h; fin_cases h <;> simp

/-- **[R.15a.3.E.h2w5d] `F1` tree value of `catEarsCtCurrentRightFG` at `ε`** (B67, S8): given the
`η → 0⁺`
limit at `ε = 0` (`hex0`; the `l⁻` limits exist by [R.15a.3.E.h2w13]), the `η → 0⁺` tree value at
`ε` is `2/(2 − 2ε)` times the
one at `ε = 0`, for every labelling. -/
theorem treeValue_catEarsCtCurrentRightFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtCurrentRightFG f g).relabel σV σH))) (ε : ℂ)
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          :=
  limUnder_termEvalDAt_eq_mul' (Term.base k R) 0 0 μ ε _
    (fun L η => preIntegrandD_catEarsCtCurrentRightFG_F1 f g σV σH k hk hi R L η _)
    (fun _ _ => hex_of_virtFree _ (virtFree_base_of_tgtCover
      (tgtCover_relabel (tgtCover_catEarsCtCurrentRightFG f g) σV σH) k R) _) hex0

/-- **[R.15a.3.E.h2w6a] Inputs of [R.15a.3.E.h2u16] for `catEarsCtQuarkLeftFG`**: no gluon line,
target at
`0`, and for every routing no single open chain and open chains with at most one photon vertex
each. -/
theorem catEarsCtQuarkLeftFG_ctInputs (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none) :
    (∀ h, (catEarsCtQuarkLeftFG f g).g.field h ≠ .gluon) ∧
      (List.finRange (catEarsCtQuarkLeftFG f g).g.nV).find?
        (fun v => (catEarsCtQuarkLeftFG f g).g.kind v == .target) = some 0 ∧
      ∀ R : MomentumRouting (catEarsCtQuarkLeftFG f g), openChain (Term.base k R) = none ∧
        (openChains (Term.base k R)).map (fun hss => hss.any fun hs =>
          decide (2 ≤ photonCount (Γ := catEarsCtQuarkLeftFG f g) hs)) = some false := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨fun h => by fin_cases h <;> simp, by simp [List.finRange_succ], fun R => ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  · simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4,
      photonCount]

/-- **[R.15a.3.E.h2w6b] `F1` scaling for `catEarsCtQuarkLeftFG`** (B67, S8): for every labelling,
the `F1`
pre-integrand at the tree's hard split is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_catEarsCtQuarkLeftFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      2 / (d - 2) * preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeftFG_ctInputs f g k hk
  exact preIntegrandD_relabel_F1_smul k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkLeftFG_unrelabel f g σV σH k hk R L η) rfl hk hi hg (hR _).1 (hR
      _).2 hT d

/-- **[R.15a.3.E.h2w6c] Projector form for `catEarsCtQuarkLeftFG`** (B67, S8, `F2` input): for every
labelling the pre-integrand at the tree's hard split is `−a(d) M + b(d) N`, `M`, `N` free of `d`. -/
theorem preIntegrandD_catEarsCtQuarkLeftFG_split (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (η : ℝ) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeftFG_ctInputs f g k hk
  exact preIntegrandD_relabel_split k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkLeftFG_unrelabel f g σV σH k hk R L η) rfl hk hg (hR _).1 (hR _).2
      hT

/-- **[R.15a.3.E.h2w6e] `catEarsCtQuarkLeftFG` is target-covered** ([R.15a.3.E.h2w10]). -/
theorem tgtCover_catEarsCtQuarkLeftFG (f g : Fin nf) : TgtCover (catEarsCtQuarkLeftFG f g) := by
  intro h; fin_cases h <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ]

/-- **[R.15a.3.E.h2w6d] `F1` tree value of `catEarsCtQuarkLeftFG` at `ε`** (B67, S8): given the `η
→ 0⁺`
limit at `ε = 0` (`hex0`; the `l⁻` limits exist by [R.15a.3.E.h2w13]), the `η → 0⁺` tree value at
`ε` is `2/(2 − 2ε)` times the
one at `ε = 0`, for every labelling. -/
theorem treeValue_catEarsCtQuarkLeftFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkLeftFG f g).relabel σV σH))) (ε : ℂ)
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          :=
  limUnder_termEvalDAt_eq_mul' (Term.base k R) 0 0 μ ε _
    (fun L η => preIntegrandD_catEarsCtQuarkLeftFG_F1 f g σV σH k hk hi R L η _)
    (fun _ _ => hex_of_virtFree _ (virtFree_base_of_tgtCover
      (tgtCover_relabel (tgtCover_catEarsCtQuarkLeftFG f g) σV σH) k R) _) hex0

/-- **[R.15a.3.E.h2w7a] Inputs of [R.15a.3.E.h2u16] for `catEarsCtQuarkLeft'FG`**: no gluon line,
target at
`0`, and for every routing no single open chain and open chains with at most one photon vertex
each. -/
theorem catEarsCtQuarkLeft'FG_ctInputs (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none) :
    (∀ h, (catEarsCtQuarkLeft'FG f g).g.field h ≠ .gluon) ∧
      (List.finRange (catEarsCtQuarkLeft'FG f g).g.nV).find?
        (fun v => (catEarsCtQuarkLeft'FG f g).g.kind v == .target) = some 0 ∧
      ∀ R : MomentumRouting (catEarsCtQuarkLeft'FG f g), openChain (Term.base k R) = none ∧
        (openChains (Term.base k R)).map (fun hss => hss.any fun hs =>
          decide (2 ≤ photonCount (Γ := catEarsCtQuarkLeft'FG f g) hs)) = some false := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨fun h => by fin_cases h <;> simp, by simp [List.finRange_succ], fun R => ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  · simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4,
      photonCount]

/-- **[R.15a.3.E.h2w7b] `F1` scaling for `catEarsCtQuarkLeft'FG`** (B67, S8): for every labelling,
the `F1`
pre-integrand at the tree's hard split is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_catEarsCtQuarkLeft'FG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      2 / (d - 2) * preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeft'FG_ctInputs f g k hk
  exact preIntegrandD_relabel_F1_smul k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel f g σV σH k hk R L η) rfl hk hi hg (hR _).1 (hR
      _).2 hT d

/-- **[R.15a.3.E.h2w7c] Projector form for `catEarsCtQuarkLeft'FG`** (B67, S8, `F2` input): for
every
labelling the pre-integrand at the tree's hard split is `−a(d) M + b(d) N`, `M`, `N` free of `d`. -/
theorem preIntegrandD_catEarsCtQuarkLeft'FG_split (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (η : ℝ) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkLeft'FG_ctInputs f g k hk
  exact preIntegrandD_relabel_split k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel f g σV σH k hk R L η) rfl hk hg (hR _).1 (hR
      _).2 hT

/-- **[R.15a.3.E.h2w7e] `catEarsCtQuarkLeft'FG` is target-covered** ([R.15a.3.E.h2w10]). -/
theorem tgtCover_catEarsCtQuarkLeft'FG (f g : Fin nf) : TgtCover (catEarsCtQuarkLeft'FG f g) := by
  intro h; fin_cases h <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ]

/-- **[R.15a.3.E.h2w7d] `F1` tree value of `catEarsCtQuarkLeft'FG` at `ε`** (B67, S8): given the `η
→ 0⁺`
limit at `ε = 0` (`hex0`; the `l⁻` limits exist by [R.15a.3.E.h2w13]), the `η → 0⁺` tree value at
`ε` is `2/(2 − 2ε)` times the
one at `ε = 0`, for every labelling. -/
theorem treeValue_catEarsCtQuarkLeft'FG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkLeft'FG f g).relabel σV σH))) (ε : ℂ)
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          :=
  limUnder_termEvalDAt_eq_mul' (Term.base k R) 0 0 μ ε _
    (fun L η => preIntegrandD_catEarsCtQuarkLeft'FG_F1 f g σV σH k hk hi R L η _)
    (fun _ _ => hex_of_virtFree _ (virtFree_base_of_tgtCover
      (tgtCover_relabel (tgtCover_catEarsCtQuarkLeft'FG f g) σV σH) k R) _) hex0

/-- **[R.15a.3.E.h2w8a] Inputs of [R.15a.3.E.h2u16] for `catEarsCtQuarkRightFG`**: no gluon line,
target at
`0`, and for every routing no single open chain and open chains with at most one photon vertex
each. -/
theorem catEarsCtQuarkRightFG_ctInputs (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none) :
    (∀ h, (catEarsCtQuarkRightFG f g).g.field h ≠ .gluon) ∧
      (List.finRange (catEarsCtQuarkRightFG f g).g.nV).find?
        (fun v => (catEarsCtQuarkRightFG f g).g.kind v == .target) = some 0 ∧
      ∀ R : MomentumRouting (catEarsCtQuarkRightFG f g), openChain (Term.base k R) = none ∧
        (openChains (Term.base k R)).map (fun hss => hss.any fun hs =>
          decide (2 ≤ photonCount (Γ := catEarsCtQuarkRightFG f g) hs)) = some false := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨fun h => by fin_cases h <;> simp, by simp [List.finRange_succ], fun R => ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  · simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4,
      photonCount]

/-- **[R.15a.3.E.h2w8b] `F1` scaling for `catEarsCtQuarkRightFG`** (B67, S8): for every labelling,
the `F1`
pre-integrand at the tree's hard split is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_catEarsCtQuarkRightFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRightFG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      2 / (d - 2) * preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRightFG_ctInputs f g k hk
  exact preIntegrandD_relabel_F1_smul k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkRightFG_unrelabel f g σV σH k hk R L η) rfl hk hi hg (hR _).1 (hR
      _).2 hT d

/-- **[R.15a.3.E.h2w8c] Projector form for `catEarsCtQuarkRightFG`** (B67, S8, `F2` input): for
every
labelling the pre-integrand at the tree's hard split is `−a(d) M + b(d) N`, `M`, `N` free of `d`. -/
theorem preIntegrandD_catEarsCtQuarkRightFG_split (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRightFG f g)) (η : ℝ) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRightFG_ctInputs f g k hk
  exact preIntegrandD_relabel_split k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkRightFG_unrelabel f g σV σH k hk R L η) rfl hk hg (hR _).1 (hR
      _).2 hT

/-- **[R.15a.3.E.h2w8e] `catEarsCtQuarkRightFG` is target-covered** ([R.15a.3.E.h2w10]). -/
theorem tgtCover_catEarsCtQuarkRightFG (f g : Fin nf) : TgtCover (catEarsCtQuarkRightFG f g) := by
  intro h; fin_cases h <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ]

/-- **[R.15a.3.E.h2w8d] `F1` tree value of `catEarsCtQuarkRightFG` at `ε`** (B67, S8): given the `η
→ 0⁺`
limit at `ε = 0` (`hex0`; the `l⁻` limits exist by [R.15a.3.E.h2w13]), the `η → 0⁺` tree value at
`ε` is `2/(2 − 2ε)` times the
one at `ε = 0`, for every labelling. -/
theorem treeValue_catEarsCtQuarkRightFG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkRightFG f g).relabel σV σH))) (ε : ℂ)
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          :=
  limUnder_termEvalDAt_eq_mul' (Term.base k R) 0 0 μ ε _
    (fun L η => preIntegrandD_catEarsCtQuarkRightFG_F1 f g σV σH k hk hi R L η _)
    (fun _ _ => hex_of_virtFree _ (virtFree_base_of_tgtCover
      (tgtCover_relabel (tgtCover_catEarsCtQuarkRightFG f g) σV σH) k R) _) hex0

/-- **[R.15a.3.E.h2w9a] Inputs of [R.15a.3.E.h2u16] for `catEarsCtQuarkRight'FG`**: no gluon line,
target at
`0`, and for every routing no single open chain and open chains with at most one photon vertex
each. -/
theorem catEarsCtQuarkRight'FG_ctInputs (f g : Fin nf) (k : Kin nf) (hk : k.pdf = none) :
    (∀ h, (catEarsCtQuarkRight'FG f g).g.field h ≠ .gluon) ∧
      (List.finRange (catEarsCtQuarkRight'FG f g).g.nV).find?
        (fun v => (catEarsCtQuarkRight'FG f g).g.kind v == .target) = some 0 ∧
      ∀ R : MomentumRouting (catEarsCtQuarkRight'FG f g), openChain (Term.base k R) = none ∧
        (openChains (Term.base k R)).map (fun hss => hss.any fun hs =>
          decide (2 ≤ photonCount (Γ := catEarsCtQuarkRight'FG f g) hs)) = some false := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
    fun _ _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨fun h => by fin_cases h <;> simp, by simp [List.finRange_succ], fun R => ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.filter, hk]
    split <;> rfl
  · simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4,
      photonCount]

/-- **[R.15a.3.E.h2w9b] `F1` scaling for `catEarsCtQuarkRight'FG`** (B67, S8): for every labelling,
the `F1`
pre-integrand at the tree's hard split is `2/(d − 2)` times its value at `d = 4`. -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      2 / (d - 2) * preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRight'FG_ctInputs f g k hk
  exact preIntegrandD_relabel_F1_smul k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkRight'FG_unrelabel f g σV σH k hk R L η) rfl hk hi hg (hR _).1 (hR
      _).2 hT d

/-- **[R.15a.3.E.h2w9c] Projector form for `catEarsCtQuarkRight'FG`** (B67, S8, `F2` input): for
every
labelling the pre-integrand at the tree's hard split is `−a(d) M + b(d) N`, `M`, `N` free of `d`. -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_split (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (η : ℝ) :
    ∃ M N : ℂ, ∀ d : ℂ, preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      -(photonSplit d k.projectorP k.q k.Q k.i).1 * M +
        (photonSplit d k.projectorP k.q k.Q k.i).2 * N := by
  obtain ⟨hg, hT, hR⟩ := catEarsCtQuarkRight'FG_ctInputs f g k hk
  exact preIntegrandD_relabel_split k R ⟨0, L, 0, true⟩ ⟨0, L, 0, true⟩ η 0
    (preIntegrandD_catEarsCtQuarkRight'FG_unrelabel f g σV σH k hk R L η) rfl hk hg (hR _).1 (hR
      _).2 hT

/-- **[R.15a.3.E.h2w9e] `catEarsCtQuarkRight'FG` is target-covered** ([R.15a.3.E.h2w10]). -/
theorem tgtCover_catEarsCtQuarkRight'FG (f g : Fin nf) : TgtCover (catEarsCtQuarkRight'FG f g) := by
  intro h; fin_cases h <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ]

/-- **[R.15a.3.E.h2w9d] `F1` tree value of `catEarsCtQuarkRight'FG` at `ε`** (B67, S8): given the
`η → 0⁺`
limit at `ε = 0` (`hex0`; the `l⁻` limits exist by [R.15a.3.E.h2w13]), the `η → 0⁺` tree value at
`ε` is `2/(2 − 2ε)` times the
one at `ε = 0`, for every labelling. -/
theorem treeValue_catEarsCtQuarkRight'FG_F1 (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hi : k.i = .F1) (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (μ : MeasureTheory.Measure (LoopMomenta ((catEarsCtQuarkRight'FG f g).relabel σV σH))) (ε : ℂ)
    (hex0 : ∃ L, Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂μ) =
      2 / ((4 - 2 * ε) - 2) *
        limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η 0 ∂μ)
          :=
  limUnder_termEvalDAt_eq_mul' (Term.base k R) 0 0 μ ε _
    (fun L η => preIntegrandD_catEarsCtQuarkRight'FG_F1 f g σV σH k hk hi R L η _)
    (fun _ _ => hex_of_virtFree _ (virtFree_base_of_tgtCover
      (tgtCover_relabel (tgtCover_catEarsCtQuarkRight'FG f g) σV σH) k R) _) hex0

end DISFact.CtGraphs
