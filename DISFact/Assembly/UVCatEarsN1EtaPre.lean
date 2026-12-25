import DISFact.Assembly.UVCatEarsN1EtaLabel
import DISFact.Assembly.UVCatEarsN1EtaPoint

/-!
# [R.15a.3.E.h2y26] N1c-η: the loop form of the pre-integrand of the N1 graphs

The hypothesis `hform` of [R.15a.3.E.h2y20d] at `d = 4`, `ξ = 1`, `l_reg² = 0`, on every labelling and routing
of `catEarsVertexLeftFG` and `catEarsVertexRightFG`:

* [h2y26a] the several-chain pre-integrand at `d = 4` as a sum over (assignment, photon mode or index);
* [h2y26b] the chain without the gluon is a constant matrix;
* [h2y26c] the target factor does not depend on the vertex loop;
* [h2y26d] the loop data `x`, `r`, `E`, `c` and the blob weight as functions of the plus components;
* [h2y26e] the loop form, abstract in the graph; [h2y26f] on the N1 labellings.
-/

namespace DISFact.GE

open Chain Finset

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y26a]** Photon mode of the summation index: `none` is the `P P` part, `some ρ` the
metric part at the photon index `ρ`. -/
def phMode : Option (Fin 4) → PhotonMode
  | none => .momenta
  | some _ => .metric

/-- **[R.15a.3.E.h2y26a]** -/
theorem phMode_spec (ρ : Option (Fin 4)) :
    (phMode ρ = .momenta ∧ ρ = none) ∨ (phMode ρ = .metric ∧ ρ.isSome = true) := by
  cases ρ <;> simp [phMode]

/-- **[R.15a.3.E.h2y26a]** Weight of the photon mode at `d = 4` ([GE.E23b] and the metric). -/
noncomputable def phWt (k : Kin nf) : Option (Fin 4) → ℂ
  | none => (photonSplit 4 k.projectorP k.q k.Q k.i).2
  | some ρ => -(photonSplit 4 k.projectorP k.q k.Q k.i).1 * DiracModel4.η ρ

/-- **[R.15a.3.E.h2y26a]** Labelling factor, `1/(4π)` and loop sign of [GE.E26b]. -/
noncomputable def mcdPref (Γ : CutGraph nf) : ℂ :=
  1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)

/-- **[R.15a.3.E.h2y26a]** The summation indices: assignments and photon mode or index. -/
noncomputable def mcdIdx (Γ : CutGraph nf) : Finset (Assign Γ × Option (Fin 4)) :=
  (Finset.univ.filter fun σ : Assign Γ => tgtSpinOnly σ) ×ˢ Finset.univ

/-- **[R.15a.3.E.h2y26a] The several-chain pre-integrand at `d = 4` with two chains**, one photon vertex
on each, as one sum over assignments and photon mode or index. -/
theorem preIntegrandMCD_eq_sum_two (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ)
    {hss : List (List (Fin Γ.g.nH))} {vT : Fin Γ.g.nV} {c₁ c₂ : List (Fin Γ.g.nH)}
    (hoc : openChains (Term.base k R) = some hss) (hp : hss.Perm [c₁, c₂])
    (hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (h1 : photonCount (Γ := Γ) c₁ < 2) (h2 : photonCount (Γ := Γ) c₂ < 2) :
    preIntegrandMCD (Term.base k R) H η 4 = ∑ i ∈ mcdIdx Γ,
      mcdPref Γ * phWt k i.2 * colorFactorD (Term.base k R) i.1 *
        targetFactor (Term.base k R) i.1 H.loops vT *
        (chainEntryD (chainMatMD (Term.base k R) H η 4 (phMode i.2) c₁
            (fun h => spin4 (Γ.g.field h) (i.1 h).1) i.2) i.1 c₁ *
          chainEntryD (chainMatMD (Term.base k R) H η 4 (phMode i.2) c₂
            (fun h => spin4 (Γ.g.field h) (i.1 h).1) i.2) i.1 c₂) := by
  have hany : (hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false := by
    rw [List.any_eq_false]
    intro hs h
    have : hs = c₁ ∨ hs = c₂ := by simpa using hp.mem_iff.1 h
    rcases this with rfl | rfl
    · simpa using Nat.le_of_lt_succ h1
    · simpa using Nat.le_of_lt_succ h2
  have hprod : ∀ F : List (Fin Γ.g.nH) → ℂ, (hss.map F).prod = F c₁ * F c₂ := fun F =>
    (hp.map F).prod_eq.trans (by simp)
  unfold preIntegrandMCD
  rw [hoc, hv, mcdIdx, Finset.sum_product]
  simp only [multiChainAmpD, hany, Bool.false_eq_true, ↓reduceIte, hprod, Term.factorTerm_base]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_option]
  simp only [phMode, phWt, mcdPref, Finset.mul_sum, mul_add, Term.base]
  rw [add_comm]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun ρ _ => by ring)

/-- **[R.15a.3.E.h2y26b]** Constant of the chain with only a photon vertex. -/
noncomputable def photonConst (k : Kin nf) (b : Fin Γ.g.nH) (f : Fin nf) : ℂ :=
  sideConj (Γ.side (Γ.g.vtx b)) (Complex.I * 1 * (k.charge f : ℂ))

/-- **[R.15a.3.E.h2y26b] The chain `target – photon vertex – target` is a constant matrix:** no
propagator, no loop momentum, no `η`, no `d`. -/
theorem chainMatMD_photon {g h0 b : Fin Γ.g.nH} (hG : OneGluon Γ g) (k : Kin nf)
    (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) {f : Fin nf}
    (kb : Γ.g.kind (Γ.g.vtx b) = .current f) (n1 : Γ.g.vtx b ≠ Γ.g.vtx g)
    (n2 : Γ.g.vtx b ≠ Γ.g.vtx (Γ.g.pair g)) (t0 : Γ.g.kind (Γ.g.vtx h0) = .target)
    (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target) (μT : Fin Γ.g.nH → Fin 4) (pm : PhotonMode)
    (ρ : Option (Fin 4)) (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    chainMatMD (Term.base k R) H η d pm [h0, b] μT ρ =
      photonConst k b f • DiracModel4.γ (chainPhotonVec k ρ) := by
  have hreps : tgtGluonReps (Γ := Γ) = [] ∧ chainGluonReps (Γ := Γ) [h0, b] = [] := by
    rcases lt_or_gt_of_ne hG.ne with h | h
    · obtain ⟨r1, -, r3⟩ := hG.symm.reps (by rwa [Γ.g.pair_invol]) [h0, b]
      exact ⟨r1, r3 (by simpa using n2)⟩
    · obtain ⟨r1, -, r3⟩ := hG.reps h [h0, b]
      exact ⟨r1, r3 (by simpa using n1)⟩
  obtain ⟨r1, r3⟩ := hreps
  have q0 := quarkLineD_tgt k R H η h0 (.inl t0)
  have qb := quarkLineD_tgt k R H η b (.inr tb)
  have vb := vertexLineD_current_eq (Term.base k R) pm [] kb
  have nb := ctVertexLineD_eq_nil (Term.base k R) H pm b (by simp [kb]) (by simp [kb])
  have hkin : (Term.base k R).kin = k := rfl
  have e : chainMatMD (Term.base k R) H η d pm [h0, b] μT ρ =
      flatMatD H d [(photonConst k b f, [Atom.vec (chainPhotonVec k ρ)])] := by
    unfold chainMatMD
    rw [r3]
    rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, hs⟩
    · simp [List.sections, chainLineD, chainElemsD, r1, q0, qb, vb, nb, fmul, fone, fsmul,
        chainPhotonVec, phWord, photonConst, hkin]
    · obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 hs
      simp [List.sections, chainLineD, chainElemsD, r1, q0, qb, vb, nb, fmul, fone, fsmul,
        chainPhotonVec, phWord, photonConst, hkin, photonSubst]
  rw [e, flatMatD_vec]

/-- **[R.15a.3.E.h2y26c]** The target factor reads the loop momenta only through its legs. -/
theorem targetFactor_congr_legs (t : Term Γ) (σ : Assign Γ) (L L' : FullLoop Γ) (vT : Fin Γ.g.nV)
    (h : ∀ e ∈ targetFactorEdges t vT, t.vertexMom e L = t.vertexMom e L') :
    targetFactor t σ L vT = targetFactor t σ L' vT := by
  simp only [targetFactor, targetFactorOn]
  refine congrArg (_ * ·) ?_
  congr 1
  funext j
  rw [h _ (List.get_mem _ _)]

/-- **[R.15a.3.E.h2y26c]** The plus component without the loop `u` does not read `m_u`. -/
theorem restPlus_congr (R : MomentumRouting Γ) (q : LC) (u : Fin Γ.g.loops) {m m' : Fin Γ.g.loops → ℝ}
    (hm : ∀ j, j ≠ u → m j = m' j) (h : Fin Γ.g.nH) : restPlus R q u m h = restPlus R q u m' h := by
  unfold restPlus
  rw [Finset.sum_congr rfl fun j hj => by rw [hm j (Finset.ne_of_mem_erase hj)]]

/-- **[R.15a.3.E.h2y26c] The target factor does not depend on the vertex loop** `u`, if no target leg does:
neither on `m_u` nor on the transverse momentum `v`. -/
theorem targetFactor_plusLoops (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (σ : Assign Γ) (vT : Fin Γ.g.nV)
    (hu : ∀ e ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff e u = 0)
    (v v' : EuclideanSpace ℝ (Fin 2)) {m m' : Fin Γ.g.loops → ℝ} (hm : ∀ j, j ≠ u → m j = m' j) :
    targetFactor (Term.base k R) σ (plusLoops ℓ u v m) vT =
      targetFactor (Term.base k R) σ (plusLoops ℓ u v' m') vT := by
  refine targetFactor_congr_legs _ σ _ _ vT fun e he => ?_
  have hb : ∀ L, (Term.base k R).vertexMom e L = (Term.base k R).propMom e L := fun L => by
    simp [Term.vertexMom, Term.propMom, Term.base, MomSub.id_apply]
  rw [hb, hb, propMom_plusLoops, propMom_plusLoops, restPlus_congr R k.q u hm e]
  simp [linePerp, hu e he]

/-! ### [R.15a.3.E.h2y26d] The loop data -/

/-- **[R.15a.3.E.h2y26d]** `x` of the three lines `ln` on the side `S`. -/
noncomputable def loopX (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (S : Bool) (n : Fin 3) : ℝ :=
  i0Sign S * (R.loopCoeff (ln n) u * lineMinus R k.q ℓ (ln n))

/-- **[R.15a.3.E.h2y26d]** `r` of the three lines, from the plus components `m`. -/
noncomputable def loopR (k : Kin nf) (R : MomentumRouting Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (m : Fin Γ.g.loops → ℝ) (n : Fin 3) : ℝ :=
  R.loopCoeff (ln n) u * restPlus R k.q u m (ln n)

/-- **[R.15a.3.E.h2y26d]** `E` of the three lines at the transverse momentum `v`. -/
noncomputable def loopE (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (S : Bool) (v : EuclideanSpace ℝ (Fin 2)) (n : Fin 3) : ℝ :=
  i0Sign S * ‖linePerp R k.q ℓ u v (ln n)‖ ^ 2

/-- **[R.15a.3.E.h2y26d]** Numerator coefficients of the entry `(i, j)`, vertex matrix `V`. -/
noncomputable def loopC (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (ln : Fin 3 → Fin Γ.g.nH) (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4)
    (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) : Fin 3 → ℂ :=
  vertexCoeff (DiracModel4.γ (cvec ⟨restPlus R k.q u m (ln 0), lineMinus R k.q ℓ (ln 0), linePerp R k.q ℓ u v (ln 0)⟩))
    (((R.loopCoeff (ln 0) u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) V
    (DiracModel4.γ (cvec ⟨restPlus R k.q u m (ln 1), lineMinus R k.q ℓ (ln 1), linePerp R k.q ℓ u v (ln 1)⟩))
    (((R.loopCoeff (ln 1) u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) i j

/-- **[R.15a.3.E.h2y26d]** [R.15a.3.E.h2y25e] `vertexLoop` in these data. -/
theorem vertexLoop_eq (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) (a b g : Fin Γ.g.nH) (S : Bool)
    (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (η : ℝ) :
    CtGraphs.vertexLoop k R ℓ u v m a b g S V i j η =
      LF.loopFun (loopX k R ℓ u ![a, b, g] S) (loopR k R u ![a, b, g] m)
        (loopE k R ℓ u ![a, b, g] S v) (loopC k R ℓ u ![a, b, g] V i j v m) η (m u) := rfl

/-- **[R.15a.3.E.h2y26d]** The loop function does not depend on which end names the gluon line. -/
theorem vertexLoop_pair (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) (a b g : Fin Γ.g.nH) (S : Bool)
    (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (η : ℝ) :
    CtGraphs.vertexLoop k R ℓ u v m a b (Γ.g.pair g) S V i j η =
      CtGraphs.vertexLoop k R ℓ u v m a b g S V i j η := by
  have e1 : R.loopCoeff (Γ.g.pair g) u = -R.loopCoeff g u := by rw [R.pair_loop]; rfl
  have e2 : restPlus R k.q u m (Γ.g.pair g) = -restPlus R k.q u m g := by
    simp [restPlus, R.pair_loop, R.pair_q, Finset.sum_neg_distrib]; ring
  have e3 : lineMinus R k.q ℓ (Γ.g.pair g) = -lineMinus R k.q ℓ g := by
    simp [lineMinus, R.pair_loop, R.pair_q, Finset.sum_neg_distrib]; ring
  have e4 : linePerp R k.q ℓ u v (Γ.g.pair g) = -linePerp R k.q ℓ u v g := by
    simp only [linePerp, R.pair_loop, R.pair_q, Pi.neg_apply, Int.cast_neg, neg_smul,
      Finset.sum_neg_distrib]
    abel
  have hx : loopX k R ℓ u ![a, b, Γ.g.pair g] S = loopX k R ℓ u ![a, b, g] S := by
    funext n; fin_cases n <;> simp [loopX, e1, e3]
  have hr : loopR k R u ![a, b, Γ.g.pair g] m = loopR k R u ![a, b, g] m := by
    funext n; fin_cases n <;> simp [loopR, e1, e2]
  have hE : loopE k R ℓ u ![a, b, Γ.g.pair g] S v = loopE k R ℓ u ![a, b, g] S v := by
    funext n; fin_cases n <;> simp [loopE, e4]
  have hC : loopC k R ℓ u ![a, b, Γ.g.pair g] V i j v m = loopC k R ℓ u ![a, b, g] V i j v m := rfl
  rw [vertexLoop_eq, vertexLoop_eq, hx, hr, hE, hC]

/-- **[R.15a.3.E.h2y26d]** The vertex chain does not depend on which end names the gluon line. -/
theorem vertexConst_mul_vertexLoop_pair (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) {a b c g g' : Fin Γ.g.nH}
    (hp : Γ.g.pair g = g') (hs : Γ.side (Γ.g.vtx g') = Γ.side (Γ.g.vtx g)) (f : Fin nf) (S : Bool)
    (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (η : ℝ) :
    vertexConst k a b c g' f * (i0Sign S : ℂ) * CtGraphs.vertexLoop k R ℓ u v m a b g' S V i j η =
      vertexConst k a b c g f * (i0Sign S : ℂ) * CtGraphs.vertexLoop k R ℓ u v m a b g S V i j η := by
  subst hp
  rw [vertexLoop_pair]
  simp only [vertexConst, hs]

/-- **[R.15a.3.E.h2y26d]** Row and column of the entry of a chain `h₀ … h_k` at the assignment `σ`. -/
def entryAt (σ : Assign Γ) (h0 hk : Fin Γ.g.nH) : Fin 4 × Fin 4 :=
  (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1, spin4 (Γ.g.field h0) (σ h0).1)

/-- **[R.15a.3.E.h2y26d]** The constant of the summand `i`: everything but the target factor and the loop.
`K` collects the chain constants; `h₀'`, `b'` are the ends of the chain without the gluon. -/
noncomputable def loopK (k : Kin nf) (R : MomentumRouting Γ) (K : ℂ) (h0' b' : Fin Γ.g.nH)
    (i : Assign Γ × Option (Fin 4)) : ℂ :=
  mcdPref Γ * phWt k i.2 * colorFactorD (Term.base k R) i.1 *
    (K * DiracModel4.γ (chainPhotonVec k i.2) (entryAt i.1 h0' b').1 (entryAt i.1 h0' b').2)

/-- **[R.15a.3.E.h2y26d]** The blob weight of the summand `i`, a function of the target-leg plus components:
`loopK` times the target factor (at loop `u` transverse momentum `0`, on which it does not depend). -/
noncomputable def blobWeight (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (vT : Fin Γ.g.nV) (K : ℂ) (h0' b' : Fin Γ.g.nH) (i : Assign Γ × Option (Fin 4))
    (m : Fin Γ.g.loops → ℝ) : ℂ :=
  loopK k R K h0' b' i * targetFactor (Term.base k R) i.1 (plusLoops ℓ u 0 m) vT

/-- **[R.15a.3.E.h2y26e] The loop form of the pre-integrand at `d = 4`**, abstract in the graph: two open chains,
the vertex chain in the form [R.15a.3.E.h2y25e], the other one constant [R.15a.3.E.h2y26b], and no target leg
on the loop `u`. The weight `blobWeight` and the data `loopR`, `loopC` may be read at any `m'` that agrees with
`m` off `u`. -/
theorem preIntegrandD_loopForm (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting Γ)
    (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) {hss : List (List (Fin Γ.g.nH))} {vT : Fin Γ.g.nV}
    {h0 a b c h0' b' g : Fin Γ.g.nH} {S : Bool} {K₁ K₂ : ℂ} (ho : openChain (Term.base k R) = none)
    (hoc : openChains (Term.base k R) = some hss) (hp : hss.Perm [[h0, a, b, c], [h0', b']])
    (hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (p1 : photonCount (Γ := Γ) [h0, a, b, c] < 2) (p2 : photonCount (Γ := Γ) [h0', b'] < 2)
    (h1 : ∀ (μT : Fin Γ.g.nH → Fin 4) (pm : PhotonMode) (ρ : Option (Fin 4)),
      (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true) →
      ∀ (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) (H : HardSplit Γ), H.extra = true →
      H.loops = plusLoops ℓ u v m → H.lsq = 0 → ∀ (η : ℝ) (i j : Fin 4),
      chainMatMD (Term.base k R) H η 4 pm [h0, a, b, c] μT ρ i j =
        K₁ * CtGraphs.vertexLoop k R ℓ u v m a b g S (DiracModel4.γ (chainPhotonVec k ρ)) i j η)
    (h2 : ∀ (H : HardSplit Γ) (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (pm : PhotonMode)
      (ρ : Option (Fin 4)), (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true) →
      chainMatMD (Term.base k R) H η 4 pm [h0', b'] μT ρ = K₂ • DiracModel4.γ (chainPhotonVec k ρ))
    (hu : ∀ e ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff e u = 0)
    (dir : Fin Γ.g.loops → ℤ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) (m m' : Fin Γ.g.loops → ℝ)
    (hm : ∀ j, j ≠ u → m j = m' j) :
    preIntegrandD (Term.base k R) ⟨dir, plusLoops ℓ u v m, 0, true⟩ η 4 =
      ∑ i ∈ mcdIdx Γ, blobWeight k R ℓ u vT (K₁ * K₂) h0' b' i m' *
        LF.loopFun (loopX k R ℓ u ![a, b, g] S) (loopR k R u ![a, b, g] m')
          (loopE k R ℓ u ![a, b, g] S v)
          (loopC k R ℓ u ![a, b, g] (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 v m')
          η (m u) := by
  rw [preIntegrandD_eq_preIntegrandMCD _ hk ho, preIntegrandMCD_eq_sum_two k R _ η hoc hp hv p1 p2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : loopR k R u ![a, b, g] m' = loopR k R u ![a, b, g] m := by
    funext n; rw [loopR, loopR, restPlus_congr R k.q u hm]
  have hC : ∀ V i j, loopC k R ℓ u ![a, b, g] V i j v m' = loopC k R ℓ u ![a, b, g] V i j v m :=
    fun V i j => by rw [loopC, loopC, restPlus_congr R k.q u hm, restPlus_congr R k.q u hm]
  have e1 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, chainEntryD M i.1 [h0, a, b, c] =
      M (entryAt i.1 h0 c).1 (entryAt i.1 h0 c).2 := fun M => rfl
  have e2 : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, chainEntryD M i.1 [h0', b'] =
      M (entryAt i.1 h0' b').1 (entryAt i.1 h0' b').2 := fun M => rfl
  rw [e1, e2, h1 _ _ _ (phMode_spec i.2) v m _ rfl rfl rfl η, h2 _ η _ _ _ (phMode_spec i.2),
    vertexLoop_eq, hr, hC, blobWeight, loopK, targetFactor_plusLoops k R ℓ u i.1 vT hu v 0 hm,
    Matrix.smul_apply, smul_eq_mul]
  ring

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2y26f]** Target legs carry no loop `u`, in the form used by the target factor. -/
theorem targetFactorEdges_loop_zero {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    {vT : Fin Γ.g.nV} (hT : Γ.g.kind vT = .target) (u : Fin Γ.g.loops)
    (hu : ∀ e, Γ.g.kind (Γ.g.vtx e) = .target → R.loopCoeff e u = 0) :
    ∀ e ∈ targetFactorEdges (Term.base k R) vT, R.loopCoeff e u = 0 := fun e he => by
  have h := (mem_targetFactorEdges _ _ _).1 he
  have h' : Γ.g.vtx e = vT := by simpa [hList] using h
  exact hu e (by rw [h', hT])

/-- **[R.15a.3.E.h2y26f]** Constant of N1, left vertex: vertex chain, `i0` sign, photon chain. -/
noncomputable def n1LConst (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) : ℂ :=
  vertexConst (Γ := (catEarsVertexLeftFG f g).relabel σV σH) k (σH 8) (σH 4) (σH 11) (σH 10) f *
    (Chain.i0Sign true : ℂ) * photonConst (Γ := (catEarsVertexLeftFG f g).relabel σV σH) k (σH 6) g

/-- **[R.15a.3.E.h2y26f]** The chain `[2, 6]` of N1, left vertex, is constant on every labelling. -/
theorem n1L_chainMatMD_photon (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (H : HardSplit ((catEarsVertexLeftFG f g).relabel σV σH)) (η : ℝ) (d : ℂ)
    (μT : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.nH → Fin 4) (pm : PhotonMode)
    (ρ : Option (Fin 4)) (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    chainMatMD (Term.base k R) H η d pm [σH 2, σH 6] μT ρ =
      photonConst (Γ := (catEarsVertexLeftFG f g).relabel σV σH) k (σH 6) g • DiracModel4.γ (chainPhotonVec k ρ) := by
  have hG' := (n1L_facts f g).2.2.relabel (σV := σV) (σH := σH)
  refine chainMatMD_photon hG' k R H η d ?_ ?_ ?_ ?_ ?_ μT pm ρ hρ
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]

/-- **[R.15a.3.E.h2y26f]** The vertex chain of N1, left vertex, with the gluon line named by `σH 10`. -/
theorem n1L_chainMatMD_vertex (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hξ : k.gaugeParam = 1)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (ℓ : LoopMomenta ((catEarsVertexLeftFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops) (h0 : R.loopCoeff (σH 0) u = 0)
    (h2 : R.loopCoeff (σH 2) u = 0) (μT : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.nH → Fin 4)
    (pm : PhotonMode) (ρ : Option (Fin 4))
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true))
    (v : EuclideanSpace ℝ (Fin 2)) (m : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops → ℝ)
    (H : HardSplit ((catEarsVertexLeftFG f g).relabel σV σH)) (hx : H.extra = true)
    (hL : H.loops = plusLoops ℓ u v m) (hl : H.lsq = 0) (η : ℝ) (i j : Fin 4) :
    chainMatMD (Term.base k R) H η 4 pm [σH 0, σH 8, σH 4, σH 11] μT ρ i j =
      vertexConst (Γ := (catEarsVertexLeftFG f g).relabel σV σH) k (σH 8) (σH 4) (σH 11) (σH 10) f *
        (Chain.i0Sign true : ℂ) *
        vertexLoop k R ℓ u v m (σH 8) (σH 4) (σH 10) true (DiracModel4.γ (chainPhotonVec k ρ)) i j η := by
  obtain ⟨g', hg', h⟩ := n1L_chainMatMD_eq_loopFun f g σV σH k hξ R ℓ u h0 h2 μT pm ρ hρ
  refine (h v m H hx hL hl η i j).trans ?_
  rcases hg' with rfl | rfl
  · rfl
  · have hp : ((catEarsVertexLeftFG f g).relabel σV σH).g.pair (σH 10) = σH 13 := by
      simp [CutGraph.relabel]
    have hs : ((catEarsVertexLeftFG f g).relabel σV σH).side
        (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx (σH 13)) =
        ((catEarsVertexLeftFG f g).relabel σV σH).side
        (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx (σH 10)) := by simp [CutGraph.relabel]
    exact vertexConst_mul_vertexLoop_pair k R ℓ u v m hp hs f _ _ i j η

/-- **[R.15a.3.E.h2y26f] The loop form of the N1 pre-integrand, left vertex**, on every labelling and routing,
at `d = 4`, `ξ = 1`, `l_reg² = 0`: `hform` of [R.15a.3.E.h2y20d]. -/
theorem n1L_preIntegrandD_loopForm (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (ℓ : LoopMomenta ((catEarsVertexLeftFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexLeftFG f g).relabel σV σH).g.kind
      (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0)
    (dir : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops → ℤ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) (m m' : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops → ℝ)
    (hm : ∀ j, j ≠ u → m j = m' j) :
    preIntegrandD (Term.base k R) ⟨dir, plusLoops ℓ u v m, 0, true⟩ η 4 =
      ∑ i ∈ mcdIdx ((catEarsVertexLeftFG f g).relabel σV σH),
        blobWeight k R ℓ u (σV 0) (n1LConst f g σV σH k) (σH 2) (σH 6) i m' *
        LF.loopFun (loopX k R ℓ u ![σH 8, σH 4, σH 10] true) (loopR k R u ![σH 8, σH 4, σH 10] m')
          (loopE k R ℓ u ![σH 8, σH 4, σH 10] true v)
          (loopC k R ℓ u ![σH 8, σH 4, σH 10] (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 (σH 0) (σH 11)).1
            (entryAt i.1 (σH 0) (σH 11)).2 v m') η (m u) := by
  obtain ⟨ht, huq, hG⟩ := n1L_facts f g
  obtain ⟨hss, hoc, hp⟩ := openChains_unrelabel_of_gluonPair (σV := σV) (σH := σH) k R ht
    (fun v hv _ => huq v hv _) (fun h h' => (hG.gl _).2 (((hG.gl h).1 h').elim
      (fun e => .inr (by rw [e])) fun e => .inl (by rw [e, (catEarsVertexLeftFG f g).g.pair_invol])))
    (n1L_openChains f g k hk _)
  have hT : ((catEarsVertexLeftFG f g).relabel σV σH).g.kind (σV 0) = .target := by
    simp [CutGraph.relabel]
  have hpc := fun hs hh => (photonCount_unrelabel (σV := σV) (σH := σH) hs).trans_lt
    (n1L_chainOK f g hs hh).1
  refine preIntegrandD_loopForm k hk R ℓ u (openChain_relabel_eq_none_of_legs _ ht ?_) hoc hp
    (findTarget_relabel ht) (hpc [0, 8, 4, 11] (by simp)) (hpc [2, 6] (by simp))
    (fun μT pm ρ hρ => n1L_chainMatMD_vertex f g σV σH k hξ R ℓ u (hu _ ?_) (hu _ ?_) μT pm ρ hρ)
    (fun H η μT pm ρ hρ => n1L_chainMatMD_photon f g σV σH k R H η 4 μT pm ρ hρ)
    (targetFactorEdges_loop_zero k R hT u hu) dir v η m m' hm
  · simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]

/-- **[R.15a.3.E.h2y26f]** Constant of N1, right vertex: vertex chain, `i0` sign, photon chain. -/
noncomputable def n1RConst (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) : ℂ :=
  vertexConst (Γ := (catEarsVertexRightFG f g).relabel σV σH) k (σH 8) (σH 6) (σH 11) (σH 10) f *
    (Chain.i0Sign false : ℂ) * photonConst (Γ := (catEarsVertexRightFG f g).relabel σV σH) k (σH 4) g

/-- **[R.15a.3.E.h2y26f]** The chain `[0, 4]` of N1, right vertex, is constant on every labelling. -/
theorem n1R_chainMatMD_photon (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (H : HardSplit ((catEarsVertexRightFG f g).relabel σV σH)) (η : ℝ) (d : ℂ)
    (μT : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.nH → Fin 4) (pm : PhotonMode)
    (ρ : Option (Fin 4)) (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    chainMatMD (Term.base k R) H η d pm [σH 0, σH 4] μT ρ =
      photonConst (Γ := (catEarsVertexRightFG f g).relabel σV σH) k (σH 4) g • DiracModel4.γ (chainPhotonVec k ρ) := by
  have hG' := (n1R_facts f g).2.2.relabel (σV := σV) (σH := σH)
  refine chainMatMD_photon hG' k R H η d ?_ ?_ ?_ ?_ ?_ μT pm ρ hρ
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]

/-- **[R.15a.3.E.h2y26f]** The vertex chain of N1, right vertex, with the gluon line named by `σH 10`. -/
theorem n1R_chainMatMD_vertex (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hξ : k.gaugeParam = 1)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (ℓ : LoopMomenta ((catEarsVertexRightFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops) (h0 : R.loopCoeff (σH 0) u = 0)
    (h2 : R.loopCoeff (σH 2) u = 0) (μT : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.nH → Fin 4)
    (pm : PhotonMode) (ρ : Option (Fin 4))
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true))
    (v : EuclideanSpace ℝ (Fin 2)) (m : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops → ℝ)
    (H : HardSplit ((catEarsVertexRightFG f g).relabel σV σH)) (hx : H.extra = true)
    (hL : H.loops = plusLoops ℓ u v m) (hl : H.lsq = 0) (η : ℝ) (i j : Fin 4) :
    chainMatMD (Term.base k R) H η 4 pm [σH 2, σH 8, σH 6, σH 11] μT ρ i j =
      vertexConst (Γ := (catEarsVertexRightFG f g).relabel σV σH) k (σH 8) (σH 6) (σH 11) (σH 10) f *
        (Chain.i0Sign false : ℂ) *
        vertexLoop k R ℓ u v m (σH 8) (σH 6) (σH 10) false (DiracModel4.γ (chainPhotonVec k ρ)) i j η := by
  obtain ⟨g', hg', h⟩ := n1R_chainMatMD_eq_loopFun f g σV σH k hξ R ℓ u h0 h2 μT pm ρ hρ
  refine (h v m H hx hL hl η i j).trans ?_
  rcases hg' with rfl | rfl
  · rfl
  · have hp : ((catEarsVertexRightFG f g).relabel σV σH).g.pair (σH 10) = σH 13 := by
      simp [CutGraph.relabel]
    have hs : ((catEarsVertexRightFG f g).relabel σV σH).side
        (((catEarsVertexRightFG f g).relabel σV σH).g.vtx (σH 13)) =
        ((catEarsVertexRightFG f g).relabel σV σH).side
        (((catEarsVertexRightFG f g).relabel σV σH).g.vtx (σH 10)) := by simp [CutGraph.relabel]
    exact vertexConst_mul_vertexLoop_pair k R ℓ u v m hp hs f _ _ i j η

/-- **[R.15a.3.E.h2y26f] The loop form of the N1 pre-integrand, right vertex**, on every labelling and routing,
at `d = 4`, `ξ = 1`, `l_reg² = 0`: `hform` of [R.15a.3.E.h2y20d]. -/
theorem n1R_preIntegrandD_loopForm (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (hξ : k.gaugeParam = 1) (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (ℓ : LoopMomenta ((catEarsVertexRightFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops)
    (hu : ∀ e, ((catEarsVertexRightFG f g).relabel σV σH).g.kind
      (((catEarsVertexRightFG f g).relabel σV σH).g.vtx e) = .target → R.loopCoeff e u = 0)
    (dir : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops → ℤ) (v : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) (m m' : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops → ℝ)
    (hm : ∀ j, j ≠ u → m j = m' j) :
    preIntegrandD (Term.base k R) ⟨dir, plusLoops ℓ u v m, 0, true⟩ η 4 =
      ∑ i ∈ mcdIdx ((catEarsVertexRightFG f g).relabel σV σH),
        blobWeight k R ℓ u (σV 0) (n1RConst f g σV σH k) (σH 0) (σH 4) i m' *
        LF.loopFun (loopX k R ℓ u ![σH 8, σH 6, σH 10] false) (loopR k R u ![σH 8, σH 6, σH 10] m')
          (loopE k R ℓ u ![σH 8, σH 6, σH 10] false v)
          (loopC k R ℓ u ![σH 8, σH 6, σH 10] (DiracModel4.γ (chainPhotonVec k i.2)) (entryAt i.1 (σH 2) (σH 11)).1
            (entryAt i.1 (σH 2) (σH 11)).2 v m') η (m u) := by
  obtain ⟨ht, huq, hG⟩ := n1R_facts f g
  obtain ⟨hss, hoc, hp⟩ := openChains_unrelabel_of_gluonPair (σV := σV) (σH := σH) k R ht
    (fun v hv _ => huq v hv _) (fun h h' => (hG.gl _).2 (((hG.gl h).1 h').elim
      (fun e => .inr (by rw [e])) fun e => .inl (by rw [e, (catEarsVertexRightFG f g).g.pair_invol])))
    (n1R_openChains f g k hk _)
  have hT : ((catEarsVertexRightFG f g).relabel σV σH).g.kind (σV 0) = .target := by
    simp [CutGraph.relabel]
  have hpc := fun hs hh => (photonCount_unrelabel (σV := σV) (σH := σH) hs).trans_lt
    (n1R_chainOK f g hs hh).1
  refine preIntegrandD_loopForm k hk R ℓ u (openChain_relabel_eq_none_of_legs _ ht ?_) hoc (hp.trans (List.Perm.swap _ _ _))
    (findTarget_relabel ht) (hpc [2, 8, 6, 11] (by simp)) (hpc [0, 4] (by simp))
    (fun μT pm ρ hρ => n1R_chainMatMD_vertex f g σV σH k hξ R ℓ u (hu _ ?_) (hu _ ?_) μT pm ρ hρ)
    (fun H η μT pm ρ hρ => n1R_chainMatMD_photon f g σV σH k R H η 4 μT pm ρ hρ)
    (targetFactorEdges_loop_zero k R hT u hu) dir v η m m' hm
  · simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  · simp [CutGraph.relabel]
  · simp [CutGraph.relabel]

end DISFact.CtGraphs
