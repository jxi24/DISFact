import DISFact.Graphs.GraphValues
import DISFact.Graphs.RelabelValue
import DISFact.Graphs.QuarkReturns
import DISFact.Graphs.CounterTermValues
import DISFact.Graphs.GraphExprExamples
import DISFact.Regions.Hypotheses

/-!
# The order-0 PDF and Collins's operator definition (B30, follow-up of #40)

The PDF-counterterm branch [GE.E33o] uses the order-0 PDF `f⁰_b` [GE.E33n], the sum of the [G.36]
values over `pdfGraphs nf b 0` ([GE.E33r]). Decision of the project lead (2026-12-06, #40): a proved
lemma ties it to Collins's operator definition at lowest order,
(Collins 2011, eq. (6.31) for a quark, eq. (6.33) for an antiquark), in the correlator form of
[G.29] (`TargetSubgraph` docstring):
`f_q(ξ) = ∫ dk⁻ d²k_T/(2π)⁴ Σ_c tr[(γ⁺/2) Φ_{·c,·c}(k)]|_{k⁺ = ξP⁺}`.

Route (B30, last bullet):
* (i) the [G.36] value of the tree graph `pdfTree b` [GE.27] is `1/(3!·6!)` times the correlator
  form ([GE.E33w], [GE.E33x]);
* (ii) the graphs of `pdfGraphs nf b 0` are the `3!·6!` labellings of `pdfTree b` [GE.E33z]
  (relabelling [GE.E33y]), which have the value of `pdfTree b` ([GE.E33ab]), and graphs whose value
  is `0` ([GE.E33ac]: the target attached to the Wilson line; the evaluator's scope [GE.E32] needs a
  target with exactly two quark legs);
* together: `f⁰_q = ` Collins (6.31) and `f⁰_q̄ = ` Collins (6.33) at lowest order ([GE.E33ad],
  [GE.E33ae]).

The gluon operator is outside the scope of the evaluator ([GE.E32], TODO), so the gluon is not
covered here.
-/

namespace DISFact

open MeasureTheory

/-- **[GE.E33t] Integrand of the tree-level antiquark density** of flavor `f` at leg momentum `k`:
`Σ_c tr[(γ⁺/2) Φ̄_{·c,·c}ᵀ(k)] = Σ_{c,i,j} (γ⁺/2)_{ij} Φ̄_{ic,jc}(k)` with `Φ̄` the antiquark-pair
amplitude `T.amp [(.antiquark f, true), (.quark f, false)] (k, k)` (orientation Q-G8, decision of
the project lead, 2026-12-04: row = Dirac index of the antiquark leaving `T` on the left, so
`Φ̄_{ab} ∝ (v v̄)_{ba}` and the transpose gives `tr[(γ⁺/2) v v̄]`; index order decided by the lead
within Q-G8, 2026-12-07, B31 option (a)). This is the
integrand of Collins (6.33), `f_q̄(ξ) = ∫ dw⁻/(2π) e^{−iξP⁺w⁻} Tr[(γ⁺/2) ⟨P| ψ(w) ψ̄(0) |P⟩]`,
in momentum space ([G.29]); the antiquark analogue of [H3.d4]. -/
noncomputable def TargetSubgraph.treeAntiquarkDensity {nf : ℕ} (T : TargetSubgraph nf)
    (f : Fin nf) (k : LC) : ℂ :=
  ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) i j *
    T.amp [(.antiquark f, true), (.quark f, false)] ![k, k]
      (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))

/-- **[GE.E33u] Collins's lowest-order PDF in correlator form:** for a density `ρ` of the leg
momentum `k` ([H3.d4] for a quark, [GE.E33t] for an antiquark),
`∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) ρ(k) = (2π)^{−4} ∫ d²k_T ∫ dk⁻ ρ(ξP⁺, k⁻, k_T)`
(target-leg momenta in 4 dimensions, decision of 2026-12-02). With `ρ = T.treeQuarkDensity f` this
is Collins (6.31), with `ρ = T.treeAntiquarkDensity f` Collins (6.33) ([G.29]), with the
operator's fields contracted directly into the target (no QCD vertex). -/
noncomputable def collinsTreePdf {nf : ℕ} (T : TargetSubgraph nf) (ρ : LC → ℂ) (ξ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
    ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ km : ℝ, ρ ⟨ξ * T.Pplus, km, kT⟩

namespace GE

variable {nf : ℕ}

section PdfTreeRouting

variable (a : Parton nf)
/-- **[GE.E33w.h1] Spanning tree of the tree graph** [GE.7c]: root `0`, vertex `1` hangs on
half-edge `2`, vertex `2` on half-edge `4`. -/
theorem up_pdfTree : Canon.up (pdfTree a) = ![none, some 2, some 4] := by
  funext v
  fin_cases v <;>
  simp (config := {decide := true}) [Canon.up, Canon.bfs, Canon.bfsFrom, Canon.bfsStep,
    Canon.rootInit, Canon.isRoot, Canon.atTarget, Canon.bfsSeed, Canon.quarkSeed,
    Canon.isQuarkLine, Canon.hasCutWilson,
    Canon.cutWilson, Canon.isCut, List.finRange_succ, Function.update] <;>
  cases a <;> rfl
/-- **[GE.E33w.h2] The chord of the tree graph** [GE.7e] is the cut Wilson line `3`–`5`. -/
theorem chords_pdfTree : Canon.chords (pdfTree a) = [3] := by
  simp (config := {decide := true}) [Canon.chords, Canon.isTree, up_pdfTree, List.finRange_succ]
/-- **[GE.E33w.h3]** The tree graph has one loop. -/
theorem loops_pdfTree : (pdfTree a).g.loops = 1 := by simp [FGraph.loops]
/-- **[GE.E33w.h4]** The tree graph has no photon vertex: every `q` source [GE.5] is `0`. -/
theorem qSource_pdfTree (v : Fin 3) : qSource (pdfTree a) v = 0 := by
  fin_cases v <;> simp [qSource]
/-- **[GE.E33w.h5]** The candidate `q` coefficients [GE.7m] of the tree graph vanish, whatever is
avoided. -/
theorem qCoeff_pdfTree (S : Finset (Fin 3)) (h : Fin 6) :
    Canon.qCoeff (Γ := pdfTree a) S h = 0 := by
  simp [Canon.qCoeff, Canon.subQ, qSource_pdfTree]
/-- **[GE.E33w.h6] Loop coefficients of a routing of the tree graph** with coordinate half-edge `3`:
forced by conservation and antisymmetry, `ℓ` flows out of the target along `0` and back in along
`1`. -/
theorem loopCoeff_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3)
    (h : Fin 6) (j : Fin (pdfTree a).g.loops) :
    R.loopCoeff h j = ![1, -1, -1, 1, 1, -1] h := by
  have e0 := congrFun (R.cons_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p0 := congrFun (R.pair_loop 0) j
  have p1 := congrFun (R.pair_loop 1) j
  have p3 := congrFun (R.pair_loop 3) j
  have c3 := congrFun (R.coord_loop j) j
  rw [hc] at c3
  simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
    at e0 e1 e2
  simp at p0 p1 p3 c3
  fin_cases h <;> simp <;> omega
/-- **[GE.E33w.h7] The routing [GE.7] of the tree graph** (quark or antiquark) is the canonical one:
coordinate half-edge `3` (the cut Wilson line), no `q` flow. -/
theorem routing_pdfTree (ha : a ≠ .gluon) :
    ∃ R, routing (pdfTree a) = some R ∧ (∀ j, R.coord j = 3) ∧ ∀ h, R.qCoeff h = 0 := by
  have hwf := (pdfTree_isPDF a ha).wf
  have hq : ∑ v, qSource (pdfTree a) v = 0 := by simp [qSource_pdfTree]
  have hlen : (Canon.chords (pdfTree a)).length = (pdfTree a).g.loops := by
    rw [chords_pdfTree, loops_pdfTree]; rfl
  have h0 := Canon.checks_empty hwf (by simp) hq hlen
  have hS : ∀ S, Canon.Checks S hlen := by
    intro S
    have e : Canon.qCoeff (Γ := pdfTree a) S = Canon.qCoeff ∅ := by
      funext h; rw [qCoeff_pdfTree, qCoeff_pdfTree]
    unfold Canon.Checks at h0 ⊢
    rw [e]; exact h0
  have hc : ∀ j, Canon.coord hlen j = 3 := by
    have key : ∀ (l : List (Fin 6)) (_ : l = [3]) (i : ℕ) (hi : i < l.length),
        l.get ⟨i, hi⟩ = 3 := by
      rintro _ rfl i hi
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi; rfl
    intro j
    exact key _ (chords_pdfTree a) _ _
  have hA : ∀ S, ∃ R, canonicalRoutingAvoiding (pdfTree a) S = some R ∧
      (∀ j, R.coord j = 3) ∧ ∀ h, R.qCoeff h = 0 := by
    intro S
    unfold canonicalRoutingAvoiding
    rw [dite_eq_left hlen, dite_eq_left (hS S)]
    refine ⟨_, rfl, fun j => ?_, fun h => ?_⟩
    · dsimp only; exact hc j
    · dsimp only; exact qCoeff_pdfTree a S h
  obtain ⟨R, hR, h1, h2⟩ := hA ∅
  have hw : Canon.hasCutWilson (pdfTree a) = true := by
    apply List.any_eq_true.mpr
    exact ⟨3, List.mem_finRange _, rfl⟩
  refine ⟨R.orientWilson, ?_, ?_, h2⟩
  · simp [routing, hw, canonicalRouting, hR]
  · intro j
    change (if Canon.cutWilson (pdfTree a) (R.coord j) &&
      !(pdfTree a).side ((pdfTree a).g.vtx (R.coord j)) then
      (pdfTree a).g.pair (R.coord j) else R.coord j) = 3
    rw [h1]
    rfl
/-- **[GE.E33w.h8]** The tree graph has no counterterm vertex. -/
theorem hasCt_pdfTree : hasCt (Γ := pdfTree a) = false := by
  simp [hasCt, List.finRange_succ, VertexKind.ctOrder]

/-- **[GE.E33w.h9]** No term of the tree graph is an on-shell insertion [GE.E14g]: every uncut line
ends at the target. -/
theorem onShellInsertion_pdfTree (t : Term (pdfTree a)) : onShellInsertion t = false := by
  simp (config := {decide := true}) [onShellInsertion, List.finRange_succ, Canon.isCut]

/-- **[GE.E33w.h10]** The tree graph carries no power of `g_s`. -/
theorem gPower_pdfTree : (pdfTree a).g.gPower = 0 := by
  simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]

/-- **[GE.E33w.h11]** The tree graph has no regulated-direction candidate [GE.E27d]: the loop runs
through the target. -/
theorem hardDirs_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3) :
    hardDirs R = [] := by
  have hL : ∀ j, R.loopCoeff 0 j = 1 := fun j => loopCoeff_pdfTree a R hc 0 j
  have hsub : Subsingleton (Fin (pdfTree a).g.loops) := by rw [loops_pdfTree]; infer_instance
  simp only [hardDirs, List.filter_eq_nil_iff]
  intro c hc'
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hc'
  rcases hc' with ⟨j, -, rfl⟩ | ⟨j, -, k, ⟨-, hjk⟩, -⟩
  · simp only [annihTarget, List.all_eq_true, not_forall]
    refine ⟨0, List.mem_finRange _, ?_⟩
    simp [hL, Pi.single_apply]
  · exact absurd (Subsingleton.elim j k) (ne_of_lt (by simpa using hjk))

/-- **[GE.E33w.h12]** The tree graph has the tree shape [GE.E27g]: no candidate, target rows of full
rank. -/
theorem hardShape_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3) :
    hardShape R = .tree := by
  unfold hardShape
  rw [hardDirs_pdfTree a R hc]
  dsimp only
  rw [ite_eq_left_iff]
  intro hn
  exfalso
  apply hn
  have hl := loops_pdfTree a
  have j : Fin (pdfTree a).g.loops := ⟨0, by omega⟩
  refine le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_
  refine hl.le.trans (Nat.one_le_iff_ne_zero.mpr ?_)
  unfold Matrix.rank
  rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) 0
  simp [targetRows, loopCoeff_pdfTree a R hc] at this
open Filter Topology in
/-- **[GE.E33w.h13] The value of the tree graph as a `.tree` integral** (B31 resume steps (1)–(3)):
routing as in [GE.E33w.h7], no coupling factor, the `.tree` branch of [GE.15d]. -/
theorem pdfGraphValue_pdfTree_reduce (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) (ha : a ≠ .gluon) (ξ μ : ℝ) (ε : ℂ) :
    ∃ R : MomentumRouting (pdfTree a), (∀ j, R.coord j = 3) ∧ (∀ h, R.qCoeff h = 0) ∧
      pdfGraphValue th D ct T a (pdfTree a) ξ μ ε =
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt
              (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)
            false 0 0 ℓ η ε ∂pinMeasure (pinPlus
              (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)) := by
  obtain ⟨R, hR, hc, hq⟩ := routing_pdfTree a ha
  refine ⟨R, hc, hq, ?_⟩
  set k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩
  have hp : (Term.base k R).pdfCt = none := rfl
  have hr : (Term.base k R).route = R := rfl
  have hμ : (Term.base k R).kin.μ = μ := rfl
  simp only [pdfGraphValue, pdfExpr, hR, ite_eq_right (pdfExpr_guard_false (pdfTree_isPDF a ha) hR
    (ξ * T.Pplus)), evalD_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  simp only [termEvalDBare, hp, hasCt_pdfTree, onShellInsertion_pdfTree, hr,
    hardShape_pdfTree a R hc]
  rw [ctCoeff_mul_couplingFactor_of_hasCt _ (hasCt_pdfTree a), hμ, FR.couplingFactor,
    gPower_pdfTree a]
  simp
/-- **[GE.E33w.h14]** The loop of the tree graph is pinned at `ℓ⁺ = ξP⁺` [GE.E31] (eikonal cut
coordinate, left side, no `q`). -/
theorem pinPlus_pdfTree (k : Kin nf) (ξ : ℝ) (hk : k.pdf = some (a, ξ))
    (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) :
    pinPlus (Term.base k R) = fun _ => some (ξ * k.T.Pplus) := by
  funext j
  have he : eikCoord R j = true := by
    simp (config := {decide := true}) [eikCoord, hc, Canon.isCut]
  simp [pinPlus, Term.base, hk, he, hc, hq]
/-- **[GE.E33w.h15]** The single loop of the tree graph. -/
instance uniqueLoops_pdfTree : Unique (Fin (pdfTree a).g.loops) := by
  rw [loops_pdfTree]; infer_instance
/-- **[GE.E33w.h14a]** The loop of the tree graph is a target-leg loop [GE.E8a] for every routing
(its coefficient on the target half-edge `0` is `±1`), so it is not virtual [GE.E29g] (B37 (a2)). -/
theorem virtFree_pdfTree (k : Kin nf) (R : MomentumRouting (pdfTree a))
    (j : FreeLoop (Term.base k R)) : virtFree (Term.base k R) j = false := by
  have hx : R.loopCoeff 0 j.1 ≠ 0 := by
    intro h0
    have e0 := congrFun (R.cons_loop 0) j.1
    have e1 := congrFun (R.cons_loop 1) j.1
    have e2 := congrFun (R.cons_loop 2) j.1
    have p0 := congrFun (R.pair_loop 0) j.1
    have p1 := congrFun (R.pair_loop 1) j.1
    have p3 := congrFun (R.pair_loop 3) j.1
    have c3 := congrFun (R.coord_loop j.1) j.1
    simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
      at e0 e1 e2
    simp at p0 p1 p3 c3
    have hall : ∀ h, R.loopCoeff h j.1 = 0 := by
      intro h
      fin_cases h <;> simp <;> omega
    rw [hall] at c3
    exact absurd c3 (by norm_num)
  have ht : tgtLoop (Term.base k R) j.1 = true := by
    simp only [tgtLoop, List.any_eq_true]
    exact ⟨0, List.mem_finRange _, by simp [Term.base, hx]⟩
  simp [virtFree, ht]
/-- **[GE.E33w.h16]** The tree graph has no cut line [GE.E14f] besides the cut Wilson line. -/
theorem cutReps_pdfTree : cutReps (Γ := pdfTree a) = [] := by
  simp (config := {decide := true}) [cutReps, List.finRange_succ, Canon.isCut]
/-- **[GE.E33w.h17]** No loop of the tree graph is a solve loop [GE.E8]. -/
theorem cutLoop_pdfTree (t : Term (pdfTree a)) (j : Fin (pdfTree a).g.loops) :
    cutLoop t j = false := by
  simp [cutLoop, solveLoops_of_noCut t (cutReps_pdfTree a)]
/-- **[GE.E33w.h18]** The cut Jacobian [GE.E14a] of the tree graph is `1`. -/
theorem cutJac_pdfTree (t : Term (pdfTree a)) (ℓ : LoopMomenta (pdfTree a)) : cutJac t ℓ = 1 := by
  have : IsEmpty (Fin (cutReps (Γ := pdfTree a)).length) := by
    rw [cutReps_pdfTree, List.length_nil]; infer_instance
  simp [cutJac, Matrix.det_isEmpty]
/-- **[GE.E33w.h19]** The single free loop [GE.E14b] of a term of the tree graph. -/
instance uniqueFreeLoop_pdfTree (t : Term (pdfTree a)) : Unique (FreeLoop t) where
  default := ⟨default, cutLoop_pdfTree a t default⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)
/-- **[GE.E33w.h19']** The momenta of the base term of the tree graph [GE.E14m]: the light-front
variables and the free minus component, Jacobian `1`. -/
theorem hardMap_pdfTree (k : Kin nf) (R : MomentumRouting (pdfTree a))
    (dir : Fin (pdfTree a).g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta (pdfTree a))
    (m : FreeLoop (Term.base k R) → ℝ) :
    hardMap (Term.base k R) dir lsq ℓ m = (fun j => ⟨(ℓ j).1, m default, (ℓ j).2⟩, 1) := by
  simp only [hardMap, Term.base]
  congr 1
  funext j
  simp only [assembleD, cutLoop_pdfTree, Bool.false_eq_true, dite_false]
  congr 1
  exact congrArg m (Subsingleton.elim _ _)
/-- **[GE.E33w.h20]** Line momenta of the tree graph: `±` the loop momentum. -/
theorem lineMomentum_pdfTree (R : MomentumRouting (pdfTree a)) (hc : ∀ j, R.coord j = 3)
    (hq : ∀ h, R.qCoeff h = 0) (q : LC) (h : Fin 6) (L : FullLoop (pdfTree a)) :
    lineMomentum R q h L = ⟨(![1, -1, -1, 1, 1, -1] h : ℤ) * (L default).plus,
      (![1, -1, -1, 1, 1, -1] h : ℤ) * (L default).minus,
      ((![1, -1, -1, 1, 1, -1] h : ℤ) : ℝ) • (L default).perp⟩ := by
  simp [lineMomentum, lcAdd, zlin, lcZsmul, hq, loopCoeff_pdfTree a R hc]
end PdfTreeRouting

/-- **[GE.E33ag] The evaluator's `n̸` is [H3.d5]'s `γ⁺`:** the operator vertex [GE.E32c] uses
`γ(cvec n)`, `n = (0, 1, 0_T)`; with `cvec` the covariant components [GE.E4] (decision B31 (a)) this
is `(γ⁰ + γ³)/√2` in the Dirac representation of [F1.D5.aux], the matrix [H3.d5] calls `γ⁺`.
(Old, before B31 (a): `γ(cvec n) = gammaMinus`.) -/
theorem gamma_cvec_n_eq_gammaPlus : DiracModel4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaPlus, DiracModel4.γ, DiracModel4.slashM, DiracModel4.η, cvec, LC.toMink] <;> ring

/-- **[GE.E33w.h21]** The target factor [GE.E11] of the quark tree graph: `T.amp` of the leg pair
`(q, q̄)` at leg momenta `(ℓ, ℓ)`, with the labels of half-edges `0` and `1`. -/
theorem targetFactor_pdfTree_quark {nf : ℕ} (f : Fin nf) (k : Kin nf) (R : MomentumRouting (pdfTree (.quark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0)
    (σ : Assign (pdfTree (.quark f))) (L : FullLoop (pdfTree (.quark f))) :
    targetFactor (Term.base k R) σ L 0 = k.T.amp [(.quark f, true), (.antiquark f, false)]
      ![L default, L default] (Fin.cons (σ 0).1 (Fin.cons (σ 1).1 finZeroElim))
      (Fin.cons (σ 0).2 (Fin.cons (σ 1).2 finZeroElim)) := by
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_pdfTree (.quark f) (Term.base k R)) (by simp)]
  dsimp only [targetFactorOn]
  have hm : ∀ h, (Term.base k R).vertexMom h L = lineMomentum R k.q h L := fun h => by
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  congr 1
  · funext j
    fin_cases j
    · change (Term.base k R).vertexMom 0 L = L default
      rw [hm, lineMomentum_pdfTree _ R hc hq]
      simp
    · change lcNeg ((Term.base k R).vertexMom 1 L) = L default
      rw [hm, lineMomentum_pdfTree _ R hc hq]
      simp [lcNeg]
  all_goals funext j; fin_cases j <;> rfl

/-- **[GE.E33w.h22] Label of a half-edge from a spin and a fundamental colour** (used to build the
index assignments of the tree graph; other species get `0`). -/
def treeIdx {nf : ℕ} : (fk : FieldKind nf) → Fin 4 → Fin 3 → fk.spinIdx × evColor fk
  | .quark _, s, c => (s, c)
  | .antiquark _, s, c => (s, c)
  | .gluon, s, _ => (s, (0 : Fin 8))
  | .ghost, _, _ => ((), (0 : Fin 8))
  | .antighost, _, _ => ((), (0 : Fin 8))
  | .eikonal, _, c => ((), c)

/-- **[GE.E33w.h23]** The colour factor [GE.E25] of the quark tree graph: the `δ`s of the operator
vertices and of the three lines. -/
theorem colorFactorD_pdfTree_quark {nf : ℕ} (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (pdfTree (.quark f))) (σ : Assign (pdfTree (.quark f))) :
    colorFactorD (Term.base k R) σ =
      (if col3 .eikonal (σ 3).2 = col3 (.antiquark f) (σ 2).2 then 1 else 0) *
      (if col3 .eikonal (σ 5).2 = col3 (.quark f) (σ 4).2 then 1 else 0) *
      ((if col3 (.quark f) (σ 0).2 = col3 (.antiquark f) (σ 2).2 then 1 else 0) *
      ((if col3 (.antiquark f) (σ 1).2 = col3 (.quark f) (σ 4).2 then 1 else 0) *
      (if col3 .eikonal (σ 3).2 = col3 .eikonal (σ 5).2 then 1 else 0))) := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter, isPdfOp,
    findField, hList, List.finRange_succ, Term.base, Parton.toField, FieldKind.dual] <;>
  by_cases h1 : col3 .eikonal (σ 3).2 = col3 (.antiquark f) (σ 2).2 <;>
  by_cases h2 : col3 .eikonal (σ 5).2 = col3 (.quark f) (σ 4).2 <;>
  by_cases h3 : col3 (.quark f) (σ 0).2 = col3 (.antiquark f) (σ 2).2 <;>
  by_cases h4 : col3 (.antiquark f) (σ 1).2 = col3 (.quark f) (σ 4).2 <;>
  by_cases h5 : col3 .eikonal (σ 3).2 = col3 .eikonal (σ 5).2 <;>
  simp_all

set_option linter.constructorNameAsVariable false in
/-- **[GE.E33w.h24]** The sum over index assignments [GE.E26a] of the quark tree graph is the
density [H3.d4] at the loop momentum. -/
theorem sum_pdfTree_quark {nf : ℕ} (f : Fin nf) (k : Kin nf) (R : MomentumRouting (pdfTree (.quark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) (L : FullLoop (pdfTree (.quark f))) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (pdfTree (.quark f)) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        ((1 / 2 : ℂ) • gammaPlus) (spin4 ((pdfTree (.quark f)).g.field 1) (σ 1).1)
          (spin4 ((pdfTree (.quark f)).g.field 0) (σ 0).1) =
      k.T.treeQuarkDensity f (L default) := by
  set G : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => ((1 / 2 : ℂ) • gammaPlus) x.2.2 x.2.1 *
    k.T.amp [(.quark f, true), (.antiquark f, false)] ![L default, L default]
      (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim)) with hG
  have e : k.T.treeQuarkDensity f (L default) = ∑ x, G x := by
    simp only [TargetSubgraph.treeQuarkDensity, Fintype.sum_prod_type, hG]
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (pdfTree (.quark f)) := fun x h =>
    treeIdx ((pdfTree (.quark f)).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
  rw [e]
  symm
  have hval : ∀ x, G x = colorFactorD (Term.base k R) (φ x) *
      targetFactor (Term.base k R) (φ x) L 0 *
        ((1 / 2 : ℂ) • gammaPlus) (spin4 ((pdfTree (.quark f)).g.field 1) (φ x 1).1)
          (spin4 ((pdfTree (.quark f)).g.field 0) (φ x 0).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 := by
      rw [colorFactorD_pdfTree_quark]
      rw [if_pos (show col3 FieldKind.eikonal (φ x 3).2 = col3 (FieldKind.antiquark f) (φ x 2).2
          from rfl), if_pos (show col3 FieldKind.eikonal (φ x 5).2 = col3 (FieldKind.quark f) (φ x 4).2
          from rfl), if_pos (show col3 (FieldKind.quark f) (φ x 0).2 =
          col3 (FieldKind.antiquark f) (φ x 2).2 from rfl), if_pos (show col3 (FieldKind.antiquark f)
          (φ x 1).2 = col3 (FieldKind.quark f) (φ x 4).2 from rfl), if_pos (show col3 FieldKind.eikonal
          (φ x 3).2 = col3 FieldKind.eikonal (φ x 5).2 from rfl)]
      norm_num
    rw [h1, one_mul, targetFactor_pdfTree_quark f k R hc hq, mul_comm]
    rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD (Term.base k R) σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_pdfTree_quark] at hcf
    have a1 : col3 .eikonal (σ 3).2 = col3 (.antiquark f) (σ 2).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a2 : col3 .eikonal (σ 5).2 = col3 (.quark f) (σ 4).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a3 : col3 (.quark f) (σ 0).2 = col3 (.antiquark f) (σ 2).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a4 : col3 (.antiquark f) (σ 1).2 = col3 (.quark f) (σ 4).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a5 : col3 .eikonal (σ 3).2 = col3 .eikonal (σ 5).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have e1 : @Eq (Fin 3) (σ 3).2 (σ 2).2 := a1
    have e2 : @Eq (Fin 3) (σ 5).2 (σ 4).2 := a2
    have e3 : @Eq (Fin 3) (σ 0).2 (σ 2).2 := a3
    have e4 : @Eq (Fin 3) (σ 1).2 (σ 4).2 := a4
    have e5 : @Eq (Fin 3) (σ 3).2 (σ 5).2 := a5
    have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
    have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
    have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (e3.trans (e1.symm.trans (e5.trans (e2.trans e4.symm))))
      · exact Prod.ext s2.symm e3
      · exact Prod.ext rfl (e3.trans e1.symm)
      · exact Prod.ext s4.symm (e3.trans (e1.symm.trans (e5.trans e2)))
      · exact Prod.ext rfl (e3.trans (e1.symm.trans e5))
    refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
    rw [hval, hφ]
    exact hne
  · intro x _ _
    exact hval x

/-- **[GE.E33w.h26]** The pre-integrand [GE.E26] of the quark tree graph: labelling factor times
the density [H3.d4]. -/
theorem preIntegrandD_pdfTree_quark {nf : ℕ} (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (pdfTree (.quark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) (H : HardSplit (pdfTree (.quark f)))
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * k.T.treeQuarkDensity f (H.loops default) := by
  have hs : (Term.base k R).kin.pdf.isSome := by simp [Term.base, hk]
  rw [preIntegrandD, if_pos hs]
  unfold pdfPreIntegrandD
  simp only [Term.factorTerm_base]
  rw [pdfChain_pdfTree_quark f k ξ hk R]
  have hT : (List.finRange (pdfTree (.quark f)).g.nV).find?
      (fun v => (pdfTree (.quark f)).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := pdfTree (.quark f)) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, List.finRange_succ, walkQuark, nextQuark]
  have he : eikLinesD (Term.base k R) H η = 1 := by
    simp (config := {decide := true}) [eikLinesD, Finset.prod_filter, Fin.prod_univ_succ, Canon.isCut,
      Parton.toField, FieldKind.dual]
  simp only [hT, show pdfGluonLegTarget (Γ := pdfTree (.quark f)) 0 = false from rfl,
    Bool.false_eq_true, ite_false, List.head?_cons, List.getLast?_singleton, hcl, he,
    pdfMatD_pdfTree_quark f k R H η d 1, gamma_cvec_n_eq_gammaPlus, pow_zero, mul_one]
  rw [← sum_pdfTree_quark f k R hc hq H.loops]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rfl

/-- **[GE.E33w.h25]** Integral over functions on a one-point type. -/
theorem integral_fun_unique_pdfTree {ι : Type*} [Unique ι] [Fintype ι] (g : ℝ → ℂ) :
    ∫ x : ι → ℝ, g (x default) = ∫ y : ℝ, g y := by
  have e : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  subst e
  exact (volume_preserving_funUnique ι ℝ).integral_comp' g

/-- **[GE.E33w.h27]** The `d`-dimensional value at fixed light-front variables [GE.E29] of the quark
tree graph: `(2π)^{−4}` times the labelling factor times the `k⁻` integral of the density. -/
theorem termEvalDAt_pdfTree_quark {nf : ℕ} (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting (pdfTree (.quark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) (ℓ : LoopMomenta (pdfTree (.quark f)))
    (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        ∫ m : ℝ, k.T.treeQuarkDensity f ⟨(ℓ default).1, m, (ℓ default).2⟩) := by
  have hl : (2 * Real.pi : ℂ) ^ (4 * (pdfTree (.quark f)).g.loops) = (2 * Real.pi : ℂ) ^ 4 := by
    rw [loops_pdfTree]
  have hU : ∫ x : FreeLoop (Term.base k R) → ℝ,
      k.T.treeQuarkDensity f ⟨(ℓ default).1, x default, (ℓ default).2⟩ =
      ∫ y : ℝ, k.T.treeQuarkDensity f ⟨(ℓ default).1, y, (ℓ default).2⟩ :=
    integral_fun_unique_pdfTree (fun y => k.T.treeQuarkDensity f ⟨(ℓ default).1, y, (ℓ default).2⟩)
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ (virtFree_pdfTree _ _ _)]
  simp only [termEvalDAt, hl, cutJac_pdfTree, hardMap_pdfTree,
    preIntegrandD_pdfTree_quark f k ξ hk R hc hq, Bool.false_eq_true, ite_false,
    Complex.ofReal_one, one_mul, mul_one, integral_const_mul]
  rw [hU]

/-- **[GE.E33w.h28]** Integral against the pinned measure [GE.E31a] on a one-point type: the
transverse integral at the pinned plus component. -/
theorem integral_pin_pdfTree {ι : Type*} [Unique ι] [Fintype ι] (x : ℝ) (g : LF.Momentum → ℂ) :
    ∫ ℓ : ι → LF.Momentum, g (ℓ default) ∂pinMeasure (fun _ => some x) =
      ∫ kT : EuclideanSpace ℝ (Fin 2), g (x, kT) := by
  have e : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  subst e
  refine ((measurePreserving_funUnique ((Measure.dirac x).prod volume) ι).integral_comp' g).trans ?_
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left x).integral_map]

/-- **[GE.E33w] The [G.36] value of the quark tree graph in correlator form:** `pdfTree (.quark f)`
has value `1/(3!·6!)` (its labelling factor, Q-D2) times Collins (6.31) at lowest order [GE.E33u],
at every `ε` and scale (no power of `g_s`). The operator matrix `γ(cvec n)` [GE.27g] is [H3.d5]'s
`γ⁺` ([GE.E33ag]). -/
theorem pdfGraphValue_pdfTree_quark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (.quark f) (pdfTree (.quark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        collinsTreePdf T (T.treeQuarkDensity f) ξ := by
  obtain ⟨R, hc, hq, hv⟩ := pdfGraphValue_pdfTree_reduce th D ct T (.quark f) (by simp) ξ μ ε
  rw [hv, pinPlus_pdfTree _ _ ξ rfl R hc hq]
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr fun η => ?_)
  symm
  refine (integral_congr_ae (ae_of_all _ fun ℓ => termEvalDAt_pdfTree_quark f
    ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (.quark f, ξ), false⟩ ξ rfl R hc hq ℓ η ε)).trans ?_
  refine (integral_pin_pdfTree (ι := Fin (pdfTree (.quark f)).g.loops) (ξ * T.Pplus)
    (fun p : LF.Momentum => ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        ∫ m : ℝ, T.treeQuarkDensity f ⟨p.1, m, p.2⟩))).trans ?_
  rw [integral_const_mul, integral_const_mul, collinsTreePdf]
  ring

/-- **[GE.E33x.h1] The PDF chain of the antiquark tree graph** [GE.E32]: `hs₁ = [1]` (the quark
half-edge at the target, towards the right operator), `hs₂ = [2]` (from the left operator back to
the target), operator sign `antiquarkOpSign` [GE.E13b]. -/
theorem pdfChain_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.antiquark f, ξ)) (R : MomentumRouting (pdfTree (.antiquark f))) :
    pdfChain (Term.base k R) = some ([1], [2], antiquarkOpSign) := by
  simp [pdfChain, Term.base, hk, hList, walkQuark, nextQuark, findField, isPdfOp,
    List.finRange, List.find?, Parton.toField, FieldKind.dual]
  rfl

/-- **[GE.E33x.h2] The PDF chain matrix of the antiquark tree graph** is the operator's `s γ⁺/2`
[GE.E13a] (no gluons). -/
theorem pdfMatD_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (pdfTree (.antiquark f))) (H : HardSplit (pdfTree (.antiquark f))) (η : ℝ)
    (d s : ℂ) :
    pdfMatD (Term.base k R) H η d [1] [2] s = (s / 2) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
  have hg : gluonReps (Γ := pdfTree (.antiquark f)) = [] := by
    simp [gluonReps, List.finRange, Parton.toField, FieldKind.dual]
  simp [pdfMatD, hg, pdfLineD, chainElemsD, quarkLineD, Term.base, matLine, fone, fmul, fsmul,
    pdfJunction, List.finRange, flatMatD_vec]

/-- **[GE.E33x.h3]** The target factor [GE.E11] of the antiquark tree graph: `T.amp` of the leg pair
`(q̄, q)` at leg momenta `(ℓ, ℓ)`, with the labels of half-edges `0` and `1`. -/
theorem targetFactor_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf) (R : MomentumRouting (pdfTree (.antiquark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0)
    (σ : Assign (pdfTree (.antiquark f))) (L : FullLoop (pdfTree (.antiquark f))) :
    targetFactor (Term.base k R) σ L 0 = k.T.amp [(.antiquark f, true), (.quark f, false)]
      ![L default, L default] (Fin.cons (σ 0).1 (Fin.cons (σ 1).1 finZeroElim))
      (Fin.cons (σ 0).2 (Fin.cons (σ 1).2 finZeroElim)) := by
  rw [targetFactor_eq_on_of_edges (targetFactorEdges_pdfTree (.antiquark f) (Term.base k R)) (by simp)]
  dsimp only [targetFactorOn]
  have hm : ∀ h, (Term.base k R).vertexMom h L = lineMomentum R k.q h L := fun h => by
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  congr 1
  · funext j
    fin_cases j
    · change (Term.base k R).vertexMom 0 L = L default
      rw [hm, lineMomentum_pdfTree _ R hc hq]
      simp
    · change lcNeg ((Term.base k R).vertexMom 1 L) = L default
      rw [hm, lineMomentum_pdfTree _ R hc hq]
      simp [lcNeg]
  all_goals funext j; fin_cases j <;> rfl

/-- **[GE.E33x.h4]** The colour factor [GE.E25] of the antiquark tree graph: the `δ`s of the operator
vertices and of the three lines. -/
theorem colorFactorD_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (pdfTree (.antiquark f))) (σ : Assign (pdfTree (.antiquark f))) :
    colorFactorD (Term.base k R) σ =
      (if col3 .eikonal (σ 3).2 = col3 (.quark f) (σ 2).2 then 1 else 0) *
      (if col3 .eikonal (σ 5).2 = col3 (.antiquark f) (σ 4).2 then 1 else 0) *
      ((if col3 (.antiquark f) (σ 0).2 = col3 (.quark f) (σ 2).2 then 1 else 0) *
      ((if col3 (.quark f) (σ 1).2 = col3 (.antiquark f) (σ 4).2 then 1 else 0) *
      (if col3 .eikonal (σ 3).2 = col3 .eikonal (σ 5).2 then 1 else 0))) := by
  simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter, isPdfOp,
    findField, hList, List.finRange_succ, Term.base, Parton.toField, FieldKind.dual] <;>
  by_cases h1 : col3 .eikonal (σ 3).2 = col3 (.quark f) (σ 2).2 <;>
  by_cases h2 : col3 .eikonal (σ 5).2 = col3 (.antiquark f) (σ 4).2 <;>
  by_cases h3 : col3 (.antiquark f) (σ 0).2 = col3 (.quark f) (σ 2).2 <;>
  by_cases h4 : col3 (.quark f) (σ 1).2 = col3 (.antiquark f) (σ 4).2 <;>
  by_cases h5 : col3 .eikonal (σ 3).2 = col3 .eikonal (σ 5).2 <;>
  simp_all

set_option linter.constructorNameAsVariable false in
/-- **[GE.E33x.h5]** The sum over index assignments [GE.E26a] of the antiquark tree graph, with the
chain matrix indexed `M[σ 0, σ 1]` as [GE.E26a] does for this graph ([GE.E33x.h1]):
`Σ_{c,i,j} (γ⁺/2)_{ij} Φ̄_{ic,jc}` (see B31, E33x transpose). -/
theorem sum_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf) (R : MomentumRouting (pdfTree (.antiquark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) (L : FullLoop (pdfTree (.antiquark f))) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (pdfTree (.antiquark f)) => tgtSpinOnly σ),
      colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L 0 *
        ((1 / 2 : ℂ) • gammaPlus) (spin4 ((pdfTree (.antiquark f)).g.field 0) (σ 0).1)
          (spin4 ((pdfTree (.antiquark f)).g.field 1) (σ 1).1) =
      ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) i j *
        k.T.amp [(.antiquark f, true), (.quark f, false)] ![L default, L default]
          (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) := by
  set G : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => ((1 / 2 : ℂ) • gammaPlus) x.2.1 x.2.2 *
    k.T.amp [(.antiquark f, true), (.quark f, false)] ![L default, L default]
      (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim)) with hG
  have e : (∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) i j *
        k.T.amp [(.antiquark f, true), (.quark f, false)] ![L default, L default]
          (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))) =
      ∑ x, G x := by
    simp only [Fintype.sum_prod_type, hG]
  let φ : Fin 3 × Fin 4 × Fin 4 → Assign (pdfTree (.antiquark f)) := fun x h =>
    treeIdx ((pdfTree (.antiquark f)).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
  rw [e]
  symm
  have hval : ∀ x, G x = colorFactorD (Term.base k R) (φ x) *
      targetFactor (Term.base k R) (φ x) L 0 *
        ((1 / 2 : ℂ) • gammaPlus) (spin4 ((pdfTree (.antiquark f)).g.field 0) (φ x 0).1)
          (spin4 ((pdfTree (.antiquark f)).g.field 1) (φ x 1).1) := by
    intro x
    have h1 : colorFactorD (Term.base k R) (φ x) = 1 := by
      rw [colorFactorD_pdfTree_antiquark]
      rw [if_pos (show col3 FieldKind.eikonal (φ x 3).2 = col3 (FieldKind.quark f) (φ x 2).2
          from rfl), if_pos (show col3 FieldKind.eikonal (φ x 5).2 = col3 (FieldKind.antiquark f) (φ x 4).2
          from rfl), if_pos (show col3 (FieldKind.antiquark f) (φ x 0).2 =
          col3 (FieldKind.quark f) (φ x 2).2 from rfl), if_pos (show col3 (FieldKind.quark f)
          (φ x 1).2 = col3 (FieldKind.antiquark f) (φ x 4).2 from rfl), if_pos (show col3 FieldKind.eikonal
          (φ x 3).2 = col3 FieldKind.eikonal (φ x 5).2 from rfl)]
      norm_num
    rw [h1, one_mul, targetFactor_pdfTree_antiquark f k R hc hq, mul_comm]
    rfl
  refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h hh
    fin_cases h <;> first | rfl | exact absurd rfl hh
  · intro x _ _ y _ _ hxy
    have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
    have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
    simp only [Prod.mk.injEq] at h0 h1
    exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
  · intro σ hσ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcf : colorFactorD (Term.base k R) σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [colorFactorD_pdfTree_antiquark] at hcf
    have a1 : col3 .eikonal (σ 3).2 = col3 (.quark f) (σ 2).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a2 : col3 .eikonal (σ 5).2 = col3 (.antiquark f) (σ 4).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a3 : col3 (.antiquark f) (σ 0).2 = col3 (.quark f) (σ 2).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a4 : col3 (.quark f) (σ 1).2 = col3 (.antiquark f) (σ 4).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have a5 : col3 .eikonal (σ 3).2 = col3 .eikonal (σ 5).2 := by
      by_contra h; apply hcf; rw [if_neg h]; ring
    have e1 : @Eq (Fin 3) (σ 3).2 (σ 2).2 := a1
    have e2 : @Eq (Fin 3) (σ 5).2 (σ 4).2 := a2
    have e3 : @Eq (Fin 3) (σ 0).2 (σ 2).2 := a3
    have e4 : @Eq (Fin 3) (σ 1).2 (σ 4).2 := a4
    have e5 : @Eq (Fin 3) (σ 3).2 (σ 5).2 := a5
    have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
    have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
    have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
      funext h
      fin_cases h
      · rfl
      · exact Prod.ext rfl (e3.trans (e1.symm.trans (e5.trans (e2.trans e4.symm))))
      · exact Prod.ext s2.symm e3
      · exact Prod.ext rfl (e3.trans e1.symm)
      · exact Prod.ext s4.symm (e3.trans (e1.symm.trans (e5.trans e2)))
      · exact Prod.ext rfl (e3.trans (e1.symm.trans e5))
    refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
    rw [hval, hφ]
    exact hne
  · intro x _ _
    exact hval x

/-- **[GE.E33x.h6]** The pre-integrand [GE.E26] of the antiquark tree graph: labelling factor
times `Σ_{c,i,j} (γ⁺/2)_{ij} Φ̄_{ic,jc}` at the loop momentum ([GE.E33x.h5]). -/
theorem preIntegrandD_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.antiquark f, ξ)) (R : MomentumRouting (pdfTree (.antiquark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) (H : HardSplit (pdfTree (.antiquark f)))
    (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) i j *
          k.T.amp [(.antiquark f, true), (.quark f, false)] ![H.loops default, H.loops default]
            (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)) := by
  have hs : (Term.base k R).kin.pdf.isSome := by simp [Term.base, hk]
  rw [preIntegrandD, if_pos hs]
  unfold pdfPreIntegrandD
  simp only [Term.factorTerm_base]
  rw [pdfChain_pdfTree_antiquark f k ξ hk R]
  have hT : (List.finRange (pdfTree (.antiquark f)).g.nV).find?
      (fun v => (pdfTree (.antiquark f)).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := pdfTree (.antiquark f)) = 0 := by
    refine closedFermionLoops_of_uncut (a := true) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, List.finRange_succ, walkQuark, nextQuark]
  have he : eikLinesD (Term.base k R) H η = 1 := by
    simp (config := {decide := true}) [eikLinesD, Finset.prod_filter, Fin.prod_univ_succ, Canon.isCut,
      Parton.toField, FieldKind.dual]
  simp only [hT, show pdfGluonLegTarget (Γ := pdfTree (.antiquark f)) 0 = false from rfl,
    Bool.false_eq_true, ite_false, List.head?_cons, List.getLast?_singleton, hcl, he,
    pdfMatD_pdfTree_antiquark f k R H η d antiquarkOpSign, gamma_cvec_n_eq_gammaPlus, pow_zero,
    mul_one]
  rw [show (antiquarkOpSign / 2 : ℂ) = 1 / 2 by simp [antiquarkOpSign]]
  rw [← sum_pdfTree_antiquark f k R hc hq H.loops]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rfl

/-- **[GE.E33x.h7]** The `d`-dimensional value at fixed light-front variables [GE.E29] of the
antiquark tree graph, for any `ρ` equal to the sum of [GE.E33x.h6]. -/
theorem termEvalDAt_pdfTree_antiquark {nf : ℕ} (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.antiquark f, ξ)) (R : MomentumRouting (pdfTree (.antiquark f)))
    (hc : ∀ j, R.coord j = 3) (hq : ∀ h, R.qCoeff h = 0) (ρ : LC → ℂ)
    (hρ : ∀ p, ρ p = ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) i j *
      k.T.amp [(.antiquark f, true), (.quark f, false)] ![p, p]
        (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim)))
    (ℓ : LoopMomenta (pdfTree (.antiquark f))) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        ∫ m : ℝ, ρ ⟨(ℓ default).1, m, (ℓ default).2⟩) := by
  have hl : (2 * Real.pi : ℂ) ^ (4 * (pdfTree (.antiquark f)).g.loops) = (2 * Real.pi : ℂ) ^ 4 := by
    rw [loops_pdfTree]
  have hU : ∫ x : FreeLoop (Term.base k R) → ℝ, ρ ⟨(ℓ default).1, x default, (ℓ default).2⟩ =
      ∫ y : ℝ, ρ ⟨(ℓ default).1, y, (ℓ default).2⟩ :=
    integral_fun_unique_pdfTree (fun y => ρ ⟨(ℓ default).1, y, (ℓ default).2⟩)
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ (virtFree_pdfTree _ _ _)]
  simp only [termEvalDAt, hl, cutJac_pdfTree, hardMap_pdfTree,
    preIntegrandD_pdfTree_antiquark f k ξ hk R hc hq, ← hρ, Bool.false_eq_true, ite_false,
    Complex.ofReal_one, one_mul, mul_one, integral_const_mul]
  rw [hU]

/-- **[GE.E33x.h8] The [G.36] value of the antiquark tree graph in correlator form**, for the
density `ρ = Σ_{c,i,j} (γ⁺/2)_{ij} Φ̄_{ic,jc}` that [GE.E26a] produces (Q-G8: `Φ̄_{ab} ∝ (v v̄)_{ba}`):
`1/(3!·6!)` times [GE.E33u] of `ρ`; [GE.E33t] is this `ρ`, so it gives [GE.E33x]. -/
theorem pdfGraphValue_pdfTree_antiquark_of (th : QCDTheory)
    (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ)
    (ε : ℂ) (ρ : LC → ℂ)
    (hρ : ∀ p, ρ p = ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℂ) • gammaPlus) i j *
      T.amp [(.antiquark f, true), (.quark f, false)] ![p, p]
        (Fin.cons i (Fin.cons j finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))) :
    pdfGraphValue th D ct T (.antiquark f) (pdfTree (.antiquark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * collinsTreePdf T ρ ξ := by
  obtain ⟨R, hc, hq, hv⟩ :=
    pdfGraphValue_pdfTree_reduce th D ct T (.antiquark f) (by simp) ξ μ ε
  rw [hv, pinPlus_pdfTree _ _ ξ rfl R hc hq]
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr fun η => ?_)
  symm
  refine (integral_congr_ae (ae_of_all _ fun ℓ => termEvalDAt_pdfTree_antiquark f
    ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (.antiquark f, ξ), false⟩ ξ rfl R hc hq ρ hρ
      ℓ η ε)).trans ?_
  refine (integral_pin_pdfTree (ι := Fin (pdfTree (.antiquark f)).g.loops) (ξ * T.Pplus)
    (fun p : LF.Momentum => ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        ∫ m : ℝ, ρ ⟨p.1, m, p.2⟩))).trans ?_
  rw [integral_const_mul, integral_const_mul, collinsTreePdf]
  ring

/-- **[GE.E33x] The [G.36] value of the antiquark tree graph in correlator form:**
`pdfTree (.antiquark f)` has value `1/(3!·6!)` times Collins (6.33) at lowest order [GE.E33u].
Proved from [GE.E33x.h8] ([GE.E33t] in the index order of B31 option (a)). -/
theorem pdfGraphValue_pdfTree_antiquark (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (.antiquark f) (pdfTree (.antiquark f)) ξ μ ε =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
        collinsTreePdf T (T.treeAntiquarkDensity f) ξ := by
  exact pdfGraphValue_pdfTree_antiquark_of th D ct T f ξ μ ε (T.treeAntiquarkDensity f)
    (fun _ => rfl)

/-- **[GE.E33aa.h1]** A vertex of the tree graph is determined by its kind and its side. -/
theorem pdfTree_vertex_inj (b : Parton nf) (u w : Fin 3)
    (hk : (pdfTree b).g.kind u = (pdfTree b).g.kind w)
    (hs : (pdfTree b).side u = (pdfTree b).side w) : u = w := by
  fin_cases u <;> fin_cases w <;> simp_all

/-- **[GE.E33aa.h2]** A half-edge of the tree graph is determined by its vertex and the vertex
of its partner. -/
theorem pdfTree_halfEdge_inj (b : Parton nf) (x y : Fin 6)
    (hv : (pdfTree b).g.vtx x = (pdfTree b).g.vtx y)
    (hp : (pdfTree b).g.vtx ((pdfTree b).g.pair x) = (pdfTree b).g.vtx ((pdfTree b).g.pair y)) :
    x = y := by
  revert hv hp
  fin_cases x <;> fin_cases y <;> simp (config := {decide := true})

/-- **[GE.E33aa.h3] The tree graph has no automorphism:** relabelling [GE.E33y] is injective in
the pair of permutations. -/
theorem relabel_pdfTree_injective (b : Parton nf) :
    Function.Injective fun σ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 6) =>
      (pdfTree b).relabel σ.1 σ.2 := by
  rintro ⟨σV, σH⟩ ⟨τV, τH⟩ h
  simp only [CutGraph.relabel, CutGraph.mk.injEq, FGraph.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨⟨hvtx, hkind, hpair, -⟩, hside⟩ := h
  have hVs : σV.symm = τV.symm := Equiv.ext fun v =>
    pdfTree_vertex_inj b _ _ (congrFun hkind v) (congrFun hside v)
  have hV : σV = τV := by simpa using congrArg Equiv.symm hVs
  subst hV
  have hHs : σH.symm = τH.symm := by
    refine Equiv.ext fun h => pdfTree_halfEdge_inj b _ _ (σV.injective (congrFun hvtx h)) ?_
    have e2 : σH.symm (τH ((pdfTree b).g.pair (τH.symm h))) =
        (pdfTree b).g.pair (σH.symm h) := by
      rw [Equiv.symm_apply_eq]; exact (congrFun hpair h).symm
    have e1 := congrFun hvtx (τH ((pdfTree b).g.pair (τH.symm h)))
    simp only [Equiv.symm_apply_apply, e2] at e1
    exact σV.injective e1
  have hH : σH = τH := by simpa using congrArg Equiv.symm hHs
  rw [hH]

/-- **[GE.E33aa] The tree graph has `3!·6!` distinct labellings** (it has no automorphism: the
target is the only target vertex, the two operator vertices sit on opposite sides, and the
half-edges are told apart by their vertex and their partner's vertex, [GE.E33aa.h3]). -/
theorem card_pdfTreeLabellings (b : Parton nf) :
    (pdfTreeLabellings b).card = Nat.factorial 3 * Nat.factorial 6 := by
  classical
  rw [pdfTreeLabellings, Finset.card_image_of_injective _ (relabel_pdfTree_injective b)]
  simp [Fintype.card_perm]

/-- **[GE.E33ac.h1] An order-0 PDF graph has three vertices:** the target and the two operator
vertices (every other vertex kind carries a power of `g_s`, as in [G.24]). First step of the
classification of `pdfGraphs b 0` (B31, fifth run). -/
theorem nV_of_mem_pdfGraphs_zero {Γ : CutGraph nf} {b : Parton nf}
    (hΓ : Γ ∈ pdfGraphs nf b 0) : Γ.g.nV = 3 := by
  classical
  obtain ⟨hP, hk⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v, w, hvw, hv, hw, -, -, huniq⟩ := hP.ops
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hP.one_target
  have htk : Γ.g.kind t = .target := by
    have : t ∈ Γ.verticesOfKind .target := by rw [ht]; exact Finset.mem_singleton_self t
    simpa [CutGraph.verticesOfKind] using this
  apply le_antisymm
  · have h1 := Γ.g.nV_le_card_zero_add_gPower
    rw [hk, add_zero] at h1
    refine h1.trans ?_
    calc (Finset.univ.filter fun u => (Γ.g.kind u).gPower = 0).card
        ≤ (Γ.verticesOfKind .target ∪ {v, w}).card := by
          apply Finset.card_le_card
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp only [Finset.mem_union, CutGraph.verticesOfKind, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          have hct := hP.wf.ct_pos u
          have hcur := hP.no_current u
          cases hk : Γ.g.kind u <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
      _ ≤ (Γ.verticesOfKind .target).card + ({v, w} : Finset _).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 2 := by rw [hP.one_target]; gcongr; exact Finset.card_le_two
      _ = 3 := rfl
  · have htv : t ≠ v := fun h => by rw [h, hv] at htk; cases htk
    have htw : t ≠ w := fun h => by rw [h, hw] at htk; cases htk
    calc 3 = ({t, v, w} : Finset (Fin Γ.g.nV)).card := by
          rw [Finset.card_insert_of_notMem (by simp [htv, htw]),
            Finset.card_pair hvw]
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Γ.g.nV := by simp

/-- **[GE.E33ab.h10] Loop coefficients of the routing of a labelling** of the tree graph: with
coordinate `σH 3`, half-edge `σH h` carries the tree's coefficient of `h` ([GE.E33w.h6]). -/
theorem loopCoeff_relabel_pdfTree (b : Parton nf) (σV : Equiv.Perm (Fin 3))
    (σH : Equiv.Perm (Fin 6)) (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (hc : ∀ j, R.coord j = σH 3) (h : Fin 6) (j : Fin (pdfTree b).g.loops) :
    R.loopCoeff (σH h) j = ![1, -1, -1, 1, 1, -1] h :=
  loopCoeff_pdfTree b R.unrelabel (fun j => by
    show σH.symm (R.coord j) = 3
    rw [hc j, Equiv.symm_apply_apply]) h j

/-- **[GE.E33ab.h11] The routing of a labelling of the tree graph** [GE.7]: coordinate `σH 3`,
no `q`, and the tree's loop coefficients carried along by `σH`. -/
theorem routing_relabel_pdfTree_coeff (b : Parton nf) (hb : b ≠ .gluon) (σV : Equiv.Perm (Fin 3))
    (σH : Equiv.Perm (Fin 6)) :
    ∃ R ∈ routing ((pdfTree b).relabel σV σH), (∀ j, R.coord j = σH 3) ∧
      (∀ e, R.qCoeff e = 0) ∧ ∀ h j, R.loopCoeff (σH h) j = ![1, -1, -1, 1, 1, -1] h := by
  obtain ⟨R, hR, ⟨j₀, hj₀⟩, hq⟩ := routing_relabel_pdfTree b hb σV σH
  have hc : ∀ j, R.coord j = σH 3 := fun j => by
    have : j = j₀ := Subsingleton.elim (h := (uniqueLoops_pdfTree b).instSubsingleton) j j₀
    rw [this, hj₀]
  exact ⟨R, hR, hc, hq, loopCoeff_relabel_pdfTree b σV σH R hc⟩

section RelabelTree

variable (b : Parton nf) (σV : Equiv.Perm (Fin 3)) (σH : Equiv.Perm (Fin 6))

/-- **[GE.E33ab.t0]** [GE.E33ab.r1]–[GE.E33ab.r6] for the tree graph (`Fin 3`, `Fin 6`). -/
@[simp] theorem relabelT_vtx (h : Fin 6) :
    ((pdfTree b).relabel σV σH).g.vtx (σH h) = σV ((pdfTree b).g.vtx h) :=
  relabel_vtx (pdfTree b) σV σH h
/-- **[GE.E33ab.t0]** -/
@[simp] theorem relabelT_pair (h : Fin 6) :
    ((pdfTree b).relabel σV σH).g.pair (σH h) = σH ((pdfTree b).g.pair h) :=
  relabel_pair (pdfTree b) σV σH h
/-- **[GE.E33ab.t0]** -/
@[simp] theorem relabelT_field (h : Fin 6) :
    ((pdfTree b).relabel σV σH).g.field (σH h) = (pdfTree b).g.field h :=
  relabel_field (pdfTree b) σV σH h
/-- **[GE.E33ab.t0]** -/
@[simp] theorem relabelT_kind (v : Fin 3) :
    ((pdfTree b).relabel σV σH).g.kind (σV v) = (pdfTree b).g.kind v :=
  relabel_kind (pdfTree b) σV σH v
/-- **[GE.E33ab.t0]** -/
@[simp] theorem relabelT_side (v : Fin 3) :
    ((pdfTree b).relabel σV σH).side (σV v) = (pdfTree b).side v :=
  relabel_side (pdfTree b) σV σH v
/-- **[GE.E33ab.t0]** -/
@[simp] theorem relabelT_isCut (h : Fin 6) :
    Canon.isCut ((pdfTree b).relabel σV σH) (σH h) = Canon.isCut (pdfTree b) h :=
  isCut_relabel (pdfTree b) σV σH h

/-- **[GE.E33ab.t1]** A labelling of the tree graph has one loop. -/
instance uniqueLoops_relabel_pdfTree : Unique (Fin ((pdfTree b).relabel σV σH).g.loops) :=
  uniqueLoops_pdfTree b

/-- **[GE.E33ab.t2]** A labelling of the tree graph has no counterterm vertex. -/
theorem hasCt_relabel_pdfTree : hasCt (Γ := (pdfTree b).relabel σV σH) = false :=
  (hasCt_relabel _ σV σH).trans (hasCt_pdfTree b)

/-- **[GE.E33ab.t3]** No term of a labelling of the tree graph is an on-shell insertion. -/
theorem onShellInsertion_relabel_pdfTree (t : Term ((pdfTree b).relabel σV σH)) :
    onShellInsertion t = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, rfl⟩ := σH.surjective x
  simp only [Bool.and_eq_true, relabelT_isCut, relabelT_pair, relabelT_vtx, relabelT_kind,
    relabelT_field] at hx
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hx
  revert h1 h2 h3 h4
  fin_cases y <;> simp (config := {decide := true}) [Canon.isCut]

/-- **[GE.E33ab.t4]** A labelling of the tree graph has no cut line [GE.E14f]. -/
theorem cutReps_relabel_pdfTree : cutReps (Γ := (pdfTree b).relabel σV σH) = [] :=
  cutReps_relabel_nil _ σV σH (cutReps_pdfTree b)

/-- **[GE.E33ab.t5]** No loop of a labelling of the tree graph is a solve loop [GE.E8]. -/
theorem cutLoop_relabel_pdfTree (t : Term ((pdfTree b).relabel σV σH))
    (j : Fin ((pdfTree b).relabel σV σH).g.loops) : cutLoop t j = false := by
  simp [cutLoop, solveLoops_of_noCut t (cutReps_relabel_pdfTree b σV σH)]

/-- **[GE.E33ab.t6]** The cut Jacobian [GE.E14a] of a labelling of the tree graph is `1`. -/
theorem cutJac_relabel_pdfTree (t : Term ((pdfTree b).relabel σV σH))
    (ℓ : LoopMomenta ((pdfTree b).relabel σV σH)) : cutJac t ℓ = 1 := by
  have : IsEmpty (Fin (cutReps (Γ := (pdfTree b).relabel σV σH)).length) := by
    rw [cutReps_relabel_pdfTree, List.length_nil]; infer_instance
  simp [cutJac, Matrix.det_isEmpty]

/-- **[GE.E33ab.t7]** The single free loop [GE.E14b] of a term of a labelling of the tree graph. -/
instance uniqueFreeLoop_relabel_pdfTree (t : Term ((pdfTree b).relabel σV σH)) :
    Unique (FreeLoop t) where
  default := ⟨default, cutLoop_relabel_pdfTree b σV σH t default⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- **[GE.E33ab.t8]** The momenta of the base term of a labelling of the tree graph [GE.E14m]. -/
theorem hardMap_relabel_pdfTree (k : Kin nf) (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (dir : Fin ((pdfTree b).relabel σV σH).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta ((pdfTree b).relabel σV σH)) (m : FreeLoop (Term.base k R) → ℝ) :
    hardMap (Term.base k R) dir lsq ℓ m = (fun j => ⟨(ℓ j).1, m default, (ℓ j).2⟩, 1) := by
  simp only [hardMap, Term.base]
  congr 1
  funext j
  simp only [assembleD, cutLoop_relabel_pdfTree, Bool.false_eq_true, dite_false]
  congr 1
  exact congrArg m (Subsingleton.elim _ _)

variable {b σV σH}

/-- **[GE.E33ab.t9]** The pull-back of a routing with coordinate `σH 3` has coordinate `3`. -/
theorem unrelabel_coord_pdfTree {R : MomentumRouting ((pdfTree b).relabel σV σH)}
    (hc : ∀ j, R.coord j = σH 3) (j : Fin (pdfTree b).g.loops) : R.unrelabel.coord j = 3 := by
  change σH.symm (R.coord j) = 3
  rw [hc j, Equiv.symm_apply_apply]

/-- **[GE.E33ab.t10]** A labelling of the tree graph has the tree shape [GE.E27g]. -/
theorem hardShape_relabel_pdfTree (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (hc : ∀ j, R.coord j = σH 3) : hardShape R = .tree :=
  hardShape_tree_of_unrelabel R (hardShape_pdfTree b R.unrelabel (unrelabel_coord_pdfTree hc))

/-- **[GE.E33ab.t11]** The loop of a labelling of the tree graph is pinned at `ℓ⁺ = ξP⁺`
[GE.E31]. -/
theorem pinPlus_relabel_pdfTree (k : Kin nf) (ξ : ℝ) (hk : k.pdf = some (b, ξ))
    (R : MomentumRouting ((pdfTree b).relabel σV σH)) (hc : ∀ j, R.coord j = σH 3)
    (hq : ∀ h, R.qCoeff h = 0) :
    pinPlus (Term.base k R) = fun _ => some (ξ * k.T.Pplus) := by
  funext j
  have he : eikCoord R j = true := by
    refine (eikCoord_unrelabel R j).trans ?_
    have h3 := unrelabel_coord_pdfTree hc j
    simp only [eikCoord]
    erw [h3]
    simp (config := {decide := true}) [Canon.isCut]
  simp [pinPlus, Term.base, hk, he, hc]
  erw [hq (σH 3)]
  simp

/-- **[GE.E33ab.t12]** Line momenta of a labelling of the tree graph: `±` the loop momentum,
carried along by `σH` ([GE.E33w.h20]). -/
theorem lineMomentum_relabel_pdfTree (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (hc : ∀ j, R.coord j = σH 3) (hq : ∀ h, R.qCoeff h = 0) (q : LC) (h : Fin 6)
    (L : FullLoop ((pdfTree b).relabel σV σH)) :
    lineMomentum R q (σH h) L = ⟨(![1, -1, -1, 1, 1, -1] h : ℤ) * (L default).plus,
      (![1, -1, -1, 1, 1, -1] h : ℤ) * (L default).minus,
      ((![1, -1, -1, 1, 1, -1] h : ℤ) : ℝ) • (L default).perp⟩ := by
  have hl := loopCoeff_relabel_pdfTree b σV σH R hc h default
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hq, Finset.univ_unique, Finset.sum_singleton]
  erw [hl, hq (σH h)]
  simp

open Filter Topology in
/-- **[GE.E33ab.t13] The value of a labelling of the tree graph as a `.tree` integral**
([GE.E33w.h13] for the labelling). -/
theorem pdfGraphValue_relabel_pdfTree_reduce (th : QCDTheory) (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf) (ha : a ≠ .gluon)
    (σV : Equiv.Perm (Fin 3)) (σH : Equiv.Perm (Fin 6)) (ξ μ : ℝ) (ε : ℂ) :
    ∃ R : MomentumRouting ((pdfTree a).relabel σV σH), (∀ j, R.coord j = σH 3) ∧
      (∀ h, R.qCoeff h = 0) ∧
      pdfGraphValue th D ct T a ((pdfTree a).relabel σV σH) ξ μ ε =
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt
              (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)
            false 0 0 ℓ η ε ∂pinMeasure (pinPlus
              (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R)) := by
  obtain ⟨R, hR, hc, hq, -⟩ := routing_relabel_pdfTree_coeff a ha σV σH
  replace hR : routing ((pdfTree a).relabel σV σH) = some R := hR
  refine ⟨R, hc, hq, ?_⟩
  set k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩
  have hp : (Term.base k R).pdfCt = none := rfl
  have hr : (Term.base k R).route = R := rfl
  have hμ : (Term.base k R).kin.μ = μ := rfl
  have hP := CutGraph.IsPDF.relabel (pdfTree_isPDF a ha) σV σH
  simp only [pdfGraphValue, pdfExpr, hR, ite_eq_right (pdfExpr_guard_false hP hR (ξ * T.Pplus)),
    evalD_single, one_smul]
  rw [termEvalD_of_pdfCt_none _ _ hp]
  simp only [termEvalDBare, hp, hasCt_relabel_pdfTree, onShellInsertion_relabel_pdfTree, hr,
    hardShape_relabel_pdfTree R hc, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    if_false]
  rw [ctCoeff_mul_couplingFactor_of_hasCt _ (hasCt_relabel_pdfTree a σV σH), hμ,
    FR.couplingFactor, CutGraph.gPower_relabel, gPower_pdfTree a]
  simp

/-! #### [GE.E33ab.t14]– The pre-integrand of a labelling of the tree graph -/

/-- **[GE.E33ab.t14]** Half-edges at a relabelled vertex of the tree graph filtered by species:
the images of those at the original vertex, up to order. -/
theorem filter_hList_relabelT (p : FieldKind nf → Bool) (v : Fin 3) :
    ((hList ((pdfTree b).relabel σV σH) (σV v)).filter
        fun h => p (((pdfTree b).relabel σV σH).g.field h)).Perm
      (((hList (pdfTree b) v).filter fun h => p ((pdfTree b).g.field h)).map σH) := by
  refine ((hList_relabel_perm (pdfTree b) σV σH v).filter _).trans ?_
  erw [List.filter_map]
  refine List.Perm.of_eq (congrArg _ (List.filter_congr fun h _ => ?_))
  show p ((pdfTree b).g.field (σH.symm (σH h))) = _
  rw [Equiv.symm_apply_apply]

/-- **[GE.E33ab.t15]** [GE.E33ab.t14] when the tree has one half-edge of the species there. -/
theorem filter_hList_relabelT_single (p : FieldKind nf → Bool) (v : Fin 3) {x : Fin 6}
    (hl : (hList (pdfTree b) v).filter (fun h => p ((pdfTree b).g.field h)) = [x]) :
    (hList ((pdfTree b).relabel σV σH) (σV v)).filter
        (fun h => p (((pdfTree b).relabel σV σH).g.field h)) = [σH x] := by
  have e := filter_hList_relabelT (b := b) (σV := σV) (σH := σH) p v
  rw [hl] at e
  exact List.perm_singleton.mp e

/-- **[GE.E33ab.t15]** [GE.E33ab.t14] when the tree has no half-edge of the species there. -/
theorem filter_hList_relabelT_nil (p : FieldKind nf → Bool) (v : Fin 3)
    (hl : (hList (pdfTree b) v).filter (fun h => p ((pdfTree b).g.field h)) = []) :
    (hList ((pdfTree b).relabel σV σH) (σV v)).filter
        (fun h => p (((pdfTree b).relabel σV σH).g.field h)) = [] := by
  have e := filter_hList_relabelT (b := b) (σV := σV) (σH := σH) p v
  rw [hl] at e
  exact List.Perm.eq_nil e

/-- **[GE.E33ab.t16]** The target of a labelling of the tree graph is `σV 0`. -/
theorem findTarget_relabelT :
    (List.finRange ((pdfTree b).relabel σV σH).g.nV).find?
      (fun v => ((pdfTree b).relabel σV σH).g.kind v == .target) =
      some (σV 0) := by
  refine find?_eq_some_of_unique (List.mem_finRange _) ?_ ?_
  · erw [relabelT_kind]; rfl
  · intro y _ hy
    obtain ⟨z, rfl⟩ := σV.surjective y
    erw [relabelT_kind] at hy
    congr 1
    revert hy
    fin_cases z <;> simp

/-- **[GE.E33ab.t17]** The operator vertices of a labelling of the tree graph. -/
theorem isPdfOp_relabelT (v : Fin 3) :
    isPdfOp (Γ := (pdfTree b).relabel σV σH) (σV v) = decide (v ≠ 0) := by
  unfold isPdfOp
  erw [relabelT_kind]
  fin_cases v <;> rfl

/-- **[GE.E33ab.t17]** -/
theorem ops_relabelT :
    ((List.finRange ((pdfTree b).relabel σV σH).g.nV).filter
      fun v => isPdfOp (Γ := (pdfTree b).relabel σV σH) v).Perm [σV 1, σV 2] := by
  have hne : ∀ x y : Fin 3, x ≠ y → σV x ≠ σV y := fun x y h e => h (σV.injective e)
  have hnd : [σV 1, σV 2].Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
    intro hm
    exact hne 1 2 (by decide) (List.mem_singleton.mp hm)
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hnd).mpr
  intro y
  refine List.mem_filter.trans ?_
  refine (and_iff_right (List.mem_finRange _)).trans ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  obtain ⟨z, rfl⟩ := σV.surjective y
  erw [isPdfOp_relabelT]
  fin_cases z
  · refine iff_of_false (by decide) ?_
    rintro (e | e)
    · exact hne 0 1 (by decide) e
    · exact hne 0 2 (by decide) e
  · exact iff_of_true (by decide) (Or.inl rfl)
  · exact iff_of_true (by decide) (Or.inr rfl)

/-- **[GE.E33ab.t18]** The colour label of a half-edge of a labelling, for the transported
assignment `σ ∘ σH⁻¹`. -/
theorem col3_relabelT (σ : Assign (pdfTree b)) (h : Fin 6) :
    col3 (((pdfTree b).relabel σV σH).g.field (σH h))
      ((fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) (σH h)).2 =
      col3 ((pdfTree b).g.field h) (σ h).2 := by
  show col3 ((pdfTree b).g.field (σH.symm (σH h))) (σ (σH.symm (σH h))).2 = _
  rw [Equiv.symm_apply_apply]

/-- **[GE.E33ab.t18]** The spin label, as [GE.E33ab.t18]. -/
theorem spin4_relabelT (σ : Assign (pdfTree b)) (h : Fin 6) :
    spin4 (((pdfTree b).relabel σV σH).g.field (σH h))
      ((fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) (σH h)).1 =
      spin4 ((pdfTree b).g.field h) (σ h).1 := by
  show spin4 ((pdfTree b).g.field (σH.symm (σH h))) (σ (σH.symm (σH h))).1 = _
  rw [Equiv.symm_apply_apply]

end RelabelTree

/-- **[GE.E33ab.t19] The line factor of the colour factor** [GE.E25] at a half-edge (the factor of
the product over pairs). -/
noncomputable def pairColorFactor {Γ : CutGraph nf} (σ : Assign Γ) (h : Fin Γ.g.nH) : ℂ :=
  match Γ.g.field h with
  | .quark _ | .antiquark _ =>
    if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
    else 0
  | .gluon | .ghost | .antighost =>
    if adjOf (Γ.g.field h) (σ h).2 = adjOf (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
    else 0
  | .eikonal =>
    if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
    else 0

/-- **[GE.E33ab.t19]** The line factor is `0` or `1`. -/
theorem pairColorFactor_mul_self {Γ : CutGraph nf} (σ : Assign Γ) (h : Fin Γ.g.nH) :
    pairColorFactor σ h * pairColorFactor σ h = pairColorFactor σ h := by
  unfold pairColorFactor
  split <;> split_ifs <;> simp

/-- **[GE.E33ab.t20]** A product over one half-edge of each pair is the product over all
half-edges, for a pair-symmetric factor with values `0`/`1`. -/
theorem prod_filter_lt_pair {α : Type*} [Fintype α] [LinearOrder α] (p : α → α)
    (hp : ∀ h, p (p h) = h) (hfix : ∀ h, p h ≠ h) (P : α → ℂ) (hsym : ∀ h, P (p h) = P h)
    (hid : ∀ h, P h * P h = P h) :
    ∏ h ∈ Finset.univ.filter (fun h => h < p h), P h = ∏ h, P h := by
  have h1 : ∏ h ∈ Finset.univ.filter (fun h => ¬ h < p h), P h =
      ∏ h ∈ Finset.univ.filter (fun h => h < p h), P h := by
    refine Finset.prod_nbij' p p ?_ ?_ (fun h _ => hp h) (fun h _ => hp h)
      (fun h _ => (hsym h).symm)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh ⊢
      rw [hp]; exact lt_of_le_of_ne hh (hfix h)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh ⊢
      rw [hp]; exact hh.le
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h => h < p h), h1,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ => (hid h).symm

section RelabelTreeQuark

/-- **[GE.E33ab.t21]** `findField` [GE.E6a] at a relabelled vertex of the tree graph, one half-edge
of the species. -/
theorem findField_relabelT {σV : Equiv.Perm (Fin 3)} {σH : Equiv.Perm (Fin 6)} (b : Parton nf)
    (v : Fin 3) (f : FieldKind nf) {x : Fin 6}
    (hl : (hList (pdfTree b) v).filter (fun h => decide ((pdfTree b).g.field h = f)) = [x]) :
    findField ((pdfTree b).relabel σV σH) (σV v) f 0 = some (σH x) := by
  unfold findField
  rw [filter_hList_relabelT_single (fun g => decide (g = f)) v hl]
  rfl

/-- **[GE.E33ab.t21]** `findField` at a relabelled vertex, no half-edge of the species. -/
theorem findField_relabelT_nil {σV : Equiv.Perm (Fin 3)} {σH : Equiv.Perm (Fin 6)}
    (b : Parton nf) (v : Fin 3) (f : FieldKind nf)
    (hl : (hList (pdfTree b) v).filter (fun h => decide ((pdfTree b).g.field h = f)) = []) :
    findField ((pdfTree b).relabel σV σH) (σV v) f 0 = none := by
  unfold findField
  rw [filter_hList_relabelT_nil (fun g => decide (g = f)) v hl]
  rfl

variable {σV : Equiv.Perm (Fin 3)} {σH : Equiv.Perm (Fin 6)}

/-- **[GE.E33ab.t21]** The next quark line from a half-edge of a labelling of the tree graph:
none at the operators and at the target. -/
theorem nextQuark_relabelT (b : Parton nf) (h : Fin 6) :
    nextQuark (Γ := (pdfTree b).relabel σV σH) (σH h) = none := by
  unfold nextQuark
  simp only
  erw [relabelT_pair, relabelT_vtx, relabelT_kind, relabelT_field]
  cases b <;> fin_cases h <;>
    simp (config := {decide := true}) [Parton.toField, FieldKind.dual] <;>
    exact findField_relabelT_nil _ _ _ (by
      simp (config := {decide := true}) [hList, List.finRange_succ, Parton.toField, FieldKind.dual])

/-- **[GE.E33ab.t22] The PDF chain of a labelling of the quark tree graph:** `([σH 0], [σH 4], 1)`
([GE.27f]). -/
theorem pdfChain_relabel_pdfTree_quark (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting ((pdfTree (.quark f)).relabel σV σH)) :
    pdfChain (Term.base k R) =
      some (([σH 0] : List (Fin ((pdfTree (.quark f)).relabel σV σH).g.nH)), ([σH 4] : List (Fin ((pdfTree (.quark f)).relabel σV σH).g.nH)), 1) := by
  have hw : ∀ h, walkQuark (Γ := ((pdfTree (.quark f)).relabel σV σH)) ((pdfTree (.quark f)).relabel σV σH).g.nH (σH h) = [] := fun h => by
    change walkQuark (Γ := ((pdfTree (.quark f)).relabel σV σH)) (5 + 1) (σH h) = []
    simp only [walkQuark, nextQuark_relabelT]
  have hq : ∀ v x, (hList (pdfTree (.quark f)) v).filter
      (fun h => match (pdfTree (.quark f)).g.field h with | .quark _ => true | _ => false) = [x] →
      (hList ((pdfTree (.quark f)).relabel σV σH) (σV v)).find?
        (fun h => match ((pdfTree (.quark f)).relabel σV σH).g.field h with | .quark _ => true | _ => false) = some (σH x) := by
    intro v x hl
    rw [← List.head?_filter]
    exact congrArg List.head?
      (filter_hList_relabelT_single (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl)
  have hq0 := hq 0 0 rfl
  have hq4 := hq 2 4 rfl
  have hv0 : ((pdfTree (.quark f)).relabel σV σH).g.vtx (((pdfTree (.quark f)).relabel σV σH).g.pair (σH 0)) = σV 1 := by
    erw [relabelT_pair, relabelT_vtx]; rfl
  have hv4 : ((pdfTree (.quark f)).relabel σV σH).g.vtx (((pdfTree (.quark f)).relabel σV σH).g.pair (σH 4)) = σV 0 := by
    erw [relabelT_pair, relabelT_vtx]; rfl
  have hops := ops_relabelT (b := .quark f) (σV := σV) (σH := σH)
  have hmem : ∀ y, y ∈ (List.finRange ((pdfTree (.quark f)).relabel σV σH).g.nV).filter (fun v => isPdfOp (Γ := ((pdfTree (.quark f)).relabel σV σH)) v) ↔
      y = σV 1 ∨ y = σV 2 := fun y =>
    hops.mem_iff.trans (List.mem_cons.trans (Iff.or Iff.rfl List.mem_singleton))
  have h2 : ((List.finRange ((pdfTree (.quark f)).relabel σV σH).g.nV).filter (fun v => isPdfOp (Γ := ((pdfTree (.quark f)).relabel σV σH)) v)).find?
      (fun v => v != σV 1) = some (σV 2) := by
    refine find?_eq_some_of_unique ((hmem _).2 (Or.inr rfl)) ?_ ?_
    · simpa using fun e => absurd (σV.injective e) (by decide)
    · intro y hy hy1
      rcases (hmem y).1 hy with rfl | rfl
      · simp at hy1
      · rfl
  have hk1 : ((pdfTree (.quark f)).relabel σV σH).g.kind (σV 1) = .pdfOp (.quark f) := relabelT_kind _ _ _ _
  have hk2 : ((pdfTree (.quark f)).relabel σV σH).g.kind (σV 2) = .pdfOp (.quark f) := relabelT_kind _ _ _ _
  have hk0 : ((pdfTree (.quark f)).relabel σV σH).g.kind (σV 0) = .target := relabelT_kind _ _ _ _
  have hlen : (hList ((pdfTree (.quark f)).relabel σV σH) (σV 0)).length = 2 :=
    (hList_relabel_perm (pdfTree (.quark f)) σV σH 0).length_eq.trans rfl
  unfold pdfChain
  simp only [Term.base, hk]
  rw [findTarget_relabelT]
  simp only [hlen, beq_self_eq_true, Bool.true_or, hops.length_eq]
  erw [hq0]; simp only [hw]; erw [hv0, h2]; simp only; erw [hq4]
  simp only [hw, List.nil_append, List.any_nil, Bool.false_and, Bool.or_false]
  erw [hv4, hk0, hk1, hk2]
  simp only [List.isEmpty_nil]
  refine if_pos ?_
  rw [Bool.and_eq_true]
  refine ⟨by simp only [beq_self_eq_true, Bool.and_true]; rfl, ?_⟩
  rw [List.all_eq_true]
  intro y _
  obtain ⟨z, rfl⟩ := σV.surjective y
  erw [relabelT_kind, isPdfOp_relabelT]
  fin_cases z <;> rfl

/-- **[GE.E33ab.t34] The PDF chain of a labelling of the antiquark tree graph:**
`([σH 1], [σH 2], antiquarkOpSign)` ([GE.E33x.h1]). -/
theorem pdfChain_relabel_pdfTree_antiquark (f : Fin nf) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (.antiquark f, ξ)) (R : MomentumRouting ((pdfTree (.antiquark f)).relabel σV σH)) :
    pdfChain (Term.base k R) =
      some (([σH 1] : List (Fin ((pdfTree (.antiquark f)).relabel σV σH).g.nH)), ([σH 2] : List (Fin ((pdfTree (.antiquark f)).relabel σV σH).g.nH)), antiquarkOpSign) := by
  have hw : ∀ h, walkQuark (Γ := ((pdfTree (.antiquark f)).relabel σV σH)) ((pdfTree (.antiquark f)).relabel σV σH).g.nH (σH h) = [] := fun h => by
    change walkQuark (Γ := ((pdfTree (.antiquark f)).relabel σV σH)) (5 + 1) (σH h) = []
    simp only [walkQuark, nextQuark_relabelT]
  have hq : ∀ v x, (hList (pdfTree (.antiquark f)) v).filter
      (fun h => match (pdfTree (.antiquark f)).g.field h with | .quark _ => true | _ => false) = [x] →
      (hList ((pdfTree (.antiquark f)).relabel σV σH) (σV v)).find?
        (fun h => match ((pdfTree (.antiquark f)).relabel σV σH).g.field h with | .quark _ => true | _ => false) = some (σH x) := by
    intro v x hl
    rw [← List.head?_filter]
    exact congrArg List.head?
      (filter_hList_relabelT_single (fun g : FieldKind nf => match g with | .quark _ => true | _ => false) v hl)
  have hq0 := hq 0 1 rfl
  have hq4 := hq 1 2 rfl
  have hv0 : ((pdfTree (.antiquark f)).relabel σV σH).g.vtx (((pdfTree (.antiquark f)).relabel σV σH).g.pair (σH 1)) = σV 2 := by
    erw [relabelT_pair, relabelT_vtx]; rfl
  have hv4 : ((pdfTree (.antiquark f)).relabel σV σH).g.vtx (((pdfTree (.antiquark f)).relabel σV σH).g.pair (σH 2)) = σV 0 := by
    erw [relabelT_pair, relabelT_vtx]; rfl
  have hops := ops_relabelT (b := .antiquark f) (σV := σV) (σH := σH)
  have hmem : ∀ y, y ∈ (List.finRange ((pdfTree (.antiquark f)).relabel σV σH).g.nV).filter (fun v => isPdfOp (Γ := ((pdfTree (.antiquark f)).relabel σV σH)) v) ↔
      y = σV 1 ∨ y = σV 2 := fun y =>
    hops.mem_iff.trans (List.mem_cons.trans (Iff.or Iff.rfl List.mem_singleton))
  have h2 : ((List.finRange ((pdfTree (.antiquark f)).relabel σV σH).g.nV).filter (fun v => isPdfOp (Γ := ((pdfTree (.antiquark f)).relabel σV σH)) v)).find?
      (fun v => v != σV 2) = some (σV 1) := by
    refine find?_eq_some_of_unique ((hmem _).2 (Or.inl rfl)) ?_ ?_
    · simpa using fun e => absurd (σV.injective e) (by decide)
    · intro y hy hy1
      rcases (hmem y).1 hy with rfl | rfl
      · rfl
      · simp at hy1
  have hk1 : ((pdfTree (.antiquark f)).relabel σV σH).g.kind (σV 1) = .pdfOp (.antiquark f) := relabelT_kind _ _ _ _
  have hk2 : ((pdfTree (.antiquark f)).relabel σV σH).g.kind (σV 2) = .pdfOp (.antiquark f) := relabelT_kind _ _ _ _
  have hk0 : ((pdfTree (.antiquark f)).relabel σV σH).g.kind (σV 0) = .target := relabelT_kind _ _ _ _
  have hlen : (hList ((pdfTree (.antiquark f)).relabel σV σH) (σV 0)).length = 2 :=
    (hList_relabel_perm (pdfTree (.antiquark f)) σV σH 0).length_eq.trans rfl
  unfold pdfChain
  simp only [Term.base, hk]
  rw [findTarget_relabelT]
  simp only [hlen, beq_self_eq_true, Bool.true_or, hops.length_eq]
  erw [hq0]; simp only [hw]; erw [hv0, h2]; simp only; erw [hq4]
  simp only [hw, List.nil_append, List.any_nil, Bool.false_and, Bool.or_false]
  erw [hv4, hk0, hk1, hk2]
  simp only [List.isEmpty_nil]
  refine if_pos ?_
  rw [Bool.and_eq_true]
  refine ⟨by simp only [beq_self_eq_true, Bool.and_true]; rfl, ?_⟩
  rw [List.all_eq_true]
  intro y _
  obtain ⟨z, rfl⟩ := σV.surjective y
  erw [relabelT_kind, isPdfOp_relabelT]
  fin_cases z <;> rfl

/-- **[GE.E33ab.t22a]** The tree graph has no uncut closed fermion loop [GE.E12b1]. -/
theorem uncutFermionLoops_pdfTree (b : Parton nf) : uncutFermionLoops (Γ := pdfTree b) = 0 := by
  cases b <;>
  simp (config := {decide := true}) [uncutFermionLoops, List.finRange_succ, walkQuark,
    nextQuark, Parton.toField, FieldKind.dual]

/-- **[GE.E33ab.t22b]** The exponent [GE.E12b] of the tree graph is `0`. -/
theorem closedFermionLoops_pdfTree (b : Parton nf) : closedFermionLoops (Γ := pdfTree b) = 0 := by
  cases b
  · exact closedFermionLoops_of_uncut (a := false) rfl (uncutFermionLoops_pdfTree _)
  · exact closedFermionLoops_of_uncut (a := true) rfl (uncutFermionLoops_pdfTree _)
  · exact closedFermionLoops_of_uncut (a := true) rfl (uncutFermionLoops_pdfTree _)

/-- **[GE.E33ab.t23]** A labelling of the tree graph has no closed fermion loop [GE.E12b]. -/
theorem closedFermionLoops_relabelT (b : Parton nf) :
    closedFermionLoops (Γ := (pdfTree b).relabel σV σH) = 0 := by
  have hu : uncutFermionLoops (Γ := (pdfTree b).relabel σV σH) = 0 := by
    refine uncutFermionLoops_eq_zero fun y => ?_
    obtain ⟨z, rfl⟩ := σH.surjective y
    have hw : walkQuark (Γ := (pdfTree b).relabel σV σH) ((pdfTree b).relabel σV σH).g.nH (σH z) =
        [] := by
      change walkQuark (Γ := (pdfTree b).relabel σV σH) (5 + 1) (σH z) = []
      simp only [walkQuark, nextQuark_relabelT]
    rw [hw]
    exact List.not_mem_nil
  have hr : closedFermionLoops (Γ := (pdfTree b).relabel σV σH) =
      closedFermionLoops (Γ := pdfTree b) :=
    closedFermionLoops_relabel_of_uncut (Γ := pdfTree b) σV σH (hu.trans (uncutFermionLoops_pdfTree b).symm)
  exact hr.trans (closedFermionLoops_pdfTree b)

/-- **[GE.E33ab.t24]** The eikonal propagators [GE.E32d] of a labelling of the tree graph: its
only eikonal line is cut, so the factor is `1`. -/
theorem eikLinesD_relabelT (b : Parton nf) (t : Term ((pdfTree b).relabel σV σH))
    (H : HardSplit ((pdfTree b).relabel σV σH)) (η : ℝ) : eikLinesD t H η = 1 := by
  unfold eikLinesD
  refine Finset.prod_eq_one fun y hy => ?_
  obtain ⟨z, rfl⟩ := σH.surjective y
  have hf := ((Finset.mem_filter.mp hy).2).2
  erw [relabelT_field] at hf
  have hc : Canon.isCut ((pdfTree b).relabel σV σH) (σH z) = true := by
    rw [relabelT_isCut]
    revert hf
    cases b <;> fin_cases z <;>
      simp (config := {decide := true}) [Canon.isCut, Parton.toField, FieldKind.dual]
  rw [if_pos hc]

/-- **[GE.E33ab.t25]** The line colour factor at a relabelled half-edge, for the transported
assignment. -/
theorem pairColorFactor_relabelT (b : Parton nf) (σ : Assign (pdfTree b)) (h : Fin 6) :
    pairColorFactor (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) (σH h) =
      pairColorFactor σ h := by
  unfold pairColorFactor
  erw [relabelT_pair]
  have ha : ∀ y : Fin 6, adjOf (((pdfTree b).relabel σV σH).g.field (σH y))
      ((fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) (σH y)).2 =
      adjOf ((pdfTree b).g.field y) (σ y).2 := fun y => by
    change adjOf ((pdfTree b).g.field (σH.symm (σH y))) (σ (σH.symm (σH y))).2 = _
    rw [Equiv.symm_apply_apply]
  rw [col3_relabelT, col3_relabelT, ha, ha]
  erw [relabelT_field]

/-- **[GE.E33ab.t25]** The line colour factor of the tree graph is symmetric under `pair`. -/
theorem pairColorFactor_pair_pdfTree (b : Parton nf) (σ : Assign (pdfTree b)) (h : Fin 6) :
    pairColorFactor σ ((pdfTree b).g.pair h) = pairColorFactor σ h := by
  unfold pairColorFactor
  cases b <;> fin_cases h <;> simp [Parton.toField, FieldKind.dual] <;>
    split_ifs <;> first | rfl | simp_all [eq_comm]

/-- **[GE.E33ab.t26] The line part of the colour factor** [GE.E25] **of a labelling of the tree
graph** at the transported assignment `σ ∘ σH⁻¹` is the tree graph's line part at `σ`. -/
theorem prod_pairColorFactor_relabelT (b : Parton nf) (σ : Assign (pdfTree b)) :
    ∏ h ∈ Finset.univ.filter (fun h : Fin ((pdfTree b).relabel σV σH).g.nH =>
        h < ((pdfTree b).relabel σV σH).g.pair h),
      pairColorFactor (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) h =
    ∏ h ∈ Finset.univ.filter (fun h : Fin 6 => h < (pdfTree b).g.pair h), pairColorFactor σ h := by
  have hfix : ∀ z : Fin 6, (pdfTree b).g.pair z ≠ z := fun z => by
    fin_cases z <;> simp (config := {decide := true})
  rw [prod_filter_lt_pair _ (pdfTree b).g.pair_invol hfix _ (pairColorFactor_pair_pdfTree b σ)
    (pairColorFactor_mul_self σ)]
  refine (prod_filter_lt_pair _ ((pdfTree b).relabel σV σH).g.pair_invol (fun y => ?_) _
    (fun y => ?_) (pairColorFactor_mul_self _)).trans
    (Fintype.prod_equiv σH _ _ fun z => (pairColorFactor_relabelT b σ z).symm).symm
  · obtain ⟨z, rfl⟩ := σH.surjective y
    erw [relabelT_pair]
    exact fun e => hfix z (σH.injective e)
  · obtain ⟨z, rfl⟩ := σH.surjective y
    erw [relabelT_pair, pairColorFactor_relabelT, pairColorFactor_relabelT,
      pairColorFactor_pair_pdfTree]

end RelabelTreeQuark

/-- **[GE.E33ab.t27] The vertex factor of the colour factor** [GE.E25] at a vertex (the factor of
the product over vertices). -/
noncomputable def vertexColorFactor {Γ : CutGraph nf} (t : Term Γ) (σ : Assign Γ)
    (v : Fin Γ.g.nV) : ℂ :=
  let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  if Γ.g.kind v = .target then 1 else
    if isPdfOp v then
      match findField Γ v .eikonal 0,
        ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with
      | some e, some hp =>
        if col3 (Γ.g.field e) (σ e).2 = col3 (Γ.g.field hp) (σ hp).2 then 1 else 0
      | _, _ => 0
    else if Γ.g.kind v = .eikonalG then
      match findField Γ v .eikonal 0, findField Γ v .eikonal 1, findField Γ v .gluon 0 with
      | some e1, some e2, some hg =>
        eikonalVertexColor σ e1 e2 hg
      | _, _, _ => 0
    else
    match Model.SM.slotKinds (Γ.g.kind v) with
    | none => 0
    | some l =>
      let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v l
      let a : ℕ → Model.SM.Adj := fun i => match he i with
        | some h => adjOf (Γ.g.field h) (σ h).2
        | none => 0
      match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v)
          zero zero 0, he 1, he 0 with
      | some (_, colF), some hOut, some hIn =>
        colF a (col3 (Γ.g.field hOut) (σ hOut).2) (col3 (Γ.g.field hIn) (σ hIn).2)
      | none, _, _ =>
        match Model.SM.bosonColor (Γ.g.kind v) with
        | some c => c a
        | none => 0
      | _, _, _ => 0

/-- **[GE.E33ab.t27]** The colour factor [GE.E25] splits into vertex and line factors. -/
theorem colorFactorD_eq_prod {Γ : CutGraph nf} (t : Term Γ) (σ : Assign Γ) :
    colorFactorD t σ = (∏ v, vertexColorFactor t σ v) *
      ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), pairColorFactor σ h :=
  rfl

section RelabelTreeColour

variable {σV : Equiv.Perm (Fin 3)} {σH : Equiv.Perm (Fin 6)}

/-- **[GE.E33ab.t28]** The vertex colour factor at the relabelled target: `1`. -/
theorem vertexColorFactor_relabelT_target (b : Parton nf)
    (t' : Term ((pdfTree b).relabel σV σH)) (t : Term (pdfTree b)) (σ : Assign (pdfTree b)) :
    vertexColorFactor t' (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) (σV 0) =
      vertexColorFactor t σ 0 := by
  unfold vertexColorFactor
  erw [relabelT_kind]
  rfl

/-- **[GE.E33ab.t28]** The vertex colour factor at a relabelled operator vertex `v` (with
Wilson-line half-edge `x` and parton half-edge `y`). -/
theorem vertexColorFactor_relabelT_op (b : Parton nf)
    (t' : Term ((pdfTree b).relabel σV σH)) (t : Term (pdfTree b)) (σ : Assign (pdfTree b))
    (v : Fin 3) (hv : v ≠ 0) (x y : Fin 6)
    (hx : (hList (pdfTree b) v).filter (fun h => decide ((pdfTree b).g.field h = .eikonal)) = [x])
    (hy : (hList (pdfTree b) v).filter (fun h => (pdfTree b).g.field h != .eikonal) = [y]) :
    vertexColorFactor t' (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) (σV v) =
      vertexColorFactor t σ v := by
  have hop : isPdfOp (Γ := pdfTree b) v = true := by
    revert hv; fin_cases v <;> simp <;> rfl
  have hk : (pdfTree b).g.kind v ≠ .target := by
    revert hv; fin_cases v <;> simp
  have hf : findField (pdfTree b) v .eikonal 0 = some x := by
    unfold findField; rw [hx]; rfl
  have hy' : ((hList (pdfTree b) v).filter fun h => (pdfTree b).g.field h != .eikonal)[0]? =
      some y := by rw [hy]; rfl
  have hy'' := filter_hList_relabelT_single (σV := σV) (σH := σH)
    (fun g => g != FieldKind.eikonal) v hy
  unfold vertexColorFactor
  erw [relabelT_kind, isPdfOp_relabelT, findField_relabelT b v .eikonal hx, hy'']
  rw [hop, hf, hy']
  simp only [hk, ite_false, ite_true]
  refine (if_pos (decide_eq_true hv)).trans ?_
  change (if col3 ((pdfTree b).g.field (σH.symm (σH x))) (σ (σH.symm (σH x))).2 =
      col3 ((pdfTree b).g.field (σH.symm (σH y))) (σ (σH.symm (σH y))).2 then (1 : ℂ) else 0) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]


/-- **[GE.E33ab.t29] The colour factor** [GE.E25] **of a labelling of the tree graph** at the
transported assignment `σ ∘ σH⁻¹` is the tree graph's at `σ`. -/
theorem colorFactorD_relabelT (b : Parton nf) (t' : Term ((pdfTree b).relabel σV σH))
    (t : Term (pdfTree b)) (σ : Assign (pdfTree b)) :
    colorFactorD t' (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) =
      colorFactorD t σ := by
  refine (colorFactorD_eq_prod _ _).trans (Eq.trans ?_ (colorFactorD_eq_prod _ _).symm)
  refine congrArg₂ (· * ·) ?_ (prod_pairColorFactor_relabelT b σ)
  have h0 := vertexColorFactor_relabelT_target (σV := σV) (σH := σH) b t' t σ
  have h1 := vertexColorFactor_relabelT_op (σV := σV) (σH := σH) b t' t σ 1 (by decide) 3 2
    (by cases b <;> simp (config := {decide := true}) [hList, List.finRange_succ,
      Parton.toField, FieldKind.dual])
    (by cases b <;> simp (config := {decide := true}) [hList, List.finRange_succ,
      List.filter_cons, bne_iff_ne, Parton.toField, FieldKind.dual])
  have h2 := vertexColorFactor_relabelT_op (σV := σV) (σH := σH) b t' t σ 2 (by decide) 5 4
    (by cases b <;> simp (config := {decide := true}) [hList, List.finRange_succ,
      Parton.toField, FieldKind.dual])
    (by cases b <;> simp (config := {decide := true}) [hList, List.finRange_succ,
      List.filter_cons, bne_iff_ne, Parton.toField, FieldKind.dual])
  have hv : ∀ v : Fin 3, vertexColorFactor t σ v =
      vertexColorFactor t' (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH))
        (σV v) := by
    intro v
    fin_cases v
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
  exact (Fintype.prod_equiv σV _ _ hv).symm

/-- **[GE.E33ab.t29]** The transported assignment carries spin labels only on the target's
half-edges iff the original one does [GE.E25a]. -/
theorem tgtSpinOnly_relabelT (b : Parton nf) (σ : Assign (pdfTree b)) :
    tgtSpinOnly (Γ := (pdfTree b).relabel σV σH)
      (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) ↔ tgtSpinOnly σ := by
  unfold tgtSpinOnly
  constructor
  · intro H h hk
    have := H (σH h) (by erw [relabelT_vtx, relabelT_kind]; exact hk)
    exact (spin4_relabelT (σV := σV) σ h).symm.trans this
  · intro H h' hk
    obtain ⟨h, rfl⟩ := σH.surjective h'
    exact (spin4_relabelT (σV := σV) σ h).trans
      (H h (by erw [relabelT_vtx, relabelT_kind] at hk; exact hk))

/-- **[GE.E33ab.t30]** Filtering a list that is a permutation of `[a, b]`, `a` passing and `b`
failing the test. -/
theorem filter_append_of_perm_pair {α : Type*} {l : List α} {a c : α} (hp : l.Perm [a, c])
    (p : α → Bool) (ha : p a = true) (hc : p c = false) :
    l.filter p ++ l.filter (fun x => !p x) = [a, c] := by
  have h1 : l.filter p = [a] :=
    List.perm_singleton.mp ((hp.filter p).trans (by simp [ha, hc]))
  have h2 : l.filter (fun x => !p x) = [c] :=
    List.perm_singleton.mp ((hp.filter _).trans (by simp [ha, hc]))
  rw [h1, h2]; rfl

/-- **[GE.E33ab.t30]** The target legs of a labelling of the tree graph in PDF order [GE.E11]:
`[σH 0, σH 1]`. -/
theorem targetFactorEdges_relabelT (b : Parton nf) (t' : Term ((pdfTree b).relabel σV σH))
    (hpdf : t'.kin.pdf.isSome = true) :
    targetFactorEdges t' (σV 0) = [σH 0, σH 1] := by
  have hp : (hList ((pdfTree b).relabel σV σH) (σV 0)).Perm [σH 0, σH 1] :=
    (hList_relabel_perm (pdfTree b) σV σH 0).trans (List.Perm.of_eq rfl)
  have hl : (hList ((pdfTree b).relabel σV σH) (σV 0)).length = 2 := hp.length_eq
  simp only [targetFactorEdges, hl, hpdf, show ¬ ((3 : ℕ) ≤ 2) by decide,
    Bool.false_eq_true, ite_false, Bool.true_or, ite_true]
  refine filter_append_of_perm_pair hp _ ?_ ?_
  · erw [relabelT_pair, side_vtx_relabel]; rfl
  · erw [relabelT_pair, side_vtx_relabel]; rfl

/-- **[GE.E33ab.t31]** The target amplitude on two legs [GE.E11] for a base term. -/
theorem targetFactorOn_pair {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (a c : Fin Γ.g.nH) :
    targetFactorOn (Term.base k R) σ ℓ [a, c] = k.T.amp
      [(Γ.g.field a, Γ.side (Γ.g.vtx (Γ.g.pair a))), (Γ.g.field c, Γ.side (Γ.g.vtx (Γ.g.pair c)))]
      ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then (Term.base k R).vertexMom a ℓ
          else lcNeg ((Term.base k R).vertexMom a ℓ),
        if Γ.side (Γ.g.vtx (Γ.g.pair c)) then (Term.base k R).vertexMom c ℓ
          else lcNeg ((Term.base k R).vertexMom c ℓ)]
      (Fin.cons (σ a).1 (Fin.cons (σ c).1 finZeroElim))
      (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ c).2) finZeroElim)) := by
  dsimp only [targetFactorOn]
  congr 1
  all_goals funext j; fin_cases j <;> rfl

/-- **[GE.E33ab.t32] The target factor** [GE.E11] **of a labelling of the tree graph** at the
transported assignment: the tree's legs `0, 1` at momenta `(ℓ, ℓ)` ([GE.E33w.h21]). -/
theorem targetFactor_relabelT (b : Parton nf) (k : Kin nf) (hpdf : k.pdf.isSome = true)
    (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (hc : ∀ j, R.coord j = σH 3) (hq : ∀ h, R.qCoeff h = 0)
    (σ : Assign (pdfTree b)) (L : FullLoop ((pdfTree b).relabel σV σH)) :
    targetFactor (Term.base k R)
        (fun h' => σ (σH.symm h') : Assign ((pdfTree b).relabel σV σH)) L (σV 0) =
      k.T.amp [((pdfTree b).g.field 0, true), ((pdfTree b).g.field 1, false)]
        ![L default, L default] (Fin.cons (σ 0).1 (Fin.cons (σ 1).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ 0).2) (Fin.cons (toColorIdx _ (σ 1).2) finZeroElim)) := by
  have key : ∀ (x0 x1 : Fin 6) (s0 s1 : Bool) (m : Fin 2 → LC), x0 = 0 → x1 = 1 → s0 = true →
      s1 = false → m = ![L default, L default] →
      k.T.amp [((pdfTree b).g.field x0, s0), ((pdfTree b).g.field x1, s1)] m
        (Fin.cons (σ x0).1 (Fin.cons (σ x1).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ x0).2) (Fin.cons (toColorIdx _ (σ x1).2) finZeroElim)) =
      k.T.amp [((pdfTree b).g.field 0, true), ((pdfTree b).g.field 1, false)]
        ![L default, L default] (Fin.cons (σ 0).1 (Fin.cons (σ 1).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ 0).2) (Fin.cons (toColorIdx _ (σ 1).2) finZeroElim)) := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl; rfl
  have hm : ∀ h, (Term.base k R).vertexMom h L = lineMomentum R k.q h L := fun h => by
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hs0 : ((pdfTree b).relabel σV σH).side (((pdfTree b).relabel σV σH).g.vtx
      (((pdfTree b).relabel σV σH).g.pair (σH 0))) = true := by
    erw [relabelT_pair, side_vtx_relabel]; rfl
  have hs1 : ((pdfTree b).relabel σV σH).side (((pdfTree b).relabel σV σH).g.vtx
      (((pdfTree b).relabel σV σH).g.pair (σH 1))) = false := by
    erw [relabelT_pair, side_vtx_relabel]; rfl
  refine (targetFactor_eq_on_of_edges (targetFactorEdges_relabelT _ (Term.base k R) hpdf)
    (Nat.le_succ 2) _ L).trans ?_
  refine (targetFactorOn_pair k R _ L _ _).trans ?_
  refine key _ _ _ _ _ (σH.symm_apply_apply 0) (σH.symm_apply_apply 1) hs0 hs1 ?_
  funext j
  fin_cases j <;> simp [lcNeg]
  · exact (hm _).trans ((lineMomentum_relabel_pdfTree R hc hq k.q 0 L).trans (by simp))
  · rw [(hm (σH 1)).trans (lineMomentum_relabel_pdfTree R hc hq k.q 1 L)]
    simp

/-- **[GE.E33ab.t33] The PDF chain matrix** [GE.E32f] **of a labelling of the tree graph** with
target-line ends: `s γ⁺/2` as for the tree graph ([GE.27g]). -/
theorem pdfMatD_relabelT (b : Parton nf) (hb : b ≠ .gluon) (k : Kin nf)
    (R : MomentumRouting ((pdfTree b).relabel σV σH)) (H : HardSplit ((pdfTree b).relabel σV σH))
    (η : ℝ) (d s : ℂ) (x y : Fin 6)
    (hx : (pdfTree b).g.kind ((pdfTree b).g.vtx x) = .target ∨
      (pdfTree b).g.kind ((pdfTree b).g.vtx ((pdfTree b).g.pair x)) = .target)
    (hy : (pdfTree b).g.kind ((pdfTree b).g.vtx y) = .target ∨
      (pdfTree b).g.kind ((pdfTree b).g.vtx ((pdfTree b).g.pair y)) = .target) :
    pdfMatD (Term.base k R) H η d [σH x] [σH y] s = (s / 2) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
  have hg : gluonReps (Γ := (pdfTree b).relabel σV σH) = [] := by
    unfold gluonReps
    refine List.filter_eq_nil_iff.mpr fun z _ => ?_
    obtain ⟨w, rfl⟩ := σH.surjective z
    erw [relabelT_field]
    cases b
    · fin_cases w <;> simp (config := {decide := true}) [Parton.toField, FieldKind.dual]
    · fin_cases w <;> simp (config := {decide := true}) [Parton.toField, FieldKind.dual]
    · exact absurd rfl hb
  have he : ((List.finRange ((pdfTree b).relabel σV σH).g.nV).filter
      fun v => ((pdfTree b).relabel σV σH).g.kind v == .eikonalG) = [] := by
    refine List.filter_eq_nil_iff.mpr fun z _ => ?_
    obtain ⟨w, rfl⟩ := σV.surjective z
    erw [relabelT_kind]
    fin_cases w <;> simp
  have hl : ∀ z : Fin 6, ((pdfTree b).g.kind ((pdfTree b).g.vtx z) = .target ∨
      (pdfTree b).g.kind ((pdfTree b).g.vtx ((pdfTree b).g.pair z)) = .target) →
      quarkLineD (Term.base k R) H η (σH z) = fone := by
    intro z hz
    have ht : (((pdfTree b).relabel σV σH).g.kind (((pdfTree b).relabel σV σH).g.vtx (σH z)) ==
          .target ||
        ((pdfTree b).relabel σV σH).g.kind (((pdfTree b).relabel σV σH).g.vtx
          (((pdfTree b).relabel σV σH).g.pair (σH z))) == .target) = true := by
      erw [relabelT_pair, relabelT_vtx, relabelT_vtx, relabelT_kind, relabelT_kind]
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact hz
    have hz' : (![VertexKind.target, VertexKind.pdfOp b, VertexKind.pdfOp b] : Fin 3 → VertexKind nf)
          ((![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) z) = VertexKind.target ∨
        (![VertexKind.target, VertexKind.pdfOp b, VertexKind.pdfOp b] : Fin 3 → VertexKind nf)
          ((![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) ((![2, 4, 0, 5, 1, 3] : Fin 6 → Fin 6) z)) =
          VertexKind.target := hz
    unfold quarkLineD
    rcases hz' with h | h <;> simp [h, Term.base, matLine, fmul, fone]
  simp [pdfMatD, hg, pdfLineD, chainElemsD, he, hl x hx, hl y hy, fone, fmul, fsmul,
    pdfJunction, flatMatD_vec]


set_option maxHeartbeats 400000 in
/-- **[GE.E33ab.t35] The pre-integrand** [GE.E26a] **of a labelling of the tree graph** is the tree
graph's (for a quark or an antiquark), at the same loop momenta: the sum over index assignments is
reindexed by `σ ↦ σ ∘ σH⁻¹` ([GE.E33ab.t16]–t33). -/
theorem preIntegrandD_relabel_pdfTree (b : Parton nf) (hb : b ≠ .gluon) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (b, ξ)) (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (hc : ∀ j, R.coord j = σH 3) (hq : ∀ h, R.qCoeff h = 0) (R0 : MomentumRouting (pdfTree b))
    (hc0 : ∀ j, R0.coord j = 3) (hq0 : ∀ h, R0.qCoeff h = 0)
    (H : HardSplit ((pdfTree b).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      preIntegrandD (Term.base k R0) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  have hs : (Term.base k R).kin.pdf.isSome := by simp [Term.base, hk]
  have hpdf : k.pdf.isSome = true := by simp [hk]
  have hiff := fun σ => tgtSpinOnly_relabelT (σV := σV) (σH := σH) b σ
  have hcol := fun σ => colorFactorD_relabelT b (Term.base k R) (Term.base k R0) σ
  have htf := fun σ => targetFactor_relabelT b k hpdf R hc hq σ H.loops
  -- the reindexing of the sum over index assignments
  have hsum : ∀ (x y : Fin 6) (M : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ σ : Assign (pdfTree b), targetFactor (Term.base k R0) σ H.loops 0 =
        k.T.amp [((pdfTree b).g.field 0, true), ((pdfTree b).g.field 1, false)]
          ![H.loops default, H.loops default] (Fin.cons (σ 0).1 (Fin.cons (σ 1).1 finZeroElim))
          (Fin.cons (toColorIdx _ (σ 0).2) (Fin.cons (toColorIdx _ (σ 1).2) finZeroElim))) →
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((pdfTree b).relabel σV σH) => tgtSpinOnly σ),
        colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ H.loops (σV 0) *
          M (spin4 (((pdfTree b).relabel σV σH).g.field (σH x)) (σ (σH x)).1)
            (spin4 (((pdfTree b).relabel σV σH).g.field (σH y)) (σ (σH y)).1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (pdfTree b) => tgtSpinOnly σ),
        colorFactorD (Term.base k R0) σ * targetFactor (Term.base k R0) σ H.loops 0 *
          M (spin4 ((pdfTree b).g.field x) (σ x).1) (spin4 ((pdfTree b).g.field y) (σ y).1) := by
    intro x y M htf0
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (Fintype.sum_equiv (Equiv.piCongrLeft' (fun h => HIdx (pdfTree b) h) σH :
      Assign (pdfTree b) ≃ Assign ((pdfTree b).relabel σV σH)) _ _ (fun σ => ?_)).symm
    split_ifs with h1 h2 h2
    · exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hcol σ).symm ((htf0 σ).trans (htf σ).symm))
        (congrArg₂ (fun i j => M i j) (spin4_relabelT (σV := σV) σ x).symm
          (spin4_relabelT (σV := σV) σ y).symm)
    · exact absurd ((hiff σ).2 h1) h2
    · exact absurd ((hiff σ).1 h2) h1
    · rfl
  have hs0 : (Term.base k R0).kin.pdf.isSome := by simp [Term.base, hk]
  simp only [preIntegrandD, hs, hs0, ite_true]
  unfold pdfPreIntegrandD
  simp only [Term.factorTerm_base]
  have hT : (List.finRange (pdfTree b).g.nV).find?
      (fun v => (pdfTree b).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl := closedFermionLoops_pdfTree b
  rw [findTarget_relabelT, hT]
  have hthree : pdfGluonLegTarget (Γ := (pdfTree b).relabel σV σH) (σV 0) = false := by
    have hlen : (hList ((pdfTree b).relabel σV σH) (σV 0)).length = 2 :=
      (hList_relabel_perm (pdfTree b) σV σH 0).length_eq.trans rfl
    simp [pdfGluonLegTarget, hlen]
  have hthree₀ : pdfGluonLegTarget (Γ := pdfTree b) 0 = false := by
    cases b <;> rfl
  cases b with
  | quark f =>
    rw [pdfChain_relabel_pdfTree_quark f k ξ hk R, pdfChain_pdfTree_quark f k ξ hk R0]
    have hp4 : ((pdfTree (.quark f)).relabel σV σH).g.pair (σH 4) = σH 1 := by
      erw [relabelT_pair]; rfl
    simp only [List.head?_cons, List.getLast?_singleton, hthree, hthree₀, Bool.false_eq_true,
      ite_false, closedFermionLoops_relabelT, hcl,
      eikLinesD_relabelT, pdfMatD_relabelT (.quark f) hb k R H η d 1 0 4 (Or.inl rfl) (Or.inr rfl),
      pdfMatD_pdfTree_quark f k R0 _ η d 1, pow_zero, mul_one]
    rw [show ([σH 0] : List (Fin ((pdfTree (.quark f)).relabel σV σH).g.nH)).head? = some (σH 0) from rfl,
      show ([σH 4] : List (Fin ((pdfTree (.quark f)).relabel σV σH).g.nH)).getLast? = some (σH 4) from rfl]
    dsimp only
    rw [hp4]
    refine congrArg₂ (· * ·) ?_ (hsum 1 0 _ fun σ => targetFactor_pdfTree_quark f k R0 hc0 hq0 σ _)
    simp [eikLinesD, Finset.prod_filter, Fin.prod_univ_succ, Canon.isCut, Parton.toField,
      FieldKind.dual]
    rfl
  | antiquark f =>
    rw [pdfChain_relabel_pdfTree_antiquark f k ξ hk R, pdfChain_pdfTree_antiquark f k ξ hk R0]
    have hp2 : ((pdfTree (.antiquark f)).relabel σV σH).g.pair (σH 2) = σH 0 := by
      erw [relabelT_pair]; rfl
    simp only [List.head?_cons, List.getLast?_singleton, hthree, hthree₀, Bool.false_eq_true,
      ite_false, closedFermionLoops_relabelT, hcl,
      eikLinesD_relabelT, pdfMatD_relabelT (.antiquark f) hb k R H η d _ 1 2 (Or.inl rfl)
        (Or.inr rfl), pdfMatD_pdfTree_antiquark f k R0 _ η d, pow_zero, mul_one]
    rw [show ([σH 1] : List (Fin ((pdfTree (.antiquark f)).relabel σV σH).g.nH)).head? = some (σH 1) from rfl,
      show ([σH 2] : List (Fin ((pdfTree (.antiquark f)).relabel σV σH).g.nH)).getLast? = some (σH 2) from rfl]
    dsimp only
    rw [hp2]
    refine congrArg₂ (· * ·) ?_
      (hsum 0 1 _ fun σ => targetFactor_pdfTree_antiquark f k R0 hc0 hq0 σ _)
    simp [eikLinesD, Finset.prod_filter, Fin.prod_univ_succ, Canon.isCut, Parton.toField,
      FieldKind.dual]
    rfl
  | gluon => exact absurd rfl hb


/-- **[GE.E33ab.t36]** The value at fixed light-front variables [GE.E29] of the tree graph as a
`k⁻` integral of its pre-integrand. -/
theorem termEvalDAt_pdfTree_eq (b : Parton nf) (k : Kin nf) (R0 : MomentumRouting (pdfTree b))
    (ℓ : LoopMomenta (pdfTree b)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R0) false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      ∫ y : ℝ, preIntegrandD (Term.base k R0) ⟨0, fun j => ⟨(ℓ j).1, y, (ℓ j).2⟩, 0, true⟩ η
        (4 - 2 * ε) := by
  have hl : (2 * Real.pi : ℂ) ^ (4 * (pdfTree b).g.loops) = (2 * Real.pi : ℂ) ^ 4 := by
    rw [loops_pdfTree]
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ (virtFree_pdfTree _ _ _)]
  simp only [termEvalDAt, hl, cutJac_pdfTree, hardMap_pdfTree, Bool.false_eq_true, ite_false,
    Complex.ofReal_one, one_mul, mul_one]
  congr 1
  exact integral_fun_unique_pdfTree (fun y : ℝ => preIntegrandD (Term.base k R0)
      ⟨0, fun j => ⟨(ℓ j).1, y, (ℓ j).2⟩, 0, true⟩ η (4 - 2 * ε))

/-- **[GE.E33ab.t36]** The value at fixed light-front variables [GE.E29] of a labelling of the
tree graph: the tree graph's `k⁻` integral ([GE.E33ab.t35]). -/
theorem termEvalDAt_relabel_pdfTree (b : Parton nf) (hb : b ≠ .gluon) (k : Kin nf) (ξ : ℝ)
    (hk : k.pdf = some (b, ξ)) (R : MomentumRouting ((pdfTree b).relabel σV σH))
    (hc : ∀ j, R.coord j = σH 3) (hq : ∀ h, R.qCoeff h = 0) (R0 : MomentumRouting (pdfTree b))
    (hc0 : ∀ j, R0.coord j = 3) (hq0 : ∀ h, R0.qCoeff h = 0)
    (ℓ : LoopMomenta ((pdfTree b).relabel σV σH)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      ∫ y : ℝ, preIntegrandD (Term.base k R0) ⟨0, fun j => ⟨(ℓ j).1, y, (ℓ j).2⟩, 0, true⟩ η
        (4 - 2 * ε) := by
  have hl : (2 * Real.pi : ℂ) ^ (4 * ((pdfTree b).relabel σV σH).g.loops) =
      (2 * Real.pi : ℂ) ^ 4 := by
    rw [show ((pdfTree b).relabel σV σH).g.loops = 1 from loops_pdfTree b]
  have hv : ∀ j, virtFree (Term.base k R) j = false := by
    intro j
    have he : eikCoord R j.1 = true := by
      refine (eikCoord_unrelabel R j.1).trans ?_
      have h3 := unrelabel_coord_pdfTree hc j.1
      simp only [eikCoord]
      erw [h3]
      simp (config := {decide := true}) [Canon.isCut]
    simp [virtFree, Term.base, he]
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ hv]
  simp only [termEvalDAt, hl, cutJac_relabel_pdfTree, hardMap_relabel_pdfTree, Bool.false_eq_true,
    ite_false, Complex.ofReal_one, one_mul, mul_one,
    preIntegrandD_relabel_pdfTree b hb k ξ hk R hc hq R0 hc0 hq0]
  congr 1
  exact integral_fun_unique_pdfTree (fun y : ℝ => preIntegrandD (Term.base k R0)
      ⟨0, fun j => ⟨(ℓ j).1, y, (ℓ j).2⟩, 0, true⟩ η (4 - 2 * ε))

open Filter Topology in
/-- **[GE.E33ab.t37] A labelling of the tree graph has the tree graph's [G.36] value** (for a
quark or an antiquark). -/
theorem pdfGraphValue_relabel_pdfTree (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (b : Parton th.nf) (hb : b ≠ .gluon) (σV : Equiv.Perm (Fin 3))
    (σH : Equiv.Perm (Fin 6)) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T b ((pdfTree b).relabel σV σH) ξ μ ε =
      pdfGraphValue th D ct T b (pdfTree b) ξ μ ε := by
  obtain ⟨R, hc, hq, hv⟩ := pdfGraphValue_relabel_pdfTree_reduce th D ct T b hb σV σH ξ μ ε
  obtain ⟨R0, hc0, hq0, hv0⟩ := pdfGraphValue_pdfTree_reduce th D ct T b hb ξ μ ε
  rw [hv, hv0, pinPlus_relabel_pdfTree _ ξ rfl R hc hq, pinPlus_pdfTree _ _ ξ rfl R0 hc0 hq0]
  refine congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun η => ?_)
  exact integral_congr_ae (ae_of_all _ fun ℓ =>
    (termEvalDAt_relabel_pdfTree b hb _ ξ rfl R hc hq R0 hc0 hq0 ℓ η ε).trans
      (termEvalDAt_pdfTree_eq b _ R0 ℓ η ε).symm)

end RelabelTreeColour

/-- **[GE.E33ab] The labellings of the tree graph are order-0 PDF graphs with the tree graph's
value** (for a quark or an antiquark): membership is [GE.E33ab.h4], the value equality
[GE.E33ab.t37]. -/
theorem pdfTreeLabellings_value (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (b : Parton th.nf) (hb : b ≠ .gluon) (ξ μ : ℝ) (ε : ℂ) :
    ∀ Γ ∈ pdfTreeLabellings b, Γ ∈ pdfGraphs th.nf b 0 ∧
      pdfGraphValue th D ct T b Γ ξ μ ε = pdfGraphValue th D ct T b (pdfTree b) ξ μ ε := by
  classical
  intro Γ hΓ
  refine ⟨pdfTreeLabellings_subset_pdfGraphs_zero b hΓ, ?_⟩
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact pdfGraphValue_relabel_pdfTree th D ct T b hb σV σH ξ μ ε

open Filter Topology in
/-- **[GE.E33ac.h2]** A PDF graph has zero value when its base terms have no PDF chain and
their routings have no one-hard-loop branch. -/
private theorem pdfGraphValue_eq_zero_of_pdfChain_none (th : QCDTheory) (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (b : Parton th.nf)
    (Γ : CutGraph th.nf) (ξ μ : ℝ) (ε : ℂ)
    (hc : ∀ R : MomentumRouting Γ,
      pdfChain (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (b, ξ), false⟩ R) = none)
    (hh : ∀ (R : MomentumRouting Γ) j c, hardShape R ≠ .one j c) :
    pdfGraphValue th D ct T b Γ ξ μ ε = 0 := by
  unfold pdfGraphValue pdfExpr
  split
  · rename_i R _
    split
    · simp
    · simp only [evalD_single, one_smul]
      let k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (b, ξ), false⟩
      change termEvalD D (Term.base k R) ε = 0
      rw [termEvalD_of_pdfCt_none _ _ rfl]
      unfold termEvalDBare
      split
      · rfl
      · simp only [show (Term.base k R).route = R from rfl]
        cases hs : hardShape R with
        | other => simp
        | one j c => exact (hh R j c hs).elim
        | tree =>
          have hn := hc R
          change pdfChain (Term.base k R) = none at hn
          have hz (ℓ : LoopMomenta Γ) (η : ℝ) :
              termEvalDAt (Term.base k R) false 0 0 ℓ η ε = 0 := by
            simp [termEvalDAt, preIntegrandD, show (Term.base k R).kin.pdf.isSome = true from rfl,
              pdfPreIntegrandD, hn]
          simp only [hz, integral_zero]
          rw [Filter.Tendsto.limUnder_eq tendsto_const_nhds, mul_zero]
  · simp

/-- **[GE.E33ac.h3]** A PDF operator has one non-eikonal leg and one eikonal leg. -/
private theorem pdfOp_halfEdges {Γ : CutGraph nf} {b : Parton nf} (hP : Γ.IsPDF b)
    {v : Fin Γ.g.nV} (hv : Γ.g.kind v = .pdfOp b) :
    ∃ p e, Γ.g.halfEdgesAt v = {p, e} ∧ Γ.g.field p ≠ .eikonal ∧ Γ.g.field e = .eikonal := by
  classical
  have extract (f : FieldKind nf) (hf : f ≠ .eikonal)
      (hs : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {f, .eikonal}) :
      ∃ p e, Γ.g.halfEdgesAt v = {p, e} ∧ Γ.g.field p ≠ .eikonal ∧ Γ.g.field e = .eikonal := by
    have he : FieldKind.eikonal ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by simp [hs]
    have hp : f ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by simp [hs]
    obtain ⟨e, he, hfe⟩ := Multiset.mem_map.mp he
    obtain ⟨p, hp, hfp⟩ := Multiset.mem_map.mp hp
    have hne : p ≠ e := by rintro rfl; exact hf (hfp.symm.trans hfe)
    have hcard : (Γ.g.halfEdgesAt v).card = 2 := by
      change ((Γ.g.halfEdgesAt v).val).card = 2
      rw [← Multiset.card_map Γ.g.field, hs]
      rfl
    refine ⟨p, e, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, hfp ▸ hf, hfe⟩
    · exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr he⟩
    · rw [hcard, Finset.card_pair hne]
  have hs : (Γ.g.kind v).signature = some {b.toField, .eikonal} := by
    rw [hv]
    cases b <;> rfl
  rcases hP.wf.signature v _ hs with h | ⟨a, ha, h⟩
  · exact extract _ (by cases b <;> simp [Parton.toField]) h
  · exact extract _ (by cases a <;> simp [Parton.toField, FieldKind.dual]) h

/-- **[GE.E33ac.h4]** With only the two bivalent operators outside the target, an eikonal
attachment to the target at each operator rules out a hard direction. -/
private theorem hardDirs_eq_nil_of_operator_attachments {Γ : CutGraph nf} (R : MomentumRouting Γ)
    {t v w : Fin Γ.g.nV} {p e q f : Fin Γ.g.nH}
    (ht : Γ.g.kind t = .target) (hcover : ∀ u, u = t ∨ u = v ∨ u = w)
    (hv : Γ.g.halfEdgesAt v = {p, e}) (hw : Γ.g.halfEdgesAt w = {q, f})
    (hpe : p ≠ e) (hqf : q ≠ f)
    (he : Γ.g.vtx (Γ.g.pair e) = t) (hf : Γ.g.vtx (Γ.g.pair f) = t) :
    hardDirs R = [] := by
  classical
  unfold hardDirs
  apply List.filter_eq_nil_iff.mpr
  intro c hc ha
  have htzero (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = t) :
      ∑ j, R.loopCoeff h j * c j = 0 := by
    have h := List.all_eq_true.mp ha h (List.mem_finRange _)
    simpa [hh, ht] using h
  have hopzero {u p e} (hu : Γ.g.halfEdgesAt u = {p, e}) (hne : p ≠ e)
      (he : Γ.g.vtx (Γ.g.pair e) = t) (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = u) :
      ∑ j, R.loopCoeff h j * c j = 0 := by
    have he0 := htzero _ he
    simp only [R.pair_loop, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at he0
    have hp := R.cons_loop u
    rw [hu, Finset.sum_pair hne] at hp
    have hpc (j : Fin Γ.g.loops) : R.loopCoeff p j = -R.loopCoeff e j := by
      have h := congrFun hp j
      change R.loopCoeff p j + R.loopCoeff e j = 0 at h
      exact eq_neg_of_add_eq_zero_left h
    have hm : h ∈ Γ.g.halfEdgesAt u := by simp [FGraph.halfEdgesAt, hh]
    rw [hu] at hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · simp [hpc, he0]
    · rw [Finset.mem_singleton.mp hm]
      exact he0
  have hc0 (j : Fin Γ.g.loops) : c j = 0 := by
    have hz : ∑ k, R.loopCoeff (R.coord j) k * c k = 0 := by
      rcases hcover (Γ.g.vtx (R.coord j)) with h | h | h
      · exact htzero _ h
      · exact hopzero hv hpe he _ h
      · exact hopzero hw hqf hf _ h
    simpa [R.coord_loop, Pi.single_apply] using hz
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ⟨j, -, rfl⟩ | ⟨j, -, k, ⟨-, hjk⟩, rfl | rfl⟩
  · simpa using hc0 j
  · have hne := (ne_of_lt (of_decide_eq_true hjk)).symm
    simpa [Pi.single_apply, hne] using hc0 j
  · have hne := (ne_of_lt (of_decide_eq_true hjk)).symm
    simpa [Pi.single_apply, hne] using hc0 j

/-- **[GE.E33ac.h5]** Two eikonal target legs exclude the quark chain: if the target has
exactly two legs, these exhaust them. -/
private theorem pdfChain_none_of_target_eikonal {Γ : CutGraph nf} (s : Term Γ)
    {t : Fin Γ.g.nV} {e f : Fin Γ.g.nH} (ht : Γ.g.kind t = .target)
    (htuniq : ∀ u, Γ.g.kind u = .target → u = t)
    (he : Γ.g.vtx e = t) (hf : Γ.g.vtx f = t) (hef : e ≠ f)
    (heik : Γ.g.field e = .eikonal) (hfik : Γ.g.field f = .eikonal) :
    pdfChain s = none := by
  classical
  have htfind : (List.finRange Γ.g.nV).find? (fun u => Γ.g.kind u == .target) = some t := by
    cases h : (List.finRange Γ.g.nV).find? (fun u => Γ.g.kind u == .target) with
    | none => exact (List.find?_eq_none.mp h t (List.mem_finRange _) (by simp [ht])).elim
    | some u => exact congrArg some (htuniq u (by simpa using List.find?_some h))
  by_cases hlen : (hList Γ t).length = 2
  · have hlegs : (hList Γ t).toFinset = {e, f} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · apply Finset.insert_subset_iff.mpr
        exact ⟨by simp [hList, he], Finset.singleton_subset_iff.mpr (by simp [hList, hf])⟩
      · rw [Finset.card_pair hef, List.toFinset_card_of_nodup, hlen]
        exact (List.nodup_finRange _).filter _
    have hq : ((hList Γ t).find? (fun h => match Γ.g.field h with
        | .quark _ => true
        | _ => false)) = none := by
      apply List.find?_eq_none.mpr
      intro h hm
      have hk : h ∈ ({e, f} : Finset _) := hlegs ▸ List.mem_toFinset.mpr hm
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [heik]
      · rw [Finset.mem_singleton.mp hk]
        simp [hfik]
    cases hk : s.kin.pdf with
    | none => simp [pdfChain, hk]
    | some k =>
      obtain ⟨a, ξ⟩ := k
      simp only [pdfChain, hk, htfind]
      split
      · rename_i hfind
        have impossible := hq.symm.trans hfind
        cases impossible
      · rfl
  · cases hk : s.kin.pdf with
    | none => simp [pdfChain, hk]
    | some k =>
      obtain ⟨a, ξ⟩ := k
      have hthree : pdfGluonLegTarget t = false := by
        cases h : pdfGluonLegTarget t
        · rfl
        · simp only [pdfGluonLegTarget, Bool.and_eq_true] at h
          have hallowed := List.all_eq_true.mp h.1.1.2 e (by simp [hList, he])
          simp [heik] at hallowed
      simp only [pdfChain, hk, htfind]
      split
      · split
        · split <;> simp [hlen, hthree]
        · rfl
      · rfl

/-- **[GE.E33ac.h6]** Bijections preserving the tree's incidence, fields and cut identify a
labelling of the tree. -/
private theorem mem_pdfTreeLabellings_of_bijective {Γ : CutGraph nf} {b : Parton nf}
    (V : Fin 3 → Fin Γ.g.nV) (H : Fin 6 → Fin Γ.g.nH)
    (hV : Function.Bijective V) (hH : Function.Bijective H)
    (hvtx : ∀ h, Γ.g.vtx (H h) = V ((pdfTree b).g.vtx h))
    (hkind : ∀ v, Γ.g.kind (V v) = (pdfTree b).g.kind v)
    (hpair : ∀ h, Γ.g.pair (H h) = H ((pdfTree b).g.pair h))
    (hfield : ∀ h, Γ.g.field (H h) = (pdfTree b).g.field h)
    (hside : ∀ v, Γ.side (V v) = (pdfTree b).side v) :
    Γ ∈ pdfTreeLabellings b := by
  classical
  have hnV : Γ.g.nV = 3 := by simpa using (Fintype.card_congr (Equiv.ofBijective V hV)).symm
  have hnH : Γ.g.nH = 6 := by simpa using (Fintype.card_congr (Equiv.ofBijective H hH)).symm
  obtain ⟨⟨nV, nH, vtx, kind, pair, invol, field⟩, side⟩ := Γ
  dsimp at hnV hnH
  subst nV nH
  let σV := Equiv.ofBijective V hV
  let σH := Equiv.ofBijective H hH
  apply Finset.mem_image.mpr
  refine ⟨(σV, σH), Finset.mem_univ _, ?_⟩
  simp only [CutGraph.relabel, CutGraph.mk.injEq, FGraph.mk.injEq, true_and, heq_eq_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · funext y
    obtain ⟨x, rfl⟩ := σH.surjective y
    change σV ((pdfTree b).g.vtx (σH.symm (σH x))) = vtx (σH x)
    rw [σH.symm_apply_apply]
    exact (hvtx x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σV.surjective y
    change (pdfTree b).g.kind (σV.symm (σV x)) = kind (σV x)
    rw [σV.symm_apply_apply]
    exact (hkind x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σH.surjective y
    change σH ((pdfTree b).g.pair (σH.symm (σH x))) = pair (σH x)
    rw [σH.symm_apply_apply]
    exact (hpair x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σH.surjective y
    change (pdfTree b).g.field (σH.symm (σH x)) = field (σH x)
    rw [σH.symm_apply_apply]
    exact (hfield x).symm
  · funext y
    obtain ⟨x, rfl⟩ := σV.surjective y
    change (pdfTree b).side (σV.symm (σV x)) = side (σV x)
    rw [σV.symm_apply_apply]
    exact (hside x).symm

/-- **[GE.E33ac] The other order-0 PDF graphs have value `0`** (for a quark or an antiquark). A PDF
graph with `gPower = 0` has only the target and the two operator vertices; besides the labellings
of `pdfTree b` the operators' fields can join as follows: the two parton half-edges joined to each
other and both Wilson-line half-edges to the target, or all four half-edges to the target. In both
the target has two eikonal legs, so the PDF chain [GE.E32] is `none`. Conservation at
the two operator vertices also rules out a hard direction, and the value is `0`. -/
theorem pdfGraphValue_of_not_mem_pdfTreeLabellings (th : QCDTheory) (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (b : Parton th.nf) (hb : b ≠ .gluon)
    (ξ μ : ℝ) (ε : ℂ) :
    ∀ Γ ∈ pdfGraphs th.nf b 0, Γ ∉ pdfTreeLabellings b →
      pdfGraphValue th D ct T b Γ ξ μ ε = 0 := by
  classical
  intro Γ hΓ htree
  have hnV := nV_of_mem_pdfGraphs_zero hΓ
  obtain ⟨hP, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v, w, hvw, hv, hw, hvs, hws, -⟩ := hP.ops
  obtain ⟨t, htset⟩ := Finset.card_eq_one.mp hP.one_target
  have htuniq (u : Fin Γ.g.nV) : Γ.g.kind u = .target ↔ u = t := by
    calc
      Γ.g.kind u = .target ↔ u ∈ Γ.verticesOfKind .target := by simp [CutGraph.verticesOfKind]
      _ ↔ u = t := by simp [htset]
  have ht := (htuniq t).2 rfl
  have htv : t ≠ v := by rintro rfl; simp_all
  have htw : t ≠ w := by rintro rfl; simp_all
  let V : Fin 3 → Fin Γ.g.nV := ![t, v, w]
  have hVi : Function.Injective V := by
    apply List.nodup_ofFn.mp
    change [t, v, w].Nodup
    simp [htv, htw, hvw]
  have hV : Function.Bijective V :=
    (Fintype.bijective_iff_injective_and_card V).2 ⟨hVi, by simp [hnV]⟩
  have cover (u : Fin Γ.g.nV) : u = t ∨ u = v ∨ u = w := by
    obtain ⟨i, rfl⟩ := hV.surjective u
    fin_cases i <;> simp [V]
  obtain ⟨p, e, hve, hp, he⟩ := pdfOp_halfEdges hP hv
  obtain ⟨q, f, hwf, hq, hf⟩ := pdfOp_halfEdges hP hw
  have mem_v (h : Fin Γ.g.nH) : Γ.g.vtx h = v ↔ h = p ∨ h = e := by
    rw [← show h ∈ Γ.g.halfEdgesAt v ↔ Γ.g.vtx h = v from by simp [FGraph.halfEdgesAt], hve]
    simp
  have mem_w (h : Fin Γ.g.nH) : Γ.g.vtx h = w ↔ h = q ∨ h = f := by
    rw [← show h ∈ Γ.g.halfEdgesAt w ↔ Γ.g.vtx h = w from by simp [FGraph.halfEdgesAt], hwf]
    simp
  have vp := (mem_v p).2 (Or.inl rfl)
  have ve := (mem_v e).2 (Or.inr rfl)
  have wq := (mem_w q).2 (Or.inl rfl)
  have wf := (mem_w f).2 (Or.inr rfl)
  have pp := hP.op_orient p (by rw [vp, hv]) hp
  have qq := hP.op_orient q (by rw [wq, hw]) hq
  simp only [vp, hvs, ite_true] at pp
  simp only [wq, hws, Bool.false_eq_true, ite_false] at qq
  have pair_eik (h : Fin Γ.g.nH) : Γ.g.field (Γ.g.pair h) = .eikonal ↔
      Γ.g.field h = .eikonal := by
    rw [hP.wf.dual]
    cases Γ.g.field h <;> simp [FieldKind.dual]
  have partners {h a a' c c' : Fin Γ.g.nH} {u u' : Fin Γ.g.nV}
      (hu : Γ.g.vtx (Γ.g.pair h) = u ↔ Γ.g.pair h = a ∨ Γ.g.pair h = a')
      (hu' : Γ.g.vtx (Γ.g.pair h) = u' ↔ Γ.g.pair h = c ∨ Γ.g.pair h = c')
      (hc : Γ.g.pair h ≠ a) (hc' : Γ.g.pair h ≠ a') (hd : Γ.g.pair h ≠ c')
      (hcov : Γ.g.vtx (Γ.g.pair h) = t ∨ Γ.g.vtx (Γ.g.pair h) = u ∨
        Γ.g.vtx (Γ.g.pair h) = u') :
      Γ.g.vtx (Γ.g.pair h) = t ∨ Γ.g.pair h = c := by
    rcases hcov with ht' | hu0 | hu0
    · exact Or.inl ht'
    · exact ((hu.mp hu0).elim hc hc').elim
    · exact Or.inr ((hu'.mp hu0).resolve_right hd)
  have flip (u : Fin Γ.g.nV) : u = t ∨ u = w ∨ u = v := by
    exact (cover u).imp_right or_comm.mp
  have eCase : Γ.g.vtx (Γ.g.pair e) = t ∨ Γ.g.pair e = f :=
    partners (mem_v _) (or_comm.trans (mem_w _).symm).symm
      (fun h => hp (h ▸ (pair_eik e).2 he)) (hP.wf.no_external e)
      (fun h => hq (h ▸ (pair_eik e).2 he)) (cover _)
  have fCase : Γ.g.vtx (Γ.g.pair f) = t ∨ Γ.g.pair f = e :=
    partners (mem_w _) (or_comm.trans (mem_v _).symm).symm
      (fun h => hq (h ▸ (pair_eik f).2 hf)) (hP.wf.no_external f)
      (fun h => hp (h ▸ (pair_eik f).2 hf)) (flip _)
  have hpCase : Γ.g.vtx (Γ.g.pair p) = t ∨ Γ.g.pair p = q :=
    partners (mem_v _) (mem_w _) (hP.wf.no_external p)
      (fun h => hp ((pair_eik p).1 (h.symm ▸ he)))
      (fun h => hp ((pair_eik p).1 (h.symm ▸ hf))) (cover _)
  have hqCase : Γ.g.vtx (Γ.g.pair q) = t ∨ Γ.g.pair q = p :=
    partners (mem_w _) (mem_v _) (hP.wf.no_external q)
      (fun h => hq ((pair_eik q).1 (h.symm ▸ hf)))
      (fun h => hq ((pair_eik q).1 (h.symm ▸ he))) (flip _)
  have pair_inj : Function.Injective Γ.g.pair :=
    Function.Involutive.injective Γ.g.pair_invol
  by_cases hef : Γ.g.pair e = f
  · -- With the Wilson line joined, joining the parton legs would disconnect the target.
    exfalso
    apply htree
    have hfe : Γ.g.pair f = e := by rw [← hef, Γ.g.pair_invol]
    have hpq : Γ.g.pair p ≠ q := by
      intro hpq
      have hqp : Γ.g.pair q = p := by rw [← hpq, Γ.g.pair_invol]
      have closed (h : Fin Γ.g.nH) (hh : Γ.g.vtx h ≠ t) :
          Γ.g.vtx (Γ.g.pair h) ≠ t := by
        rcases (cover _).resolve_left hh with hu | hu
        · rcases (mem_v h).1 hu with rfl | rfl
          · simpa [hpq, wq] using htw.symm
          · simpa [hef, wf] using htw.symm
        · rcases (mem_w h).1 hu with rfl | rfl
          · simpa [hqp, vp] using htv.symm
          · simpa [hfe, ve] using htv.symm
      have never {u} (path : Relation.ReflTransGen
          (fun a b => ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v u) : u ≠ t := by
        induction path with
        | refl => exact htv.symm
        | tail _ step ih =>
          obtain ⟨h, rfl, rfl⟩ := step
          exact closed h ih
      exact never (hP.wf.connected v t) rfl
    have pt := hpCase.resolve_right hpq
    have qt := hqCase.resolve_right (fun h => hpq (by rw [← h, Γ.g.pair_invol]))
    have targetLeg (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = t) :
        h = Γ.g.pair p ∨ h = Γ.g.pair q := by
      have hn := hP.wf.no_target_selfloop h ((congrArg Γ.g.kind hh).trans ht)
      rcases (cover (Γ.g.vtx (Γ.g.pair h))).resolve_left
          (fun h' => hn ((congrArg Γ.g.kind h').trans ht)) with hv' | hw'
      · rcases (mem_v _).1 hv' with hp' | he'
        · exact Or.inl (by rw [← hp', Γ.g.pair_invol])
        · exact False.elim (htw (hh.symm.trans (by rw [← Γ.g.pair_invol h, he', hef, wf])))
      · rcases (mem_w _).1 hw' with hq' | hf'
        · exact Or.inr (by rw [← hq', Γ.g.pair_invol])
        · exact False.elim (htv (hh.symm.trans (by rw [← Γ.g.pair_invol h, hf', hfe, ve])))
    -- List the actual half-edges in the order of the canonical tree.
    let H : Fin 6 → Fin Γ.g.nH := ![Γ.g.pair p, Γ.g.pair q, p, e, q, f]
    have p_ne_q : p ≠ q := fun h => hvw (vp.symm.trans (h ▸ wq))
    have pair_ne : Γ.g.pair p ≠ Γ.g.pair q := fun h =>
      p_ne_q (pair_inj h)
    have hHi : Function.Injective H := by
      apply List.nodup_ofFn.mp
      change [Γ.g.pair p, Γ.g.pair q, p, e, q, f].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      have hp_ne_e : p ≠ e := fun h => hp (h ▸ he)
      have hq_ne_f : q ≠ f := fun h => hq (h ▸ hf)
      grind only
    have hHs : Function.Surjective H := by
      intro h
      rcases cover (Γ.g.vtx h) with ht' | hv' | hw'
      · rcases targetLeg h ht' with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rcases (mem_v _).1 hv' with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rcases (mem_w _).1 hw' with rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
    have pfield : Γ.g.field (Γ.g.pair p) = b.toField := by
      rw [hP.wf.dual, pp]
      cases b <;> rfl
    have qfield : Γ.g.field (Γ.g.pair q) = b.toField.dual := by rw [hP.wf.dual, qq]
    refine mem_pdfTreeLabellings_of_bijective V H hV ⟨hHi, hHs⟩ ?_ ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> first | exact pt | exact qt | exact vp | exact ve | exact wq | exact wf
    · intro i
      fin_cases i <;> first | exact ht | exact hv | exact hw
    · intro i
      fin_cases i <;> first | exact Γ.g.pair_invol _ | exact hef | exact hfe | rfl
    · intro i
      fin_cases i <;> first | exact pfield | exact qfield | exact pp | exact he | exact qq | exact hf
    · intro i
      fin_cases i <;> first | exact hP.target_side t ht | exact hvs | exact hws
  · -- Both eikonal legs now meet the target, excluding a PDF chain and a hard direction.
    have et := eCase.resolve_right hef
    have ft := fCase.resolve_right (fun h => hef (by rw [← h, Γ.g.pair_invol]))
    have ef : e ≠ f := fun h => hvw (ve.symm.trans (h ▸ wf))
    refine pdfGraphValue_eq_zero_of_pdfChain_none th D ct T b Γ ξ μ ε ?_ ?_
    · intro R
      exact pdfChain_none_of_target_eikonal _ ht (fun u => (htuniq u).1) et ft
        (fun h => ef (pair_inj h)) ((pair_eik e).2 he) ((pair_eik f).2 hf)
    · intro R j c
      have hd := hardDirs_eq_nil_of_operator_attachments R ht cover hve hwf
        (fun h => hp (h ▸ he)) (fun h => hq (h ▸ hf)) et ft
      simp only [hardShape, hd]
      split <;> simp

/-- **[GE.E33af] The order-0 PDF is `3!·6!` times the value of the tree graph** (for a quark or an
antiquark), from [GE.E33r], [GE.E33aa]–[GE.E33ac]. -/
theorem treePdfD_eq_pdfTree (D : DimReg) (k : Kin nf) (b : Parton nf) (hb : b ≠ .gluon)
    (ε : ℂ) (ξ : ℝ) :
    treePdfD D k b ε ξ = (Nat.factorial 3 * Nat.factorial 6 : ℂ) *
      pdfGraphValue ⟨nf, k.charge, k.gaugeParam⟩ D k.ct k.T b (pdfTree b) ξ k.μ ε := by
  classical
  set th : QCDTheory := ⟨nf, k.charge, k.gaugeParam⟩
  have hL := pdfTreeLabellings_value th D k.ct k.T b hb ξ k.μ ε
  have hZ := pdfGraphValue_of_not_mem_pdfTreeLabellings th D k.ct k.T b hb ξ k.μ ε
  have hsub : pdfTreeLabellings b ⊆ pdfGraphs nf b 0 := fun Γ hΓ => (hL Γ hΓ).1
  rw [treePdfD_eq_sum_pdfGraphValue, ← Finset.sum_subset hsub (fun Γ hΓ hn => hZ Γ hΓ hn),
    Finset.sum_congr rfl (fun Γ hΓ => (hL Γ hΓ).2), Finset.sum_const, card_pdfTreeLabellings,
    nsmul_eq_mul]
  push_cast
  ring

/-- **[GE.E33ad] The order-0 quark PDF is Collins's definition (6.31) at lowest order** (B30 Q2,
project lead 2026-12-05/06): `f⁰_q(ξ) = ∫ dk⁻ d²k_T/(2π)⁴ Σ_c tr[(γ⁺/2) Φ_{·c,·c}(k)]|_{k⁺=ξP⁺}`
[GE.E33u], at every `ε` and scale. -/
theorem treePdfD_quark_eq_collins (D : DimReg) (k : Kin nf) (f : Fin nf) (ε : ℂ) (ξ : ℝ) :
    treePdfD D k (.quark f) ε ξ = collinsTreePdf k.T (k.T.treeQuarkDensity f) ξ := by
  rw [treePdfD_eq_pdfTree D k _ (by simp) ε ξ, pdfGraphValue_pdfTree_quark]
  field_simp

/-- **[GE.E33ae] The order-0 antiquark PDF is Collins's definition (6.33) at lowest order**
(B30 Q2, project lead 2026-12-05/06):
`f⁰_q̄(ξ) = ∫ dk⁻ d²k_T/(2π)⁴ Σ_c tr[(γ⁺/2) Φ̄_{·c,·c}(k)]|_{k⁺=ξP⁺}` [GE.E33u]. -/
theorem treePdfD_antiquark_eq_collins (D : DimReg) (k : Kin nf) (f : Fin nf) (ε : ℂ) (ξ : ℝ) :
    treePdfD D k (.antiquark f) ε ξ = collinsTreePdf k.T (k.T.treeAntiquarkDensity f) ξ := by
  rw [treePdfD_eq_pdfTree D k _ (by simp) ε ξ, pdfGraphValue_pdfTree_antiquark]
  field_simp


end GE


end DISFact

