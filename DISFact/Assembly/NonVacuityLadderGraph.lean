import DISFact.Assembly.NonVacuityLadderPole
import DISFact.Assembly.OrderTwoLadderNestClass
import DISFact.Assembly.OrderTwoFiniteEpsSum
import DISFact.Assembly.WitnessQuarkCuts
import DISFact.Assembly.UVCancelNonCt

/-!
# [P5.V.1.L4] The remainder of the ladder cut near `ε = 0`

On every labelling the remainder is the exact value minus `T_{T}` minus `T_{T,x,y}`: the regions `{T, x}` and `{T, y}` and the
nested terms have the value `0`, and there is no UV value. The two region terms together have a limit. So the remainder has
a limit as soon as the exact cut has one.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo NonVacuityPdf

variable {nf : ℕ}

/-- **[P5.V.1.L4.g1]** The order of the vertices on the quark line of the ladder. -/
theorem ladder_order (f : Fin nf) : HasQuarkOrder (ladderG f).g f .ladder (0 : Fin 5) (3 : Fin 5) (4 : Fin 5)
    (1 : Fin 5) (2 : Fin 5) where
  verts := {
    wf := (isDIS_real f).1.wf
    nodup := by change ([0, 3, 4, 1, 2] : List (Fin 5)).Nodup; decide
    cover := by intro w; fin_cases w <;> simp
    kT := rfl
    kv := ⟨f, rfl⟩
    ku := ⟨f, rfl⟩
    kx := ⟨f, rfl⟩
    ky := ⟨f, rfl⟩
    out := by
      intro w; fin_cases w
      exacts [⟨(0 : Fin 12), f, rfl, rfl⟩, ⟨(2 : Fin 12), f, rfl, rfl⟩, ⟨(4 : Fin 12), f, rfl, rfl⟩,
        ⟨(6 : Fin 12), f, rfl, rfl⟩, ⟨(9 : Fin 12), f, rfl, rfl⟩]
    inn := by
      intro w; fin_cases w
      exacts [⟨(1 : Fin 12), f, rfl, rfl⟩, ⟨(3 : Fin 12), f, rfl, rfl⟩, ⟨(5 : Fin 12), f, rfl, rfl⟩,
        ⟨(7 : Fin 12), f, rfl, rfl⟩, ⟨(10 : Fin 12), f, rfl, rfl⟩]
    uniq := by intro h h'; fin_cases h <;> fin_cases h' <;> simp
    flav := by intro h h' g g'; fin_cases h <;> fin_cases h' <;> simp <;> (intros; simp_all)
    kflav := by intro h g g'; fin_cases h <;> simp <;> (intros; simp_all)
    species := by intro h; fin_cases h <;> simp
    gluon := by intro h; fin_cases h <;> simp
    gluon_ex := ⟨(8 : Fin 12), rfl, rfl⟩ }
  kp := rfl
  kq := rfl
  kx := rfl
  ky := rfl
  chain := by
    simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨⟨(0 : Fin 12), rfl, rfl, rfl⟩, ⟨(6 : Fin 12), rfl, rfl, rfl⟩, ⟨(2 : Fin 12), rfl, rfl, rfl⟩,
      ⟨(4 : Fin 12), rfl, rfl, rfl⟩, ⟨(9 : Fin 12), rfl, rfl, rfl⟩⟩
  gluon := ⟨(8 : Fin 12), rfl, rfl, rfl⟩

/-- **[P5.V.1.L4.g2]** No UV subtraction and no counterterm vertex on any labelling of the ladder cut. -/
theorem ladder_uvSubs (f : Fin nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    hasCt (Γ := (ladderG f).relabel σV σH) = false ∧
      ∀ R : MomentumRouting ((ladderG f).relabel σV σH), uvSubsOf R = [] := by
  refine ⟨(hasCt_relabel (σV := σV) (σH := σH)).trans
    (by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]), fun R => ?_⟩
  have hs : (ladderG f).side (3 : Fin 5) ≠ (ladderG f).side (4 : Fin 5) := by
    change (true : Bool) ≠ false; decide
  have hn : uvSubsOf R.unrelabel = [] :=
    (ladder_order f).uvSubsOf_eq_nil_of_gluon_cut (s := (ladderG f).side) hs R.unrelabel
  rw [← uvSubsOf_unrelabel (Γ := ladderG f) (isDIS_real f).1.wf R] at hn
  exact List.map_eq_nil_iff.1 hn

/-- **[P5.V.1.L4.g3]** The remainder is the graph value minus the region terms minus the UV value. -/
theorem ladder_remainder_split {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) (Γ : CutGraph th.nf) : remainderValueDExt radialDimReg th ct T Γ i x Q μ ε =
    evalD radialDimReg (disExpr th ct T Γ i x Q μ) ε - (∑ R, evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε) -
      remainderUVValueD radialDimReg th ct T Γ i x Q μ ε := by
  have h3 := Subtraction.map_remainder_eq (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (disExpr th ct T Γ i x Q μ) (evalD radialDimReg (Γ := Γ)).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at h3
  rw [remainderValueDExt, regionRemainderExpr, h3]
  simp [regionTermExpr, Finset.sum_apply]

/-- **[P5.V.1.L4.g4]** The regions `{T, x}` and `{T, y}` of the ladder have the value `0`. -/
theorem ladder_two_zero {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) (f : Fin th.nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    ∑ R ∈ (Finset.univ : Finset (Region ((ladderG f).relabel σV σH))).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T ((ladderG f).relabel σV σH) i x Q μ R) ε = 0 := by
  have hD := (isDIS_real f).1.relabel σV σH
  have HS := (ladderG_hasSkel f).map (CutGraph.relabelIso (ladderG f) σV σH)
  obtain ⟨s0, sx, sy, st⟩ := skelSet_id
  have hS := skelSet_relabel f σV σH
  refine Finset.sum_eq_zero fun R hR => ?_
  obtain ⟨c, -, hc⟩ := FiniteEps.exists_content hD (S := .ladder) (anti := false) HS R
  have h2 := (Finset.mem_filter.1 hR).2
  have hA : R.A = (skelSet (id : Fin 5 → Fin 5) c).map (β := Fin (ladderG f).g.nV) σV.toEmbedding := hc.trans (hS c)
  replace h2 : (skelSet (id : Fin 5 → Fin 5) c).card = 2 :=
    (Finset.card_map (β := Fin (ladderG f).g.nV) σV.toEmbedding).symm.trans ((congrArg Finset.card hA).symm.trans h2)
  refine evalD_regionTerm_rung_xy f σV σH ct T i x Q μ R ?_ ε
  rcases c with ⟨_ | _, _ | _⟩
  · rw [s0] at h2; exact absurd h2 (by decide)
  · right; rw [← sy]; exact hA
  · left; rw [← sx]; exact hA
  · rw [st] at h2; exact absurd h2 (by decide)

/-- **[P5.V.1.L4.g5]** A relabelled graph is in the labelling class. -/
theorem ladder_relabel_mem {Γ₁ Γ₀ : CutGraph nf} (h : Γ₁ = Γ₀) (σV : Equiv.Perm (Fin Γ₀.g.nV))
    (σH : Equiv.Perm (Fin Γ₀.g.nH)) : Γ₀.relabel σV σH ∈ labellings Γ₁ := by
  classical
  subst h
  exact Finset.mem_image.mpr ⟨(σV, σH), Finset.mem_univ _, rfl⟩

attribute [local irreducible] CtGraphs.labellings

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P5.V.1.L4.b] The remainder of the ladder cut near `ε = 0`**, on every labelling: the exact value minus the two
region terms. -/
theorem ladder_remainder_near (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1) (f : Fin th.nf)
    (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ =ᶠ[𝓝[≠] 0]
      fun ε => evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ) ε -
        FR.couplingFactor μ ε 2 * (ladT (th.charge f) i x Q ε + ladU (th.charge f) i x ε) := by
  have hD := (isDIS_real f).1.relabel σV σH
  have HS := (ladderG_hasSkel f).map (CutGraph.relabelIso (ladderG f) σV σH)
  have hm := ladder_relabel_mem (graph_eq f f).1 σV σH
  obtain ⟨u1, u2⟩ := ladder_uvSubs f σV σH
  have hU := remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ren.ct (edgeQuarkTarget th.nf f) i x Q μ u1
    fun R _ => u2 R
  filter_upwards [ladder_region_value th ren f i hx hx1 hQ hμ σV σH, ladder_top_value th ren.ct hξ f i μ hx hx1 hQ,
    targetRegionD_ladder_relabel f σV σH ren.ct (edgeQuarkTarget th.nf f) i μ
      (edgeQuarkTarget_collinearScaling th.nf f) hx hQ] with ε h1 h2 h3
  have h4 := FiniteEps.sum_region_split hD (S := .ladder) (anti := false) HS
    fun R => evalD radialDimReg (regionTermExpr th ren.ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ R) ε
  have h5 := h3.trans h1
  unfold targetRegionD at h5
  rw [ladder_remainder_split, hU, h4, ladder_two_zero, h2 _ hm]
  refine (congrArg (fun z => _ - (z + 0 + _) - _) (Eq.trans (by congr!) h5)).trans ?_
  simp only [Pi.zero_apply]
  ring

/-- **[P5.V.1.L4.c] The remainder of the ladder cut has a limit if the exact cut has one.** The limit of the region terms
is the one of [P5.V.1.L4.a]. -/
theorem ladder_remainder_tendsto (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1)
    (f : Fin th.nf) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) {E : ℂ}
    (hE : Tendsto (evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ))
      (𝓝[≠] 0) (𝓝 E)) :
    Tendsto (remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ)
      (𝓝[≠] 0) (𝓝 (E - ladN (th.charge f) 0 *
        (regCoef i x * (∫ y, ladL x Q y) + regCoefB i x 0 * (wF * ladB x Q 0)))) := by
  have hc : ContinuousAt (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)).continuousAt
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h0 : FR.couplingFactor μ 0 2 = 1 := by simp [FR.couplingFactor]
  rw [h0] at h1
  have h := hE.sub (h1.mul (ladder_region_limit (th.charge f) i hx hx1 hQ).2)
  rw [one_mul] at h
  exact h.congr' (ladder_remainder_near th ren hξ f i hx hx1 hQ hμ σV σH).symm

end DISFact.NonVac
