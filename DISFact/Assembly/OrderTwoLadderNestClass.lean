import DISFact.Assembly.OrderTwoLadderNestTop

/-!
# [P4.h13.reg.c.u] The region terms of the rung

On every labelling of `ladderG`, for `F₁` and `F₂`: `C_{T,x} Γ = C_{T,y} Γ = 0`, and `C_{T} Γ` has near `ε = 0` the value of
`T_{T} Γ`, the convolution of the one-loop kernel with the bare tree PDF. Then the class sum.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-- **[P4.h13.reg.c.u.b2]** The scaleless form of a term of a labelling, from that of its pull-back and the transport of the
pre-integrand. As [P4.h13.reg.c.w.b2]. -/
theorem RungForm.of_unrelabel {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ}
    {P x qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ} (F : RungForm t.unrelabel k j hq hg a s P x qm C dens)
    (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = s) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d) :
    RungForm (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s P x qm C dens where
  two := RegionReal.TwoCutNest.of_unrelabel F.two he hcg hcq hlg
  loops := F.loops
  pdf := F.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans F.ons
  shape := (hardShape_unrelabel t.route).trans F.shape
  q := F.q
  pre := fun ℓ ρ η ε h0 h1 h2 => (hpre _ _ _ _).trans (F.pre ℓ ρ η ε h0 h1 h2)

variable {th : QCDTheory}

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.u.l1] The nested term `T_{T} T_{T,x,y} Γ` of the rung is `0`** near `ε = 0` on every labelling, for `F₁` and
`F₂`: a scaleless integral in the limit [GE.E30]. -/
theorem evalD_rung_top (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV))
    (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    evalD radialDimReg (approxChain (Γ := ladderG f) σV σH [({0} : Finset (Fin 5)), {0, 3, 4}]
      (disExpr th ct T ((ladderG f).relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hD := (isDIS_real f).1
  have hsum : ∑ v, qSource (ladderG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (ladderG f)) rfl
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := exists_loopRoute_ladder σV σH hR'
  have hq0 := qCoeff_gluon hD rfl (.inl rfl) (R₁ := skelRegion hD.wf (ladderG_hasSkel f) ⟨(true, false), by decide⟩)
    skelSet_id.2.1 σV σH hR'
  obtain ⟨a0, -, -, at'⟩ := quarkAttach_ladder f
  obtain ⟨t, l, e1, e2, e3, e4⟩ := evalD_nested_relabel (Γ := ladderG f) radialDimReg (σV := σV) (σH := σH)
    ({0} : Finset (Fin 5)) ({0, 3, 4} : Finset (Fin 5)) a0.1 a0.2 at'.1 at'.2 ct T i x Q μ hR'
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have F := rungForm_top hL hq0 (disKin th ct T i x Q μ) rfl l k1 k2
  have hc : PairListClass (Γ := ladderG f) (0 : Fin 5) (8 : Fin 12) t.unrelabel := by
    rw [e3]
    exact ((PairListClass.base (Γ := ladderG f) (0 : Fin 5) (8 : Fin 12) _ R'.unrelabel l).approx
      (Finset.mem_insert_self _ _) (gluon_not_hard f {0, 3, 4} (by decide)).1 _).approx
      (Finset.mem_singleton_self _) (gluon_not_hard f {0} (by decide)).1 _
  have hr : t.unrelabel.route = R'.unrelabel := by rw [e3]; rfl
  have hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH (8 : Fin 12)) = (R'.unrelabel.loopCoeff (8 : Fin 12) j : ℂ) := by
    intro i
    have e : ({ t.unrelabel with kin := (cutTerm t i).kin } : Term (ladderG f)) =
        rungTT (cutTerm t i).kin R'.unrelabel l := by rw [e3]; rfl
    refine (congrArg (fun u : Term (ladderG f) => ltCoeff u (Pi.single j 1) (8 : Fin 12)) e).trans ?_
    have hm := fun L => mom_top_in hL (cutTerm t i).kin l (.inr (.inr rfl)) L
    unfold ltCoeff
    dsimp only
    rw [hm, hm]
    simp
  have h3' : rungTT (disKin th ct T i x Q μ) R'.unrelabel l = t.unrelabel := e3.symm
  rw [h3'] at F
  have G := F.of_unrelabel (by rw [hr]; exact HardKernelReal.eikCoord_false _ LoopRoute.field_ne)
    (by rw [hr]; exact hL.cg) (by rw [hr]; exact hL.cq) hlg e1 fun L lsq η d =>
      hc.preIntegrandD (ladderG_oneGluonChain f) (by rw [e2]; rfl) ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨β, hβ, hdens⟩ := exists_holderDensity_quark hT f
  have hP := T.Pplus_pos
  exact (congrArg (fun g : ℂ → ℂ => g =ᶠ[𝓝[≠] 0] fun _ => 0) e4).mpr
    (G.termEvalDBare_eq_zero hP (by positivity) hx (realDens_of_holder hβ hdens (treeQuarkDensity_support hT f) hx))

/-! ### The region terms -/

section Regions

variable (f : Fin th.nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH))

/-- **[P4.h13.reg.c.u.s1]** The region sets on a labelling. -/
theorem skelSet_relabel (c : Bool × Bool) :
    skelSet (⇑(CutGraph.relabelIso (ladderG f) σV σH).eV ∘ (id : Fin 5 → Fin 5)) c =
      (skelSet (id : Fin 5 → Fin 5) c).map (β := Fin (ladderG f).g.nV) σV.toEmbedding := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, h1, h2⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_map.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, u, rfl, h2⟩, h1⟩
  · intro hv
    obtain ⟨u, h1, h2⟩ := Finset.mem_map.1 hv
    obtain ⟨w, h3, h4⟩ := (Finset.mem_filter.1 h1).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, (congrArg σV h3).trans h2, h4⟩

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)

/-- **[P4.h13.reg.c.u.z] `C_{T,x} Γ = C_{T,y} Γ = 0` for the rung**, at every `ε`, on every labelling, for `F₁` and `F₂`. -/
theorem evalD_regionTerm_rung_xy (R : Region ((ladderG f).relabel σV σH))
    (hR : R.A = ({0, 3} : Finset (Fin 5)).map (β := Fin (ladderG f).g.nV) σV.toEmbedding ∨
      R.A = ({0, 4} : Finset (Fin 5)).map (β := Fin (ladderG f).g.nV) σV.toEmbedding) (ε : ℂ) :
    evalD radialDimReg (regionTermExpr th ct T ((ladderG f).relabel σV σH) i x Q μ R) ε = 0 := by
  have hD := (isDIS_real f).1.relabel σV σH
  have HS := (ladderG_hasSkel f).map (CutGraph.relabelIso (ladderG f) σV σH)
  obtain ⟨-, sx, sy, st⟩ := skelSet_id
  have hS := skelSet_relabel f σV σH
  rcases hR with hR | hR
  · have e : R = skelRegion hD.wf HS ⟨(true, false), by decide⟩ :=
      Subtype.ext (hR.trans (by rw [← sx]; exact (hS _).symm))
    rw [e, regionTermExpr_ladder_x HS hD]
    unfold skelApprox
    rw [hS, hS, sx, st, map_sub, Pi.sub_apply]
    have z1 := evalD_rung_x ct T i x Q μ f σV σH ε [{0, 3}] (by simp)
    have z2 := evalD_rung_x ct T i x Q μ f σV σH ε [{0, 3}, {0, 3, 4}] (by simp)
    exact (congrArg₂ (· - ·) z1 z2).trans (sub_zero _)
  · have e : R = skelRegion hD.wf HS ⟨(false, true), by decide⟩ :=
      Subtype.ext (hR.trans (by rw [← sy]; exact (hS _).symm))
    rw [e, regionTermExpr_ladder_y HS hD]
    unfold skelApprox
    rw [hS, hS, sy, st, map_sub, Pi.sub_apply]
    have z1 := evalD_rung_y ct T i x Q μ f σV σH ε [{0, 4}] (by simp)
    have z2 := evalD_rung_y ct T i x Q μ f σV σH ε [{0, 4}, {0, 3, 4}] (by simp)
    exact (congrArg₂ (· - ·) z1 z2).trans (sub_zero _)

variable {x Q} in
/-- **[P4.h13.reg.c.u.l2]** The region term `C_{T} Γ` of the rung has near `ε = 0` the value of `T_{T} Γ` on every labelling. -/
theorem targetRegionD_ladder_relabel (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) :
    targetRegionD ct T i x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ ((ladderG f).relabel σV σH) := by
  classical
  have hD := (isDIS_real f).1.relabel σV σH
  have HS := (ladderG_hasSkel f).map (CutGraph.relabelIso (ladderG f) σV σH)
  obtain ⟨s0, sx, sy, st⟩ := skelSet_id
  have hS := skelSet_relabel f σV σH
  have hset := targetSet_relabel (Γ := ladderG f) σV σH (0 : Fin 5) (ladderG_oneGluonChain f).target
  set R₀ := skelRegion hD.wf HS ⟨(false, false), by decide⟩ with hR₀
  have hA : R₀.A = ({0} : Finset (Fin 5)).map (β := Fin (ladderG f).g.nV) σV.toEmbedding := by
    rw [← s0]; exact hS _
  have hf : (Finset.univ.filter fun R : Region ((ladderG f).relabel σV σH) =>
      R.A = Finset.univ.filter fun v => ((ladderG f).relabel σV σH).g.kind v = .target) = {R₀} := by
    ext R
    rw [Finset.mem_filter, Finset.mem_singleton, hset]
    exact ⟨fun h => Subtype.ext (h.2.trans hA.symm), fun h => ⟨Finset.mem_univ _, h ▸ hA⟩⟩
  filter_upwards [evalD_rung_top i ct T hT μ hx hQ f σV σH] with ε hε
  unfold targetRegionD targetTermD
  have hs : (∑ R : Region ((ladderG f).relabel σV σH) with
        R.A = Finset.univ.filter fun v => ((ladderG f).relabel σV σH).g.kind v = .target,
      evalD radialDimReg (regionTermExpr th ct T ((ladderG f).relabel σV σH) i x Q μ R) ε) =
      evalD radialDimReg (regionTermExpr th ct T ((ladderG f).relabel σV σH) i x Q μ R₀) ε := by
    rw [hf, Finset.sum_singleton]
  refine Eq.trans (by convert hs) ?_
  rw [hR₀, regionTermExpr_ladder_target HS hD]
  unfold skelApprox
  simp only [hS, s0, sx, sy, st, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
  have x1 := evalD_rung_x ct T i x Q μ f σV σH ε [{0}, {0, 3}] (by simp)
  have x2 := evalD_rung_x ct T i x Q μ f σV σH ε [{0}, {0, 3}, {0, 3, 4}] (by simp)
  have y1 := evalD_rung_y ct T i x Q μ f σV σH ε [{0}, {0, 4}] (by simp)
  have y2 := evalD_rung_y ct T i x Q μ f σV σH ε [{0}, {0, 4}, {0, 3, 4}] (by simp)
  refine (congrArg₂ (· - ·) rfl (congrArg₂ (· + ·) (congrArg₂ (· - ·) x1 x2)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) y1 y2) hε))).trans ?_
  rw [hset]
  simp only [sub_zero, add_zero]

end Regions

/-- **[P4.h13.reg.c.u.l3] The region term `C_{T} Γ` of the rung** on every labelling, `F₁` and `F₂`: `StructFn.weight x` times the
convolution of the one-loop kernel with the bare tree PDF. -/
theorem targetRegionD_ladder_value (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetRegionD ct T i x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  (targetRegionD_ladder_relabel f σV σH ct T i μ hT hx hQ).trans
    (evalD_ladder_relabel_all i ren ct T hT hx hx1 hQ hμ μr f σV σH)

/-- **[P4.h13.reg.c.u.l4] The class sum** of the region terms `C_{T} Γ` of the rung over the labellings, `F₁` and `F₂`. -/
theorem sum_targetRegionD_ladder (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (ladderG f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) := by
  have hc := (card_labellings_real f).1
  have hv := evalD_ladder_relabel_all i ren ct T hT hx hx1 hQ hμ μr f
  have hr := fun σV σH => targetRegionD_ladder_relabel f σV σH ct T i μ hT hx hQ
  generalize ladderG f = Γ₀ at hc hv hr ⊢
  refine (sum_targetRegionD_eq ct T i x Q μ fun Γ hΓ => ?_).trans (sum_targetTermD_of_relabel hc hv)
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact hr σV σH

end DISFact.RegionReal
