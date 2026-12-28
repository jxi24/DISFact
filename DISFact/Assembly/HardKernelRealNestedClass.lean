import DISFact.Assembly.HardKernelRealNestedForms
import DISFact.Assembly.HardKernelRealNestedTerms
import DISFact.Assembly.HardKernelRegionRealTerms
import DISFact.Assembly.HardKernelVertexNestedSum

/-!
# [P4.h13.reg.c.w] The larger-region term `C_{T} Γ` of the two interference cuts

`T_{T} T_{T,x} Γ` is `0` near `ε = 0` on every labelling of `outerLeftG`, `outerRightG`, so `C_{T} Γ` has the value of
`T_{T} Γ`: the convolution of the one-loop kernel with the bare tree PDF, for `F₁` and `F₂`, and the class sums.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### Transport to a labelling -/

section Relabel

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h13.reg.c.w.b1]** The two-cut data [P4.h13.reg.c.v] of a term of a labelling, from those of its pull-back. -/
theorem TwoCutNest.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a b s : ℤ}
    (h : TwoCutNest t.unrelabel k j hq hg a b s) (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = s) :
    TwoCutNest (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a b s := by
  have hreps : ∀ e, e ∈ cutReps (Γ := Γ.relabel σV σH) ↔ e = σH hq ∨ e = σH hg := by
    intro e
    refine (cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)).mem_iff.trans ?_
    refine List.mem_map.trans ?_
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((h.reps u).1 hu).imp (congrArg σH) (congrArg σH)
    · rintro (rfl | rfl)
      · exact ⟨hq, (h.reps _).2 (.inl rfl), rfl⟩
      · exact ⟨hg, (h.reps _).2 (.inr rfl), rfl⟩
  have hnd : (cutReps (Γ := Γ.relabel σV σH)).Nodup := (List.nodup_finRange _).filter _
  have hne : σH hq ≠ σH hg := fun e => h.nqg (σH.injective e)
  have hco : ∀ i, σH (t.unrelabel.route.coord i) = t.route.coord i := fun i => σH.apply_symm_apply _
  have hpair : ∀ e, (Γ.relabel σV σH).g.pair (σH e) = σH (Γ.g.pair e) :=
    fun e => relabel_pair (Γ := Γ) (σV := σV) (σH := σH) e
  have hl : ∀ e, t.route.loopCoeff (σH e) = t.unrelabel.route.loopCoeff e := fun _ => rfl
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (Γ := Γ.relabel σV σH) t (k := k) (j := j) h.ne h.all (eq_pair_of_mem hnd hne hreps)
    h.gk (by rw [hl, h.gj]; exact h.hs) (by rw [hl, h.qk]; exact h.ha)
    (fun i => (eikCoord_unrelabel t.route i).trans (he i))
    (hcg.imp (fun e => (hco j).symm.trans (congrArg σH e))
      fun e => (hco j).symm.trans ((congrArg σH e).trans (hpair _).symm))
    (fun i => ⟨fun e => (hcq i).1 (σH.injective ((hco i).trans e)),
      fun e => (hcq i).2 (σH.injective ((hco i).trans (e.trans (hpair _))))⟩)
  exact
    { ne := h.ne, all := h.all, nqg := hne, reps := hreps, solve := s2, len := s1, det := s3, ha := h.ha, hs := h.hs
      qk := h.qk, gk := h.gk, gj := h.gj, gq := h.gq, hard := h.hard, pq := h.pq, pg := h.pg, lg := hlg, lq := h.lq
      mom := h.mom }

/-- **[P4.h13.reg.c.w.b2]** The nested form of a term of a labelling, from that of its pull-back and the transport of the
pre-integrand. -/
theorem NestForm.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ} {b : Bool}
    {P x qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ} (F : NestForm t.unrelabel k j hq hg a s b P x qm C dens)
    (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = s) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d) :
    NestForm (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s b P x qm C dens where
  two := RegionReal.TwoCutNest.of_unrelabel F.two he hcg hcq hlg
  loops := F.loops
  pdf := F.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans F.ons
  shape := (hardShape_unrelabel t.route).trans F.shape
  q := F.q
  pre := fun ℓ ρ η ε h1 h2 h3 => (hpre _ _ _ _).trans (F.pre ℓ ρ η ε h1 h2 h3)

end Relabel

/-! ### Regions -/

section Regions

variable {nf : ℕ}

variable {th : QCDTheory}

/-- **[P4.h13.reg.c.w.g1]** The two regions of an interference graph: `{T}` and `{T, x}`. -/
theorem exists_regions_outer (a b : Bool) (f : Fin th.nf)
    {V : Fin 5 → Fin ((OrderTwoShape.outer a b).graph f f false).g.nV}
    (H : HasSkel ((OrderTwoShape.outer a b).graph f f false) V ((OrderTwoShape.outer a b).flav f f)
      ((OrderTwoShape.outer a b).next false) (OrderTwoShape.outer a b).joined
      ![true, true, false, (OrderTwoShape.outer a b).sides.1, (OrderTwoShape.outer a b).sides.2]) (hV : ∀ i, (V i).1 = i.1) :
    ∃ R₀ R₁ : Region ((OrderTwoShape.outer a b).graph f f false), R₁ < R₀ ∧ (∀ R, R = R₀ ∨ R = R₁) ∧
      (∀ v, v ∈ R₀.A ↔ v.1 = 0) ∧ ∀ v, v ∈ R₁.A ↔ v.1 = 0 ∨ v.1 = 3 := by
  have hD : ((OrderTwoShape.outer a b).graph f f false).IsDIS :=
    ((Set.Finite.mem_toFinset _).1 ((OrderTwoShape.outer a b).graph_mem_disGraphs f f false)).1
  have hm := fun c i => mem_skelSet H.bij.injective c i
  refine ⟨skelRegion hD.wf H ⟨(false, false), by simp [OrderTwoShape.contents]⟩,
    skelRegion hD.wf H ⟨(true, false), by simp [OrderTwoShape.contents]⟩, ?_, ?_, ?_, ?_⟩
  · rw [skelRegion_lt_iff]; simp
  · intro R
    obtain ⟨c, hc, h⟩ := region_content hD R H
    simp only [OrderTwoShape.contents, List.mem_cons, List.not_mem_nil, or_false] at hc
    refine hc.imp ?_ ?_ <;> rintro rfl <;> refine Subtype.ext (Finset.ext fun v => ?_) <;>
      obtain ⟨i, rfl⟩ := H.bij.surjective v <;> exact (h i).trans (hm _ i).symm
  · intro v
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    refine (hm (false, false) i).trans ?_
    rw [hV]; fin_cases i <;> simp
  · intro v
    obtain ⟨i, rfl⟩ := H.bij.surjective v
    refine (hm (true, false) i).trans ?_
    rw [hV]; fin_cases i <;> simp

/-- **[P4.h13.reg.c.w.g2]** The regions `{0}` and `{0, 3}` of the two interference cuts. -/
theorem regions_outer (f : Fin th.nf) :
    (∃ R₀ R₁ : Region (outerLeftG f), R₁ < R₀ ∧ (∀ R, R = R₀ ∨ R = R₁) ∧ R₀.A = ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      R₁.A = ({(0 : Fin 5), 3} : Finset (Fin 5))) ∧
    ∃ R₀ R₁ : Region (outerRightG f), R₁ < R₀ ∧ (∀ R, R = R₀ ∨ R = R₁) ∧ R₀.A = ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      R₁.A = ({(0 : Fin 5), 3} : Finset (Fin 5)) := by
  obtain ⟨-, e2, e3, -⟩ := graph_eq f f
  have s0 : ∀ A : Finset (Fin 5), (∀ v, v ∈ A ↔ v.1 = 0) → A = {(0 : Fin 5)} := fun A h => by
    ext v; rw [h]; fin_cases v <;> simp
  have s1 : ∀ A : Finset (Fin 5), (∀ v, v ∈ A ↔ v.1 = 0 ∨ v.1 = 3) → A = {(0 : Fin 5), 3} := fun A h => by
    ext v; rw [h]; fin_cases v <;> simp
  have k2 := exists_regions_outer true false f (V := (id : Fin 5 → Fin 5))
    (repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl) (fun _ => rfl)
  have k3 := exists_regions_outer false true f (V := (id : Fin 5 → Fin 5))
    (repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl) (fun _ => rfl)
  rw [e2] at k2
  rw [e3] at k3
  obtain ⟨A, B, a1, a2, a3, a4⟩ := k2
  obtain ⟨C, D, b1, b2, b3, b4⟩ := k3
  exact ⟨⟨A, B, a1, a2, s0 _ a3, s1 _ a4⟩, ⟨C, D, b1, b2, s0 _ b3, s1 _ b4⟩⟩

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}

/-- **[P4.h13.reg.c.w.g3]** No external momentum on the gluon of a labelling: its end at `x` is in a region. -/
theorem qCoeff_gluon (hD : (realG f p hp sx sy).IsDIS) (p8 : p 8 = 11) {hg : Fin 12} (hg8 : hg = 8 ∨ hg = 11)
    {R₁ : Region (realG f p hp sx sy)} (hR₁ : R₁.A = ({(0 : Fin 5), 3} : Finset (Fin 5)))
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    {R' : MomentumRouting ((realG f p hp sx sy).relabel σV σH)}
    (hR : routing ((realG f p hp sx sy).relabel σV σH) = some R') : R'.unrelabel.qCoeff hg = 0 := by
  have hk : ((realG f p hp sx sy).relabel σV σH).g.gPower ≤ 2 := by
    have : ((realG f p hp sx sy).relabel σV σH).g.gPower = (realG f p hp sx sy).g.gPower := CutGraph.gPower_relabel _ σV σH
    rw [this]; exact le_of_eq rfl
  have hQ := routing_qAvoids_regionUnion (hD.relabel σV σH) hk R' hR
  let e := (CutGraph.relabelIso (realG f p hp sx sy) σV σH).regionIso
  have hA : (e R₁).A = R₁.A.map σV.toEmbedding := rfl
  have h8 : R'.unrelabel.qCoeff (8 : Fin 12) = 0 := by
    refine hQ (σH (8 : Fin 12)) (CutGraph.A_subset_regionUnion (e R₁) ?_)
    rw [hA, hR₁, relabel_vtx]
    exact Finset.mem_map_of_mem _ (by decide : (3 : Fin 5) ∈ ({(0 : Fin 5), 3} : Finset (Fin 5)))
  rcases hg8 with rfl | rfl
  · exact h8
  · have h1 : R'.unrelabel.qCoeff (p 8) = -R'.unrelabel.qCoeff (8 : Fin 12) := (flow_q f R'.unrelabel).pair 8
    rw [p8, h8, neg_zero] at h1
    exact h1

end Regions

attribute [local irreducible] CtGraphs.labellings

/-! ### The value `0` -/

section Value

variable {th : QCDTheory}

/-- **[P4.h13.reg.c.w.a1] The nested term on a labelling of `realG`** is `0` near `ε = 0`, from the nested form for the
representative. -/
theorem evalD_nest_relabel {i : StructFn} {f : Fin th.nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    (hD : (realG f p hp sx sy).IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q μ : ℝ} (hx : 0 < x) (hQ : 0 < Q) {hq hg qa qb : Fin 12} {b : Bool} {C : ℂ → ℂ}
    (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (h8 : p 8 = 11) (hg8 : hg = 8 ∨ hg = 11)
    (hge : (hg ≠ 0 ∧ hg ≠ 1) ∧ p hg ≠ 0 ∧ p hg ≠ 1) (hgx : ¬ OffX p hg)
    (t1 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) true = {(0 : Fin 12)})
    (t2 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) false = {(1 : Fin 12)})
    (t3 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5), 3} : Finset (Fin 5)) true = {qa})
    (t4 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5), 3} : Finset (Fin 5)) false = {qb})
    {hs : List (Fin 12)} (hG : OneGluonChain (realG f p hp sx sy) (0 : Fin 5) (8 : Fin 12) hs)
    (hon : pairOnTargets (Γ := realG f p hp sx sy) hs [.quark (0 : Fin 12) (1 : Fin 12)] = true)
    (hcu : (pairCuts (Γ := realG f p hp sx sy) hs [.quark qa qb]).isSome = true)
    {R₁ : Region (realG f p hp sx sy)} (hR₁ : R₁.A = ({(0 : Fin 5), 3} : Finset (Fin 5)))
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    (hroute : ∀ {R' : MomentumRouting ((realG f p hp sx sy).relabel σV σH)},
      routing ((realG f p hp sx sy).relabel σV σH) = some R' → ∃ k j, LoopRoute R'.unrelabel hq hg k j)
    (form : ∀ {R : MomentumRouting (realG f p hp sx sy)} {k j : Fin (realG f p hp sx sy).g.loops},
      LoopRoute R hq hg k j → R.qCoeff hg = 0 → ∀ l : List (UVSub (realG f p hp sx sy)),
        NestForm (realT01 (disKin th ct T i x Q μ) R l qa qb) k j hq hg (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j) b
          T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) C (T.treeQuarkDensity f)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (realG f p hp sx sy).relabel σV σH)
          (({(0 : Fin 5)} : Finset (Fin 5)).map (β := Fin (realG f p hp sx sy).g.nV) σV.toEmbedding))
        (Finsupp.linearCombination ℂ
          (approxTerm (Γ := (realG f p hp sx sy).relabel σV σH)
            (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (realG f p hp sx sy).g.nV) σV.toEmbedding))
          (disExpr th ct T ((realG f p hp sx sy).relabel σV σH) i x Q μ))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hsum : ∑ v, qSource (realG f p hp sx sy) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (realG f p hp sx sy)) rfl
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := hroute hR'
  have hq0 := qCoeff_gluon hD h8 hg8 hR₁ σV σH hR'
  obtain ⟨t, l, e1, e2, e3, e4⟩ := evalD_nested_relabel (Γ := realG f p hp sx sy) radialDimReg (σV := σV) (σH := σH)
    ({(0 : Fin 5)} : Finset (Fin 5)) ({(0 : Fin 5), 3} : Finset (Fin 5)) t1 t2 t3 t4 ct T i x Q μ hR'
  have F := form hL hq0 l
  let S : Fin 12 → Fin 12 → Prop := fun a b =>
    (pairOnTargets (Γ := realG f p hp sx sy) hs [.quark a b] ||
      (pairCuts (Γ := realG f p hp sx sy) hs [.quark a b]).isSome) = true
  have hr₀ : (8 : Fin 12) ∉ hardAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) := by
    simp [hardAttach, h8]
  have hr₁ : (8 : Fin 12) ∉ hardAttach (realG f p hp sx sy) ({(0 : Fin 5), 3} : Finset (Fin 5)) := by
    simp [hardAttach, h8]
  have hsh : sharesEnd (Γ := realG f p hp sx sy) (.quark (0 : Fin 12) (1 : Fin 12)) (.quark qa qb) = true := by
    refine sharesEnd_of_side (Γ := realG f p hp sx sy) (A := ({(0 : Fin 5)} : Finset (Fin 5)))
      (B := ({(0 : Fin 5), 3} : Finset (Fin 5))) (s₀ := (realG f p hp sx sy).side (3 : Fin 5))
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (fun v h1 h2 => ?_) t1 t2 t3 t4
    rcases Finset.mem_insert.1 h1 with h | h
    · exact absurd (Finset.mem_singleton.2 h) h2
    · exact congrArg (realG f p hp sx sy).side (Finset.mem_singleton.1 h)
  have hc : PairClass (Γ := realG f p hp sx sy) S (0 : Fin 5) (8 : Fin 12) t.unrelabel := by
    rw [e3]
    exact ((PairClass.base (Γ := realG f p hp sx sy) S (0 : Fin 5) (8 : Fin 12) _ R'.unrelabel l).approx
      (Finset.mem_insert_self _ _) hr₁ (Bool.or_eq_true_iff.2 (.inr hcu))
      (fun _ h => (List.not_mem_nil h).elim)).approx
      (Finset.mem_singleton_self _) hr₀ (Bool.or_eq_true_iff.2 (.inl hon)) fun q hq => by
        rw [List.mem_singleton.mp (show q ∈ [PairProj.quark (Γ := realG f p hp sx sy) qa qb] from hq)]
        exact hsh
  have hr : t.unrelabel.route = R'.unrelabel := by rw [e3]; rfl
  have hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = (R'.unrelabel.loopCoeff hg j : ℂ) := by
    intro i
    have e : ({ t.unrelabel with kin := (cutTerm t i).kin } : Term (realG f p hp sx sy)) =
        realT01 (cutTerm t i).kin R'.unrelabel l qa qb := by rw [e3]; rfl
    refine (congrArg (fun u : Term (realG f p hp sx sy) => ltCoeff u (Pi.single j 1) hg) e).trans ?_
    have hm := fun L => hL.mom_x h0 (cutTerm t i).kin l qa qb hge hgx L
    unfold ltCoeff
    dsimp only
    rw [hm, hm]
    simp
  have h3' : realT01 (disKin th ct T i x Q μ) R'.unrelabel l qa qb = t.unrelabel := e3.symm
  rw [h3'] at F
  have G := F.of_unrelabel (by rw [hr]; exact HardKernelReal.eikCoord_false _ LoopRoute.field_ne)
    (by rw [hr]; exact hL.cg) (by rw [hr]; exact hL.cq) hlg e1 fun L lsq η d =>
      hc.preIntegrandD hG (fun _ _ h => h) (by rw [e2]; rfl) ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  obtain ⟨β, hβ, hdens⟩ := exists_holderDensity_quark hT f
  have hP := T.Pplus_pos
  exact (congrArg (fun g : ℂ → ℂ => g =ᶠ[𝓝[≠] 0] fun _ => 0) e4).mpr
    (G.termEvalDBare_eq_zero hP (by positivity) hx (realDens_of_holder hβ hdens (treeQuarkDensity_support hT f) hx))

/-- **[P4.h13.reg.c.w.g5]** Membership in the attached quark lines of a set of vertices of `realG`. -/
theorem mem_quarkAttach_real {f : Fin th.nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    (A : Finset (Fin 5)) (b : Bool) (e : Fin 12) : e ∈ quarkAttach (realG f p hp sx sy) A b ↔
      (OrderTwo.repVtx e ∈ A ∧ OrderTwo.repVtx (p e) ∉ A ∧
        (realG f p hp sx sy).side (OrderTwo.repVtx (p e)) = b) ∧ CutGraph.isQuarkLike ((realG f p hp sx sy).g.field e) := by
  unfold quarkAttach CutGraph.attachments
  exact Finset.mem_filter.trans (and_congr_left' (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))))

/-- **[P4.h13.reg.c.w.g4]** The quark lines that attach to the regions `{0}`, `{0, 3}`. -/
theorem quarkAttach_outer (f : Fin th.nf) :
    (quarkAttach (outerLeftG f) ({(0 : Fin 5)} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
      quarkAttach (outerLeftG f) ({(0 : Fin 5)} : Finset (Fin 5)) false = {(1 : Fin 12)} ∧
      quarkAttach (outerLeftG f) ({(0 : Fin 5), 3} : Finset (Fin 5)) true = {(6 : Fin 12)} ∧
      quarkAttach (outerLeftG f) ({(0 : Fin 5), 3} : Finset (Fin 5)) false = {(1 : Fin 12)}) ∧
    (quarkAttach (outerRightG f) ({(0 : Fin 5)} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
      quarkAttach (outerRightG f) ({(0 : Fin 5)} : Finset (Fin 5)) false = {(1 : Fin 12)} ∧
      quarkAttach (outerRightG f) ({(0 : Fin 5), 3} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
      quarkAttach (outerRightG f) ({(0 : Fin 5), 3} : Finset (Fin 5)) false = {(7 : Fin 12)}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
  · refine Finset.ext fun e => (mem_quarkAttach_real _ _ e).trans (Iff.trans ?_ Finset.mem_singleton.symm)
    change Fin 12 at e
    fin_cases e <;> simp (config := {decide := true}) [CutGraph.isQuarkLike]

/-- **[P4.h13.reg.c.w.l1] The nested term `T_{T} T_{T,x} Γ` is `0`** near `ε = 0` on every labelling: the interference, gluon
from the left target leg. -/
theorem evalD_nestedLeft_relabel_outer (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV))
    (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerLeftG f).relabel σV σH)
          (({(0 : Fin 5)} : Finset (Fin 5)).map (β := Fin (outerLeftG f).g.nV) σV.toEmbedding))
        (Finsupp.linearCombination ℂ
          (approxTerm (Γ := (outerLeftG f).relabel σV σH)
            (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerLeftG f).g.nV) σV.toEmbedding))
          (disExpr th ct T ((outerLeftG f).relabel σV σH) i x Q μ))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).1
  obtain ⟨-, R₁, -, -, -, hR₁⟩ := (regions_outer f).1
  exact evalD_nest_relabel (isDIS_real f).2.1 ct T hT hx hQ (hq := 2) (hg := 8) (by decide) rfl (by decide) (by decide)
    (by unfold OffX; decide) t1 t2 t3 t4 (outerLeftG_oneGluonChain f) rfl (by rw [pairCuts_singleton]; rfl) hR₁ σV σH (exists_loopRoute_outerLeft σV σH)
    fun {R k j} h hq0 l => nestForm_outerLeft h hq0 (disKin th ct T i x Q μ) rfl l k1 k2

/-- **[P4.h13.reg.c.w.l2]** The region term `C_{T} Γ` has near `ε = 0` the value of `T_{T} Γ` on every labelling. -/
theorem targetRegionD_outerLeft_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV))
    (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetRegionD ct T i x Q μ ((outerLeftG f).relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ ((outerLeftG f).relabel σV σH) := by
  have hS := targetSet_relabel (Γ := outerLeftG f) σV σH (0 : Fin 5) (outerLeftG_oneGluonChain f).target
  have hz := evalD_nestedLeft_relabel_outer i ct T hT μ hx hQ f σV σH
  obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).1
  exact targetRegionD_relabel ct T hlt hall hA₀ hA₁ i x Q μ σV σH hS hz

/-- **[P4.h13.reg.c.w.l3] The region term `C_{T} Γ`** on every labelling, `F₁` and `F₂`: `StructFn.weight x` times the convolution of
the one-loop kernel with the bare tree PDF. -/
theorem targetRegionD_outerLeft_value (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    targetRegionD ct T i x Q μ ((outerLeftG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  (targetRegionD_outerLeft_relabel i ct T hT μ hx hQ f σV σH).trans
    (evalD_outerLeft_relabel_all i ren ct T hT hx hx1 hQ hμ μr f σV σH)

/-- **[P4.h13.reg.c.w.l4] The class sum** of the region terms `C_{T} Γ` over the labellings, `F₁` and `F₂`. -/
theorem sum_targetRegionD_outerLeft (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerLeftG f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) := by
  refine (sum_targetRegionD_eq ct T i x Q μ fun Γ hΓ => ?_).trans
    (sum_targetTermD_of_relabel (card_labellings_real f).2.1 fun σV σH =>
      evalD_outerLeft_relabel_all i ren ct T hT hx hx1 hQ hμ μr f σV σH)
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact targetRegionD_outerLeft_relabel i ct T hT μ hx hQ f σV σH

/-- **[P4.h13.reg.c.w.r1] The nested term `T_{T} T_{T,x} Γ` is `0`** near `ε = 0` on every labelling: the interference, gluon
from the right target leg. -/
theorem evalD_nestedRight_relabel_outer (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV))
    (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerRightG f).relabel σV σH)
          (({(0 : Fin 5)} : Finset (Fin 5)).map (β := Fin (outerRightG f).g.nV) σV.toEmbedding))
        (Finsupp.linearCombination ℂ
          (approxTerm (Γ := (outerRightG f).relabel σV σH)
            (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerRightG f).g.nV) σV.toEmbedding))
          (disExpr th ct T ((outerRightG f).relabel σV σH) i x Q μ))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).2
  obtain ⟨-, R₁, -, -, -, hR₁⟩ := (regions_outer f).2
  exact evalD_nest_relabel (isDIS_real f).2.2.1 ct T hT hx hQ (hq := 9) (hg := 11) (by decide) rfl (by decide) (by decide)
    (by unfold OffX; decide) t1 t2 t3 t4 (outerRightG_oneGluonChain f) rfl (by rw [pairCuts_singleton]; rfl) hR₁ σV σH (exists_loopRoute_outerRight σV σH)
    fun {R k j} h hq0 l => nestForm_outerRight h hq0 (disKin th ct T i x Q μ) rfl l k1 k2

/-- **[P4.h13.reg.c.w.r2]** The region term `C_{T} Γ` has near `ε = 0` the value of `T_{T} Γ` on every labelling. -/
theorem targetRegionD_outerRight_relabel (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV))
    (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetRegionD ct T i x Q μ ((outerRightG f).relabel σV σH) =ᶠ[𝓝[≠] 0] targetTermD ct T i x Q μ ((outerRightG f).relabel σV σH) := by
  have hS := targetSet_relabel (Γ := outerRightG f) σV σH (0 : Fin 5) (outerRightG_oneGluonChain f).target
  have hz := evalD_nestedRight_relabel_outer i ct T hT μ hx hQ f σV σH
  obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).2
  exact targetRegionD_relabel ct T hlt hall hA₀ hA₁ i x Q μ σV σH hS hz

/-- **[P4.h13.reg.c.w.r3] The region term `C_{T} Γ`** on every labelling, `F₁` and `F₂`: `StructFn.weight x` times the convolution of
the one-loop kernel with the bare tree PDF. -/
theorem targetRegionD_outerRight_value (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) :
    targetRegionD ct T i x Q μ ((outerRightG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (i.weight x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x :=
  (targetRegionD_outerRight_relabel i ct T hT μ hx hQ f σV σH).trans
    (evalD_outerRight_relabel_all i ren ct T hT hx hx1 hQ hμ μr f σV σH)

/-- **[P4.h13.reg.c.w.r4] The class sum** of the region terms `C_{T} Γ` over the labellings, `F₁` and `F₂`. -/
theorem sum_targetRegionD_outerRight (i : StructFn) {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ)
    (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (outerRightG f), targetRegionD ct T i x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((i.weight x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) := by
  refine (sum_targetRegionD_eq ct T i x Q μ fun Γ hΓ => ?_).trans
    (sum_targetTermD_of_relabel (card_labellings_real f).2.2.1 fun σV σH =>
      evalD_outerRight_relabel_all i ren ct T hT hx hx1 hQ hμ μr f σV σH)
  obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
  exact targetRegionD_outerRight_relabel i ct T hT μ hx hQ f σV σH

end Value

end DISFact.RegionReal
