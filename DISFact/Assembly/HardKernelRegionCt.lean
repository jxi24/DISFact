import DISFact.Assembly.OrderTwoSum
import DISFact.Assembly.UVStruckClassSum
import DISFact.Assembly.BornCheckAssembly
import DISFact.Assembly.AssemblyBornExplicit

/-!
# Region terms of the one-loop DIS graphs with a counterterm (P4.h13.reg.f)

The region `{T}` of the current and cut-line quark counterterm graphs has a tree hard part. Its value is the
weight × Born factor × counterterm coefficient × tree PDF, on every labelling. `{T}` is the only region of these
graphs, so the region term has no nested subtraction. All other order-two DIS graphs with a counterterm have no
region. The sum over all of them has the coefficient `2 δ₁ − δ₂` of `B f⁰(x)` for each flavour and flow.
-/

namespace DISFact.RegionCt

open DISFact.GE DISFact.CtGraphs DISFact.CtStruck DISFact.OrderTwo MeasureTheory Filter Topology Set

variable {th : QCDTheory}

/-- **[P4.h13.reg.f1]** The Born value of one flow: weight × `e_f²` × (`½` for `F₁`, `1` for `F₂`) × tree PDF. -/
noncomputable def bornValue (T : TargetSubgraph th.nf) (anti : Bool) (f : Fin th.nf) (i : StructFn) (x : ℝ) : ℂ :=
  ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
    collinsTreePdf T (flowDens T anti f) x

/-- **[P4.h13.reg.f1a]** The value [P4.h13.reg.f1] with the bare PDF of order zero. -/
theorem bornValue_eq_pdfBare {D : DimReg} (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (anti : Bool)
    (f : Fin th.nf) (i : StructFn) (μr x : ℝ) (ε : ℂ) :
    bornValue T anti f i x = ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
      ren.pdfBare T 0 (if anti then .antiquark f else .quark f) μr ε x := by
  cases anti
  · exact congrArg _ (pdfBare_zero_eq_collins ren T f μr x ε).1.symm
  · exact congrArg _ (pdfBare_zero_eq_collins ren T f μr x ε).2.symm

/-- **[P4.h13.reg.f2]** The projected Born integral [R.15a.3.p2.v122b] is [P4.h13.reg.f1] over `3! 6!`. -/
theorem integral_bornTargetVal (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (anti : Bool) (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (μr : ℝ) (ε : ℂ) (hx : 0 < x) (hx1 : x < 1)
    (hQ : Q ≠ 0) (hε : ε ≠ 1) :
    ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
        ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (flowDens T anti f) (4 - 2 * ε) p =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * bornValue T anti f i x := by
  have hd : (4 - 2 * ε : ℂ) ≠ 2 := fun h => hε (by linear_combination (-1 / 2 : ℂ) * h)
  cases anti
  · obtain ⟨R, hR, -, -⟩ := routing_bornHandbag f
    have hc : FR.couplingFactor μr ε (handbag f).g.gPower = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, VertexKind.gPower, Fin.sum_univ_three]
    have h := (evalD_handbag_eq radialDimReg ct T f i x Q μr ε).2.symm.trans
      (evalD_target_bornHandbag_explicit radialDimReg ct T hT f i μr ε hx hx1 hQ hd hR)
    rw [hc, one_mul] at h
    refine h.trans ?_
    simp only [bornValue, collinsTreePdf, flowDens]
    ring
  · obtain ⟨R, hR, -, -⟩ := routing_bornAntiHandbag f
    have hc : FR.couplingFactor μr ε (antiHandbagB f).g.gPower = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, VertexKind.gPower, Fin.sum_univ_three]
    have h := (evalD_antiHandbagB_eq radialDimReg ct T f i x Q μr ε).2.symm.trans
      (evalD_target_bornAntiHandbag_explicit radialDimReg ct T hT f i μr ε hx hx1 hQ hd hR)
    rw [hc, one_mul] at h
    refine h.trans ?_
    simp only [bornValue, collinsTreePdf, flowDens]
    ring

/-- **[P4.h13.reg.f3]** The current-counterterm triangle with the counterterm left or right of the cut. -/
def curG (f : Fin th.nf) (left anti : Bool) : CutGraph th.nf :=
  match left, anti with
  | true, false => ctCurrentLeft f
  | false, false => ctCurrentRight f
  | true, true => antiCtCurrentLeft f
  | false, true => antiCtCurrentRight f

/-! ### The regions -/

/-- **[P4.h13.reg.f4a]** A graph whose only region is `{v}`: on every labelling the regions are the target. -/
theorem region_relabel_eq {nf : ℕ} {Γ₀ : CutGraph nf} {v : Fin Γ₀.g.nV} (hu : ∀ R : Region Γ₀, R.A = {v})
    (hv : ∀ w, Γ₀.g.kind w = .target ↔ w = v) (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
    (R : Region (Γ₀.relabel σV σH)) :
    R.A = Finset.univ.filter fun w => (Γ₀.relabel σV σH).g.kind w = .target := by
  have hk : ∀ w, (Γ₀.relabel σV σH).g.kind (σV w) = Γ₀.g.kind w := fun w => by simp [CutGraph.relabel]
  have hsymm := (CutGraph.relabelIso Γ₀ σV σH).symm.isRegion_map R.2
  have h1 := hu ⟨_, hsymm⟩
  ext w
  obtain ⟨w, rfl⟩ := σV.surjective w
  have h2 : σV w ∈ R.A ↔ w ∈ Region.A (⟨_, hsymm⟩ : Region Γ₀) := by
    change σV w ∈ R.1 ↔ w ∈ R.1.map _
    rw [Finset.mem_map]
    constructor
    · intro h; exact ⟨_, h, σV.symm_apply_apply w⟩
    · rintro ⟨u, hu', he⟩
      have : σV w = u := by rw [← he]; exact σV.apply_symm_apply u
      rwa [this]
  refine h2.trans ?_
  rw [h1, Finset.mem_singleton]
  exact (hv w).symm.trans ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hk w).trans h⟩,
    fun h => (hk w).symm.trans (Finset.mem_filter.1 h).2⟩

/-- **[P4.h13.reg.f4b]** The only region of a current-counterterm triangle is `{T}`. -/
theorem region_curG (f : Fin th.nf) (left anti : Bool) {Γ : CutGraph th.nf} (hΓ : Γ ∈ labellings (curG f left anti))
    (R : Region Γ) : R.A = Finset.univ.filter fun w => Γ.g.kind w = .target := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  cases left <;> cases anti
  · exact region_relabel_eq (Γ₀ := ctCurrentRight f) (v := (0 : Fin 3)) (region_A_ctCurrentRight f)
      (by change ∀ w : Fin 3, _; intro w; fin_cases w <;> simp [ctCurrentRight]) σV σH R
  · exact region_relabel_eq (Γ₀ := antiCtCurrentRight f) (v := (0 : Fin 3))
      (fun R => region_A_ctCurrentRight f ⟨R.1, (CutGraph.isRegion_dual_fields (ctCurrentRight f) R.1).mp R.2⟩)
      (by change ∀ w : Fin 3, _; intro w; fin_cases w <;> simp [antiCtCurrentRight, ctCurrentRight]) σV σH R
  · exact region_relabel_eq (Γ₀ := ctCurrentLeft f) (v := (0 : Fin 3)) (region_A_ctCurrentLeft f)
      (by change ∀ w : Fin 3, _; intro w; fin_cases w <;> simp [ctCurrentLeft]) σV σH R
  · exact region_relabel_eq (Γ₀ := antiCtCurrentLeft f) (v := (0 : Fin 3))
      (fun R => region_A_ctCurrentLeft f ⟨R.1, (CutGraph.isRegion_dual_fields (ctCurrentLeft f) R.1).mp R.2⟩)
      (by change ∀ w : Fin 3, _; intro w; fin_cases w <;> simp [antiCtCurrentLeft, ctCurrentLeft]) σV σH R

/-- **[P4.h13.reg.f4c]** The only region of a struck line with a `ctQuark` insertion is `{T}`. -/
theorem region_ctStruck_labelling (f : Fin th.nf) (left anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (ctStruck f left anti)) (R : Region Γ) :
    R.A = Finset.univ.filter fun w => Γ.g.kind w = .target := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact region_relabel_eq (Γ₀ := ctG f left anti) (v := (0 : Fin 4)) (region_ctStruck f left anti)
    (target_ctStruck f left anti) σV σH R

/-- **[P4.h13.reg.f4] No nested subtraction.** If every region of `Γ` is the target, the region term of `R` is
`T_{T}` of the graph expression, without a term `T_{T} T_{R'}`. -/
theorem evalD_regionTermExpr_of_unique {D : DimReg} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hu : ∀ R : Region Γ, R.A = Finset.univ.filter fun w => Γ.g.kind w = .target)
    (i : StructFn) (x Q μr : ℝ) (R : Region Γ) (ε : ℂ) :
    evalD D (regionTermExpr th ct T Γ i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm (Finset.univ.filter fun w => Γ.g.kind w = .target))
        (disExpr th ct T Γ i x Q μr)) ε := by
  have hall : ∀ R' : Region Γ, R' = R := fun R' => Subtype.ext ((hu R').trans (hu R).symm)
  have h1 : ∑ R', evalD D (regionTermExpr th ct T Γ i x Q μr R') ε =
      evalD D (regionTermExpr th ct T Γ i x Q μr R) ε :=
    Fintype.sum_eq_single R fun R' h => absurd (hall R') h
  rw [← h1, sum_evalD_regionTermExpr, sum_subtractionTerm_one _ _ R hall, LinearMap.toAddMonoidHom_coe, ← hu R]

/-! ### Values on every labelling -/

variable (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)

include hT in
/-- **[P4.h13.reg.f5] The region terms of the `ctCurrent` triangles**, on every labelling: `δ₁` times the Born value. -/
theorem sum_regionTerm_curG (f : Fin th.nf) (left anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (curG f left anti)) (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ)
    {ε : ℂ} (hε : ε ≠ 1) :
    ∑ R, evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
      ren.ct (.ctCurrent f 1) ε *
        (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * bornValue T anti f i x) := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  rw [← integral_bornTargetVal ren.ct T hT anti f i μr ε x.2.1 x.2.2 hQ hε]
  cases left <;> cases anti
  · exact (evalD_disExpr_ctHandbag_relabel ren T f (Γ₀ := ctCurrentRight f) (Or.inr (Or.inl rfl)) σV σH i x Q μr
      ε).2.trans ((sum_regionTerm_ctCurrentRight radialDimReg ren.ct T f i x Q μr ε).trans
        (evalD_ctCurrentRight_eq radialDimReg ren.ct T f i x Q μr ε).2)
  · exact (evalD_disExpr_ctHandbag_relabel ren T f (Γ₀ := antiCtCurrentRight f)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) σV σH i x Q μr
      ε).2.trans ((sum_regionTerm_antiCtCurrentRight radialDimReg ren.ct T f i x Q μr ε).trans
        (evalD_antiCtCurrentRight_eq radialDimReg ren.ct T f i x Q μr ε).2)
  · exact (evalD_disExpr_ctHandbag_relabel ren T f (Γ₀ := ctCurrentLeft f) (Or.inl rfl) σV σH i x Q μr
      ε).2.trans ((sum_regionTerm_ctCurrentLeft radialDimReg ren.ct T f i x Q μr ε).trans
        (evalD_ctCurrentLeft_eq radialDimReg ren.ct T f i x Q μr ε).2)
  · exact (evalD_disExpr_ctHandbag_relabel ren T f (Γ₀ := antiCtCurrentLeft f)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) σV σH i x Q μr
      ε).2.trans ((sum_regionTerm_antiCtCurrentLeft radialDimReg ren.ct T f i x Q μr ε).trans
        (evalD_antiCtCurrentLeft_eq radialDimReg ren.ct T f i x Q μr ε).2)

include hT in
/-- **[P4.h13.reg.f6] The region terms of the struck line with `ctQuark`**, on every labelling, in Feynman gauge:
`−½ δ₂` times the Born value. The factor `½` is the residue rule [GE.15r] of the cut line. -/
theorem sum_regionTerm_ctStruck (hξ : th.gaugeParam = 1) (f : Fin th.nf) (left anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (ctStruck f left anti)) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0)
    (μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    ∑ R, evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
      -(1 / 2 : ℂ) * ren.ct (.ctQuark f 1) ε *
        (1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * bornValue T anti f i x) := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  refine (sum_regionTerm_relabel_of_unique radialDimReg ren.ct T (ctG f left anti) σV σH
    (isRegion_ctStruck f left anti) (region_ctStruck f left anti) i x Q μr ε).trans ?_
  refine (((evalD_ctStruck ren.ct T f left anti σV σH i x Q μr ε).1 hξ).2).trans ?_
  rw [integral_bornTargetVal ren.ct T hT anti f i μr ε hx hx1 hQ hε, ctRatio]
  have h3 : (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  field_simp

/-- **[P4.h13.reg.f6a]** Outside Feynman gauge the evaluator gives `0` for these graphs (B94). -/
theorem sum_regionTerm_ctStruck_of_gauge (hξ : th.gaugeParam ≠ 1) (f : Fin th.nf) (left anti : Bool)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ labellings (ctStruck f left anti)) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε = 0 := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact (sum_regionTerm_relabel_of_unique radialDimReg ren.ct T (ctG f left anti) σV σH
    (isRegion_ctStruck f left anti) (region_ctStruck f left anti) i x Q μr ε).trans
    ((evalD_ctStruck ren.ct T f left anti σV σH i x Q μr ε).2 hξ).2

/-! ### Sums over labellings -/

include hT in
/-- **[P4.h13.reg.f7]** The sum over the labellings of one `ctCurrent` triangle: `δ₁` × Born value. -/
theorem sum_labellings_curG (f : Fin th.nf) (left anti : Bool) (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q : ℝ}
    (hQ : Q ≠ 0) (μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    ∑ Γ ∈ labellings (curG f left anti), ∑ R,
        evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
      ren.ct (.ctCurrent f 1) ε * bornValue T anti f i x := by
  have hN : (labellings (curG f left anti)).card = Nat.factorial 3 * Nat.factorial 6 := by
    cases left <;> cases anti
    exacts [(card_labellings_ctCurrent f).2, (card_labellings_antiCt f).2.1, (card_labellings_ctCurrent f).1,
      (card_labellings_antiCt f).1]
  refine (sum_labellings_const hN fun Γ hΓ => sum_regionTerm_curG ren T hT f left anti hΓ i x hQ μr hε).trans ?_
  have h3 : (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  push_cast
  field_simp

include hT in
/-- **[P4.h13.reg.f8]** The sum over the labellings of one struck line with `ctQuark`: `−½ δ₂` × Born value. -/
theorem sum_labellings_ctStruck (hξ : th.gaugeParam = 1) (f : Fin th.nf) (left anti : Bool) (i : StructFn)
    {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    ∑ Γ ∈ labellings (ctStruck f left anti), ∑ R,
        evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
      -(1 / 2 : ℂ) * ren.ct (.ctQuark f 1) ε * bornValue T anti f i x := by
  refine (sum_labellings_const (card_labellings_ctStruck f left anti) fun Γ hΓ =>
    sum_regionTerm_ctStruck ren T hT hξ f left anti hΓ i hx hx1 hQ μr hε).trans ?_
  have h3 : (Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  push_cast
  field_simp

/-! ### All counterterm graphs of order two -/

/-- **[P4.h13.reg.f9a]** The representatives of the shapes without counterterm have none. -/
theorem hasCt_shape {nf : ℕ} (S : OrderTwoShape) (f f' : Fin nf) (anti : Bool) :
    hasCt (Γ := S.graph f f' anti) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [hasCt, List.any_eq_true, List.mem_finRange, true_and] at h
  obtain ⟨v, hv⟩ := h
  rcases S with _ | ⟨_ | _, s⟩ | c | c | ⟨_ | _⟩ | _ | _ <;> (change Fin 5 at v; fin_cases v <;> cases hv)

/-- **[P4.h13.reg.f9] Which counterterm graphs have a region.** An order-two DIS graph with a counterterm vertex
and a region is a labelling of a `ctCurrent` triangle or of a struck line with `ctQuark`. The two-flavour cat's
ears with `ctCurrent` have no region. The target-leg `ctQuark` graphs are not DIS graphs ([G.20c]). -/
theorem ct_classification {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2) (hct : hasCt (Γ := Γ) = true)
    (R : Region Γ) :
    (∃ f, Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f) ∨
      Γ ∈ labellings (antiCtCurrentLeft f) ∨ Γ ∈ labellings (antiCtCurrentRight f)) ∨
    ∃ f left anti, Γ ∈ labellings (ctStruck f left anti) := by
  rcases orderTwo_classification hΓ R with ⟨S, f, f', anti, hm, -⟩ | h
  · classical
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hm
    exact absurd (hct.symm.trans ((hasCt_relabel _ σV σH).trans (hasCt_shape S f f' anti)))
      (by decide)
  · exact h

/-- **[P4.h13.reg.f10a]** The region sums of the order-two counterterm graphs over the classes. -/
theorem sum_regionTerm_ct_eq_classes (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => hasCt (Γ := Γ) = true), ∑ R : Region Γ,
        evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
      ∑ f, ((∑ c ∈ curIdx, ∑ Γ ∈ labellings (repAll f c), ∑ R : Region Γ,
          evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε) +
        ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (ctStruck f left anti), ∑ R : Region Γ,
          evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε) := by
  classical
  let F : CutGraph th.nf → ℂ := fun Γ => ∑ R : Region Γ,
    evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε
  have hct : ∀ {Γ₀ Γ : CutGraph th.nf}, Γ ∈ labellings Γ₀ → hasCt (Γ := Γ) = hasCt (Γ := Γ₀) := by
    intro Γ₀ Γ h
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp h
    exact hasCt_relabel _ σV σH
  have hsum := sum_disGraphs_two_eq_classes (fun Γ => if hasCt (Γ := Γ) = true then F Γ else 0)
    fun Γ hΓ h => by
      rw [show F Γ = 0 from sum_regionTerm_two_eq_zero_of_not_class ren.ct T hΓ h i x Q μr ε, ite_self]
  rw [Finset.sum_filter]
  refine hsum.trans ?_
  have h1 : ∀ p : OrderTwoShape × Fin th.nf × Bool, ∑ Γ ∈ labellings (LiveClass.graph (.inl p)),
      (if hasCt (Γ := Γ) = true then F Γ else 0) = 0 := fun p =>
    Finset.sum_eq_zero fun Γ hΓ => by
      rw [hct hΓ, LiveClass.graph_shape, hasCt_shape]; simp
  have h2 : ∀ p : Fin th.nf × Fin 8, ∑ Γ ∈ labellings (LiveClass.graph (.inr (.inl p))),
      (if hasCt (Γ := Γ) = true then F Γ else 0) = ∑ Γ ∈ labellings (repAll p.1 p.2), F Γ := fun p =>
    Finset.sum_congr rfl fun Γ hΓ => by
      rw [hct hΓ, hasCt_repAll]; simp
  have h3 : ∀ p : Fin th.nf × Bool × Bool, ∑ Γ ∈ labellings (LiveClass.graph (.inr (.inr p))),
      (if hasCt (Γ := Γ) = true then F Γ else 0) = ∑ Γ ∈ labellings (ctStruck p.1 p.2.1 p.2.2), F Γ := fun p =>
    Finset.sum_congr rfl fun Γ hΓ => by
      have : hasCt (Γ := ctStruck p.1 p.2.1 p.2.2) = true :=
        List.any_eq_true.mpr ⟨(3 : Fin 4), List.mem_finRange _, rfl⟩
      rw [hct hΓ, this]; simp
  rw [liveClasses, Finset.sum_disjSum, Finset.sum_disjSum]
  simp only [h1, h2, h3, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_product, Fintype.sum_prod_type, Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  rfl

include hT in
/-- **[P4.h13.reg.f10] The region terms of all order-two DIS graphs with a counterterm** (Feynman gauge):
`2 δ₁ − δ₂` times the Born values of both flows. -/
theorem sum_regionTerm_ct (hξ : th.gaugeParam = 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0)
    (μr : ℝ) {ε : ℂ} (hε : ε ≠ 1) :
    ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => hasCt (Γ := Γ) = true), ∑ R : Region Γ,
        evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
      ∑ f, (2 * ren.ct (.ctCurrent f 1) ε - ren.ct (.ctQuark f 1) ε) *
        (bornValue T false f i x + bornValue T true f i x) := by
  rw [sum_regionTerm_ct_eq_classes]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_repAll_curIdx f (fun Γ => ∑ R : Region Γ, evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε)
    (sum_labellings_curG ren T hT f true false i x hQ μr hε) (sum_labellings_curG ren T hT f false false i x hQ μr hε)
    (sum_labellings_curG ren T hT f true true i x hQ μr hε) (sum_labellings_curG ren T hT f false true i x hQ μr hε)]
  simp only [sum_labellings_ctStruck ren T hT hξ f _ _ i x.2.1 x.2.2 hQ μr hε, Fintype.sum_bool]
  ring

include hT in
/-- **[P4.h13.reg.f11]** [P4.h13.reg.f10] near `ε = 0` for a valid scheme: the Ward identity `δ₁ = δ₂` leaves
`δ₂ · B f⁰(x)` for each flavour and flow. -/
theorem eventually_sum_regionTerm_ct (hξ : th.gaugeParam = 1) (hren : ren.Valid)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => hasCt (Γ := Γ) = true), ∑ R : Region Γ,
          evalD radialDimReg (regionTermExpr th ren.ct T Γ i x Q μr R) ε =
        ∑ f, ren.ct (.ctQuark f 1) ε * (bornValue T false f i x + bornValue T true f i x) := by
  have hct : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf, ren.ct (.ctCurrent f 1) ε = ren.ct (.ctQuark f 1) ε :=
    Filter.eventually_all.2 fun f => hren.ct_ward f
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1))
  filter_upwards [hct, h1] with ε hε h1
  rw [sum_regionTerm_ct ren T hT hξ i x hQ μr h1]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hε f]
  ring

end DISFact.RegionCt
