import DISFact.Assembly.UVStruckClass

/-!
# [R.15a.3.p3.s158]–[R.15a.3.p3.s169] The class sum of [R.15a.3.p3] at `k = 2` as a sum over labelling classes

The labellings of the four virtual cuts `seStruck` and of the four `ctQuark` graphs `ctStruck` of each flavour are pairwise
disjoint subsets of the struck class, and every other graph of the class has UV value `0`.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs DISFact.OrderTwo MeasureTheory Filter Topology Set Asymptotics

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p3.s158]** The representatives of the struck class: `ctStruck` for `c = true`, `seStruck` for `c = false`. -/
def strRep (f : Fin nf) (c left anti : Bool) : CutGraph nf :=
  if c then ctStruck f left anti else seStruck f left anti

/-- **[R.15a.3.p3.s159]** The vertex kind that tells the two families apart (its side is `left`). -/
def strKind (f : Fin nf) (c : Bool) : VertexKind nf := if c then .ctQuark f 1 else .qqg f

/-- **[R.15a.3.p3.s159a]** The field at the current of the left target leg, which gives the flow. -/
def strField (f : Fin nf) (anti : Bool) : FieldKind nf := if anti then .quark f else .antiquark f

/-- **[R.15a.3.p3.s160]** Each representative has its vertex [R.15a.3.p3.s159] on side `left` and its left target leg. -/
theorem strRep_has (f : Fin nf) (c left anti : Bool) :
    HasVtx (strRep f c left anti) (strKind f c) left ∧
      HasCtLeg (strRep f c left anti) (.current f) true (strField f anti) := by
  cases c <;> cases left <;> cases anti
  all_goals first
    | exact ⟨⟨(3 : Fin 5), rfl, rfl⟩, ⟨(3 : Fin 12), rfl, rfl, rfl, rfl⟩⟩
    | exact ⟨⟨(3 : Fin 4), rfl, rfl⟩, ⟨(3 : Fin 8), rfl, rfl, rfl, rfl⟩⟩

/-- **[R.15a.3.p3.s161]** The data of [R.15a.3.p3.s160] determine the representative. -/
theorem strRep_unique {f g : Fin nf} {c c' l l' a a' : Bool} (h1 : HasVtx (strRep f c l a) (strKind g c') l')
    (h2 : HasCtLeg (strRep f c l a) (.current g) true (strField g a')) : g = f ∧ c' = c ∧ l' = l ∧ a' = a := by
  have hv : g = f ∧ c' = c ∧ l' = l := by
    obtain ⟨v, hk, hs⟩ := h1
    cases c <;> cases l <;> cases a <;> cases c'
    all_goals
      first
        | (change Fin 5 at v; fin_cases v <;> simp_all [strRep, seStruck, strKind])
        | (change Fin 4 at v; fin_cases v <;> simp_all [strRep, ctStruck, strKind])
  obtain ⟨rfl, rfl, rfl⟩ := hv
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨e, hk, hs, ht, hf⟩ := h2
  cases c' <;> cases l' <;> cases a <;> cases a'
  all_goals
    first
      | rfl
      | (change Fin 12 at e; fin_cases e <;> simp_all [strRep, seStruck, strField, FieldKind.dual])
      | (change Fin 8 at e; fin_cases e <;> simp_all [strRep, ctStruck, strField, FieldKind.dual])

/-- **[R.15a.3.p3.s162]** Labelling classes of different representatives are disjoint. -/
theorem eq_of_mem_labellings_strRep {Γ : CutGraph nf} {f g : Fin nf} {c c' l l' a a' : Bool}
    (h : Γ ∈ labellings (strRep f c l a)) (h' : Γ ∈ labellings (strRep g c' l' a')) :
    g = f ∧ c' = c ∧ l' = l ∧ a' = a := by
  classical
  have key : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → ∀ k s, HasVtx Γ k s ↔ HasVtx Γ₀ k s := by
    intro Γ₀ hΓ k s
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact hasVtx_relabel _ _ _ k s
  obtain ⟨h1, h2⟩ := strRep_has g c' l' a'
  exact strRep_unique ((key h _ _).1 ((key h' _ _).2 h1))
    ((hasCtLeg_of_mem_labellings h _ _ _).1 ((hasCtLeg_of_mem_labellings h' _ _ _).2 h2))

/-- **[R.15a.3.p3.s163]** The cut-line `ctQuark` graphs [P4.h10.a.d11] are DIS graphs with `gPower = 2`. -/
theorem ctStruck_mem_disGraphs (f : Fin nf) (left anti : Bool) : ctStruck f left anti ∈ disGraphs nf 2 := by
  have h3 : ∀ v, (ctG f left anti).LegVertexOK v → v = (3 : Fin 4) := by
    intro v hv
    fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢
  refine (Set.Finite.mem_toFinset _).mpr ⟨{ ctStruck_isDISBase f left anti with no_target_leg := ?_ }, ?_⟩
  · refine CutGraph.noTargetLegCorrection_of_two_lines (Γ := ctG f left anti) fun v hv => ?_
    obtain rfl := h3 v hv
    refine ⟨(6 : Fin 8), (7 : Fin 8), by simp, rfl, rfl, ⟨by simp, fun h => ?_⟩, ⟨by simp, fun h => ?_⟩⟩
    · exact absurd (h3 _ h) (by simp)
    · exact absurd (h3 _ h) (by simp)
  · change ∑ v : Fin 4, _ = 2
    simp [Fin.sum_univ_four, ctStruck, VertexKind.gPower]

/-- **[R.15a.3.p3.s164]** The labellings of the representatives lie in the summation set of [R.15a.3.p3]. -/
theorem labellings_strRep_subset (f : Fin nf) (c left anti : Bool) :
    labellings (strRep f c left anti) ⊆
      ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => StruckClass Γ := by
  classical
  have h : strRep f c left anti ∈ disGraphs nf 2 ∧ Keep (strRep f c left anti) ∧
      StruckClass (strRep f c left anti) := by
    cases c
    · cases left <;> cases anti
      · exact ⟨selfEnergyCutRight_mem_disGraphs f, keep_of_region ⟨_, seG_isRegion_target f false true⟩,
          selfEnergyCutRight_struckClass f⟩
      · exact ⟨antiSelfEnergyCutRight_mem_disGraphs f, keep_of_region ⟨_, seG_isRegion_target f false false⟩,
          antiSelfEnergyCutRight_struckClass f⟩
      · exact ⟨selfEnergyCutLeft_mem_disGraphs f, keep_of_region ⟨_, seG_isRegion_target f true true⟩,
          selfEnergyCutLeft_struckClass f⟩
      · exact ⟨antiSelfEnergyCutLeft_mem_disGraphs f, keep_of_region ⟨_, seG_isRegion_target f true false⟩,
          antiSelfEnergyCutLeft_struckClass f⟩
    · have hD := ctStruck_mem_disGraphs f left anti
      have hK : Keep (ctStruck f left anti) := keep_of_region ⟨_, isRegion_ctStruck f left anti⟩
      refine ⟨hD, hK, ctQuark_struckClass ((Set.Finite.mem_toFinset _).mp hD).1 hK (3 : Fin 4) f rfl ?_⟩
      intro w hw
      change Fin 4 at w
      fin_cases w <;> first | rfl | exact absurd rfl hw
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  obtain ⟨hD, hP⟩ := (Set.Finite.mem_toFinset _).mp h.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr ⟨hD.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact hP⟩,
      (keep_relabel _ _ _).2 h.2.1⟩, (struckClass_relabel _ _ _).2 h.2.2⟩

/-- **[R.15a.3.p3.s165]** A graph of the struck class at `k = 2` outside the labelling classes [R.15a.3.p3.s158] (e.g. the
real cut of the struck-line self-energy) has UV value `0`, for every `ξ` and `ε`. -/
theorem remainderUVValueD_eq_zero_of_not_strRep (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ))
    (hnot : ∀ f c left anti, Γ ∉ labellings (strRep f c left anti)) (i : StructFn) (x Q μr : ℝ) :
    remainderUVValueD radialDimReg th ct T Γ i x Q μr = 0 := by
  obtain ⟨h, hs⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hD, hk⟩ := Finset.mem_filter.mp h
  cases hc : hasCt (Γ := Γ) with
  | true =>
    obtain ⟨f, left, anti, hm⟩ := struckClass_ct hD hk hs hc
    exact absurd hm (hnot f true left anti)
  | false =>
    refine remainderUVValueD_eq_zero_of_uvSubsOf_nil radialDimReg ct T i x Q μr hc fun R _ => ?_
    by_contra hR
    obtain ⟨f, left, anti, hm⟩ := struckClass_entry hD hk hs hc R hR
    exact hnot f false left anti hm

/-- **[R.15a.3.p3.s166] The class sum of [R.15a.3.p3] at `k = 2`**, for every `ξ` and `ε`: the labellings of the four virtual
cuts of the struck-line self-energy plus those of the four cut-line `ctQuark` graphs, summed over the flavour. -/
theorem sum_struckClass_eq (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => StruckClass Γ),
        remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
      ∑ f, ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (seStruck f left anti),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε +
        ∑ f, ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (ctStruck f left anti),
          remainderUVValueD radialDimReg th ct T Γ i x Q μr ε := by
  rw [sum_eq_sum_sum_of_disjoint_of_zero _
    (fun p : Bool × Fin th.nf × Bool × Bool => labellings (strRep p.2.1 p.1 p.2.2.1 p.2.2.2)) _ ?_
    (fun p => labellings_strRep_subset _ _ _ _) ?_]
  · simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_bool, add_comm]
    rfl
  · rintro ⟨c, f, l, a⟩ ⟨c', f', l', a'⟩ Γ h h'
    obtain ⟨e1, e2, e3, e4⟩ := eq_of_mem_labellings_strRep h' h
    dsimp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
  · intro Γ hΓ hnot
    exact congrFun (remainderUVValueD_eq_zero_of_not_strRep ct T hΓ
      (fun f c left anti => hnot (c, f, left, anti)) i x Q μr) ε

/-- **[R.15a.3.p3.s167] The struck side [R.15a.3.p3.s123] from the four virtual cuts**: it is enough that their labelling
classes sum to `P̃(ε)/ε · a` near `ε = 0`, with `π a = −C_F Σ_f 3! 6! ·` the subtracted Born value. -/
theorem struckSide_of_virtual (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (h : ∀ᶠ Q in atTop, ∃ a : ℂ,
      (Real.pi : ℂ) * a = -FR.CF * ∑ f, ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr 0 ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
        ∑ f, ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (seStruck f left anti),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε = CatEarsResidue.poleFactor ε / ε * a) :
    StruckSide ren T i x μr := by
  filter_upwards [h] with Q ⟨a, ha, hs⟩
  refine ⟨a, ha, ?_⟩
  filter_upwards [hs] with ε hε
  rw [sum_struckClass_eq, hε]

/-- **[R.15a.3.p3.s168] [R.15a.3.p3] at `k = 2` for every `ξ`**, from the struck side [R.15a.3.p3.s123] at `ξ = 1`. -/
theorem tendsto_sum_struckClass_two (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hLR : LeadingRegions.InclusiveDIS ren T) (hPC : ApproximatorBounds ren T hLR) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) (hV : th.gaugeParam = 1 → StruckSide ren T i x μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
          (fun Γ => StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  by_cases hξ : th.gaugeParam = 1
  · exact tendsto_sum_struckClass_of_struckSide hξ ren hren T hT hfin hLR hPC i x hμr (hV hξ)
  · exact tendsto_sum_struckClass_of_gauge hξ ren.ct T i x μr

end DISFact.CtStruck
