import DISFact.Assembly.UVVertexSide

/-!
# [R.15a.3.p2.v182]–[R.15a.3.p2.v187] The Right graphs, the class sum and `VertexSide` (B62 V11)

[R.15a.3.p2.v185]: the input [R.15a.3.p2.v178] on the four vertex graphs, with the residue [R.15a.3.p2.v184], gives
`VertexSide` [R.15a.3.p2.v138a]. [R.15a.3.p2.v187]: on `vertexLeft` only the tree value [R.15a.3.p2.v186] is left.
-/

namespace DISFact.CtGraphs

open DISFact.GE DISFact.CatEarsResidue MeasureTheory Filter Topology Set

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v182] `{0}` (the target alone) is a region of `vertexRight`** ([RG.5], as [R.15a.3.p3.h5zz57]). -/
theorem vertexRight_isRegion_target {nf : ℕ} (f : Fin nf) :
    (vertexRight f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (vertexRight f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexRight f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (vertexRight f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (vertexRight f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩) ⟨by simp, by simp, 7, rfl, rfl⟩
      · exact .tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩) ⟨by simp, by simp, 9, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[R.15a.3.p2.v182]** The region `{0}` of `vertexRightQ a f`. -/
def vertexRightQR₀ {nf : ℕ} (a : Bool) (f : Fin nf) : Region (vertexRightQ a f) :=
  ⟨{0}, by
    cases a
    · exact vertexRight_isRegion_target f
    · exact (CutGraph.isRegion_dual_fields (vertexRight f) _).2 (vertexRight_isRegion_target f)⟩

/-- **[R.15a.3.p2.v182]** The region `{0, 3}` of `vertexRightQ a f`. -/
def vertexRightQR₁ {nf : ℕ} (a : Bool) (f : Fin nf) : Region (vertexRightQ a f) :=
  ⟨{0, 3}, vertexRightQ_isRegion_pair a f⟩

/-- **[R.15a.3.p2.v182]** The regions of `vertexRightQ a f` are `{0, 3} < {0}` (as [R.15a.3.p3.h5zz58]). -/
theorem vertexRightQ_regions {nf : ℕ} (a : Bool) (f : Fin nf) :
    vertexRightQR₁ a f < vertexRightQR₀ a f ∧
      ∀ R : Region (vertexRightQ a f), R = vertexRightQR₀ a f ∨ R = vertexRightQR₁ a f := by
  have hle : vertexRightQR₁ a f ≤ vertexRightQR₀ a f :=
    (Region.le_iff _ _).2 (by decide : ({0} : Finset (Fin 5)) ⊆ {0, 3})
  refine ⟨lt_of_le_of_ne hle fun h => ?_, fun R => ?_⟩
  · have h' : ({0, 3} : Finset (Fin 5)) = {0} := congrArg Region.A h
    exact absurd h' (by decide)
  · have hsub : R.A ⊆ ({0, 3} : Finset (Fin 5)) := fun v hv =>
      GE.vertexRightQ_regionUnion_subset a f ((CutGraph.mem_regionUnion v).2 ⟨R, hv⟩)
    have h0 : (0 : Fin 5) ∈ R.A := R.2.target_mem 0 rfl
    have key : ∀ S : Finset (Fin 5), S ⊆ {0, 3} → 0 ∈ S → S = {0} ∨ S = {0, 3} := by decide +kernel
    rcases key R.A hsub h0 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- **[R.15a.3.p2.v183] [R.15a.3.p2.v179] on the Right graphs.** -/
theorem vertexRightQ_labellings_value (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {w : ℂ}
    (h : GraphInput (Γ := vertexRightQ a f) ct T i x Q μr {0} {0, 3} (.quark 0 1) (.quark 0 3) w) :
    ∀ Γ' ∈ labellings (vertexRightQ a f), ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ' i x Q μr ε = poleFactor ε / ε * w :=
  GraphInput.labellings (R₀ := vertexRightQR₀ a f) (R₁ := vertexRightQR₁ a f) ct T (vertexRightQ_isDIS a f).1
    (Nat.succ_pos 4) (vertexQ_qSource a f).2 (vertexRightQ_regions a f).1 (vertexRightQ_regions a f).2
    (fun t => (vertexRightQ_approxTerm a f t).1) (fun t => (vertexRightQ_approxTerm a f t).2) (vertexQ_gPower a f).2
    (by cases a <;> simp [hasCt, List.finRange_succ, VertexKind.ctOrder]) (vertexRightQ_onShellInsertion_any a f)
    i x Q hμ (vertexRightQ_remainderUVValueDAt_unrelabel radialDimReg th ct T a f · · i x Q μr ·) h

/-- **[R.15a.3.p2.v184] The residue of one vertex graph:** `π⁻¹ C_F · 3!6!/(5!12!) · (Born − T₀ Born)|₀` of its own flow
(`q = true`: quark), as [R.15a.3.E.h2n14d]. -/
noncomputable def vtxResidue (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (q : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * (FR.CF * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) /
    ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)) * bornSub1 ct T q f i x Q μr 0

/-- **[R.15a.3.p2.v185] The input on the vertex graph `repVtx f c`**: [R.15a.3.p2.v178] with its regions, pair
projections and the residue [R.15a.3.p2.v184]. -/
def VertexInput (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ) (f : Fin th.nf) :
    Fin 4 → Prop
  | 0 => GraphInput (Γ := vertexLeftQ false f) ct T i x Q μr {0} {0, 3} (.quark 0 1) (.quark 2 1)
      (vtxResidue ct T true f i x Q μr)
  | 1 => GraphInput (Γ := vertexLeftQ true f) ct T i x Q μr {0} {0, 3} (.quark 0 1) (.quark 2 1)
      (vtxResidue ct T false f i x Q μr)
  | 2 => GraphInput (Γ := vertexRightQ false f) ct T i x Q μr {0} {0, 3} (.quark 0 1) (.quark 0 3)
      (vtxResidue ct T true f i x Q μr)
  | 3 => GraphInput (Γ := vertexRightQ true f) ct T i x Q μr {0} {0, 3} (.quark 0 1) (.quark 0 3)
      (vtxResidue ct T false f i x Q μr)

/-- **[R.15a.3.p2.v185a]** The flow of `repVtx f c`: quark for `c = 0, 2`. -/
def vtxFlow : Fin 4 → Bool
  | 0 | 2 => true
  | 1 | 3 => false

/-- **[R.15a.3.p2.v185b]** The UV value of every labelling of `repVtx f c`. -/
theorem VertexInput.value {ct : CounterTerms th.nf} {T : TargetSubgraph th.nf} {i : StructFn} {x Q μr : ℝ}
    (hμ : 0 < μr) {f : Fin th.nf} {c : Fin 4} (h : VertexInput ct T i x Q μr f c) :
    ∀ Γ ∈ labellings (repVtx f c), ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
        poleFactor ε / ε * vtxResidue ct T (vtxFlow c) f i x Q μr := by
  match c, h with
  | 0, h => exact vertexLeftQ_labellings_value ct T false f i x Q hμ h
  | 1, h => exact vertexLeftQ_labellings_value ct T true f i x Q hμ h
  | 2, h => exact vertexRightQ_labellings_value ct T false f i x Q hμ h
  | 3, h => exact vertexRightQ_labellings_value ct T true f i x Q hμ h

/-- **[R.15a.3.p2.v185c]** The number of labellings of `repVtx f c`. -/
theorem card_repVtx {nf : ℕ} (f : Fin nf) (c : Fin 4) :
    (labellings (repVtx f c)).card = Nat.factorial 5 * Nat.factorial 12 := by
  rw [card_labellings_repVtx]
  match c with
  | 0 | 1 | 2 | 3 => rfl

/-- **[R.15a.3.p2.v185d]** The constants: four classes of `N` graphs, each with weight `M/N`. -/
theorem vertex_const {N M CF b1 b2 b : ℂ} (hN : N ≠ 0) (hb : b1 + b2 = b) :
    (Real.pi : ℂ) * (N * ((Real.pi : ℂ)⁻¹ * (CF * M / N) * b1) + N * ((Real.pi : ℂ)⁻¹ * (CF * M / N) * b2) +
      N * ((Real.pi : ℂ)⁻¹ * (CF * M / N) * b1) + N * ((Real.pi : ℂ)⁻¹ * (CF * M / N) * b2)) = CF * (2 * M * b) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  subst hb
  field_simp
  ring

/-- **[R.15a.3.p2.v185e]** The classes of [R.15a.3.p2.v17] in the numbering of [R.15a.3.p2.v28]. -/
theorem not_vertexClass_of_reps {nf : ℕ} (Γ : CutGraph nf) (f : Fin nf) (h1 : ∀ c, Γ ∉ labellings (repVtx f c))
    (h2 : ∀ c ∈ curIdx, Γ ∉ labellings (repAll f c)) :
    ¬ ((Γ ∈ labellings (vertexLeft f) ∨ Γ ∈ labellings (antiVertexLeft f) ∨ Γ ∈ labellings (vertexRight f) ∨
        Γ ∈ labellings (antiVertexRight f)) ∨
      (Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f) ∨ Γ ∈ labellings (antiCtCurrentLeft f) ∨
        Γ ∈ labellings (antiCtCurrentRight f))) := by
  have key : ∀ {Γ₀ Γ₁ : CutGraph nf}, Γ₀ = Γ₁ → Γ ∉ labellings Γ₀ → Γ ∉ labellings Γ₁ := fun e h => e ▸ h
  have v0 := key (show repVtx f 0 = vertexLeft f from rfl) (h1 0)
  have v1 := key (show repVtx f 1 = antiVertexLeft f from rfl) (h1 1)
  have v2 := key (show repVtx f 2 = vertexRight f from rfl) (h1 2)
  have v3 := key (show repVtx f 3 = antiVertexRight f from rfl) (h1 3)
  have c0 := key (show repAll f 0 = ctCurrentLeft f from rfl) (h2 0 (by decide))
  have c1 := key (show repAll f 1 = ctCurrentRight f from rfl) (h2 1 (by decide))
  have c4 := key (show repAll f 4 = antiCtCurrentLeft f from rfl) (h2 4 (by decide))
  have c5 := key (show repAll f 5 = antiCtCurrentRight f from rfl) (h2 5 (by decide))
  exact not_or.2 ⟨not_or.2 ⟨v0, not_or.2 ⟨v1, not_or.2 ⟨v2, v3⟩⟩⟩, not_or.2 ⟨c0, not_or.2 ⟨c1, not_or.2 ⟨c4, c5⟩⟩⟩⟩

/-- **[R.15a.3.p2.v185] V11: `VertexSide` [R.15a.3.p2.v138a] from the input on the four vertex graphs.** -/
theorem vertexSide_of_input (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμ : 0 < μr)
    (h : ∀ᶠ Q in atTop, ∀ f c, VertexInput ren.ct T i x Q μr f c) : VertexSide ren T i x μr := by
  filter_upwards [h] with Q hQ
  let N : ℂ := ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)
  refine ⟨∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ (Finset.univ : Finset (Fin 4)),
    N * vtxResidue ren.ct T (vtxFlow p.2) p.1 i x Q μr, ?_, ?_⟩
  · have hN : N ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.sum_univ_four]
    have hb := bornSub1_add ren.ct T f i x Q μr 0
    simp only [vtxResidue, vtxFlow]
    generalize bornSub1 ren.ct T true f i x Q μr 0 = b1 at hb ⊢
    generalize bornSub1 ren.ct T false f i x Q μr 0 = b2 at hb ⊢
    generalize bornSub ren.ct T f i x Q μr 0 = b0 at hb ⊢
    change (Real.pi : ℂ) * (N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b1) + N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b2) +
      N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b1) + N * ((Real.pi : ℂ)⁻¹ * (FR.CF * _ / N) * b2)) = _
    clear_value N
    exact vertex_const hN hb
  · have hv : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Fin 4, ∀ Γ ∈ labellings (repVtx p.1 p.2),
        remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
          poleFactor ε / ε * vtxResidue ren.ct T (vtxFlow p.2) p.1 i x Q μr :=
      Filter.eventually_all.2 fun p => (Filter.eventually_all_finset _).2 fun Γ hΓ => (hQ p.1 p.2).value hμ Γ hΓ
    filter_upwards [hv] with ε hε
    rw [sum_keep_eq_sum_vertexClass (fun Γ => remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε)]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl (hε p), Finset.sum_const, nsmul_eq_mul, card_repVtx]
      ring
    · intro Γ hΓ h1 h2
      obtain ⟨hD, hns⟩ := Finset.mem_filter.mp hΓ
      obtain ⟨hD, hk⟩ := Finset.mem_filter.mp hD
      exact congrFun (remainderUVValueD_eq_zero_of_not_vertexClass ren.ct T hD hk hns
        (fun hex => hex.elim fun f hf => not_vertexClass_of_reps Γ f (h1 f) (h2 f) hf) i x Q μr) ε

/-- **[R.15a.3.p2.v186] The tree value on `vertexLeft`** (V11, step 4; a hypothesis of [R.15a.3.p2.v187], not proved):
`c (∫B − ∫T₀B)` of [R.15a.3.p2.v113j] is the residue [R.15a.3.p2.v184], for every routing with the shell centre `κ = 1`
and `q` off the target and vertex `3`. -/
def VertexLeftTreeValue (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (f : Fin th.nf) : Prop :=
  ∀ (R : MomentumRouting (vertexLeft f)) (o u : Fin (vertexLeft f).g.loops),
    Centre (vertexLeftQFrame false f) R 1 o u →
    (R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ R.qCoeff 5 = R.qCoeff 7 ∧ R.qCoeff 7 = 1) →
    let b : Term (vertexLeft f) := { Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R }
    vertexLeftC f b * ((∫ z : {k // k ≠ u} → LF.Momentum, vertexLeftTree f b o u (withHard u z 0 0)) -
      ∫ z : {k // k ≠ u} → LF.Momentum, vertexLeftTreeHard f (vertexLeftT0 f b) o u (withHard u z 0 0)) =
        vtxResidue ct T true f i x Q μr

/-- **[R.15a.3.p2.v187] The input on `vertexLeft`** in every labelling, from [R.15a.3.p2.v176] and the tree value. -/
theorem vertexInput_vertexLeft (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ)
    (ht : VertexLeftTreeValue ct T i x Q μr f) : VertexInput ct T i x Q μr f 0 := by
  rintro R ⟨σV, σH, R', hR', rfl⟩
  have hI := vertexLeftQ_isDIS false f
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource false f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexLeftQ_seenQ false f σV σH) hR'
  obtain ⟨⟨o, u, hC⟩, hq⟩ := vertexLeft_routing_facts f hcan
  exact ⟨u, _, _, _, vertexLeftQ_uvSubsOf false f hC, vertexLeft_loopInput hξ ct T f i hx0 hx1 hQ μr hC hq rfl,
    ht _ o u hC hq⟩

end DISFact.CtGraphs
