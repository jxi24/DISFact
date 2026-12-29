import DISFact.Assembly.UVCtCurrentPower

/-!
# [R.15a.3.p2.v135]–[R.15a.3.p2.v138] The `ctCurrent` graphs in [R.15a.3.p2], and V11 from the vertex side

The UV value [R.15a.d1] of every labelling of the four `ctCurrent` handbags is `δ₁(ε)` times the subtracted Born value
([R.15a.3.p2.v136]); [R.15a.3.p2.v138] is [R.15a.3.p2] at `k = 2` with the vertex side as a hypothesis.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology Asymptotics Set

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v135a]** Subtracted Born value of the quark (`a = true`) or antiquark handbag. -/
noncomputable def bornSub1 (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Bool) (f : Fin th.nf)
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) : ℂ :=
  match a with
  | true => evalD radialDimReg (disExpr th ct T (handbag f) i x Q μr) ε -
      evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (handbag f) i x Q μr)) ε
  | false => evalD radialDimReg (disExpr th ct T (antiHandbagB f) i x Q μr) ε -
      evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (antiHandbagB f) i x Q μr)) ε

/-- **[R.15a.3.p2.v135b]** The two flows add up to [R.15a.3.p2.v133a]. -/
theorem bornSub1_add (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) (ε : ℂ) :
    bornSub1 ct T true f i x Q μr ε + bornSub1 ct T false f i x Q μr ε = bornSub ct T f i x Q μr ε := by
  simp only [bornSub1, bornSub, bornSum, bornSumT]
  ring

/-- **[R.15a.3.p2.v135c]** Labelling invariance of the UV value of a `ctCurrent` handbag ([R.15a.3.p2l], [R.15a.3.p2i]). -/
theorem remainderUVValueD_ctCurrent_relabel (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) {Γ₀ : CutGraph th.nf}
    (h₀ : Γ₀ = ctCurrentLeft f ∨ Γ₀ = ctCurrentRight f ∨ Γ₀ = ctQuarkLeft f ∨ Γ₀ = ctQuarkRight f ∨
      Γ₀ = antiCtCurrentLeft f ∨ Γ₀ = antiCtCurrentRight f ∨ Γ₀ = antiCtQuarkLeft f ∨ Γ₀ = antiCtQuarkRight f)
    (hct : GE.hasCt (Γ := Γ₀) = true) {Γ : CutGraph th.nf} (hΓ : Γ ∈ labellings Γ₀) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
      evalD radialDimReg (disExpr th ren.ct T Γ₀ i x Q μr) ε - regionValueD ren.ct T Γ₀ i x Q μr ε := by
  classical
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  have hct' : GE.hasCt (Γ := Γ₀.relabel σV σH) = true := (hasCt_relabel (σV := σV) (σH := σH)).trans hct
  have h := evalD_disExpr_ctHandbag_relabel ren T f h₀ σV σH i x Q μr ε
  rw [remainderUVValueD_ct_eq ren.ct T hct', h.1, h.2]

/-- **[R.15a.3.p2.v136] UV value of every labelling of the four `ctCurrent` handbags**, for every `ε`:
`δ₁(ε)` times the subtracted Born value of the same fermion flow. -/
theorem remainderUVValueD_ctCurrent_eq (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    ((Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f)) →
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        ren.ct (.ctCurrent f 1) ε * bornSub1 ren.ct T true f i x Q μr ε) ∧
    ((Γ ∈ labellings (antiCtCurrentLeft f) ∨ Γ ∈ labellings (antiCtCurrentRight f)) →
      remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        ren.ct (.ctCurrent f 1) ε * bornSub1 ren.ct T false f i x Q μr ε) := by
  have hq := evalD_handbag_eq radialDimReg ren.ct T f i x Q μr ε
  have ha := evalD_antiHandbagB_eq radialDimReg ren.ct T f i x Q μr ε
  refine ⟨?_, ?_⟩ <;> rintro (hΓ | hΓ)
  · have h := evalD_ctCurrentLeft_eq radialDimReg ren.ct T f i x Q μr ε
    rw [remainderUVValueD_ctCurrent_relabel ren T f (Γ₀ := ctCurrentLeft f) (Or.inl rfl)
      (hasCt_repAll f 0) hΓ, regionValueD,
      sum_regionTerm_ctCurrentLeft, h.1, h.2, bornSub1, hq.1, hq.2]
    ring
  · have h := evalD_ctCurrentRight_eq radialDimReg ren.ct T f i x Q μr ε
    rw [remainderUVValueD_ctCurrent_relabel ren T f (Γ₀ := ctCurrentRight f) (Or.inr (Or.inl rfl))
      (hasCt_repAll f 1) hΓ, regionValueD,
      sum_regionTerm_ctCurrentRight, h.1, h.2, bornSub1, hq.1, hq.2]
    ring
  · have h := evalD_antiCtCurrentLeft_eq radialDimReg ren.ct T f i x Q μr ε
    rw [remainderUVValueD_ctCurrent_relabel ren T f (Γ₀ := antiCtCurrentLeft f) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (hasCt_repAll f 4) hΓ, regionValueD,
      sum_regionTerm_antiCtCurrentLeft, h.1, h.2, bornSub1, ha.1, ha.2]
    ring
  · have h := evalD_antiCtCurrentRight_eq radialDimReg ren.ct T f i x Q μr ε
    rw [remainderUVValueD_ctCurrent_relabel ren T f (Γ₀ := antiCtCurrentRight f) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (hasCt_repAll f 5) hΓ, regionValueD,
      sum_regionTerm_antiCtCurrentRight, h.1, h.2, bornSub1, ha.1, ha.2]
    ring

/-- **[R.15a.3.p2.v137a]** The two quark `ctCurrent` handbags have `3! 6!` labellings each. -/
theorem card_labellings_ctCurrent (f : Fin th.nf) :
    (labellings (ctCurrentLeft f)).card = Nat.factorial 3 * Nat.factorial 6 ∧
      (labellings (ctCurrentRight f)).card = Nat.factorial 3 * Nat.factorial 6 := by
  constructor
  · exact card_labellings_of_rigid_incidence (ctCurrentLeft f)
      (by change ∀ v w : Fin 3, _; intro v w; fin_cases v <;> fin_cases w <;> simp [ctCurrentLeft])
      (by change ∀ a b : Fin 6, _; intro a b; fin_cases a <;> fin_cases b <;> simp [ctCurrentLeft])
  · exact card_labellings_of_rigid_incidence (ctCurrentRight f)
      (by change ∀ v w : Fin 3, _; intro v w; fin_cases v <;> fin_cases w <;> simp [ctCurrentRight])
      (by change ∀ a b : Fin 6, _; intro a b; fin_cases a <;> fin_cases b <;> simp [ctCurrentRight])

/-- **[R.15a.3.p2.v137b]** A constant summand over a labelling class. -/
theorem sum_labellings_const {nf : ℕ} {Γ₀ : CutGraph nf} {N : ℕ} (hN : (labellings Γ₀).card = N)
    {F : CutGraph nf → ℂ} {c : ℂ} (h : ∀ Γ ∈ labellings Γ₀, F Γ = c) : ∑ Γ ∈ labellings Γ₀, F Γ = (N : ℂ) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, hN]

/-- **[R.15a.3.p2.v137d]** A sum over the four `ctCurrent` indices. -/
theorem sum_curIdx (G : Fin 8 → ℂ) : ∑ c ∈ curIdx, G c = G 0 + (G 1 + (G 4 + G 5)) := by
  rw [show curIdx = ({0, 1, 4, 5} : Finset (Fin 8)) from rfl, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **[R.15a.3.p2.v137e]** The algebra of [R.15a.3.p2.v137c]. -/
theorem ctCurrent_flavour_algebra {s0 s1 s4 s5 N z a b c : ℂ} (h0 : s0 = N * (z * a)) (h1 : s1 = N * (z * a))
    (h4 : s4 = N * (z * b)) (h5 : s5 = N * (z * b)) (hc : a + b = c) :
    s0 + (s1 + (s4 + s5)) = z * (2 * N * c) := by
  rw [h0, h1, h4, h5, ← hc]
  ring

/-- **[R.15a.3.p2.v137g]** The four `ctCurrent` indices of `repAll`, for any summand. -/
theorem sum_repAll_curIdx {nf : ℕ} (f : Fin nf) (F : CutGraph nf → ℂ) {s0 s1 s4 s5 : ℂ}
    (h0 : ∑ Γ ∈ labellings (ctCurrentLeft f), F Γ = s0) (h1 : ∑ Γ ∈ labellings (ctCurrentRight f), F Γ = s1)
    (h4 : ∑ Γ ∈ labellings (antiCtCurrentLeft f), F Γ = s4)
    (h5 : ∑ Γ ∈ labellings (antiCtCurrentRight f), F Γ = s5) :
    ∑ c ∈ curIdx, ∑ Γ ∈ labellings (repAll f c), F Γ = s0 + (s1 + (s4 + s5)) := by
  have e0 : repAll f 0 = ctCurrentLeft f := rfl
  have e1 : repAll f 1 = ctCurrentRight f := rfl
  have e4 : repAll f 4 = antiCtCurrentLeft f := rfl
  have e5 : repAll f 5 = antiCtCurrentRight f := rfl
  let S : CutGraph nf → ℂ := fun Γ₀ => ∑ Γ ∈ labellings Γ₀, F Γ
  exact (sum_curIdx fun c => S (repAll f c)).trans (congrArg₂ (· + ·) ((congrArg S e0).trans h0)
    (congrArg₂ (· + ·) ((congrArg S e1).trans h1) (congrArg₂ (· + ·) ((congrArg S e4).trans h4)
      ((congrArg S e5).trans h5))))

/-- **[R.15a.3.p2.v137f]** [R.15a.3.p2.v137c] with the number `N` of labellings kept as a variable. -/
theorem sum_ctCurrent_flavour_aux (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) {N : ℕ} (n0 : (labellings (ctCurrentLeft f)).card = N)
    (n1 : (labellings (ctCurrentRight f)).card = N) (n4 : (labellings (antiCtCurrentLeft f)).card = N)
    (n5 : (labellings (antiCtCurrentRight f)).card = N) :
    ∑ c ∈ curIdx, ∑ Γ ∈ labellings (repAll f c), remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
      ren.ct (.ctCurrent f 1) ε * (2 * (N : ℂ) * bornSub ren.ct T f i x Q μr ε) := by
  have h0 := sum_labellings_const n0
    fun Γ h => (remainderUVValueD_ctCurrent_eq ren T f i x Q μr ε).1 (Or.inl h)
  have h1 := sum_labellings_const n1
    fun Γ h => (remainderUVValueD_ctCurrent_eq ren T f i x Q μr ε).1 (Or.inr h)
  have h4 := sum_labellings_const n4
    fun Γ h => (remainderUVValueD_ctCurrent_eq ren T f i x Q μr ε).2 (Or.inl h)
  have h5 := sum_labellings_const n5
    fun Γ h => (remainderUVValueD_ctCurrent_eq ren T f i x Q μr ε).2 (Or.inr h)
  exact (sum_repAll_curIdx f (fun Γ => remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) h0 h1 h4 h5).trans
    (ctCurrent_flavour_algebra rfl rfl rfl rfl (bornSub1_add ren.ct T f i x Q μr ε))

/-- **[R.15a.3.p2.v137c]** The four `ctCurrent` classes of one flavour, for every `ε`. -/
theorem sum_ctCurrent_flavour (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) (ε : ℂ) :
    ∑ c ∈ curIdx, ∑ Γ ∈ labellings (repAll f c), remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
      ren.ct (.ctCurrent f 1) ε *
        (2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr ε) :=
  sum_ctCurrent_flavour_aux ren T f i x Q μr ε (card_labellings_ctCurrent f).1 (card_labellings_ctCurrent f).2
    (card_labellings_antiCt f).1 (card_labellings_antiCt f).2.1

/-- **[R.15a.3.p2.v137] The `ctCurrent` side near `ε = 0`**: `δ₂(ε)` ([H2.w]) times the subtracted Born values, summed
over the four labelling classes of each flavour (`3! 6!` labellings each). -/
theorem eventually_sum_ctCurrent_eq (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hfin : ren.FiniteFor T 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (Q μr : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ curIdx, ∑ Γ ∈ labellings (repAll p.1 p.2),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        SE.msbarDelta2 th.gaugeParam ε *
          ∑ f, 2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr ε := by
  have hct : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ f : Fin th.nf,
      ren.ct (.ctCurrent f 1) ε = SE.msbarDelta2 th.gaugeParam ε :=
    Filter.eventually_all.2 fun f => (ct_oneLoop_eq_msbarDelta2 ren hren hfin f).mono fun ε h => h.1
  filter_upwards [hct] with ε hε
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_ctCurrent_flavour, hε f]

/-- **[R.15a.3.p2.v138a] The vertex side of [R.15a.3.p2] at `k = 2`** (the input V11 needs from V9 and [v28]): for all large
`Q` the sum of the class is `P̃(ε)/ε · a` plus the `ctCurrent` classes, with the residue
`π a = C_F Σ_f 2 · 3! 6! · (Born − T₀ Born)|₀` (`ξ = 1`). -/
def VertexSide (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ) : Prop :=
  ∀ᶠ Q in atTop, ∃ a : ℂ,
    (Real.pi : ℂ) * a = FR.CF * ∑ f, 2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ren.ct T f i x Q μr 0 ∧
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter (fun Γ => ¬ StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε =
        CatEarsResidue.poleFactor ε / ε * a +
          ∑ p ∈ (Finset.univ : Finset (Fin th.nf)) ×ˢ curIdx, ∑ Γ ∈ labellings (repAll p.1 p.2),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε

/-- **[P5.S.h10] Pole plus counterterm of a class of graphs.** Let the UV values `S Q ε` of a class be the
pole `P̃(ε)/ε · a` plus `δ₂(ε) Σ_f M ·` the subtracted Born value, with `π a = C_F Σ_f M ·` that value at
`ε = 0`. Then the poles cancel, and `S Q` tends to `−C_F Σ_f M ·` the slope, which is power suppressed by
[R.15a.3.p2.v134]. The common part of [R.15a.3.p2.v138] and [R.15a.3.p3.s124]. -/
theorem tendsto_class_of_pole {ren : MSbarScheme th radialDimReg} {T : TargetSubgraph th.nf}
    (hT : T.CollinearScaling) (hW : GraphRemainderSuppressed ren T 0) (i : StructFn) (x : Ioo (0 : ℝ) 1)
    {μr : ℝ} (hμr : 0 < μr) (M : ℂ) {S : ℝ → ℂ → ℂ}
    (hS : ∀ᶠ Q in atTop, ∃ a : ℂ,
      (Real.pi : ℂ) * a = FR.CF * ∑ f, M * bornSub ren.ct T f i x Q μr 0 ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), S Q ε = CatEarsResidue.poleFactor ε / ε * a +
        SE.msbarDelta2 1 ε * ∑ f, M * bornSub ren.ct T f i x Q μr ε) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (S Q) (𝓝[≠] 0) (𝓝 (L Q)) := by
  refine ⟨fun Q => ∑ f, -FR.CF * M * bornSubSlope ren.ct T f i x Q μr,
    isBigO_sum_powerScale T.m_pos _ (fun f Q => -FR.CF * M * bornSubSlope ren.ct T f i x Q μr) fun f _ => ?_, ?_⟩
  · obtain ⟨p, hp, N, h⟩ := isBigO_bornSubSlope hT hW f i x hμr
    exact ⟨p, hp, N, h.const_mul_left _⟩
  filter_upwards [hS, eventually_gt_atTop 0] with Q ⟨a, ha, hs⟩ hQ
  have hd : HasDerivAt (fun ε => ∑ f, M * bornSub ren.ct T f i x Q μr ε)
      (∑ f, M * bornSubSlope ren.ct T f i x Q μr) 0 :=
    HasDerivAt.fun_sum fun f _ => (hasDerivAt_bornSub ren.ct T hT f i x.2.1 x.2.2 hQ.ne' μr).const_mul M
  have hlim := CatEarsResidue.tendsto_pair 1 a hd.differentiableAt (by rw [ha, Complex.ofReal_one, one_mul])
  rw [hd.deriv, Complex.ofReal_one, Finset.mul_sum] at hlim
  have hL : ∑ f, -(1 : ℂ) * FR.CF * (M * bornSubSlope ren.ct T f i x Q μr) =
      ∑ f, -FR.CF * M * bornSubSlope ren.ct T f i x Q μr := Finset.sum_congr rfl fun f _ => by ring
  rw [hL] at hlim
  exact hlim.congr' (hs.mono fun ε h => h.symm)

/-- **[R.15a.3.p2.v138] [R.15a.3.p2] at `k = 2` from the vertex side** [R.15a.3.p2.v138a]: the limit is
`−C_F Σ_f 2 · 3! 6! ·` the slope [R.15a.3.p2.v133b], and it is power suppressed ([R.15a.3.p2.v134]). -/
theorem tendsto_sum_vertexClass_of_vertexSide (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (hW : GraphRemainderSuppressed ren T 0) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) (hV : VertexSide ren T i x μr) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => Keep Γ)).filter
          (fun Γ => ¬ StruckClass Γ),
          remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) := by
  let M : ℂ := 2 * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ)
  refine tendsto_class_of_pole hT hW i x hμr M ?_
  filter_upwards [hV] with Q ⟨a, ha, hs⟩
  refine ⟨a, ha, ?_⟩
  filter_upwards [hs, eventually_sum_ctCurrent_eq ren hren T hfin i x Q μr] with ε h1 h2
  rw [h1, h2, hξ]

end DISFact.CtGraphs
