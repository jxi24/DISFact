import DISFact.Assembly.UVStruckLabelGraph
import DISFact.Assembly.UVCatEarsN1Regroup

/-!
# [R.15a.3.p3.s136]–[R.15a.3.p3.s140] The four virtual cuts of the struck line, summed over the labellings (B95)

The pole part [R.15a.3.p3.s139], and `StruckSide` [R.15a.3.p3.s123] at `ξ = 1`.
-/

namespace DISFact

open CtGraphs GE MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s136]** One more sweep of the `q` search [GE.7], along a line or none. -/
theorem seenQ_succ {nf : ℕ} (Γ : CutGraph nf) {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)} {n : ℕ} :
    (∀ v, SeenQ Γ σV σH n v → SeenQ Γ σV σH (n + 1) v) ∧ ∀ (h : Fin Γ.g.nH) (v w : Fin Γ.g.nV), Γ.g.vtx h = v →
      Γ.g.vtx (Γ.g.pair h) = w → v ∉ Γ.regionUnion → w ∉ Γ.regionUnion → SeenQ Γ σV σH n w → SeenQ Γ σV σH (n + 1) v :=
  ⟨fun _ h => Canon.bfsFrom_succ h, by rintro h _ _ rfl rfl h1 h2 h3; exact SeenQ.step h h1 h2 h3⟩

/-- **[R.15a.3.p3.s136]** The `q` search [GE.7] sees both photon vertices in every labelling. -/
theorem seG_seenQ {nf : ℕ} (f : Fin nf) (left a : Bool) (σV : Equiv.Perm (Fin (seG f left a).g.nV))
    (σH : Equiv.Perm (Fin (seG f left a).g.nH)) (v : Fin (seG f left a).g.nV) (hv : qSource (seG f left a) v ≠ 0) :
    SeenQ (seG f left a) σV σH 5 v := by
  have hn : ∀ v : Fin 5, v ≠ 0 → v ∉ (seG f left a).regionUnion := fun v hv h => by
    obtain ⟨R, hR⟩ := (CutGraph.mem_regionUnion (Γ := seG f left a) v).1 h
    rw [seG_region] at hR
    exact hv (Finset.mem_singleton.1 hR)
  have up : ∀ n (w : Fin 5), SeenQ (seG f left a) σV σH n w → SeenQ (seG f left a) σV σH (n + 1) w :=
    fun n => (seenQ_succ (seG f left a)).1
  have st : ∀ n (h : Fin 12) (v w : Fin 5), (seG f left a).g.vtx h = v → (seG f left a).g.vtx ((seG f left a).g.pair h) = w →
      v ≠ 0 → w ≠ 0 → SeenQ (seG f left a) σV σH n w → SeenQ (seG f left a) σV σH (n + 1) v :=
    fun n h v w e1 e2 h1 h2 => (seenQ_succ (seG f left a)).2 h v w e1 e2 (hn v h1) (hn w h2)
  have key : SeenQ (seG f left a) σV σH 5 (1 : Fin 5) ∧ SeenQ (seG f left a) σV σH 5 (2 : Fin 5) := by
    obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := seG f left a) (σV := σV) (σH := σH) (u := (1 : Fin 5)) rfl
    have h0 : SeenQ (seG f left a) σV σH 0 w := h0
    have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
      fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
    rcases hw' with rfl | rfl
    · have h2 := st 2 11 2 4 rfl rfl (by decide) (by decide)
        (st 1 8 4 3 rfl rfl (by decide) (by decide) (st 0 5 3 1 rfl rfl (by decide) (by decide) h0))
      exact ⟨up _ _ (up _ _ (up _ _ (up _ _ (up _ _ h0)))), up _ _ (up _ _ h2)⟩
    · have h1 := st 2 2 1 3 rfl rfl (by decide) (by decide)
        (st 1 4 3 4 rfl rfl (by decide) (by decide) (st 0 7 4 2 rfl rfl (by decide) (by decide) h0))
      exact ⟨up _ _ (up _ _ h1), up _ _ (up _ _ (up _ _ (up _ _ (up _ _ h0))))⟩
  have h5 : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
  rcases h5 v with rfl | rfl | rfl | rfl | rfl
  exacts [absurd rfl hv, key.1, key.2, absurd rfl hv, absurd rfl hv]

/-- **[R.15a.3.p3.s137]** The four graphs satisfy [R.15a.3.p3.s131]. -/
theorem seG_lab {nf : ℕ} (f : Fin nf) (left a : Bool) :
    StruckLab (seG f left a) f (0 : Fin 5) (cond a 3 4 : Fin 5) (cond a 4 3 : Fin 5) (cond a 1 2 : Fin 5) (cond a 2 1 : Fin 5)
      (cond a 2 11 : Fin 12) (cond a 4 8 : Fin 12) (cond a 7 5 : Fin 12) (cond a 6 9 : Fin 12) (cond a 0 1 : Fin 12)
      (cond a 10 3 : Fin 12) (cond left (cond a 7 11) (cond a 2 5) : Fin 12) (cond left (cond a 2 5) (cond a 7 11) : Fin 12)
      (6 : Fin 12) (cond left 7 2 : Fin 12) (0 : Fin 12) (1 : Fin 12)
      (cond a [0, 2, 4, 7, 10] [1, 11, 8, 5, 3] : List (Fin 12)) where
  dis := by
    have h : seG f left a ∈ disGraphs nf 2 := by
      cases left <;> cases a
      exacts [antiSelfEnergyCutRight_mem_disGraphs f, selfEnergyCutRight_mem_disGraphs f, antiSelfEnergyCutLeft_mem_disGraphs f,
        selfEnergyCutLeft_mem_disGraphs f]
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  nV := Nat.succ_pos 4
  src := (Fin.sum_univ_five _).trans (by cases left <;> simp [qSource, VertexKind.photonFlavor])
  seen := seG_seenQ f left a
  gP := by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]
  noCt := by simp (config := {decide := true}) [hasCt, List.finRange_succ, VertexKind.ctOrder]
  ons := by
    cases left <;> cases a
    exacts [onShellInsertion_antiSelfEnergyCutRight f, onShellInsertion_selfEnergyCutRight f,
      onShellInsertion_antiSelfEnergyCutLeft f, onShellInsertion_selfEnergyCutLeft f]
  S := by
    cases left <;> cases a
    exacts [antiSelfEnergyCutRight_struckGraph f, selfEnergyCutRight_struckGraph f, antiSelfEnergyCutLeft_struckGraph f,
      selfEnergyCutLeft_struckGraph f]
  zw := by cases left <;> cases a <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  cz := by cases left <;> cases a <;> rfl
  cw := by cases left <;> cases a <;> rfl
  cb := by cases left <;> cases a <;> rfl
  chain := seG_chain f left a
  reps := by
    cases left <;> cases a <;> simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]
  reg := by
    cases left <;> cases a
    exacts [struckAntiRight_isRegion_target f, struckRight_isRegion_target f, struckAntiLeft_isRegion_target f,
      struckLeft_isRegion_target f]
  uniq := seG_region f left a
  aL := by
    ext h
    fin_cases h <;> simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> cases left <;> cases a <;> simp [CutGraph.isQuarkLike, FieldKind.dual]
  aR := by
    ext h
    fin_cases h <;> simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> cases left <;> cases a <;> simp [CutGraph.isQuarkLike, FieldKind.dual]
  hard := by simp [hardAttach]
  onT := by cases a <;> rfl

/-- **[R.15a.3.p3.s138] The UV value of every labelling of the four virtual cuts** near `ε = 0`, `ξ = 1`: minus one half of the
vertex residue [R.15a.3.p2.v184] of the flow. -/
theorem seG_labellings_value (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (left a : Bool) (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) :
    ∀ Γ ∈ labellings (seG f left a), ∀ᶠ ε in 𝓝[≠] (0 : ℂ), remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T a f i x Q μr) := by
  refine (seG_lab f left a).labellings ct T i x Q μr fun σV σH R' hR => ?_
  cases left <;> cases a
  · obtain ⟨o, u, B, hq, hu⟩ := struckAntiRight_routing_facts f hR
    exact ⟨o, u, B, hu ▸ struckAntiRight_value hξ ct T f i x Q hμ B hq .selfEnergy⟩
  · obtain ⟨o, u, B, hq, hu⟩ := struckRight_routing_facts f hR
    exact ⟨o, u, B, hu ▸ struckRight_value hξ ct T f i x Q hμ B hq .selfEnergy⟩
  · obtain ⟨o, u, B, hq, hu⟩ := struckAntiLeft_routing_facts f hR
    exact ⟨o, u, B, hu ▸ struckAntiLeft_value hξ ct T f i x Q hμ B hq .selfEnergy⟩
  · obtain ⟨o, u, B, hq, hu⟩ := struckLeft_routing_facts f hR
    exact ⟨o, u, B, hu ▸ struckLeft_value hξ ct T f i x Q hμ B hq .selfEnergy⟩

/-- **[R.15a.3.p3.s138]** Each of the four graphs has `5! · 12!` labellings. -/
theorem card_labellings_seG {nf : ℕ} (f : Fin nf) (left a : Bool) :
    (labellings (seG f left a)).card = Nat.factorial 5 * Nat.factorial 12 := by
  refine card_labellings_of_rigid_legs (seG f left a) (fun v => ?_) fun b c => ?_
  · refine ⟨(![0, 2, 11, 5, 7] : Fin 5 → Fin 12) v, by fin_cases v <;> rfl, fun h => ?_⟩
    cases a <;> fin_cases v <;> fin_cases h <;> simp [FieldKind.dual]
  · cases a <;> fin_cases b <;> fin_cases c <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.s139] The four virtual cuts of the struck line, summed over flavours and labellings**, `ξ = 1`, every `Q`:
near `ε = 0` the sum is `P̃(ε)/ε · a` with `π a = −C_F Σ_f 3! 6! ·` the subtracted Born value at `ε = 0`. -/
theorem sum_seStruck (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) :
    ∃ a : ℂ, (Real.pi : ℂ) * a =
        -FR.CF * ∑ f, ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) * bornSub ct T f i x Q μr 0 ∧
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∑ f, ∑ left : Bool, ∑ anti : Bool, ∑ Γ ∈ labellings (CtStruck.seStruck f left anti),
        remainderUVValueD radialDimReg th ct T Γ i x Q μr ε = CatEarsResidue.poleFactor ε / ε * a := by
  obtain ⟨N, hNe⟩ : ∃ N : ℂ, N = ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) := ⟨_, rfl⟩
  have hN : N ≠ 0 := hNe ▸ Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  refine ⟨∑ f, -(N * (vtxResidue ct T true f i x Q μr + vtxResidue ct T false f i x Q μr)), ?_, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← bornSub1_add ct T f i x Q μr 0]
    simp only [vtxResidue, ← hNe]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  · have hv : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ p : Fin th.nf × Bool × Bool, ∀ Γ ∈ labellings (seG p.1 p.2.1 p.2.2),
        remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
          CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T p.2.2 p.1 i x Q μr) :=
      Filter.eventually_all.2 fun p => (Filter.eventually_all_finset _).2
        (seG_labellings_value hξ ct T p.1 p.2.1 p.2.2 i x Q hμ)
    filter_upwards [hv] with ε hε
    have k : ∀ f left anti, ∑ Γ ∈ labellings (CtStruck.seStruck f left anti),
        remainderUVValueD radialDimReg th ct T Γ i x Q μr ε =
          N * (CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T (!anti) f i x Q μr)) := fun f left anti => by
      rw [seStruck_eq]
      rw [Finset.sum_congr rfl (hε (f, left, !anti)), Finset.sum_const, nsmul_eq_mul, card_labellings_seG, ← hNe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [k, Fintype.sum_bool, Bool.not_true, Bool.not_false]
    ring

/-- **[R.15a.3.p3.s140] The struck side [R.15a.3.p3.s123] at `ξ = 1`.** -/
theorem struckSide (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf) (i : StructFn)
    (x : Set.Ioo (0 : ℝ) 1) {μr : ℝ} (hμ : 0 < μr) : CtStruck.StruckSide ren T i x μr :=
  CtStruck.struckSide_of_virtual ren T i x μr (Eventually.of_forall fun Q => sum_seStruck hξ ren.ct T i x Q hμ)

end DISFact
