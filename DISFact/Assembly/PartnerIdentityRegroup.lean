import DISFact.Assembly.CtGraphs

/-!
# Regrouping the counterterm graphs by labelling class ([R.15a.3.p2f], B54)

The sum over the DIS cut graphs with a counterterm vertex and `gPower = 2` regroups into the
labelling classes [R.15a.3.c9] of the four counterterm handbags [R.15a.3.c1]–[R.15a.3.c4] per
flavor, once every other graph contributes `0` and each class is constant. Ingredients: relabelling
preserves DIS membership, the classes lie in the summation set, and they are pairwise disjoint
(each is detected by the kind and side of its counterterm vertex).
-/

namespace DISFact

open Classical

variable {nf : ℕ}

namespace CutGraph

/-- **[R.15a.3.p2f.h1]** Relabelling preserves well-formedness. -/
theorem wellFormed_relabel {Γ : CutGraph nf} (H : Γ.g.WellFormed)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel σV σH).g.WellFormed := by
  have hlegs := halfEdgesAt_relabel Γ σV σH
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h e
    apply H.no_external (σH.symm h)
    simpa [CutGraph.relabel] using congrArg σH.symm e
  · intro h
    simpa [CutGraph.relabel] using H.dual (σH.symm h)
  · intro h
    simpa [CutGraph.relabel] using H.no_target_selfloop (σH.symm h)
  · intro v sig hs
    have key : ((Γ.relabel σV σH).g.halfEdgesAt v).val.map (Γ.relabel σV σH).g.field =
        (Γ.g.halfEdgesAt (σV.symm v)).val.map Γ.g.field := by
      rw [hlegs]
      simp [Finset.map_val, Multiset.map_map, CutGraph.relabel]
    rw [key]
    exact H.signature (σV.symm v) sig hs
  · exact fun v => H.ct_pos (σV.symm v)
  · intro (v : Fin Γ.g.nV) (w : Fin Γ.g.nV)
    have step : ∀ a b : Fin Γ.g.nV, (∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) →
        ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = σV a ∧
          σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = σV b := by
      rintro a b ⟨h, ha, hb⟩
      exact ⟨σH h, by simp [ha], by simp [hb]⟩
    have : Relation.ReflTransGen (fun a b => ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = a ∧
        σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) (σV (σV.symm v))
        (σV (σV.symm w)) :=
      (H.connected (σV.symm v) (σV.symm w)).lift σV step
    change Relation.ReflTransGen (fun a b => ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = a ∧
      σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) v w
    simpa only [Equiv.apply_symm_apply] using this

/-- **[R.15a.3.p2f.h2]** Relabelling preserves the DIS membership conditions [G.20]. -/
theorem IsDIS.relabel {Γ : CutGraph nf} (H : Γ.IsDIS)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel σV σH).IsDIS := by
  have hcut (h : Fin Γ.g.nH) : (Γ.relabel σV σH).IsCut h ↔ Γ.IsCut (σH.symm h) := by
    simp [IsCut, CutGraph.relabel]
  obtain ⟨f, f', v₀, w₀, hvw, hv, hw, hl, hr, huniq⟩ := H.currents
  refine ⟨wellFormed_relabel H.wf σV σH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htarget : (Finset.univ.filter fun v : Fin Γ.g.nV => Γ.g.kind (σV.symm v) = .target) =
        (Γ.verticesOfKind .target).map σV.toEmbedding := by
      ext v
      simp [verticesOfKind]
    change (Finset.univ.filter fun v : Fin Γ.g.nV => Γ.g.kind (σV.symm v) = .target).card = 1
    rw [htarget, Finset.card_map]
    exact H.one_target
  · refine ⟨f, f', σV v₀, σV w₀, fun e => hvw (σV.injective e), ?_, ?_, ?_, ?_, ?_⟩
    · change (Γ.g.kind (σV.symm (σV v₀))).photonFlavor = some f
      rw [Equiv.symm_apply_apply]; exact hv
    · change (Γ.g.kind (σV.symm (σV w₀))).photonFlavor = some f'
      rw [Equiv.symm_apply_apply]; exact hw
    · change Γ.side (σV.symm (σV v₀)) = true
      rw [Equiv.symm_apply_apply]; exact hl
    · change Γ.side (σV.symm (σV w₀)) = false
      rw [Equiv.symm_apply_apply]; exact hr
    · intro u a hu
      rcases huniq (σV.symm u) a hu with he | he
      · exact Or.inl ((Equiv.symm_apply_eq σV).mp he)
      · exact Or.inr ((Equiv.symm_apply_eq σV).mp he)
  · exact fun v => H.no_eikonal (σV.symm v)
  · exact fun v a => H.no_pdfOp (σV.symm v) a
  · exact fun h hh => H.cut_ok (σH.symm h) ((hcut h).mp hh)
  · exact fun v hv => H.target_side (σV.symm v) hv
  · intro (v : Fin Γ.g.nV) hv s
    obtain ⟨h, h1, h2⟩ := H.target_cut (σV.symm v) hv s
    exact ⟨σH h, by simp [CutGraph.relabel, h1], by simpa [CutGraph.relabel] using h2⟩
  · intro (v : Fin Γ.g.nV) hv
    obtain ⟨w, f'', hw', hp⟩ := H.photon_reach (σV.symm v) hv
    refine ⟨σV w, f'', by simpa [CutGraph.relabel] using hw', ?_⟩
    have step : ∀ a b : Fin Γ.g.nV, (Γ.g.kind a ≠ .target ∧ Γ.g.kind b ≠ .target ∧
        ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) →
        (Γ.g.kind (σV.symm (σV a)) ≠ .target ∧ Γ.g.kind (σV.symm (σV b)) ≠ .target ∧
          ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = σV a ∧
            σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = σV b) := by
      rintro a b ⟨ha, hb, h, h1, h2⟩
      exact ⟨by simpa using ha, by simpa using hb, σH h, by simp [h1], by simp [h2]⟩
    have : Relation.ReflTransGen (fun a b => Γ.g.kind (σV.symm a) ≠ .target ∧
        Γ.g.kind (σV.symm b) ≠ .target ∧ ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = a ∧
          σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) (σV (σV.symm v)) (σV w) :=
      hp.lift σV step
    change Relation.ReflTransGen (fun a b => Γ.g.kind (σV.symm a) ≠ .target ∧
      Γ.g.kind (σV.symm b) ≠ .target ∧ ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = a ∧
        σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) v (σV w)
    simpa only [Equiv.apply_symm_apply] using this

end CutGraph

namespace CtGraphs

/-- **[R.15a.3.p2f.h3]** The four counterterm handbags of flavor `f` ([R.15a.3.c1]–[R.15a.3.c4]),
indexed by `c : Fin 4`: `ctCurrent` left, `ctCurrent` right, `ctQuark` left, `ctQuark` right. -/
def rep (f : Fin nf) : Fin 4 → CutGraph nf
  | 0 => ctCurrentLeft f
  | 1 => ctCurrentRight f
  | 2 => ctQuarkLeft f
  | 3 => ctQuarkRight f

/-- **[R.15a.3.p2f.h4]** A graph has a vertex of kind `k` on side `s`. -/
def HasVtx (Γ : CutGraph nf) (k : VertexKind nf) (s : Bool) : Prop :=
  ∃ v, Γ.g.kind v = k ∧ Γ.side v = s

/-- **[R.15a.3.p2f.h5]** `HasVtx` is invariant under relabelling. -/
theorem hasVtx_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : VertexKind nf) (s : Bool) :
    HasVtx (Γ.relabel σV σH) k s ↔ HasVtx Γ k s := by
  constructor
  · rintro ⟨v, hk, hs⟩
    exact ⟨σV.symm v, hk, hs⟩
  · rintro ⟨v, hk, hs⟩
    exact ⟨σV v, by simpa [CutGraph.relabel] using hk, by simpa [CutGraph.relabel] using hs⟩

/-- **[R.15a.3.p2f.h6]** The counterterm vertex kind of the handbag `rep f c`. -/
def sigKind (f : Fin nf) : Fin 4 → VertexKind nf
  | 0 => .ctCurrent f 1
  | 1 => .ctCurrent f 1
  | 2 => .ctQuark f 1
  | 3 => .ctQuark f 1

/-- **[R.15a.3.p2f.h7]** The side of the counterterm vertex of the handbag `rep f c`. -/
def sigSide : Fin 4 → Bool
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false

/-- **[R.15a.3.p2f.h8]** Each handbag has its counterterm vertex. -/
theorem hasVtx_rep (f : Fin nf) (c : Fin 4) : HasVtx (rep f c) (sigKind f c) (sigSide c) := by
  match c with
  | 0 => exact ⟨(1 : Fin 3), rfl, rfl⟩
  | 1 => exact ⟨(2 : Fin 3), rfl, rfl⟩
  | 2 => exact ⟨(3 : Fin 4), rfl, rfl⟩
  | 3 => exact ⟨(3 : Fin 4), rfl, rfl⟩

/-- **[R.15a.3.p2f.h9]** The only counterterm vertex of a handbag is its own. -/
theorem hasVtx_rep_ct {f : Fin nf} {c : Fin 4} {k : VertexKind nf} {s : Bool}
    (h : HasVtx (rep f c) k s) (hk : k.ctOrder.isSome) : k = sigKind f c ∧ s = sigSide c := by
  match c with
  | 0 =>
    obtain ⟨v, rfl, rfl⟩ := (h : HasVtx (ctCurrentLeft f) k s)
    fin_cases v <;> first | exact ⟨rfl, rfl⟩ | cases hk
  | 1 =>
    obtain ⟨v, rfl, rfl⟩ := (h : HasVtx (ctCurrentRight f) k s)
    fin_cases v <;> first | exact ⟨rfl, rfl⟩ | cases hk
  | 2 =>
    obtain ⟨v, rfl, rfl⟩ := (h : HasVtx (ctQuarkLeft f) k s)
    fin_cases v <;> first | exact ⟨rfl, rfl⟩ | cases hk
  | 3 =>
    obtain ⟨v, rfl, rfl⟩ := (h : HasVtx (ctQuarkRight f) k s)
    fin_cases v <;> first | exact ⟨rfl, rfl⟩ | cases hk

/-- **[R.15a.3.p2f.h9a]** The counterterm vertex determines the handbag. -/
theorem eq_of_hasVtx_rep {f f' : Fin nf} {c c' : Fin 4}
    (h : HasVtx (rep f' c') (sigKind f c) (sigSide c)) : f' = f ∧ c' = c := by
  have hct : (sigKind f c).ctOrder.isSome := by
    match c with
    | 0 | 1 | 2 | 3 => simp [sigKind, VertexKind.ctOrder]
  obtain ⟨h1, h2⟩ := hasVtx_rep_ct h hct
  match c, c' with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp_all [sigKind, sigSide]

/-- **[R.15a.3.p2f.h10]** Labelling classes of different handbags are disjoint. -/
theorem eq_of_mem_labellings {Γ : CutGraph nf} {f f' : Fin nf} {c c' : Fin 4}
    (h : Γ ∈ labellings (rep f c)) (h' : Γ ∈ labellings (rep f' c')) : f' = f ∧ c' = c := by
  have key : ∀ {Γ₀ : CutGraph nf}, Γ ∈ labellings Γ₀ → ∀ k s, HasVtx Γ k s ↔ HasVtx Γ₀ k s := by
    intro Γ₀ hΓ k s
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
    exact hasVtx_relabel _ _ _ k s
  exact eq_of_hasVtx_rep ((key h' _ _).mp ((key h _ _).mpr (hasVtx_rep f c)))

/-- **[R.15a.3.p2f.h11]** The labellings of a DIS cut graph with a counterterm vertex and
`gPower = 2` lie in the summation set of [R.15a.3.p2f]. -/
theorem labellings_subset_filter {Γ₀ : CutGraph nf} (h₀ : Γ₀ ∈ disGraphs nf 2)
    (hct : GE.hasCt (Γ := Γ₀) = true) :
    labellings Γ₀ ⊆ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true) := by
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀
  refine Finset.mem_filter.mpr ⟨?_, by rw [GE.hasCt_relabel]; exact hct⟩
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨h₀.1.relabel σ.1 σ.2, by rw [CutGraph.gPower_relabel]; exact h₀.2⟩

/-- **[R.15a.3.p2f.h12]** The handbags are DIS cut graphs with `gPower = 2` ([R.15a.3.c5]–[c8]). -/
theorem rep_mem_disGraphs (f : Fin nf) (c : Fin 4) : rep f c ∈ disGraphs nf 2 := by
  match c with
  | 0 => exact ctCurrentLeft_mem_disGraphs f
  | 1 => exact ctCurrentRight_mem_disGraphs f
  | 2 => exact ctQuarkLeft_mem_disGraphs f
  | 3 => exact ctQuarkRight_mem_disGraphs f

/-- **[R.15a.3.p2f.h13]** The handbags have a counterterm vertex. -/
theorem hasCt_rep (f : Fin nf) (c : Fin 4) : GE.hasCt (Γ := rep f c) = true := by
  obtain ⟨v, hk, -⟩ := hasVtx_rep f c
  simp only [GE.hasCt, List.any_eq_true, List.mem_finRange, true_and]
  refine ⟨v, ?_⟩
  rw [hk]
  match c with
  | 0 | 1 | 2 | 3 => rfl

/-- **[R.15a.3.p2f.h14] Regrouping by labelling class**: a function on the DIS cut graphs with a
counterterm vertex and `gPower = 2` that vanishes outside the labelling classes of the handbags and
is constant on each class sums to `∑_f ∑_c |class| × value(rep f c)`. -/
theorem sum_filter_eq_sum_labellings (V : CutGraph nf → ℂ)
    (hzero : ∀ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
      (∀ f c, Γ ∉ labellings (rep f c)) → V Γ = 0)
    (hconst : ∀ f c, ∀ Γ ∈ labellings (rep f c), V Γ = V (rep f c)) :
    ∑ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true), V Γ =
      ∑ p : Fin nf × Fin 4, ((labellings (rep p.1 p.2)).card : ℂ) * V (rep p.1 p.2) := by
  set F := (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true)
  have hsplit : ∀ Γ ∈ F, V Γ =
      ∑ p : Fin nf × Fin 4, if Γ ∈ labellings (rep p.1 p.2) then V Γ else 0 := by
    intro Γ hΓ
    by_cases hc : ∃ p : Fin nf × Fin 4, Γ ∈ labellings (rep p.1 p.2)
    · obtain ⟨p, hp⟩ := hc
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _), if_pos hp]
      intro q _ hqp
      rw [if_neg]
      intro hq
      obtain ⟨h1, h2⟩ := eq_of_mem_labellings hp hq
      exact hqp (Prod.ext h1 h2)
    · push_neg at hc
      rw [hzero Γ hΓ fun f c => hc (f, c)]
      exact (Finset.sum_eq_zero fun p _ => if_neg (hc p)).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (labellings_subset_filter (rep_mem_disGraphs p.1 p.2)
      (hasCt_rep p.1 p.2)),
    Finset.sum_congr rfl (hconst p.1 p.2), Finset.sum_const, nsmul_eq_mul]

/-- **[R.15a.3.p2f.h15]** Each `rep f c` is one of the four handbags. -/
theorem rep_cases (f : Fin nf) (c : Fin 4) :
    rep f c = ctCurrentLeft f ∨ rep f c = ctCurrentRight f ∨ rep f c = ctQuarkLeft f ∨
      rep f c = ctQuarkRight f := by
  match c with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

/-- **[R.15a.3.p2f.h16] The partner pairs cancel the regrouped sum**: under the hypotheses of
[R.15a.3.p2f.h14], if for every flavor the `ctCurrent` class and its `ctQuark` partner class (same
side) have opposite summed values, the sum is `0`. -/
theorem sum_filter_eq_zero_of_pairs (V : CutGraph nf → ℂ)
    (hzero : ∀ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true),
      (∀ f c, Γ ∉ labellings (rep f c)) → V Γ = 0)
    (hconst : ∀ f c, ∀ Γ ∈ labellings (rep f c), V Γ = V (rep f c))
    (hpair : ∀ f, ((labellings (rep f 0)).card : ℂ) * V (rep f 0) +
        ((labellings (rep f 2)).card : ℂ) * V (rep f 2) = 0 ∧
      ((labellings (rep f 1)).card : ℂ) * V (rep f 1) +
        ((labellings (rep f 3)).card : ℂ) * V (rep f 3) = 0) :
    ∑ Γ ∈ (disGraphs nf 2).filter (fun Γ => GE.hasCt (Γ := Γ) = true), V Γ = 0 := by
  rw [sum_filter_eq_sum_labellings V hzero hconst, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Fin.sum_univ_four]
  obtain ⟨h1, h2⟩ := hpair f
  linear_combination h1 + h2

end CtGraphs

end DISFact
