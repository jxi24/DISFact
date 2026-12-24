import DISFact.Assembly.RelabelPairClass
import DISFact.Assembly.VertexClassRegroup

/-!
# [R.15a.3.p2.v68] Class form with references up to `o(1)`

[R.15a.3.p2.v57] asks for equal values at every routing of a class. Between the two shell centres of
the vertex skeletons only the limit `ε → 0` survives (B100, decision of 2026-12-23), so here the
value at every labelling differs from one of several references `W s` (one per centre) by a function
that tends to `0` on `𝓝[≠] 0`.
-/

namespace DISFact

open Filter Topology

/-- **[R.15a.3.p2.v68] (V6, class form up to `o(1)`)** Every labelling of `Γ₀` has a UV value
[R.15a.d1] that differs from some reference `W s` by a function tending to `0`, from the structural
transport `hterm` ([R.15a.3.p2.v66c], [R.15a.3.p2.v66d]) and the same statement `hroute` for the
values of `Γ₀` at the pulled-back routings. -/
theorem remainderUVValueD_labellings_tendsto (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ₀ : CutGraph th.nf}
    (hwf : Γ₀.g.WellFormed) (hV : 0 < Γ₀.g.nV) (hq : ∑ v, GE.qSource Γ₀ v = 0)
    (hW : GE.Canon.hasCutWilson Γ₀ = false) (i : StructFn) (x Q μr : ℝ)
    (hterm : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)),
      remainderUVValueDAt D th ct T (Γ₀.relabel σV σH) i x Q μr R' =
        remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel)
    {ι : Type*} (W : ι → ℂ → ℂ)
    (hroute : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)), GE.routing (Γ₀.relabel σV σH) = some R' →
      ∃ s, Tendsto (fun ε => remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel ε - W s ε)
        (𝓝[≠] 0) (𝓝 0)) :
    ∀ Γ ∈ CtGraphs.labellings Γ₀, ∃ s,
      Tendsto (fun ε => remainderUVValueD D th ct T Γ i x Q μr ε - W s ε) (𝓝[≠] 0) (𝓝 0) := by
  classical
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  obtain ⟨R', hR'⟩ := CtGraphs.exists_routing_relabel hwf hV hq hW σ.1 σ.2
  obtain ⟨s, hs⟩ := hroute σ.1 σ.2 R' hR'
  refine ⟨s, ?_⟩
  rw [remainderUVValueD_eq_at D th ct T _ i x Q μr R' hR', hterm σ.1 σ.2 R']
  exact hs

/-- **[R.15a.3.p2.v68f]** [R.15a.3.p2.v68] with one asymptotic form `G` for the whole class. -/
theorem remainderUVValueD_labellings_tendsto_one (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ₀ : CutGraph th.nf}
    (hwf : Γ₀.g.WellFormed) (hV : 0 < Γ₀.g.nV) (hq : ∑ v, GE.qSource Γ₀ v = 0)
    (hW : GE.Canon.hasCutWilson Γ₀ = false) (i : StructFn) (x Q μr : ℝ)
    (hterm : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)),
      remainderUVValueDAt D th ct T (Γ₀.relabel σV σH) i x Q μr R' =
        remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel)
    (G : ℂ → ℂ)
    (hroute : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)), GE.routing (Γ₀.relabel σV σH) = some R' →
      Tendsto (fun ε => remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel ε - G ε)
        (𝓝[≠] 0) (𝓝 0)) :
    ∀ Γ ∈ CtGraphs.labellings Γ₀,
      Tendsto (fun ε => remainderUVValueD D th ct T Γ i x Q μr ε - G ε) (𝓝[≠] 0) (𝓝 0) :=
  fun Γ hΓ => (remainderUVValueD_labellings_tendsto D th ct T hwf hV hq hW i x Q μr hterm
    (fun _ : Unit => G) (fun σV σH R' hR' => ⟨(), hroute σV σH R' hR'⟩) Γ hΓ).elim fun _ h => h

/-- **[R.15a.3.p2.v68a]** An identity near `ε = 0`, `ε ≠ 0` (e.g. for `Re ε < 1`), gives a
difference that tends to `0`: the form in which exact values within one centre enter
[R.15a.3.p2.v68]. -/
theorem tendsto_sub_of_eventuallyEq {F W : ℂ → ℂ} (h : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), F ε = W ε) :
    Tendsto (fun ε => F ε - W ε) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_const_nhds.congr' (h.mono fun ε hε => by simp [hε])

/-- **[R.15a.3.p2.v68b]** The references of [R.15a.3.p2.v68] replaced by their own asymptotic forms
`G s` (supplied by V9 at each centre). With `G s` constant this is the limit of each reference. -/
theorem tendsto_sub_of_references {ι : Type*} {F : ℂ → ℂ} {W G : ι → ℂ → ℂ}
    (hF : ∃ s, Tendsto (fun ε => F ε - W s ε) (𝓝[≠] 0) (𝓝 0))
    (hW : ∀ s, Tendsto (fun ε => W s ε - G s ε) (𝓝[≠] 0) (𝓝 0)) :
    ∃ s, Tendsto (fun ε => F ε - G s ε) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨s, hs⟩ := hF
  exact ⟨s, by simpa using hs.add (hW s)⟩

/-- **[R.15a.3.p2.v68c]** The sum over a finite class: if every member differs from one common
asymptotic form `G` by `o(1)`, the sum differs from `|class| G` by `o(1)`. -/
theorem tendsto_sum_sub_card_mul {α : Type*} (S : Finset α) {F : α → ℂ → ℂ} {G : ℂ → ℂ}
    (h : ∀ a ∈ S, Tendsto (fun ε => F a ε - G ε) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun ε => ∑ a ∈ S, F a ε - (S.card : ℂ) * G ε) (𝓝[≠] 0) (𝓝 0) := by
  have h' := tendsto_finsetSum S h
  simp only [Finset.sum_const_zero] at h'
  refine h'.congr fun ε => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- **[R.15a.3.p2.v68d]** The class sum of [R.15a.3.p2.v68] when all references have the same
asymptotic form `G` (at the vertex skeletons `−δ₁ (B − T₀ B)`, which has a pole; so the difference
tends to `0`, not the value to a limit). -/
theorem tendsto_sum_labellings_sub (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ₀ : CutGraph th.nf}
    (i : StructFn) (x Q μr : ℝ) {ι : Type*} {W : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hcl : ∀ Γ ∈ CtGraphs.labellings Γ₀, ∃ s,
      Tendsto (fun ε => remainderUVValueD D th ct T Γ i x Q μr ε - W s ε) (𝓝[≠] 0) (𝓝 0))
    (hW : ∀ s, Tendsto (fun ε => W s ε - G ε) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun ε => ∑ Γ ∈ CtGraphs.labellings Γ₀, remainderUVValueD D th ct T Γ i x Q μr ε -
      ((CtGraphs.labellings Γ₀).card : ℂ) * G ε) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_sum_sub_card_mul _ fun Γ hΓ =>
    (tendsto_sub_of_references (G := fun _ => G) (hcl Γ hΓ) hW).elim fun _ h => h

namespace CtGraphs

/-- **[R.15a.3.p2.v68e] (V8 up to `o(1)`)** [R.15a.3.p2.v29] with values that agree on each class up
to `o(1)`: the `Keep` sum off the struck class differs from
`∑ |class| × (asymptotic form of the class)` by `o(1)`. -/
theorem tendsto_sum_keep_sub_sum_card_vertexClass {nf : ℕ} (V : CutGraph nf → ℂ → ℂ)
    (Gv : Fin nf → Fin 4 → ℂ → ℂ) (Gc : Fin nf → Fin 8 → ℂ → ℂ)
    (hzero : ∀ Γ ∈ ((disGraphs nf 2).filter fun Γ => Keep Γ).filter fun Γ => ¬ StruckClass Γ,
      (∀ f c, Γ ∉ labellings (repVtx f c)) →
      (∀ f, ∀ c ∈ curIdx, Γ ∉ labellings (repAll f c)) → ∀ ε, V Γ ε = 0)
    (hvtx : ∀ f c, ∀ Γ ∈ labellings (repVtx f c),
      Tendsto (fun ε => V Γ ε - Gv f c ε) (𝓝[≠] 0) (𝓝 0))
    (hcur : ∀ f, ∀ c ∈ curIdx, ∀ Γ ∈ labellings (repAll f c),
      Tendsto (fun ε => V Γ ε - Gc f c ε) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun ε =>
      ∑ Γ ∈ ((disGraphs nf 2).filter fun Γ => Keep Γ).filter (fun Γ => ¬ StruckClass Γ), V Γ ε -
      ((∑ p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ (Finset.univ : Finset (Fin 4)),
        ((labellings (repVtx p.1 p.2)).card : ℂ) * Gv p.1 p.2 ε) +
      ∑ p ∈ (Finset.univ : Finset (Fin nf)) ×ˢ curIdx,
        ((labellings (repAll p.1 p.2)).card : ℂ) * Gc p.1 p.2 ε)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := tendsto_finsetSum ((Finset.univ : Finset (Fin nf)) ×ˢ (Finset.univ : Finset (Fin 4)))
    fun p _ => tendsto_sum_sub_card_mul _ (hvtx p.1 p.2)
  have h2 := tendsto_finsetSum ((Finset.univ : Finset (Fin nf)) ×ˢ curIdx)
    fun p hp => tendsto_sum_sub_card_mul _ (hcur p.1 p.2 (Finset.mem_product.mp hp).2)
  have h := h1.add h2
  simp only [Finset.sum_const_zero, add_zero] at h
  refine h.congr fun ε => ?_
  rw [sum_keep_eq_sum_vertexClass (fun Γ => V Γ ε) fun Γ hΓ a b => hzero Γ hΓ a b ε]
  simp only [Finset.sum_sub_distrib]
  ring

end CtGraphs

end DISFact
