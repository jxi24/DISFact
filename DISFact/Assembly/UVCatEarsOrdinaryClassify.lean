import DISFact.Assembly.UVCatEarsOrdinary
import DISFact.Assembly.UVClassifyShape

/-!
# [R.15a.3.E.h2j] Classification of the ordinary graphs failing `Keep` at `k = 2` (B67)

Inputs for "an order-two graph without counterterm vertex that fails [R.15a.3.keep] and has a
[GE.19a] entry is a labelling of one of the 12 cat's-ears families of
`DISFact/Assembly/UVCatEarsOrdinary.lean`". The vertex set (target `u`, currents `p`, `q`, two
`qqg` vertices `w₁`, `w₂`) comes from [R.15a.3.p3.h6x] `GE.noCt_entry_vertices`, which does not use
`Keep`. First step ([R.15a.3.E.h2j13]): the two gluon legs either form the line `w₁`–`w₂`
(families N1, N4) or both end at the target (family N2). Plan in `NOTES/blockers/B67.md`.
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j13a] Where a gluon leg of a `qqg` vertex ends** (B67, h2j): if the vertices
are the target `u`, two currents and two `qqg` vertices `w ≠ w'`, the gluon leg `γ` at `w` ends at
the target or at `w'` (currents carry no gluon, `w` has a single gluon leg). -/
theorem GE.gluon_end_cases {Γ : CutGraph nf} (hD : Γ.IsDIS) {u p q w w' : Fin Γ.g.nV}
    {gp gq g : Fin nf} (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (kw : Γ.g.kind w = .qqg g) (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w ∨ v = w')
    {γ : Fin Γ.g.nH} (hγ : Γ.g.vtx γ = w) (fγ : Γ.g.field γ = .gluon) :
    Γ.g.vtx (Γ.g.pair γ) = u ∨ Γ.g.vtx (Γ.g.pair γ) = w' := by
  have fx : Γ.g.field (Γ.g.pair γ) = .gluon := by rw [hD.wf.dual, fγ]; rfl
  rcases cover (Γ.g.vtx (Γ.g.pair γ)) with h | h | h | h | h
  · exact .inl h
  · obtain ⟨g'', hg | hg⟩ := (GE.current_legs hD kp).2 _ h <;> rw [hg] at fx <;> cases fx
  · obtain ⟨g'', hg | hg⟩ := (GE.current_legs hD kq).2 _ h <;> rw [hg] at fx <;> cases fx
  · exact absurd (GE.eq_of_gluon_qqg hD kw h hγ fx fγ) (hD.wf.no_external γ)
  · exact .inr h

/-- **[R.15a.3.E.h2j13] The two gluon legs** (B67, h2j): with vertices target `u`, currents `p`,
`q` and `qqg` vertices `w₁ ≠ w₂` (as in [R.15a.3.p3.h6x]), the gluon legs `γ₁` at `w₁`, `γ₂` at
`w₂` either form one line `w₁`–`w₂` or both end at the target. No `Keep`. -/
theorem GE.gluon_line_or_target {Γ : CutGraph nf} (hD : Γ.IsDIS) {u p q w₁ w₂ : Fin Γ.g.nV}
    {gp gq g₁ g₂ : Fin nf} (kp : Γ.g.kind p = .current gp) (kq : Γ.g.kind q = .current gq)
    (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂)
    {γ₁ γ₂ : Fin Γ.g.nH} (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon) :
    Γ.g.pair γ₁ = γ₂ ∨ (Γ.g.vtx (Γ.g.pair γ₁) = u ∧ Γ.g.vtx (Γ.g.pair γ₂) = u) := by
  have cover' : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₂ ∨ v = w₁ := fun v => by
    rcases cover v with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h))),
      .inr (.inr (.inr (.inl h)))]
  have fx₁ : Γ.g.field (Γ.g.pair γ₁) = .gluon := by rw [hD.wf.dual, fγ₁]; rfl
  have fx₂ : Γ.g.field (Γ.g.pair γ₂) = .gluon := by rw [hD.wf.dual, fγ₂]; rfl
  rcases GE.gluon_end_cases hD kp kq k₁ cover hγ₁ fγ₁ with h₁ | h₁
  · rcases GE.gluon_end_cases hD kp kq k₂ cover' hγ₂ fγ₂ with h₂ | h₂
    · exact .inr ⟨h₁, h₂⟩
    · left
      have := GE.eq_of_gluon_qqg hD k₁ h₂ hγ₁ fx₂ fγ₁
      rw [← this, Γ.g.pair_invol]
  · exact .inl (GE.eq_of_gluon_qqg hD k₂ h₁ hγ₂ fx₁ fγ₂)

/-- **[R.15a.3.E.h2j14]** (B67, h2j; `Keep`-free copy of [R.15a.3.p3.h6y7], with the gluon line `hγ` and the off-loop vertex exclusion `hoff` as hypotheses)
**The gluon line carries the entry loop** (B62 (b) step 3): in the setting
of [R.15a.3.p3.h6y3], the gluon legs `γ₁`, `γ₂` carry `e.loop` (a self-energy loop has a gluon,
[R.15a.3.p3.h6g], and the only gluons off the target are `γ₁`, `γ₂`; a vertex entry by
[R.15a.3.p3.h6y6]). -/
theorem GE.gluon_loop_of_entry_of_pair {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon)
    (hγ : Γ.g.pair γ₁ = γ₂)
    (hoff : e.kind = .vertex → R.loopCoeff γ₁ e.loop = 0 → R.loopCoeff γ₂ e.loop = 0 → False) :
    R.loopCoeff γ₁ e.loop ≠ 0 ∧ R.loopCoeff γ₂ e.loop ≠ 0 := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  suffices h1 : R.loopCoeff γ₁ e.loop ≠ 0 by
    refine ⟨h1, ?_⟩
    rw [← hγ, R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact h1
  intro h0
  have h20 : R.loopCoeff γ₂ e.loop = 0 := by
    rw [← hγ, R.pair_loop, Pi.neg_apply, h0, neg_zero]
  obtain ⟨u, p, q, htgt, -, -, -, ⟨gp, hp⟩, ⟨gq, hq⟩, -, hcov⟩ := CtGraphs.noCtSetup hD hct
  rcases GE.uvSubsOf_card_loopLegs hwf R he with ⟨-, -, -, x, hx, hxf⟩ | ⟨hk, -⟩
  · rcases hcov (Γ.g.vtx x) with h | h | h | h
    · exact (GE.uvSubsOf_loop_ne_target hwf R he hx).1 (by rw [h]; exact (htgt u).2 rfl)
    · obtain ⟨g', hg'⟩ := (GE.current_legs hD hp).2 x h; rw [hxf] at hg'; simp at hg'
    · obtain ⟨g', hg'⟩ := (GE.current_legs hD hq).2 x h; rw [hxf] at hg'; simp at hg'
    · rcases hall _ h.ne' with hw | hw
      · exact hx (by rw [GE.eq_of_gluon_qqg hD hg₁ hw hγ₁ hxf hγ₁f]; exact h0)
      · exact hx (by rw [GE.eq_of_gluon_qqg hD hg₂ hw hγ₂ hxf hγ₂f]; exact h20)
  · exact hoff hk h0 h20


/-- **[R.15a.3.E.h2j15]** (B67, h2j; `Keep`-free copy of [R.15a.3.p3.h6y8], with the gluon line `hγ` and the off-loop vertex exclusion `hoff` as hypotheses)
**The quark line of a self-energy entry** (B62 (b) step 3b): in the setting
of [R.15a.3.p3.h6y3], a self-energy entry's loop runs through the gluon line `γ₁`–`γ₂`
([R.15a.3.p3.h6y7]) and one quark line `x₁`–`x₂` from `w₁` to `w₂` (the second loop leg at `w₁`,
whose pair is a loop leg at `w₁` or `w₂`, [R.15a.3.p3.h6q]). -/
theorem GE.selfEnergy_quarkLine_of_pair {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon)
    (hγ : Γ.g.pair γ₁ = γ₂) :
    ∃ x₁ x₂, Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair x₁ = x₂ ∧ x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ ∧
      R.loopCoeff x₁ e.loop ≠ 0 ∧ R.loopCoeff x₂ e.loop ≠ 0 := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨hγ₁e, -⟩ := GE.gluon_loop_of_entry_of_pair hΓ hct R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f hγ
      (fun hv _ _ => by rw [hk] at hv; cases hv)
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hc2 := GE.card_loopLegs_gVertex_two hΓ R he w₁ hw₁
  have hmem : γ₁ ∈ (Γ.g.halfEdgesAt w₁).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
    simp [FGraph.halfEdgesAt, hγ₁, hγ₁e]
  obtain ⟨x₁, hx₁γ, hA⟩ : ∃ x₁, x₁ ≠ γ₁ ∧
      (Γ.g.halfEdgesAt w₁).filter (fun x => R.loopCoeff x e.loop ≠ 0) = {γ₁, x₁} := by
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2
    rw [hAB] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ⟨b, fun h' => hab (h.symm.trans h'.symm), by rw [hAB, h]⟩
    · exact ⟨a, fun h' => hab (h'.trans h), by rw [hAB, h, Finset.pair_comm]⟩
  have hx₁ : x₁ ∈ (Γ.g.halfEdgesAt w₁).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
    rw [hA]; simp
  simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at hx₁
  have hpx := hpe x₁ hx₁.2
  have hat := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).1 hk
  have hpw₂ : Γ.g.vtx (Γ.g.pair x₁) = w₂ := by
    rcases hat _ hpx with h | h
    · exfalso
      have hm : Γ.g.pair x₁ ∈ (Γ.g.halfEdgesAt w₁).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h, hpx]
      rw [hA] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · have : x₁ = γ₂ := by rw [← Γ.g.pair_invol x₁, h', hγ]
        exact h12 (by rw [← hx₁.1, this, hγ₂])
      · exact hwf.no_external _ h'
    · exact h
  refine ⟨x₁, _, hx₁.1, hpw₂, rfl, hx₁γ, fun h => hx₁γ ?_, hx₁.2, hpx⟩
  rw [← Γ.g.pair_invol x₁, h, hpγ]


/-- **[R.15a.3.E.h2j16]** (B67, h2j; `Keep`-free copy of [R.15a.3.p3.h6y9], with the gluon line `hγ` and the off-loop vertex exclusion `hoff` as hypotheses)
**The triangle of a vertex entry** (B62 (b) step 3b): in the setting of
[R.15a.3.p3.h6y3], a vertex entry's loop is the gluon line `γ₁`–`γ₂` ([R.15a.3.p3.h6y7]) and two
quark lines from the legs `c₁ ≠ c₂` of one current `c` to the second loop legs `x₁` at `w₁` and
`x₂` at `w₂` ([R.15a.3.p3.h6q]). -/
theorem GE.vertex_triangle_of_pair {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₁f : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₂f : Γ.g.field γ₂ = .gluon)
    (hγ : Γ.g.pair γ₁ = γ₂)
    (hoff : e.kind = .vertex → R.loopCoeff γ₁ e.loop = 0 → R.loopCoeff γ₂ e.loop = 0 → False) :
    ∃ c gc c₁ c₂ x₁ x₂, Γ.g.kind c = .current gc ∧ Γ.g.vtx c₁ = c ∧ Γ.g.vtx c₂ = c ∧
      c₁ ≠ c₂ ∧ Γ.g.vtx x₁ = w₁ ∧ Γ.g.vtx x₂ = w₂ ∧ Γ.g.pair c₁ = x₁ ∧ Γ.g.pair c₂ = x₂ ∧
      x₁ ≠ γ₁ ∧ x₂ ≠ γ₂ := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨hγ₁e, hγ₂e⟩ :=
    GE.gluon_loop_of_entry_of_pair hΓ hct R he h12 hw₁ hw₂ hall hγ₁ hγ₁f hγ₂ hγ₂f hγ hoff
  have hpe : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hA : ∀ w γ, 0 < (Γ.g.kind w).gPower → Γ.g.vtx γ = w → R.loopCoeff γ e.loop ≠ 0 →
      ∃ x, x ≠ γ ∧ Γ.g.vtx x = w ∧
        (Γ.g.halfEdgesAt w).filter (fun x => R.loopCoeff x e.loop ≠ 0) = {γ, x} := by
    intro w γ hw hγw hγe
    have hc2 := GE.card_loopLegs_gVertex_two hΓ R he w hw
    have hmem : γ ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      simp [FGraph.halfEdgesAt, hγw, hγe]
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2
    have hb : b ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    have ha : a ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at ha hb
    rw [hAB] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ⟨b, fun h' => hab (h.symm.trans h'.symm), hb.1, by rw [hAB, h]⟩
    · exact ⟨a, fun h' => hab (h'.trans h), ha.1, by rw [hAB, h, Finset.pair_comm]⟩
  obtain ⟨x₁, hx₁γ, hx₁w, hA₁⟩ := hA w₁ γ₁ hw₁ hγ₁ hγ₁e
  obtain ⟨x₂, hx₂γ, hx₂w, hA₂⟩ := hA w₂ γ₂ hw₂ hγ₂ hγ₂e
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨c, gc, hc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  obtain ⟨-, -, x, hx, gx, hxg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  have hwpf : ∀ w, (w = w₁ ∨ w = w₂) → (Γ.g.kind w).photonFlavor = none := by
    intro w hw
    rcases hw with h | h <;> rw [h] <;> simp [hg₁, hg₂, VertexKind.photonFlavor]
  have hxc : Γ.g.vtx x = c := by
    rcases hat x hx with h | h | h
    · rw [hwpf _ (.inl h)] at hxg; cases hxg
    · rw [hwpf _ (.inr h)] at hxg; cases hxg
    · exact h
  have hct' : Γ.g.kind c ≠ .target := by rw [hc]; simp
  have hcw₁ : c ≠ w₁ := fun h => by rw [h, hg₁] at hc; cases hc
  have hcw₂ : c ≠ w₂ := fun h => by rw [h, hg₂] at hc; cases hc
  obtain ⟨hc2, -⟩ := GE.current_legs hD hc
  obtain ⟨x', hx'x, hx'c, hHc, hvx'⟩ := GE.exists_other_of_card_two R hc2 hxc
  have hx'e : R.loopCoeff x' e.loop ≠ 0 := by
    rw [hvx', Pi.neg_apply, neg_ne_zero]; exact hx
  have hto : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 →
      Γ.g.pair h = x₁ ∨ Γ.g.pair h = x₂ := fun h hh hhe => by
    have hp := hpe h hhe
    rcases hat _ hp with h' | h' | h'
    · have hm : Γ.g.pair h ∈ (Γ.g.halfEdgesAt w₁).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h', hp]
      rw [hA₁] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h'' | h''
      · exfalso
        have : h = γ₂ := by rw [← Γ.g.pair_invol h, h'', hγ]
        exact hcw₂ (by rw [← hh, this, hγ₂])
      · exact .inl h''
    · have hm : Γ.g.pair h ∈ (Γ.g.halfEdgesAt w₂).filter
          fun x => R.loopCoeff x e.loop ≠ 0 := by
        simp [FGraph.halfEdgesAt, h', hp]
      rw [hA₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h'' | h''
      · exfalso
        have : h = γ₁ := by rw [← Γ.g.pair_invol h, h'', hpγ]
        exact hcw₁ (by rw [← hh, this, hγ₁])
      · exact .inr h''
    · exfalso
      rcases hHc h hh with rfl | rfl
      · exact GE.pair_vtx_ne_of_two hD hct' hHc hxc hx'c h'
      · exact GE.pair_vtx_ne_of_two hD hct' (fun k hk => (hHc k hk).symm) hx'c hxc h'
  have hne : Γ.g.pair x ≠ Γ.g.pair x' := fun h =>
    hx'x (by rw [← Γ.g.pair_invol x', ← h, Γ.g.pair_invol])
  rcases hto x hxc hx with h1 | h1 <;> rcases hto x' hx'c hx'e with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨c, gc, x, x', x₁, x₂, hc, hxc, hx'c, hx'x.symm, hx₁w, hx₂w, h1, h2, hx₁γ, hx₂γ⟩
  · exact ⟨c, gc, x', x, x₁, x₂, hc, hx'c, hxc, hx'x, hx₁w, hx₂w, h2, h1, hx₁γ, hx₂γ⟩
  · exact absurd (h1.trans h2.symm) hne

/-- **[R.15a.3.E.h2j17] No vertex entry avoids the gluon line** (B67, h2j; `Keep`-free variant of
[R.15a.3.p3.h6y6]): if the gluon legs form the line `γ₁`–`γ₂`, a vertex entry whose loop avoids
both is impossible: as in [R.15a.3.p3.h6y6] both lines of the other current `c'` end at the target,
and a target leg into the other side of the cut (`target_cut`) would end at `c`, `w₁` or `w₂`,
whose legs are loop legs or the gluon line. This discharges `hoff` of [R.15a.3.E.h2j14],
[R.15a.3.E.h2j16]. -/
theorem GE.false_of_vertex_gluons_offLoop_of_line {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .vertex) {w₁ w₂ : Fin Γ.g.nV}
    (h12 : w₁ ≠ w₂) (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ₁0 : R.loopCoeff γ₁ e.loop = 0)
    (hγ₂0 : R.loopCoeff γ₂ e.loop = 0)
    (hγ₁c : ∀ g, Γ.g.kind (Γ.g.vtx (Γ.g.pair γ₁)) ≠ .current g)
    (hγ₂c : ∀ g, Γ.g.kind (Γ.g.vtx (Γ.g.pair γ₂)) ≠ .current g)
    (hγ : Γ.g.pair γ₁ = γ₂) : False := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hwf := hD.wf
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  obtain ⟨u, p, q, htgt, -, hps, hqs, ⟨gp, hp⟩, ⟨gq, hq⟩, huniq, hcov⟩ :=
    CtGraphs.noCtSetup hD hct
  have hku : Γ.g.kind u = .target := (htgt u).2 rfl
  have hnc : ∀ w, 0 < (Γ.g.kind w).gPower → ∀ g, Γ.g.kind w ≠ .current g := fun w hw g h => by
    rw [h] at hw; simp [VertexKind.gPower] at hw
  have hP : ∀ {a b : Fin Γ.g.nH}, Γ.g.pair a = b → a = Γ.g.pair b := fun h => by
    rw [← h, Γ.g.pair_invol]
  have hpe0 : ∀ h, R.loopCoeff h e.loop = 0 → R.loopCoeff (Γ.g.pair h) e.loop = 0 :=
    fun h hh => by rw [R.pair_loop, Pi.neg_apply, hh, neg_zero]
  obtain ⟨-, -, x, hx, gx, hxg⟩ := (GE.uvSubsOf_card_loopLegs hwf R he).resolve_left
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  obtain ⟨c, gc, hc, hat⟩ := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).2 hk
  have hwpf : ∀ w, (w = w₁ ∨ w = w₂) → (Γ.g.kind w).photonFlavor = none := by
    intro w hw
    rcases hw with h | h <;> rw [h] <;> simp [hg₁, hg₂, VertexKind.photonFlavor]
  have hxc : Γ.g.vtx x = c := by
    rcases hat x hx with h | h | h
    · rw [hwpf _ (.inl h)] at hxg; cases hxg
    · rw [hwpf _ (.inr h)] at hxg; cases hxg
    · exact h
  obtain ⟨hc2, -⟩ := GE.current_legs hD hc
  obtain ⟨x', -, -, hHc, hvx'⟩ := GE.exists_other_of_card_two R hc2 hxc
  have hx'e : R.loopCoeff x' e.loop ≠ 0 := by
    rw [hvx', Pi.neg_apply, neg_ne_zero]; exact hx
  have hcloop : ∀ h, Γ.g.vtx h = c → R.loopCoeff h e.loop ≠ 0 := fun h hh => by
    rcases hHc h hh with rfl | rfl
    · exact hx
    · exact hx'e
  -- the other current
  have hcf : (Γ.g.kind c).photonFlavor = some gc := by rw [hc]; rfl
  obtain ⟨c', g', hc', hcc'⟩ : ∃ c' g', Γ.g.kind c' = .current g' ∧ c' ≠ c := by
    rcases huniq c gc hcf with h | h
    · refine ⟨q, gq, hq, fun h' => ?_⟩
      have := hqs; rw [h', h, hps] at this; cases this
    · refine ⟨p, gp, hp, fun h' => ?_⟩
      have := hps; rw [h', h, hqs] at this; cases this
  have hcf' : (Γ.g.kind c').photonFlavor = some g' := by rw [hc']; rfl
  have hc'w₁ : c' ≠ w₁ := fun h => hnc w₁ hw₁ g' (by rw [← h]; exact hc')
  have hc'w₂ : c' ≠ w₂ := fun h => hnc w₂ hw₂ g' (by rw [← h]; exact hc')
  have hc'0 : ∀ h, Γ.g.vtx h = c' → R.loopCoeff h e.loop = 0 := fun h hh => by
    by_contra h0
    rcases hat h h0 with h' | h' | h'
    · exact hc'w₁ (hh.symm.trans h')
    · exact hc'w₂ (hh.symm.trans h')
    · exact hcc' (hh.symm.trans h')
  have hct'' : Γ.g.kind c' ≠ .target := by rw [hc']; simp
  obtain ⟨hc'2, hc'Q⟩ := GE.current_legs hD hc'
  have hV : ∀ v, v = u ∨ v = c ∨ v = c' ∨ v = w₁ ∨ v = w₂ := fun v => by
    rcases hcov v with h | h | h | h
    · exact .inl h
    · rcases huniq c gc hcf with h1 | h1 <;> rcases huniq c' g' hcf' with h2 | h2
      · exact absurd (h2.trans h1.symm) hcc'
      · exact .inr (.inl (h.trans h1.symm))
      · exact .inr (.inr (.inl (h.trans h2.symm)))
      · exact absurd (h2.trans h1.symm) hcc'
    · rcases huniq c gc hcf with h1 | h1 <;> rcases huniq c' g' hcf' with h2 | h2
      · exact absurd (h2.trans h1.symm) hcc'
      · exact .inr (.inr (.inl (h.trans h2.symm)))
      · exact .inr (.inl (h.trans h1.symm))
      · exact absurd (h2.trans h1.symm) hcc'
    · rcases hall v h.ne' with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr h')))
  -- at `w₁`, `w₂` the only loop-free leg is the gluon
  have hwlegs : ∀ w γ, (w = w₁ ∨ w = w₂) → Γ.g.vtx γ = w → R.loopCoeff γ e.loop = 0 →
      ∀ y, Γ.g.vtx y = w → R.loopCoeff y e.loop = 0 → y = γ := by
    intro w γ hw hγw hγ0' y hy hy0
    have hpos : 0 < (Γ.g.kind w).gPower := by
      rcases hw with h | h <;> rw [h] <;> assumption
    have h3 : (Γ.g.halfEdgesAt w).card ≤ 3 := by
      rcases hw with h | h <;> rw [h]
      · exact (GE.qqg_legs hD hg₁).1.le
      · exact (GE.qqg_legs hD hg₂).1.le
    have hc2' := GE.card_loopLegs_gVertex_two hΓ R he w hpos
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc2'
    have ha : a ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    have hb : b ∈ (Γ.g.halfEdgesAt w).filter fun x => R.loopCoeff x e.loop ≠ 0 := by
      rw [hAB]; simp
    simp only [Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and] at ha hb
    have hγa : a ≠ γ := fun h => ha.2 (by rw [h]; exact hγ0')
    have hγb : b ≠ γ := fun h => hb.2 (by rw [h]; exact hγ0')
    rcases (GE.legs_of_three R h3 ha.1 hb.1 hγw hab hγa hγb).1 y hy with rfl | rfl | rfl
    · exact absurd hy0 ha.2
    · exact absurd hy0 hb.2
    · rfl
  -- the lines of `c'` end at the target
  have hfar' : ∀ z, Γ.g.vtx z = c' → Γ.g.vtx (Γ.g.pair z) = u := fun z hz => by
    have hpz0 := hpe0 z (hc'0 z hz)
    rcases hV (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h | h
    · exact h
    · exact absurd hpz0 (hcloop _ h)
    · exfalso
      obtain ⟨t, -, htc, hH, -⟩ := GE.exists_other_of_card_two R hc'2 hz
      exact GE.pair_vtx_ne_of_two hD hct'' hH hz htc h
    · exfalso
      have h1 := hwlegs w₁ γ₁ (.inl rfl) hγ₁ hγ₁0 _ h hpz0
      apply hγ₁c g'; rw [← h1, Γ.g.pair_invol, hz]; exact hc'
    · exfalso
      have h1 := hwlegs w₂ γ₂ (.inr rfl) hγ₂ hγ₂0 _ h hpz0
      apply hγ₂c g'; rw [← h1, Γ.g.pair_invol, hz]; exact hc'
  -- a target leg into the other side of the cut has no far end
  have hpγ' : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  obtain ⟨t₀, htu, hts⟩ := hD.target_cut u hku (!Γ.side c')
  have hloop : R.loopCoeff (Γ.g.pair t₀) e.loop ≠ 0 → False := fun hne => by
    have h' : R.loopCoeff t₀ e.loop ≠ 0 := fun h0 => hne (hpe0 t₀ h0)
    exact (GE.uvSubsOf_loop_ne_target hwf R he h').1 (by rw [htu]; exact hku)
  rcases hV (Γ.g.vtx (Γ.g.pair t₀)) with hv | hv | hv | hv | hv
  · exact hwf.no_target_selfloop t₀ (by rw [htu]; exact hku) (by rw [hv]; exact hku)
  · exact hloop (hcloop _ hv)
  · rw [hv] at hts; revert hts; cases Γ.side c' <;> decide
  · by_cases h0 : R.loopCoeff (Γ.g.pair t₀) e.loop = 0
    · have h1 := hwlegs w₁ γ₁ (.inl rfl) hγ₁ hγ₁0 _ hv h0
      have e1 : t₀ = γ₂ := by rw [← hγ, ← h1, Γ.g.pair_invol]
      have hw := htu; rw [e1, hγ₂] at hw
      rw [hw, hku] at hg₂; cases hg₂
    · exact hloop h0
  · by_cases h0 : R.loopCoeff (Γ.g.pair t₀) e.loop = 0
    · have h1 := hwlegs w₂ γ₂ (.inr rfl) hγ₂ hγ₂0 _ hv h0
      have e1 : t₀ = γ₁ := by rw [← hpγ', ← h1, Γ.g.pair_invol]
      have hw := htu; rw [e1, hγ₁] at hw
      rw [hw, hku] at hg₁; cases hg₁
    · exact hloop h0

/-- **[R.15a.3.E.h2j18] `hoff` from the gluon line** (B67, h2j): the hypothesis `hoff` of
[R.15a.3.E.h2j14], [R.15a.3.E.h2j16] holds whenever the gluon legs form one line
([R.15a.3.E.h2j17]). -/
theorem GE.hoff_of_line {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ)
    {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (hγ₂ : Γ.g.vtx γ₂ = w₂) (hγ : Γ.g.pair γ₁ = γ₂) :
    e.kind = .vertex → R.loopCoeff γ₁ e.loop = 0 → R.loopCoeff γ₂ e.loop = 0 → False := by
  intro hk h0 h20
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := GE.qqg_of_entry hΓ hct R he h12 hw₁ hw₂ hall
  have hpγ : Γ.g.pair γ₂ = γ₁ := by rw [← hγ, Γ.g.pair_invol]
  exact GE.false_of_vertex_gluons_offLoop_of_line hΓ hct R he hk h12 hw₁ hw₂ hall hγ₁ hγ₂ h0 h20
    (fun g h => by rw [hγ, hγ₂, hg₂] at h; cases h)
    (fun g h => by rw [hpγ, hγ₁, hg₁] at h; cases h) hγ

/-- **[R.15a.3.E.h2j22] No self-energy entry when both gluons end at the target** (B67, h2j
step 3): with vertices target `u`, currents `p`, `q` and `qqg` vertices `w₁`, `w₂`, if the gluon
legs `γ₁` at `w₁` and `γ₂` at `w₂` both end at the target, no entry of [GE.19a] is a self-energy:
its loop carries a gluon half-edge ([R.15a.3.p3.h6g]) with both ends off the target
([R.15a.3.p3.h4i]), but the only gluon legs off the target are `γ₁`, `γ₂`. -/
theorem GE.false_of_selfEnergy_gluons_target {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R)
    (hk : e.kind = .selfEnergy) {u p q w₁ w₂ : Fin Γ.g.nV} {gp gq g₁ g₂ : Fin nf}
    (ku : Γ.g.kind u = .target) (kp : Γ.g.kind p = .current gp)
    (kq : Γ.g.kind q = .current gq) (k₁ : Γ.g.kind w₁ = .qqg g₁) (k₂ : Γ.g.kind w₂ = .qqg g₂)
    (cover : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = w₁ ∨ v = w₂) {γ₁ γ₂ : Fin Γ.g.nH}
    (hγ₁ : Γ.g.vtx γ₁ = w₁) (fγ₁ : Γ.g.field γ₁ = .gluon)
    (hγ₂ : Γ.g.vtx γ₂ = w₂) (fγ₂ : Γ.g.field γ₂ = .gluon)
    (h₁ : Γ.g.vtx (Γ.g.pair γ₁) = u) (h₂ : Γ.g.vtx (Γ.g.pair γ₂) = u) : False := by
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  rcases GE.uvSubsOf_card_loopLegs hD.wf R he with ⟨-, -, -, h, hh, hf⟩ | ⟨hv, -⟩
  · obtain ⟨hnt, hnt'⟩ := GE.uvSubsOf_loop_ne_target hD.wf R he hh
    rcases cover (Γ.g.vtx h) with e | e | e | e | e
    · exact hnt (by rw [e]; exact ku)
    · obtain ⟨g'', hg | hg⟩ := (GE.current_legs hD kp).2 _ e <;> rw [hg] at hf <;> cases hf
    · obtain ⟨g'', hg | hg⟩ := (GE.current_legs hD kq).2 _ e <;> rw [hg] at hf <;> cases hf
    · have hx := GE.eq_of_gluon_qqg hD k₁ e hγ₁ hf fγ₁
      rw [hx] at hnt'
      exact hnt' (by rw [h₁]; exact ku)
    · have hx := GE.eq_of_gluon_qqg hD k₂ e hγ₂ hf fγ₂
      rw [hx] at hnt'
      exact hnt' (by rw [h₂]; exact ku)
  · rw [hk] at hv; cases hv

end DISFact.CtGraphs
