import DISFact.Assembly.NonVacuityStruckSum

/-!
# [P5.V.1.S4] Every struck-line forward graph has the limit

`exists_struck_relabel`: a forward graph with the struck order is a relabelling of the model graph. `struck_limit`: its cut sum
tends to `struckLim` at every `Q > 0`, given that the cuts outside the table of sides have remainder 0.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

/-! ### The tables of the model graph -/

/-- **[P5.V.1.S4.t1]** The vertex of each half-edge. -/
def tabVtx : Fin 12 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]

/-- **[P5.V.1.S4.t2]** The partner of each half-edge. -/
def tabPair : Fin 12 → Fin 12 := ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8]

/-- **[P5.V.1.S4.t3]** The species of each half-edge: quark, antiquark, gluon. -/
def tabSpec : Fin 12 → Fin 3 := ![0, 1, 0, 1, 0, 1, 0, 1, 2, 0, 1, 2]

/-- **[P5.V.1.S4.t4]** The field of a species. -/
def specField {nf : ℕ} (f : Fin nf) : Fin 3 → FieldKind nf := ![.quark f, .antiquark f, .gluon]

/-- **[P5.V.1.S4.t5]** The kinds of the vertices. -/
def tabKind {nf : ℕ} (f : Fin nf) : Fin 5 → VertexKind nf := ![.target, .current f, .current f, .qqg f, .qqg f]

/-- **[P5.V.1.S4.t6]** The tables describe the real cut. -/
theorem struckCut_tables {nf : ℕ} (f : Fin nf) : (∀ h : Fin 12, (struckCut f true false).g.vtx h = tabVtx h) ∧
    (∀ h : Fin 12, (struckCut f true false).g.pair h = tabPair h) ∧
    (∀ h : Fin 12, (struckCut f true false).g.field h = specField f (tabSpec h)) ∧
    (∀ v : Fin 5, (struckCut f true false).g.kind v = tabKind f v) ∧
    ∀ v : Fin 5, (struckCut f true false).side v = (![true, true, false, true, false] : Fin 5 → Bool) v := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun v => ?_, fun v => ?_⟩
  · fin_cases h <;> rfl
  · fin_cases h <;> rfl
  · fin_cases h <;> rfl
  · fin_cases v <;> rfl
  · fin_cases v <;> rfl

/-- **[P5.V.1.S4.t7]** A half-edge is fixed by its vertex and species, and each vertex has a quark and an antiquark. -/
theorem tab_props : (∀ a b, tabVtx a = tabVtx b → tabSpec a = tabSpec b → a = b) ∧
    (∀ v, ∃ a, tabVtx a = v ∧ tabSpec a = 0) ∧ ∀ v, ∃ a, tabVtx a = v ∧ tabSpec a = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **[P5.V.1.S4.t8]** The species is fixed by the field. -/
theorem specField_injective {nf : ℕ} (f : Fin nf) : Function.Injective (specField f) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [specField] at h)

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S4.t9] A forward graph with the struck order is a relabelling of the model graph**, with the first photon
vertex on the left of the cut. -/
theorem exists_struck_relabel {nf : ℕ} {G : FGraph nf} {f : Fin nf} {T p q y z : Fin G.nV}
    (H : HasQuarkOrder G f .struck T p q y z) : ∃ (s : Fin G.nV → Bool) (σV : Equiv.Perm (Fin (struckCut f true false).g.nV))
      (σH : Equiv.Perm (Fin (struckCut f true false).g.nH)),
      (struckCut f true false).relabel σV σH = (⟨G, s⟩ : CutGraph nf) ∧ s y = true := by
  classical
  have L := H.verts
  have hc := H.chain
  simp only [QuarkLineOrder.word, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hc
  obtain ⟨⟨oT, a1, a2, a3⟩, ⟨oy, b1, b2, b3⟩, ⟨op, c1, c2, c3⟩, ⟨oq, d1, d2, d3⟩, ⟨oz, e1, e2, e3⟩⟩ := hc
  obtain ⟨g, g1, g2, g3⟩ := H.gluon
  have hdq : ∀ h, G.field h = .quark f → G.field (G.pair h) = .antiquark f := fun h hh => by rw [L.wf.dual, hh]; rfl
  have hdg : G.field (G.pair g) = .gluon := by rw [L.wf.dual, g2]; rfl
  have hinv : ∀ h, G.pair (G.pair h) = h := fun h => G.pair_invol h
  obtain ⟨V, hV⟩ : ∃ V : Fin 5 → Fin G.nV, V = ![T, y, z, p, q] := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin 12 → Fin G.nH, M = ![oT, G.pair oz, oy, G.pair oT, oz, G.pair oq, op, G.pair oy, g, oq,
    G.pair op, G.pair g] := ⟨_, rfl⟩
  have hvtx : ∀ h, G.vtx (M h) = V (tabVtx h) := by
    subst hV hM; intro h; fin_cases h
    exacts [a1, e3, b1, a3, e1, d3, c1, b3, g1, d1, c3, g3]
  have hfld : ∀ h, G.field (M h) = specField f (tabSpec h) := by
    subst hM; intro h; fin_cases h
    exacts [a2, hdq _ e2, b2, hdq _ a2, e2, hdq _ d2, c2, hdq _ b2, g2, d2, hdq _ c2, hdg]
  have hpr : ∀ h, G.pair (M h) = M (tabPair h) := by
    subst hM; intro h; fin_cases h
    exacts [rfl, hinv _, rfl, hinv _, rfl, hinv _, rfl, hinv _, rfl, rfl, hinv _, hinv _]
  have hknd : ∀ v, G.kind (V v) = tabKind f v := by
    subst hV; intro v; fin_cases v
    exacts [L.kT, H.kx, H.ky, H.kp, H.kq]
  have hVi : Function.Injective V := by
    have hn := L.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, -⟩ := hn
    subst hV
    intro a b h
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd h n1 | exact absurd h n2 | exact absurd h n3 | exact absurd h n4 | exact absurd h n5
      | exact absurd h n6 | exact absurd h n7 | exact absurd h n8 | exact absurd h n9 | exact absurd h n10
      | exact absurd h.symm n1 | exact absurd h.symm n2 | exact absurd h.symm n3 | exact absurd h.symm n4
      | exact absurd h.symm n5 | exact absurd h.symm n6 | exact absurd h.symm n7 | exact absurd h.symm n8
      | exact absurd h.symm n9 | exact absurd h.symm n10
  have hVs : Function.Surjective V := by
    subst hV
    intro w
    rcases L.cover w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨t1, t2, t3⟩ := tab_props
  have hMi : Function.Injective M := fun a b h =>
    t1 a b (hVi (by rw [← hvtx, ← hvtx, h])) (specField_injective f (by rw [← hfld, ← hfld, h]))
  have hMs : Function.Surjective M := by
    intro h
    obtain ⟨v, hv⟩ := hVs (G.vtx h)
    obtain ⟨a, r1, r2⟩ := t2 v
    obtain ⟨b, r3, r4⟩ := t3 v
    have ha : G.vtx (M a) = G.vtx h := by rw [hvtx, r1, hv]
    have hb : G.vtx (M b) = G.vtx h := by rw [hvtx, r3, hv]
    have fa : G.field (M a) = .quark f := by rw [hfld, r2]; rfl
    have fb : G.field (M b) = .antiquark f := by rw [hfld, r4]; rfl
    rcases L.species h with ⟨k, hk⟩ | ⟨k, hk⟩ | hk
    · obtain rfl := L.flav h (M a) k f ha.symm (.inl hk) (.inl fa)
      exact ⟨a, L.uniq _ _ ha (fa.trans hk.symm)⟩
    · obtain rfl := L.flav h (M a) k f ha.symm (.inr hk) (.inl fa)
      exact ⟨b, L.uniq _ _ hb (fb.trans hk.symm)⟩
    · subst hM
      rcases L.gluon h hk with e | e
      · exact ⟨8, L.uniq _ _ (g1.trans e.symm) (g2.trans hk.symm)⟩
      · exact ⟨11, L.uniq _ _ (g3.trans e.symm) (hdg.trans hk.symm)⟩
  let E := Equiv.ofBijective V ⟨hVi, hVs⟩
  let s : Fin G.nV → Bool := fun w => (![true, true, false, true, false] : Fin 5 → Bool) (E.symm w)
  have hs : ∀ v, s (V v) = (![true, true, false, true, false] : Fin 5 → Bool) v := fun v =>
    congrArg (![true, true, false, true, false] : Fin 5 → Bool) (E.symm_apply_apply v)
  obtain ⟨q1, q2, q3, q4, q5⟩ := struckCut_tables f
  have hcl : InClass (⟨G, s⟩ : CutGraph nf) (struckCut f true false) :=
    inClass_of_bijective (Γ₀ := struckCut f true false) (Γ := ⟨G, s⟩) V M ⟨hVi, hVs⟩ ⟨hMi, hMs⟩
      (fun h => (hvtx h).trans (congrArg V (q1 h).symm)) (fun v => (hknd v).trans (q4 v).symm)
      (fun h => (hpr h).trans (congrArg M (q2 h).symm)) (fun h => (hfld h).trans (q3 h).symm)
      (fun v => (hs v).trans (q5 v).symm)
  obtain ⟨σV, σH, h⟩ := hcl.exists_relabel
  refine ⟨s, σV, σH, h, ?_⟩
  have hy := hs 1
  rw [hV] at hy
  exact hy

variable {th : QCDTheory} (f : Fin th.nf) (i : StructFn)

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S4.t10]** [P5.V.1.S4.t11] for a graph given as a relabelling of the model graph. -/
theorem struck_limit_relabel (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) {x Q μ : ℝ} (hx : 0 < x)
    (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (Γ : CutGraph th.nf) {p q y z : Fin Γ.g.nV} (hk : Γ.g.kind y = .current f)
    (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) (hs : (struckCut f true false).relabel σV σH = Γ)
    (hy : Γ.side y = true) (hcs : ∀ ε, ∀ s ∈ cutsOf th.nf 2 Γ.g, ¬ QuarkLineOrder.struck.CutSides (s p) (s q) (s y) (s z) →
      remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ⟨Γ.g, s⟩ i x Q μ ε = 0) :
    Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 Γ.g,
      remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ⟨Γ.g, s⟩ i x Q μ ε) (𝓝[≠] 0)
      (𝓝 (struckLim (th.charge f) th.nf f i x Q μ)) := by
  subst hs
  obtain ⟨-, -, -, q4, q5⟩ := struckCut_tables f
  have hv : ∀ v : Fin 5, tabKind f v = .current f → (![true, true, false, true, false] : Fin 5 → Bool) v = true → v = 1 := by
    intro v; fin_cases v <;> simp [tabKind]
  have h1 : σV.symm y = 1 := hv _ ((q4 _).symm.trans hk) ((q5 _).symm.trans hy)
  have hy1 : y = σV 1 := (Equiv.symm_apply_eq σV).1 h1
  refine (struck_tendsto f i hξ ren hx hx1 hQ hμ σV σH).congr fun ε => ?_
  exact (struck_cut_sum ren.ct (edgeQuarkTarget th.nf f) f i x Q μ ε σV σH fun s hs h0 => hcs ε s hs fun hcut =>
    Bool.false_ne_true (h0.symm.trans ((congrArg s hy1).symm.trans hcut.1))).symm

/-- **[P5.V.1.S4.t11] Every struck-line forward graph has a limit at every `Q > 0`**, the same value `struckLim` for all
labellings. The hypothesis `hcs` (cuts outside the table of sides have remainder 0) is
`remainder_eq_zero_of_not_cutSides` [P5.V.1.Z4.h1]. -/
theorem struck_limit (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) {x μ : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hμ : 0 < μ) {G : FGraph th.nf} {T p q y z : Fin G.nV} (H : HasQuarkOrder G f .struck T p q y z)
    (hcs : ∀ Q ε, ∀ s ∈ cutsOf th.nf 2 G, ¬ QuarkLineOrder.struck.CutSides (s p) (s q) (s y) (s z) →
      remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε = 0) :
    ∀ Q, 0 < Q → Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
      remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε) (𝓝[≠] 0)
      (𝓝 (struckLim (th.charge f) th.nf f i x Q μ)) := by
  intro Q hQ
  obtain ⟨s, σV, σH, h, hy⟩ := exists_struck_relabel H
  exact struck_limit_relabel f i hξ ren hx hx1 hQ hμ ⟨G, s⟩ (p := p) (q := q) (y := y) (z := z) H.kx σV σH h hy (hcs Q)

end DISFact.NonVac
