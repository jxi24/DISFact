import DISFact.Assembly.WitnessQuarkClassify
import DISFact.Assembly.WitnessTadpoleColor
import DISFact.Graphs.OpenTasks

/-!
# Order-two witness graphs: three-gluon and ghost tadpoles, counterterm graphs [P5.V.d2]

Step (a') of the order-two quark case of the witness `dimReg` clause (B77 (C), B61 Resume).

* A DIS term of a graph with a three-gluon or ghost vertex and no gluon half-edge paired with the
  target (quark-like target legs) is outside every chain scope of [GE.E26], including the
  target-fed `ggg` scope [GE.E24g1] of B85 (A). So its pre-integrand [GE.E26] is `0`, and with the
  radial functional so is its bare dim-reg value ([R.15c.1.h60]). (Before B85 (A) this also
  followed from a zero colour factor; since B85 (A) the `ggg` colour is `f^{abc}`, [N.R3c], and
  the tadpole colour sum `f^{abb} = 0` is used on the four-dimensional side only.)
* A supported term of a graph with a `ggg` or ghost vertex (any `uvSub` entries) has
  `termEvalD − termUVValueD = 0`; with a vanishing four-dimensional pre-integrand its [GE.14]
  value is `0` as well, and the witness clause holds for the graph.
* Counterterm graphs: `termUVValueD = termEvalD` and `termEval = 0` by definition, so every
  counterterm forward graph satisfies the witness clause.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.d2]** A term whose graph has a three-gluon vertex is outside the chain scope
[GE.E24]. -/
theorem openChain_eq_none_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) : openChain t = none := by
  unfold openChain
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right_iff]
      intro h
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ h).2
      rw [List.all_eq_true] at hall
      have := hall v (List.mem_finRange v)
      simp [hv] at this

/-- **[P5.V.d2]** A term whose graph has a three-gluon vertex is outside the scope of
[GE.E24n]. -/
theorem openChains_eq_none_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) : openChains t = none := by
  unfold openChains
  split
  · rfl
  · rw [ite_eq_right_iff]
    intro h
    exfalso
    have hall := (Bool.and_eq_true _ _ ▸ h).2
    rw [List.all_eq_true] at hall
    have := hall v (List.mem_finRange v)
    simp [hv] at this

/-- **[P5.V.d2]** A term whose graph has a three-gluon vertex is outside the scope of
[GE.E24u]. -/
theorem pairChain_eq_none_of_ggg (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ggg) : pairChain t = none := by
  have hc : openChain { t with pairProj := [] } = none := openChain_eq_none_of_ggg _ v hv
  unfold pairChain
  split
  · rfl
  · rw [hc]

/-- **[P5.V.d2]** The `d`-dimensional pre-integrand [GE.E26] of a DIS term whose graph has a
three-gluon or ghost vertex and no gluon half-edge paired with the target is `0` (B85 (A): with a
target-fed `ggg` vertex [GE.E24g1] it is not). -/
theorem preIntegrandD_eq_zero_of_gluonic (t : Term Γ) (hpdf : t.kin.pdf = none)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost)
    (hfed : ∀ h, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target → Γ.g.field h ≠ .gluon)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = 0 := by
  rcases hv with hv | hv
  · rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_ggg t v hv)]
    simp [preIntegrandMCD, openChains_eq_none_of_ggg t v hv,
      preIntegrandPPD_of_pairChain_none t (pairChain_eq_none_of_ggg t v hv)
        (openChainG_eq_none_of_noFed t hfed)]
  · rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_ghost t v hv)]
    exact preIntegrandMCD_eq_zero_of_ghost t v hv H η d

/-- **[P5.V.d2]** The limit of the zero function. -/
theorem limUnder_zero_fun {α : Type*} (F : Filter α) [F.NeBot] :
    limUnder F (fun _ => (0 : ℂ)) = 0 :=
  tendsto_const_nhds.limUnder_eq

/-- **[P5.V.d2]** The compensator input [GE.E30a] vanishes with the `d`-dimensional
pre-integrand. -/
theorem uvBarInput_eq_zero_of_preIntegrandD (t : Term Γ)
    (h0 : ∀ H η d, preIntegrandD t H η d = 0) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) :
    uvBarInput t u ℓ = fun _ _ => 0 := by
  funext ε tt
  simp only [uvBarInput, uvBarShell, uvBarPoint, h0, mul_zero, LF.minusValue_zero,
    intervalIntegral.integral_zero, sub_zero]
  exact limUnder_zero_fun _

/-- **[P5.V.d2]** The ray input [GE.E30] vanishes with the four-dimensional pre-integrand. -/
theorem uvRayInput_eq_zero_of_preIntegrand (t : Term Γ)
    (h0 : ∀ L η, preIntegrand t L η = 0) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) :
    uvRayInput t u ℓ = fun _ => 0 := by
  funext v
  simp only [uvRayInput, termEvalAt, h0, mul_zero, LF.minusValue_zero]
  exact limUnder_zero_fun _

/-- **[P5.V.d2]** A term whose pre-integrands vanish in four and in `d` dimensions has [GE.14]
value `0`, whatever its `uvSub` entries (each subtraction [G.35s.d9] of the zero integrand is
`0`). -/
theorem termEval_eq_zero_of_preIntegrand_of_preIntegrandD (t : Term Γ)
    (h0 : ∀ L η, preIntegrand t L η = 0)
    (h0D : t.kin.pdf = none → ∀ H η d, preIntegrandD t H η d = 0) : termEval t = 0 := by
  funext ℓ
  simp only [termEval, Pi.zero_apply]
  split_ifs with h
  · rfl
  · simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, not_or, ne_eq, not_not] at h
    have hR := uvRayInput_eq_zero_of_preIntegrand t h0
    have hB := uvBarInput_eq_zero_of_preIntegrandD t (h0D h.1.1.2)
    have hA : limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t ℓ η) = 0 := by
      simp only [termEvalAt, h0, mul_zero, LF.minusValue_zero]
      exact limUnder_zero_fun _
    have hS : ∀ u : UVSub Γ, uvSubtractionRay (uvRayInput t u.loop ℓ) (uvBarInput t u.loop ℓ)
        t.kin.μ (ℓ u.loop).2 = 0 := fun u => by
      have hl : limUnder Filter.atTop (fun _ : ℝ => (0 : ℂ)) = 0 := limUnder_zero_fun _
      simp [hR, hB, uvSubtractionRay, rayLead, rayLin, rayLog, uvCompensator, uvLogCoeff,
        uvLead, hl]
    simp [hA, hS]

/-! ### The tadpole structure of an order-two graph with a `ggg` or ghost vertex -/

/-- **[P5.V.d2]** Two distinct half-edges of species `f` at `v` give multiplicity at least two of
`f` in the field multiset of `v`. -/
theorem two_le_count_of_ne {v : Fin Γ.g.nV} {sig : Multiset (FieldKind nf)}
    (hs : (Γ.g.halfEdgesAt v).val.map Γ.g.field = sig) {f : FieldKind nf} {h₁ h₂ : Fin Γ.g.nH}
    (hne : h₁ ≠ h₂) (h₁v : Γ.g.vtx h₁ = v) (h₂v : Γ.g.vtx h₂ = v) (h₁f : Γ.g.field h₁ = f)
    (h₂f : Γ.g.field h₂ = f) : 2 ≤ sig.count f := by
  subst hs
  rw [Multiset.count_map]
  have hsub : ({h₁, h₂} : Finset (Fin Γ.g.nH)) ⊆
      (Γ.g.halfEdgesAt v).filter (fun h => f = Γ.g.field h) := by
    intro h hh
    rw [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp [FGraph.halfEdgesAt, *]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact hc

/-- **[P5.V.d2]** `findField v f n` is filled when at least `n + 1` half-edges at `v` carry `f`. -/
theorem findField_isSome_of_card {v : Fin Γ.g.nV} {f : FieldKind nf} {n : ℕ}
    (S : Finset (Fin Γ.g.nH)) (hS : ∀ h ∈ S, Γ.g.vtx h = v ∧ Γ.g.field h = f)
    (hn : n < S.card) : ∃ k, findField Γ v f n = some k := by
  unfold findField
  have hsub : S ⊆ ((hList Γ v).filter fun h => Γ.g.field h = f).toFinset := fun h hh => by
    simp [hList, (hS h hh).1, (hS h hh).2]
  have hlen := lt_of_lt_of_le hn ((Finset.card_le_card hsub).trans (List.toFinset_card_le _))
  exact ⟨_, List.getElem?_eq_getElem hlen⟩

/-- **[P5.V.d2]** In an order-two DIS graph without counterterms and with quark-like target legs,
a vertex with a gluon half-edge carries a power of `g_s`. -/
theorem gPower_ne_zero_of_gluon (hD : Γ.IsDIS) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    (htq : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      ∃ f', Γ.g.field h = .quark f' ∨ Γ.g.field h = .antiquark f')
    {h : Fin Γ.g.nH} (hf : Γ.g.field h = .gluon) : (Γ.g.kind (Γ.g.vtx h)).gPower ≠ 0 := by
  by_cases hT : Γ.g.kind (Γ.g.vtx h) = .target
  · obtain ⟨f', e | e⟩ := htq h hT <;> rw [hf] at e <;> cases e
  have hmem := fun sig (hs : (Γ.g.kind (Γ.g.vtx h)).signature = some sig) =>
    field_mem_signature_of_isDIS hD h hs
  have h2 := hct (Γ.g.vtx h)
  have h3 := hD.no_eikonal (Γ.g.vtx h)
  have h4 := hD.no_pdfOp (Γ.g.vtx h)
  cases hk : Γ.g.kind (Γ.g.vtx h) <;>
    simp_all [VertexKind.gPower, VertexKind.ctOrder, VertexKind.signature]

/-- **[P5.V.d2]** Three elements cover a three-element set once two distinct ones are given. -/
theorem exists_third {α : Type*} [DecidableEq α] {a b c x y : α} (hxy : x ≠ y)
    (hx : x ∈ ({a, b, c} : Finset α)) (hy : y ∈ ({a, b, c} : Finset α)) :
    ∃ g, ∀ h ∈ ({a, b, c} : Finset α), h = x ∨ h = y ∨ h = g := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact ⟨a, fun h hh => by simp only [Finset.mem_insert, Finset.mem_singleton] at hh; tauto⟩
    | exact ⟨b, fun h hh => by simp only [Finset.mem_insert, Finset.mem_singleton] at hh; tauto⟩
    | exact ⟨c, fun h hh => by simp only [Finset.mem_insert, Finset.mem_singleton] at hh; tauto⟩

/-- **[P5.V.d2]** A non-counterterm vertex kind of a DIS graph with an antighost leg is a ghost
vertex. -/
theorem kind_eq_ghost_of_antighost {k : VertexKind nf}
    (hmem : ∀ sig, k.signature = some sig → FieldKind.antighost ∈ sig) (hct : k.ctOrder = none)
    (hT : k ≠ .target) (he : k ≠ .eikonalG) (hp : ∀ a, k ≠ .pdfOp a) : k = .ghost := by
  cases k <;> simp_all [VertexKind.ctOrder, VertexKind.signature]

/-- **[P5.V.d2] Tadpole structure:** in an order-two DIS graph without counterterm vertices and
with quark-like target legs whose `g_s`-carrying vertices are a quark-gluon vertex `v` and a
three-gluon or ghost vertex `u` (`orderTwo_powerVertices_of_quarkTarget`), the vertex `u` carries a
self-loop `k, pair k` (gluon resp. ghost) and one more half-edge `g`, and every slot of its rule
is filled: the hypotheses of `preIntegrand_eq_zero_of_selfLoop`. -/
theorem tadpole_structure (hD : Γ.IsDIS) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    (htq : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      ∃ f', Γ.g.field h = .quark f' ∨ Γ.g.field h = .antiquark f')
    {v u : Fin Γ.g.nV} {f' : Fin nf} (hvu : v ≠ u) (hv : Γ.g.kind v = .qqg f')
    (hu : Γ.g.kind u = .ggg ∨ Γ.g.kind u = .ghost)
    (hrest : ∀ w, w ≠ v → w ≠ u → (Γ.g.kind w).gPower = 0) :
    ∃ k g : Fin Γ.g.nH, Γ.g.vtx k = u ∧ Γ.g.vtx (Γ.g.pair k) = u ∧
      (∀ h, Γ.g.vtx h = u → h = k ∨ h = Γ.g.pair k ∨ h = g) ∧
      (Γ.g.field k = .gluon ∨ Γ.g.field k = .ghost ∨ Γ.g.field k = .antighost) ∧
      (∀ i < 3, ∃ k', slotHE Γ u ((Model.SM.slotKinds (Γ.g.kind u)).getD []) i = some k') := by
  classical
  have hpinj : ∀ x y, Γ.g.pair x = Γ.g.pair y → x = y := fun x y e => by
    rw [← Γ.g.pair_invol x, e, Γ.g.pair_invol]
  -- the field multiset at `u`
  obtain ⟨sig, hsig⟩ : ∃ sig, (Γ.g.kind u).signature = some sig := by
    rcases hu with hu | hu <;> simp [hu, VertexKind.signature]
  have hs : (Γ.g.halfEdgesAt u).val.map Γ.g.field = sig := by
    rcases hD.wf.signature u sig hsig with hs | ⟨a, ha, -⟩
    · exact hs
    · exact absurd ha (hD.no_pdfOp _ a)
  have hcard : (Γ.g.halfEdgesAt u).card = 3 := by
    have := congrArg Multiset.card hs
    rw [Multiset.card_map] at this
    rw [Finset.card_def, this]
    rcases hu with hu | hu <;> rw [hu] at hsig <;> simp [VertexKind.signature] at hsig <;>
      subst hsig <;> rfl
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
  have hmemS : ∀ h, Γ.g.vtx h = u ↔ h ∈ ({a, b, c} : Finset _) := fun h => by
    rw [← hS]; simp [FGraph.halfEdgesAt]
  have hfS : ∀ h, Γ.g.vtx h = u → Γ.g.field h ∈ sig := fun h hh => by
    rw [← hs]; exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])
  -- the partner of a gluon half-edge sits at `v` or `u`
  have hpart : ∀ h, Γ.g.field h = .gluon → Γ.g.vtx (Γ.g.pair h) = v ∨ Γ.g.vtx (Γ.g.pair h) = u :=
    fun h hf => by
      have hf' : Γ.g.field (Γ.g.pair h) = .gluon := by rw [hD.wf.dual, hf]; rfl
      by_contra hn
      push Not at hn
      exact gPower_ne_zero_of_gluon hD hct htq hf' (hrest _ hn.1 hn.2)
  have hvs : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.quark f', .antiquark f', .gluon} := by
    rcases hD.wf.signature v _ (by rw [hv]; rfl) with hs | ⟨a, ha, -⟩
    · exact hs
    · exact absurd ha (hD.no_pdfOp _ a)
  -- the self-loop
  obtain ⟨k, hkS, hk, hpk, hkf⟩ : ∃ k ∈ ({a, b, c} : Finset _), Γ.g.vtx k = u ∧
      Γ.g.vtx (Γ.g.pair k) = u ∧
      (Γ.g.field k = .gluon ∨ Γ.g.field k = .ghost ∨ Γ.g.field k = .antighost) := by
    rcases hu with hu' | hu'
    · have hg : ∀ h, Γ.g.vtx h = u → Γ.g.field h = .gluon := fun h hh => by
        have := hfS h hh
        rw [hu'] at hsig; simp [VertexKind.signature] at hsig; subst hsig; simpa using this
      have ha := (hmemS a).mpr (by simp)
      have hb := (hmemS b).mpr (by simp)
      by_cases hau : Γ.g.vtx (Γ.g.pair a) = u
      · exact ⟨a, by simp, ha, hau, Or.inl (hg a ha)⟩
      by_cases hbu : Γ.g.vtx (Γ.g.pair b) = u
      · exact ⟨b, by simp, hb, hbu, Or.inl (hg b hb)⟩
      exfalso
      have hav := (hpart a (hg a ha)).resolve_right hau
      have hbv := (hpart b (hg b hb)).resolve_right hbu
      have := two_le_count_of_ne (f := .gluon) hvs (fun e => hab (hpinj _ _ e)) hav hbv
        (by rw [hD.wf.dual, hg a ha]; rfl) (by rw [hD.wf.dual, hg b hb]; rfl)
      simp at this
    · have hgm : FieldKind.ghost ∈ sig := by
        rw [hu'] at hsig; simp [VertexKind.signature] at hsig; subst hsig; simp
      rw [← hs] at hgm
      obtain ⟨k, hkm, hkf⟩ := Multiset.mem_map.mp hgm
      have hk : Γ.g.vtx k = u := by simpa [FGraph.halfEdgesAt] using hkm
      refine ⟨k, (hmemS k).mp hk, hk, ?_, Or.inr (Or.inl hkf)⟩
      have hf' : Γ.g.field (Γ.g.pair k) = .antighost := by rw [hD.wf.dual, hkf]; rfl
      by_contra hn
      have hmem := fun sig (hs : (Γ.g.kind (Γ.g.vtx (Γ.g.pair k))).signature = some sig) =>
        field_mem_signature_of_isDIS hD (Γ.g.pair k) hs
      have hne : Γ.g.vtx (Γ.g.pair k) ≠ v := fun e => by
        have := hmem _ (by rw [e, hv]; rfl); rw [hf'] at this; simp at this
      have h0 := hrest _ hne hn
      have h2 := hct (Γ.g.vtx (Γ.g.pair k))
      have h3 := hD.no_eikonal (Γ.g.vtx (Γ.g.pair k))
      have h4 := hD.no_pdfOp (Γ.g.vtx (Γ.g.pair k))
      have hT : Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) ≠ .target := fun e => by
        obtain ⟨f'', e' | e'⟩ := htq _ e <;> rw [hf'] at e' <;> cases e'
      have hgh := kind_eq_ghost_of_antighost (fun sig hs => hf' ▸ hmem sig hs) h2 hT h3 h4
      rw [hgh] at h0
      simp [VertexKind.gPower] at h0
  obtain ⟨g, hg⟩ := exists_third (fun e => hD.wf.no_external k e.symm) hkS
    ((hmemS _).mp hpk)
  refine ⟨k, g, hk, hpk, fun h hh => hg h ((hmemS h).mp hh), hkf, ?_⟩
  -- the slots
  intro i hi
  rcases hu with hu' | hu'
  · have hg3 : ∀ n < 3, ∃ k', findField Γ u .gluon n = some k' := fun n hn =>
      findField_isSome_of_card {a, b, c} (fun h hh => by
        have hh' := (hmemS h).mpr hh
        refine ⟨hh', ?_⟩
        have := hfS h hh'
        rw [hu'] at hsig; simp [VertexKind.signature] at hsig; subst hsig; simpa using this)
        (by rw [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]; exact hn)
    rw [hu']
    interval_cases i <;> simpa [Model.SM.slotKinds, slotHE, slotField] using hg3 _ (by norm_num)
  · have hone : ∀ φ : FieldKind nf, φ ∈ sig → ∃ k', findField Γ u φ 0 = some k' := fun φ hφ => by
      rw [← hs] at hφ
      obtain ⟨x, hxm, hxf⟩ := Multiset.mem_map.mp hφ
      exact findField_isSome_of_card {x}
        (fun h hh => by
          rw [Finset.mem_singleton] at hh; subst hh
          exact ⟨by simpa [FGraph.halfEdgesAt] using hxm, hxf⟩) (by simp)
    rw [hu'] at hsig ⊢
    simp [VertexKind.signature] at hsig
    subst hsig
    interval_cases i <;> simpa [Model.SM.slotKinds, slotHE, slotField] using hone _ (by simp)

end GE

variable {th : QCDTheory}

/-- **[P5.V.d2]** The dim-reg value [R.15a.d1a] of a UV subtraction of a term with vanishing
`d`-dimensional pre-integrand is `0` (radial functional). -/
theorem uvSubValueD_radial_eq_zero_of_preIntegrandD {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (h0 : ∀ H η d, GE.preIntegrandD t H η d = 0) (u : Fin Γ.g.loops) (ε : ℂ) :
    uvSubValueD radialDimReg t u ε = 0 := by
  have hl : limUnder Filter.atTop (fun _ : ℝ => (0 : ℂ)) = 0 := GE.limUnder_zero_fun _
  have hS : ∀ μ ε' (x : ℝ), uvSubtraction (fun _ _ => (0 : ℂ)) μ ε' x = 0 := fun μ ε' x => by
    simp [uvSubtraction, uvCompensator, uvLogCoeff, uvLead, hl]
  have hI : ∀ s, radialDimReg.integral s 0 (fun _ _ => (0 : ℂ)) = 0 := fun s =>
    congrFun (DR.splitDR_zero_fun 0) s
  simp only [uvSubValueD, GE.uvBarInput_eq_zero_of_preIntegrandD t h0, hS, hI,
    MeasureTheory.integral_zero, mul_zero]

/-- **[P5.V.d2]** A term of a graph with a three-gluon or ghost vertex has vanishing UV-subtracted dim-reg value `termEvalD − termUVValueD` (radial functional).
The `uvSub` entries contribute `0` as well: their input [GE.E30a] is built from the vanishing
`d`-dimensional pre-integrand.
PDF, PDF-counterterm and counterterm-graph terms give `0` by the definition of [R.15a.d1b]. -/
theorem termEvalD_sub_termUVValueD_eq_zero_of_gluonic {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost)
    (hfed : ∀ h, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target → Γ.g.field h ≠ .gluon) (ε : ℂ) :
    GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0 := by
  by_cases h1 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = true
  · simp only [termUVValueD, h1, if_true, sub_self]
  · have h1' : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = false := by
      simpa using h1
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at h1'
    obtain ⟨⟨hpc, hpdf⟩, hct⟩ := h1'
    have hU : termUVValueD (th := th) radialDimReg t ε = 0 := by
      simp [termUVValueD, hpc, hpdf, hct, uvSubValueD_radial_eq_zero_of_preIntegrandD t
        (fun H η d => GE.preIntegrandD_eq_zero_of_gluonic t hpdf v hv hfed H η d)]
    rw [hU, sub_zero, GE.termEvalD_of_pdfCt_none _ _ hpc]
    exact GE.termEvalDBare_radial_eq_zero t
      (fun H η d => GE.preIntegrandD_eq_zero_of_gluonic t hpdf v hv hfed H η d) ε

/-- **[P5.V.d2]** The witness clause for one forward graph when every supported term of every
cut has vanishing UV-subtracted dim-reg value and vanishing four-dimensional value. -/
theorem dimRegContinuity_spacelikeWitness_of_terms_zero
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (h0 : ∀ (s : Fin G.nV → Bool) (Q : ℝ),
      ∀ t ∈ spacelikeWitnessSupportedTerms f
        (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
        (∀ ε, GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0) ∧
          GE.termEval t = 0) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  apply dimRegContinuity_spacelikeWitness_of_supported_sum ren f k i x μr G
  refine Eventually.of_forall fun Q => ?_
  have hd : ∀ ε : ℂ, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f
      (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
      regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr t *
        (GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε) = 0 :=
    fun ε => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => by
      rw [(h0 s Q t ht).1 ε, mul_zero]
  have h4 : ∀ ℓ : FwdLoop G, ∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f
      (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
      regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr t *
        GE.termEval t ℓ = 0 :=
    fun ℓ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => by
      rw [(h0 s Q t ht).2, Pi.zero_apply, mul_zero]
  simp only [hd, h4, integral_zero]
  exact tendsto_const_nhds

/-- **[P5.V.d2]** Counterterm forward graphs satisfy the witness clause: on a graph with a
counterterm vertex `termUVValueD = termEvalD` ([R.15a.d1b]) and `termEval = 0` ([GE.14]). -/
theorem dimRegContinuity_spacelikeWitness_of_hasCt
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (v : Fin G.nV) (hv : (G.kind v).ctOrder.isSome) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  refine dimRegContinuity_spacelikeWitness_of_terms_zero ren f k i x μr G
    fun s Q t _ => ?_
  have hct : GE.hasCt (Γ := (⟨G, s⟩ : CutGraph th.nf)) = true :=
    List.any_eq_true.mpr ⟨v, List.mem_finRange v, hv⟩
  refine ⟨fun ε => by simp [termUVValueD, hct], funext fun ℓ => by simp [GE.termEval, hct]⟩

/-- **[P5.V.d2]** The witness clause for a forward graph with a three-gluon or ghost vertex
(order two with a quark target: the tadpoles of step (a')), given that its supported terms have
vanishing four-dimensional pre-integrand (for a tadpole the colour sum `f^{abb} = 0`,
`GE.preIntegrand_eq_zero_of_selfLoop`). The `uvSub` entries need no hypothesis: their inputs are
built from the vanishing pre-integrands. -/
theorem dimRegContinuity_spacelikeWitness_of_gluonic
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (v : Fin G.nV) (hv : G.kind v = .ggg ∨ G.kind v = .ghost)
    (hfed : ∀ h, G.kind (G.vtx (G.pair h)) = .target → G.field h ≠ .gluon)
    (h4 : ∀ (s : Fin G.nV → Bool) (Q : ℝ),
      ∀ t ∈ spacelikeWitnessSupportedTerms f
        (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
        ∀ L η, GE.preIntegrand t L η = 0) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G :=
  dimRegContinuity_spacelikeWitness_of_terms_zero ren f k i x μr G fun s Q t ht =>
    ⟨termEvalD_sub_termUVValueD_eq_zero_of_gluonic t v hv hfed,
      GE.termEval_eq_zero_of_preIntegrand_of_preIntegrandD t (h4 s Q t ht)
        fun hpdf H η d => GE.preIntegrandD_eq_zero_of_gluonic t hpdf v hv hfed H η d⟩

/-- **[P5.V.d2]** The witness clause for an order-two tadpole graph: the `g_s`-carrying vertices
are a quark-gluon vertex `v` and a three-gluon or ghost vertex `u` (`tadpole_structure` gives the
self-loop at `u`, whose colour sum `f^{abb}` vanishes). Open input `hpe`: no pair projection of a
supported term sits on a line at `u` (listed in the Resume of `B61-r15c1.md`). -/
theorem dimRegContinuity_spacelikeWitness_of_tadpole
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf) (s₀ : Fin G.nV → Bool)
    (hD : (⟨G, s₀⟩ : CutGraph th.nf).IsDIS) (hct : ∀ v, (G.kind v).ctOrder = none)
    (htq : ∀ h, G.kind (G.vtx h) = .target →
      ∃ f', G.field h = .quark f' ∨ G.field h = .antiquark f')
    {v u : Fin G.nV} {f' : Fin th.nf} (hvu : v ≠ u) (hv : G.kind v = .qqg f')
    (hu : G.kind u = .ggg ∨ G.kind u = .ghost)
    (hrest : ∀ w, w ≠ v → w ≠ u → (G.kind w).gPower = 0)
    (hpe : ∀ (s : Fin G.nV → Bool) (Q : ℝ),
      ∀ t ∈ spacelikeWitnessSupportedTerms f
        (regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr),
        ∀ h, G.vtx h = u → h ∉ GE.pairEdges t.factorTerm) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  obtain ⟨kk, g, hk, hpk, hall, hkf, hsome⟩ :=
    GE.tadpole_structure (Γ := ⟨G, s₀⟩) hD hct htq hvu hv hu hrest
  have hfed : ∀ h, G.kind (G.vtx (G.pair h)) = .target → G.field h ≠ .gluon := fun h hT hg => by
    obtain ⟨f'', hq⟩ := htq _ hT
    have hd : G.field (G.pair h) = (G.field h).dual := hD.wf.dual h
    rw [hg] at hd
    rcases hq with hq | hq <;> rw [hq] at hd <;> simp [FieldKind.dual] at hd
  exact dimRegContinuity_spacelikeWitness_of_gluonic ren f k i x μr G u hu hfed
    fun s Q t ht L η => GE.preIntegrand_eq_zero_of_selfLoop (Γ := ⟨G, s⟩) hD.wf t u hu hsome kk g
      hk hpk hall hkf ⟨hpe s Q t ht kk hk, hpe s Q t ht _ hpk⟩ L η

end DISFact
