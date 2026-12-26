import DISFact.Graphs.StruckLine
import DISFact.Graphs.LowOrderTree
import DISFact.Graphs.MultiChainD
import DISFact.DimReg.SplitUVTerms
import DISFact.DimReg.EndpointBetaGen

/-!
# The photon bubble at `gPower ≤ 1`: the `d`-dimensional side ([R.15c.1], B61)

In a [R.15c.1.h44] bubble the two lines of a photon vertex `P` end on the `g_s` vertex `N`, whose
third leg goes to the target ([R.15c.1.h49]). No quark walk from the target enters `P` or `N`
([R.15c.1.h53]), so the chain scopes [GE.E24], [GE.E24n], [GE.E24u] all fail at `N` and the
`d`-dimensional pre-integrand [GE.E26] is `0` ([R.15c.1.h57]); with the zero values of the
regulated integrals of `0` ([R.15c.1.h58], [R.15c.1.h59]) the bare dim-reg value [GE.15d] is `0`
for every hard shape ([R.15c.1.h60]).
-/

namespace DISFact

open Filter MeasureTheory Set

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15c.1.h50] Legs of a bubble:** in the setting of [R.15c.1.h49], `P` has exactly the legs
`a`, `b`, `N` exactly `pair a`, `pair b` and a third leg `e`, and `e` is not quark-like. -/
theorem photonBubble_legs {Γ : CutGraph nf} (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {a b : Fin Γ.g.nH} (hab : a ≠ b) (hv : Γ.g.vtx a = Γ.g.vtx b)
    (hP : (Γ.g.kind (Γ.g.vtx a)).photonFlavor.isSome)
    (hN : Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair b))
    (hNT : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target) :
    Γ.g.halfEdgesAt (Γ.g.vtx a) = {a, b} ∧ ∃ e,
      Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a)) = {Γ.g.pair a, Γ.g.pair b, e} ∧
      (Γ.g.field e).quarkLike = false := by
  classical
  have hwf := hdis.wf
  have hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a := hdis.no_pdfOp
  have hle1 : ∀ v, (Γ.g.kind v).gPower ≤ 1 := fun v => (Γ.g.gPower_kind_le v).trans hk
  have hmemL : ∀ z v, z ∈ Γ.g.halfEdgesAt v ↔ Γ.g.vtx z = v := fun z v => by
    simp [FGraph.halfEdgesAt]
  have hfacts : ∀ v, Γ.g.kind v ≠ .target → ∃ sig, (Γ.g.kind v).signature = some sig ∧
      (Γ.g.halfEdgesAt v).card = Multiset.card sig := by
    intro v hv
    obtain ⟨sig, hs, -⟩ := VertexKind.signature_card_le _ hv
    refine ⟨sig, hs, ?_⟩
    rcases hwf.signature v sig hs with h | ⟨c, hc, -⟩
    · rw [← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdf _ c)
  have hPT : Γ.g.kind (Γ.g.vtx a) ≠ .target := by
    intro h; rw [h] at hP; simp at hP
  obtain ⟨sigP, hsP, hcP⟩ := hfacts _ hPT
  have FP := VertexKind.gPower_facts _ hsP (hwf.ct_pos _) (hpdf _)
  have hpb : Γ.g.pair a ≠ Γ.g.pair b := fun h => hab (by
    rw [← Γ.g.pair_invol a, h, Γ.g.pair_invol])
  have hlegP : Γ.g.halfEdgesAt (Γ.g.vtx a) = {a, b} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hmemL]; rcases hz with rfl | rfl
      · rfl
      · exact hv.symm
    · rw [hcP, FP.2.1 hP, Finset.card_pair hab]
  obtain ⟨-, e, he, hea, heb, -⟩ := photonBubble_shape hdis hk hab hv hP hN hNT
  obtain ⟨sigN, hsN, hcN⟩ := hfacts _ hNT
  have FN := VertexKind.gPower_facts _ hsN (hwf.ct_pos _) (hpdf _)
  have QN := VertexKind.quarkLike_facts _ hsN (hwf.ct_pos _) (hpdf _)
  have hsub3 : ({Γ.g.pair a, Γ.g.pair b, e} : Finset _) ⊆
      Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [hmemL]; rcases hz with rfl | rfl | rfl
    · rfl
    · exact hN.symm
    · exact he
  have hc3 : ({Γ.g.pair a, Γ.g.pair b, e} : Finset _).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hpb, hea.symm, heb.symm, rfl⟩
  have hlegN : Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a)) = {Γ.g.pair a, Γ.g.pair b, e} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by rw [hc3, hcN]; exact FN.2.2 (hle1 _))).symm
  refine ⟨hlegP, e, hlegN, ?_⟩
  by_contra hQ
  have hQ' : (Γ.g.field e).quarkLike = true := by simpa using hQ
  have hqP : ∀ z, Γ.g.vtx z = Γ.g.vtx a → (Γ.g.field z).quarkLike = true := by
    intro z hz
    have Q := VertexKind.quarkLike_facts _ hsP (hwf.ct_pos _) (hpdf _)
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset
      (fun h => (Γ.g.field h).quarkLike = true) (Γ.g.halfEdgesAt (Γ.g.vtx a)))
      (by rw [FGraph.card_filter_quarkLike hwf hsP (hpdf _), Q.2.1 hP, hcP])
    have : z ∈ (Γ.g.halfEdgesAt (Γ.g.vtx a)).filter
        (fun h => (Γ.g.field h).quarkLike = true) := by
      rw [heq, hmemL]; exact hz
    exact (Finset.mem_filter.mp this).2
  have hdq : ∀ z, (Γ.g.field z).quarkLike = true →
      (Γ.g.field (Γ.g.pair z)).quarkLike = true :=
    fun z hz => by rw [hwf.dual, FieldKind.quarkLike_dual]; exact hz
  have hq3 : ((Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a))).filter
      fun h => (Γ.g.field h).quarkLike = true) = {Γ.g.pair a, Γ.g.pair b, e} := by
    rw [hlegN, Finset.filter_eq_self]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> rw [h]
    · exact hdq _ (hqP a rfl)
    · exact hdq _ (hqP b hv.symm)
    · exact hQ'
  have := QN.1
  rw [← FGraph.card_filter_quarkLike hwf hsN (hpdf _), hq3, hc3] at this
  omega

/-- **[R.15c.1.h51]** A field slot selected at a vertex belongs to that vertex and carries the
requested species (as the private [G.38.E79]). -/
theorem findField_spec' (v : Fin Γ.g.nV) (f : FieldKind nf) (h : Fin Γ.g.nH)
    (hh : findField Γ v f 0 = some h) : Γ.g.vtx h = v ∧ Γ.g.field h = f := by
  unfold findField at hh
  have hm := List.mem_of_getElem? hh
  simpa [hList, and_comm] using hm

/-- **[R.15c.1.h52]** A step of the quark walk [GE.E12] goes from a quark half-edge `h` to a
quark half-edge at the vertex of `pair h` (as the private [G.38.E80]). -/
theorem nextQuark_spec' (h k : Fin Γ.g.nH) (hk : nextQuark h = some k) :
    Γ.g.vtx k = Γ.g.vtx (Γ.g.pair h) ∧ ∃ f, Γ.g.field h = .quark f := by
  by_cases hnt : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
  · simp [nextQuark, hnt] at hk
  · cases hf : Γ.g.field h <;> simp [nextQuark, hnt, hf] at hk
    exact ⟨(findField_spec' _ _ _ hk).1, _, rfl⟩

/-- **[R.15c.1.h53] Quark walks avoid a closed vertex set:** if every quark half-edge `h` whose
line ends in `bad` starts in `bad`, a quark walk [GE.E12a] starting outside `bad` stays outside. -/
theorem walkQuark_avoid (bad : Fin Γ.g.nV → Prop)
    (hcl : ∀ h f, Γ.g.field h = .quark f → bad (Γ.g.vtx (Γ.g.pair h)) → bad (Γ.g.vtx h)) :
    ∀ (n : ℕ) (h : Fin Γ.g.nH), ¬ bad (Γ.g.vtx h) → ∀ k ∈ walkQuark n h, ¬ bad (Γ.g.vtx k) := by
  intro n
  induction n with
  | zero => intro h _ k hk; simp [walkQuark] at hk
  | succ n ih =>
    intro h hh k hk
    cases he : nextQuark h with
    | none => simp [walkQuark, he] at hk
    | some r =>
      simp only [walkQuark, he, List.mem_cons] at hk
      obtain ⟨hv, f, hf⟩ := nextQuark_spec' h r he
      have hr : ¬ bad (Γ.g.vtx r) := fun hb => hh (hcl h f hf (by rwa [hv] at hb))
      rcases hk with rfl | hk
      · exact hr
      · exact ih r hr k hk

/-- **[R.15c.1.h54]** Under the hypotheses of [R.15c.1.h53], with the target outside `bad` and a
non-target vertex `N` in `bad`, the single-chain scope [GE.E24] fails: `openChain` is `none`. -/
theorem openChain_eq_none_of_avoid (t : Term Γ) (bad : Fin Γ.g.nV → Prop)
    (hcl : ∀ h f, Γ.g.field h = .quark f → bad (Γ.g.vtx (Γ.g.pair h)) → bad (Γ.g.vtx h))
    (htb : ∀ v, Γ.g.kind v = .target → ¬ bad v) (N : Fin Γ.g.nV) (hN : bad N)
    (hNT : Γ.g.kind N ≠ .target) : openChain t = none := by
  unfold openChain
  split
  · rfl
  · rename_i vT hvT
    split
    · rfl
    · rename_i h0 hh0
      rw [ite_eq_right_iff]
      intro h
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ h).2
      rw [List.all_eq_true] at hall
      have hNa := hall N (List.mem_finRange N)
      have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
      have h0v : Γ.g.vtx h0 = vT := by
        have := List.mem_of_find?_eq_some hh0
        simpa [hList] using this
      have hw := walkQuark_avoid bad hcl Γ.g.nH h0 (h0v ▸ htb vT hT)
      simp [hNT] at hNa
      obtain ⟨⟨k, hk, hkN⟩, -⟩ := hNa
      exact hw k hk (hkN ▸ hN)

/-- **[R.15c.1.h55]** As [R.15c.1.h54] for the several-chain scope [GE.E24n]. -/
theorem openChains_eq_none_of_avoid (t : Term Γ) (bad : Fin Γ.g.nV → Prop)
    (hcl : ∀ h f, Γ.g.field h = .quark f → bad (Γ.g.vtx (Γ.g.pair h)) → bad (Γ.g.vtx h))
    (htb : ∀ v, Γ.g.kind v = .target → ¬ bad v) (N : Fin Γ.g.nV) (hN : bad N)
    (hNT : Γ.g.kind N ≠ .target) : openChains t = none := by
  unfold openChains
  split
  · rfl
  · rename_i vT hvT
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have hall := (Bool.and_eq_true _ _ ▸ h).2
    rw [List.all_eq_true] at hall
    have hNa := hall N (List.mem_finRange N)
    have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    simp [hNT] at hNa
    obtain ⟨⟨h0, hh0, -, k, hk, hkN⟩, -⟩ := hNa
    have h0v : Γ.g.vtx h0 = vT := by simpa [hList] using hh0
    have hw := walkQuark_avoid bad hcl Γ.g.nH h0 (h0v ▸ htb vT hT)
    exact hw k hk (hkN ▸ hN)

/-- **[R.15c.1.h56]** As [R.15c.1.h54] for the pair-projected scope [GE.E24u]. -/
theorem pairChain_eq_none_of_avoid (t : Term Γ) (bad : Fin Γ.g.nV → Prop)
    (hcl : ∀ h f, Γ.g.field h = .quark f → bad (Γ.g.vtx (Γ.g.pair h)) → bad (Γ.g.vtx h))
    (htb : ∀ v, Γ.g.kind v = .target → ¬ bad v) (N : Fin Γ.g.nV) (hN : bad N)
    (hNT : Γ.g.kind N ≠ .target) : pairChain t = none := by
  have hc := openChain_eq_none_of_avoid { t with pairProj := [] } bad hcl htb N hN hNT
  unfold pairChain
  split
  · rfl
  · rw [hc]

/-- **[R.15c.1.h57a]** As [R.15c.1.h54] for the scope [GE.E24g1], when the avoided vertex `N` is not
a `ggg` vertex (B85 (A)). -/
theorem openChainG_eq_none_of_avoid (t : Term Γ) (bad : Fin Γ.g.nV → Prop)
    (hcl : ∀ h f, Γ.g.field h = .quark f → bad (Γ.g.vtx (Γ.g.pair h)) → bad (Γ.g.vtx h))
    (htb : ∀ v, Γ.g.kind v = .target → ¬ bad v) (N : Fin Γ.g.nV) (hN : bad N)
    (hNT : Γ.g.kind N ≠ .target) (hNg : Γ.g.kind N ≠ .ggg) : openChainG t = none := by
  unfold openChainG
  split
  · rfl
  · rename_i vT hvT
    split
    · rfl
    · rename_i h0 hh0
      rw [ite_eq_right_iff]
      intro h
      exfalso
      have hall := (Bool.and_eq_true _ _ ▸ h).2
      rw [List.all_eq_true] at hall
      have hNa := hall N (List.mem_finRange N)
      have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
      have h0v : Γ.g.vtx h0 = vT := by
        have := List.mem_of_find?_eq_some hh0
        simpa [hList] using this
      have hw := walkQuark_avoid bad hcl Γ.g.nH h0 (h0v ▸ htb vT hT)
      simp [hNT, gggTargetFed_of_ne _ hNg] at hNa
      obtain ⟨⟨k, hk, hkN⟩, -⟩ := hNa
      exact hw k hk (hkN ▸ hN)

/-- **[R.15c.1.h57]** Under the hypotheses of [R.15c.1.h54], and `N` not a `ggg` vertex (B85 (A),
scope [GE.E24g1]), the `d`-dimensional pre-integrand [GE.E26] of a DIS term is `0`. -/
theorem preIntegrandD_eq_zero_of_avoid (t : Term Γ) (hpdf : t.kin.pdf = none)
    (bad : Fin Γ.g.nV → Prop)
    (hcl : ∀ h f, Γ.g.field h = .quark f → bad (Γ.g.vtx (Γ.g.pair h)) → bad (Γ.g.vtx h))
    (htb : ∀ v, Γ.g.kind v = .target → ¬ bad v) (N : Fin Γ.g.nV) (hN : bad N)
    (hNT : Γ.g.kind N ≠ .target) (hNg : Γ.g.kind N ≠ .ggg) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = 0 := by
  rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_avoid t bad hcl htb N hN hNT)]
  simp [preIntegrandMCD, openChains_eq_none_of_avoid t bad hcl htb N hN hNT,
    preIntegrandPPD_of_pairChain_none t (pairChain_eq_none_of_avoid t bad hcl htb N hN hNT)
      (openChainG_eq_none_of_avoid t bad hcl htb N hN hNT hNg)]

end GE

namespace DR

/-- **[R.15c.1.h58]** The split continuation [P0.d38] of the zero integrand is `0` everywhere
(both sides are in normal form and agree off a discrete set, [P0.U1]). -/
theorem splitDR_zero_fun (r : ℕ) : splitDR r (fun _ _ => (0 : ℂ)) = fun _ => 0 :=
  eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitDR r _)
    (analyticOnNhd_const).meromorphicNFOn (splitDR_const r 0).2

/-- **[R.15c.1.h59]** The regulated endpoint integral of the zero function is `0`. -/
theorem endpointRegAny_zero_fun (L : ℝ) : endpointRegAny (fun _ => (0 : ℂ)) L = 0 := by
  by_cases h : Nonempty (EndpointData (fun _ : ℝ => (0 : ℂ)) L)
  · obtain ⟨D⟩ := h
    simpa using endpointRegAny_smul D 0
  · unfold endpointRegAny
    simp [h]

end DR

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15c.1.h60]** With the radial functional, a term whose `d`-dimensional pre-integrand
[GE.E26] vanishes identically has bare dim-reg value [GE.15d] `0`, for every hard shape (tree:
[GE.CZ6.h1]; one hard loop: [R.15c.1.h58], [R.15c.1.h59]). The hypothesis is for every choice of
residue rules [GE.12r], for the on-shell insertions [GE.15r] (B94-2; old: for `t` only). -/
theorem termEvalDBare_radial_eq_zero (t : Term Γ)
    (hr : ∀ r H η d, preIntegrandD (t.withRes r) H η d = 0)
    (ε : ℂ) : termEvalDBare radialDimReg t ε = 0 := by
  have h0 : ∀ H η d, preIntegrandD t H η d = 0 := hr t.res
  have hA : ∀ hard dir lsq ℓ η ε, termEvalDAt t hard dir lsq ℓ η ε = 0 := by
    intro hard dir lsq ℓ η ε
    simp only [termEvalDAt, h0, mul_zero, MeasureTheory.integral_zero, LF.minusValue_zero]
  have hI : ∀ s, radialDimReg.integral s 2 (fun _ _ => (0 : ℂ)) = 0 := fun s =>
    congrFun (DR.splitDR_zero_fun 2) s
  unfold termEvalDBare
  split_ifs
  · exact struckValueD_eq_zero_of_preIntegrandD t hr ε
  · refine mul_eq_zero_of_right _ ?_
    split
    · simp only [hA, MeasureTheory.integral_zero]
      exact tendsto_const_nhds.limUnder_eq
    · have hB : ∀ hard dir lsq ℓ η ε, termEvalDBlobAt t hard dir lsq ℓ η ε = 0 := by
        intro hard dir lsq ℓ η ε
        simp only [termEvalDBlobAt, h0, mul_zero, LF.minusValue_zero]
      have hv : ∀ j c b η ε, hardValueOne radialDimReg t j c b η ε = 0 := by
        intro j c b η ε
        unfold hardValueOne
        split
        · simp only [hA, hI]
        split
        · split_ifs
          · simp only [hB, DR.lebesgueDR_zero, MeasureTheory.integral_zero]
          · simp only [hB, hI, MeasureTheory.integral_zero]
        simp only [hardValue, hardPlusIntegrand, hardIntegrand, hA, hI, DR.endpointDR,
          DR.endpointRegAny_zero_fun, List.map_const', List.sum_replicate, smul_zero]
      simp only [hv, MeasureTheory.integral_zero]
      exact DR.limCont_zero ε
    · rfl

/-- **[R.15c.1.h61] The `d`-dimensional pre-integrand of a bubble is `0`:** in a DIS cut graph with
`gPower ≤ 1` and a [R.15c.1.h44] bubble `P ⇉ N`, the vertex set `{P, N}` is closed for the quark
walk ([R.15c.1.h50]: the lines entering it come from it, and `N`'s third leg is not quark-like),
so [R.15c.1.h57] applies with the non-target vertex `N`, for an arbitrary labelling. -/
theorem preIntegrandD_eq_zero_of_photonBubble (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : Γ.g.PhotonBubble) (t : Term Γ) (hpdf : t.kin.pdf = none) (H : HardSplit Γ) (η : ℝ)
    (d : ℂ) : preIntegrandD t H η d = 0 := by
  obtain ⟨a, b, hab, hv, hP, hN, hNT⟩ := hbub
  obtain ⟨hlegP, e, hlegN, he⟩ := photonBubble_legs hdis hk hab hv hP hN hNT
  have hwf := hdis.wf
  have hinv : ∀ h z, Γ.g.pair h = z → h = Γ.g.pair z := fun h z hz => by
    rw [← hz, Γ.g.pair_invol]
  refine preIntegrandD_eq_zero_of_avoid t hpdf
    (fun v => v = Γ.g.vtx a ∨ v = Γ.g.vtx (Γ.g.pair a)) (fun h f hf hb => ?_) (fun v hvT hb => ?_)
    (Γ.g.vtx a) (Or.inl rfl) (fun hT => by simp [hT, VertexKind.photonFlavor] at hP)
    (fun hg => by simp [hg, VertexKind.photonFlavor] at hP) H η d
  · rcases hb with hb | hb
    · have hm : Γ.g.pair h ∈ Γ.g.halfEdgesAt (Γ.g.vtx a) := by simp [FGraph.halfEdgesAt, hb]
      rw [hlegP] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      right
      rcases hm with hm | hm <;> rw [hinv h _ hm]
      exact hN.symm
    · have hm : Γ.g.pair h ∈ Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair a)) := by
        simp [FGraph.halfEdgesAt, hb]
      rw [hlegN] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      left
      rcases hm with hm | hm | hm
      · rw [hinv h _ hm, Γ.g.pair_invol]
      · rw [hinv h _ hm, Γ.g.pair_invol, hv]
      · exfalso
        have hd := hwf.dual h
        rw [hm] at hd
        rw [hd, FieldKind.quarkLike_dual, hf] at he
        simp [FieldKind.quarkLike] at he
  · rcases hb with rfl | rfl
    · rw [hvT] at hP; simp at hP
    · exact hNT hvT

/-- **[R.15c.1.h62] The dim-reg value of a bubble term is `0`:** [R.15c.1.h61] and
[R.15c.1.h60] for a DIS term without PDF-counterterm replacement. -/
theorem termEvalD_radial_eq_zero_of_photonBubble (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : Γ.g.PhotonBubble) (t : Term Γ) (hpdf : t.kin.pdf = none) (hpc : t.pdfCt = none)
    (ε : ℂ) : termEvalD radialDimReg t ε = 0 := by
  rw [termEvalD_of_pdfCt_none _ _ hpc]
  exact termEvalDBare_radial_eq_zero t
    (fun r H η d => preIntegrandD_eq_zero_of_photonBubble hdis hk hbub (t.withRes r) hpdf H η d) ε

/-- **[R.15c.1.h64] The 4-d value from the pre-integrand:** a term without UV subtractions whose
pre-integrand [GE.E13] vanishes identically has [GE.14] value `0`. (For a bubble the open input is
`preIntegrand t L η = 0`, the colour trace `Tr tᵃ = 0` of the closed quark loop; B61.) -/
theorem termEval_eq_zero_of_preIntegrand (t : Term Γ) (huv : t.uvSub = [])
    (hr : ∀ r L η, preIntegrand (t.withRes r) L η = 0) : termEval t = 0 := by
  have h0 : ∀ L η, preIntegrand t L η = 0 := hr t.res
  funext ℓ
  simp only [termEval, huv, List.map_nil, List.sum_nil, sub_zero, Pi.zero_apply]
  split_ifs
  · refine congrFun (struckEval_eq_zero_of_inner t fun _ r ℓ => ?_) ℓ
    have huv' : (t.withRes r).uvSub = [] := huv
    have hz : ∀ η, termEvalAt (t.withRes r) ℓ η = 0 := fun η => by
      simp only [termEvalAt, hr, mul_zero, LF.minusValue_zero]
    simp only [huv', List.map_nil, List.sum_nil, sub_zero, hz]
    exact tendsto_const_nhds.limUnder_eq
  · simp only [termEvalAt, h0, mul_zero, MeasureTheory.integral_zero, LF.minusValue_zero]
    exact tendsto_const_nhds.limUnder_eq

end GE

end DISFact
