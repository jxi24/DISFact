import DISFact.Assembly.UVCancelNonCt
import DISFact.Assembly.WitnessTadpole

/-!
# Pair projections and closed quark loops of the order-two witness graphs [P5.V.d2]

* `regionRemainderExpr_pairProj_quark_orderTwo`: with quark-like target legs and two `g_s`
  vertices, every pair projection of a remainder term joins quark lines. This discharges the
  hypothesis `hpe` of `dimRegContinuity_spacelikeWitness_of_tadpole`
  (`dimRegContinuity_spacelikeWitness_of_tadpole'`).
* `GE.preIntegrand_eq_zero_of_quarkLoop`: a closed quark loop with one quark-gluon vertex and
  photon vertices has colour factor `Tr tᵃ = 0`, so its four-dimensional pre-integrand vanishes;
  `GE.preIntegrandD_eq_zero_of_quarkLoop` is the `d`-dimensional statement.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

section PairProj

/-- **[P5.V.d2]** All pair projections of a term are quark projections on quark-like half-edges. -/
def PairQuark {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) : Prop :=
  ∀ p ∈ t.pairProj, ∃ hL hR, p = .quark hL hR ∧
    (Γ.g.field hL).quarkLike = true ∧ (Γ.g.field hR).quarkLike = true

/-- **[P5.V.d2]** The approximation [RG.11.d8] adds only quark pair projections when the set `A`
has no gluon attachments on both sides of the cut. -/
theorem approxTerm_pairQuark {nf : ℕ} {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (hA : ∀ gl ∈ gluonAttach Γ A true, ∀ gr ∈ gluonAttach Γ A false, False)
    (t : GE.Term Γ) (ht : PairQuark t) : ∀ u ∈ (approxTerm A t).support, PairQuark u := by
  classical
  have hq : ∀ s h, h ∈ quarkAttach Γ A s → (Γ.g.field h).quarkLike = true := by
    intro s h hh
    have := (Finset.mem_filter.mp hh).2
    revert this
    cases Γ.g.field h <;> simp [CutGraph.isQuarkLike, FieldKind.quarkLike]
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ {u | PairQuark u} := by
    unfold approxTerm
    split
    · rename_i hl hr e1 e2
      refine Finsupp.single_mem_supported ℂ _ fun p hp => ?_
      rcases mem_addPair_pairProj hp with rfl | h
      · exact ⟨hl, hr, rfl, hq true _ (Finset.mem_toList.mp (by simp [e1])),
          hq false _ (Finset.mem_toList.mp (by simp [e2]))⟩
      · exact ht p h
    · split_ifs
      · exact Submodule.sum_mem _ fun gl hgl => Submodule.sum_mem _ fun gr hgr =>
          (hA gl (Finset.mem_filter.mp hgl).1 gr (Finset.mem_filter.mp hgr).1).elim
      · exact Finsupp.single_mem_supported ℂ _ (by
          simpa [PairQuark, kGluonsExcept, momProj, onShellHard] using ht)
    · exact Finsupp.single_mem_supported ℂ _ (by
        simpa [PairQuark, kGluonsExcept, momProj, onShellHard] using ht)
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[P5.V.d2] Placement of the pair projections:** in an order-two graph without counterterms
and with quark-like target legs whose `g_s`-carrying vertices are `v` and `u`, every pair
projection of a remainder term of any cut is a quark projection. A gluon projection needs gluon
attachments on both sides of the cut; their hard ends would be `v` and `u`, which leaves no
vertex for the collinear ends. -/
theorem regionRemainderExpr_pairProj_quark_orderTwo (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {G : FGraph th.nf} {s₀ : Fin G.nV → Bool}
    (hD : (⟨G, s₀⟩ : CutGraph th.nf).IsDIS) (hct : ∀ v, (G.kind v).ctOrder = none)
    (htq : ∀ h, G.kind (G.vtx h) = .target →
      ∃ f', G.field h = .quark f' ∨ G.field h = .antiquark f')
    {v u : Fin G.nV} (hrest : ∀ w, w ≠ v → w ≠ u → (G.kind w).gPower = 0)
    (s : Fin G.nV → Bool) (i : StructFn) (x Q μr : ℝ) :
    ∀ t ∈ (regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr).support, PairQuark t := by
  classical
  rcases hR : GE.routing (⟨G, s⟩ : CutGraph th.nf) with _ | R
  · rw [regionRemainderExpr_eq_zero_of_routing_none ct T i x Q μr hR]
    simp
  have hvu : ∀ h, G.field h = .gluon → G.vtx h = v ∨ G.vtx h = u := fun h hf => by
    by_contra hn
    push Not at hn
    exact GE.gPower_ne_zero_of_gluon (Γ := ⟨G, s₀⟩) hD hct htq hf (hrest _ hn.1 hn.2)
  have hatt : ∀ A : Finset (Fin G.nV), ∀ gl ∈ gluonAttach (⟨G, s⟩ : CutGraph th.nf) A true,
      ∀ gr ∈ gluonAttach (⟨G, s⟩ : CutGraph th.nf) A false, False := by
    intro A gl hl gr hr
    simp only [gluonAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
      true_and] at hl hr
    obtain ⟨⟨l1, l2, l3⟩, l4⟩ := hl
    obtain ⟨⟨r1, r2, r3⟩, r4⟩ := hr
    have d1 : G.field (G.pair gl) = .gluon := by rw [hD.wf.dual gl, l4]; rfl
    have d2 : G.field (G.pair gr) = .gluon := by rw [hD.wf.dual gr, r4]; rfl
    have hne : G.vtx (G.pair gl) ≠ G.vtx (G.pair gr) := fun e => by
      rw [e, r3] at l3; cases l3
    rcases hvu _ d1 with a | a <;> rcases hvu _ d2 with b | b <;> rcases hvu _ l4 with c | c <;>
      first
      | exact hne (a.trans b.symm)
      | exact l2 (by rw [a, ← c]; exact l1)
      | exact r2 (by rw [b, ← c]; exact l1)
  let S := Finsupp.supported ℂ ℂ {t : GE.Term (⟨G, s⟩ : CutGraph th.nf) | PairQuark t}
  have hT : ∀ (R' : Region (⟨G, s⟩ : CutGraph th.nf)), ∀ m ∈ S, approx T ⟨G, s⟩ R' x Q m ∈ S := by
    intro R' m hm
    rw [approx, Finsupp.linearCombination_apply]
    exact S.sum_mem fun t ht => S.smul_mem _ ((Finsupp.mem_supported ℂ _).2 fun w hw =>
      approxTerm_pairQuark R'.A (hatt R'.A) t ((Finsupp.mem_supported ℂ m).mp hm ht) w hw)
  have hbase : GE.disExpr th ct T ⟨G, s⟩ i x Q μr ∈ S := by
    rw [GE.disExpr, hR]
    exact Finsupp.single_mem_supported ℂ _ fun p hp => by simp [GE.Term.base] at hp
  have hrem : regionRemainderExpr th ct T ⟨G, s⟩ i x Q μr ∈ S :=
    Subtraction.remainder_mem S.toAddSubgroup _ hT hbase
  exact fun t ht => (Finsupp.mem_supported ℂ _).mp hrem ht

/-- **[P5.V.d2]** The half-edges replaced by quark pair projections are quark-like. -/
theorem quarkLike_of_mem_pairEdges {nf : ℕ} {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    {t : GE.Term Γ} (ht : PairQuark t) {h : Fin Γ.g.nH} (hh : h ∈ GE.pairEdges t) :
    (Γ.g.field h).quarkLike = true := by
  obtain ⟨p, hp, hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨hL, hR, rfl, qL, qR⟩ := ht p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact qL
  · rw [hwf.dual, FieldKind.quarkLike_dual]; exact qL
  · exact qR
  · rw [hwf.dual, FieldKind.quarkLike_dual]; exact qR

end PairProj

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### A closed quark loop with one gluon vertex: `Tr tᵃ = 0` -/

/-- **[P5.V.d2]** The sum over index assignments of a graph with a closed quark loop through one
`qqg` vertex `N` and photon vertices vanishes: `B` is the set of half-edges on the loop's vertices
`C`, and a non-zero product of factors forces equal colour labels on the quark legs of `N`
(`hcol`); along the orbit of the colour shift [R.15c.1.h66] the sum is `Tr tᵃ = 0`. -/
theorem sum_quarkLoop_eq_zero (hwf : Γ.g.WellFormed) (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (ρL ρR : Fin 4) (C : Fin Γ.g.nV → Prop) [DecidablePred C] {N : Fin Γ.g.nV} {f : Fin nf}
    (hNC : C N) (hN : Γ.g.kind N = .qqg f)
    (hP : ∀ w, C w → w ≠ N → (Γ.g.kind w).photonFlavor.isSome)
    (hC : ∀ k, (Γ.g.field k).quarkLike = true → (C (Γ.g.vtx (Γ.g.pair k)) ↔ C (Γ.g.vtx k)))
    (hcol : ∀ σ k k', Γ.g.vtx k = N → Γ.g.vtx k' = N → (Γ.g.field k).quarkLike = true →
      (Γ.g.field k').quarkLike = true →
      col3 (Γ.g.field k) (σ k).2 ≠ col3 (Γ.g.field k') (σ k').2 →
      (∏ v, vertexFactor t σ ℓ ρL ρR v) *
        ((∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
          lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod) = 0)
    (T : Assign Γ → ℂ) (hT : ∀ σ, T (colShift (fun k => C (Γ.g.vtx k)) σ) = T σ) :
    ∑ σ : Assign Γ, (∏ v, vertexFactor t σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod * T σ = 0 := by
  set B : Fin Γ.g.nH → Prop := fun k => C (Γ.g.vtx k) with hBdef
  set body : Assign Γ → ℂ := fun σ => (∏ v, vertexFactor t σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod * T σ with hbody
  set X : Assign Γ → ℂ := fun σ => (∏ v ∈ Finset.univ.erase N, vertexFactor t σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ ℓ η h) * (t.pairProj.map (pairFactor t σ ℓ η)).prod * T σ with hXdef
  have hsplit : ∀ σ, body σ = vertexFactor t σ ℓ ρL ρR N * X σ := by
    intro σ
    simp only [hbody, hXdef, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ N)]
    ring
  have hX : ∀ σ, X (colShift B σ) = X σ := by
    intro σ
    simp only [hXdef]
    have h1 : ∀ v ∈ Finset.univ.erase N,
        vertexFactor t (colShift B σ) ℓ ρL ρR v = vertexFactor t σ ℓ ρL ρR v := by
      intro v hv
      by_cases hvC : C v
      · exact vertexFactor_colShift_photon B t σ ℓ ρL ρR v (hP v hvC (Finset.ne_of_mem_erase hv))
          (fun k hk _ => by simpa [hBdef, hk] using hvC)
      · exact vertexFactor_colShift_of_not B t σ ℓ ρL ρR v
          (fun k hk hBk => hvC (by simpa [hBdef, hk] using hBk))
    have h2 : pairFactor t (colShift B σ) ℓ η = pairFactor t σ ℓ η :=
      funext fun p => pairFactor_colShift B hwf hC t σ ℓ η p
    rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl
      (fun h _ => lineFactor_colShift B hwf hC t σ ℓ η h), h2, hT]
  let P : Assign Γ → Prop := fun σ => ∀ k k', Γ.g.vtx k = N → Γ.g.vtx k' = N →
      (Γ.g.field k).quarkLike = true → (Γ.g.field k').quarkLike = true →
      col3 (Γ.g.field k) (σ k).2 = col3 (Γ.g.field k') (σ k').2
  have hz : ∀ σ, ¬ P σ → body σ = 0 := by
    intro σ hn
    simp only [P, not_forall] at hn
    obtain ⟨k, k', a, b, c, d, e⟩ := hn
    simp only [hbody]
    rw [mul_assoc (∏ v, _), hcol σ k k' a b c d e, zero_mul]
  have hPs : ∀ σ, ¬ P σ → ¬ P (colShift B σ) := by
    intro σ hn hs
    refine hn fun k k' a b c d => ?_
    have := hs k k' a b c d
    have r : ∀ z, Γ.g.vtx z = N → (Γ.g.field z).quarkLike = true → colPerm B z = finRotate 3 :=
      fun z hz hq => by simp [colPerm, hBdef, hz, hNC, hq]
    rw [col_colShift, col_colShift, r k a c, r k' b d] at this
    exact (finRotate 3).injective this
  have horbit : ∀ σ, body σ + body (colShift B σ) + body (colShift B (colShift B σ)) = 0 := by
    intro σ
    by_cases hc : P σ
    · rw [hsplit, hsplit, hsplit]
      simp only [hX]
      rw [← add_mul, ← add_mul]
      rw [vertexFactor_colShift_qqg_sum B t σ ℓ ρL ρR N hN
        (fun k hk _ => by simpa [hBdef, hk] using hNC) hc, zero_mul]
    · rw [hz σ hc, hz _ (hPs σ hc), hz _ (hPs _ (hPs σ hc))]
      ring
  have hsum : ∀ g : Assign Γ → ℂ, ∑ σ, g (colShift B σ) = ∑ σ, g σ := fun g =>
    Function.Bijective.sum_comp (colShift_bijective B) g
  have h3 : (3 : ℂ) * ∑ σ, body σ = 0 := by
    calc (3 : ℂ) * ∑ σ, body σ
        = ∑ σ, body σ + ∑ σ, body (colShift B σ) + ∑ σ, body (colShift B (colShift B σ)) := by
          rw [hsum body, hsum (fun σ => body (colShift B σ)), hsum body]; ring
      _ = 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun σ _ => horbit σ
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- **[P5.V.d2]** A closed quark loop through one `qqg` vertex `N` and at most one photon vertex
`P` (`P = N` for a self-contraction): the outgoing quark half-edges are `a` at `N` and `b` at `P`,
with partners at `P` and `N`. The four-dimensional pre-integrand of a DIS term with quark pair
projections vanishes (`Tr tᵃ = 0`). -/
theorem preIntegrand_eq_zero_of_quarkLoop (hwf : Γ.g.WellFormed) (t : Term Γ)
    (hpdf : t.kin.pdf = none) (hpq : PairQuark t) {N P : Fin Γ.g.nV} {f : Fin nf}
    (hN : Γ.g.kind N = .qqg f) (hP : P = N ∨ (Γ.g.kind P).photonFlavor.isSome)
    {a b : Fin Γ.g.nH} (ha : Γ.g.vtx a = N) (hb : Γ.g.vtx b = P)
    (hpa : Γ.g.vtx (Γ.g.pair a) = P) (hpb : Γ.g.vtx (Γ.g.pair b) = N)
    (hqa : (Γ.g.field a).quarkLike = true) (hqb : (Γ.g.field b).quarkLike = true)
    (hNq : ∀ k, Γ.g.vtx k = N → (Γ.g.field k).quarkLike = true → k = a ∨ k = Γ.g.pair b)
    (hPq : ∀ k, Γ.g.vtx k = P → (Γ.g.field k).quarkLike = true → k = b ∨ k = Γ.g.pair a)
    (L : FullLoop Γ) (η : ℝ) : preIntegrand t L η = 0 := by
  have hql : ∀ x, (Γ.g.field (Γ.g.pair x)).quarkLike = (Γ.g.field x).quarkLike := fun x => by
    rw [hwf.dual, FieldKind.quarkLike_dual]
  let C : Fin Γ.g.nV → Prop := fun w => w = N ∨ w = P
  have hCT : ∀ w, C w → Γ.g.kind w ≠ .target := by
    rintro w (rfl | rfl) h
    · rw [hN] at h; cases h
    · rcases hP with e | e
      · rw [e, hN] at h; cases h
      · rw [h] at e; simp at e
  have hC1 : ∀ k, (Γ.g.field k).quarkLike = true → C (Γ.g.vtx k) →
      C (Γ.g.vtx (Γ.g.pair k)) := by
    rintro k hq (h | h)
    · rcases hNq k h hq with rfl | rfl
      · exact Or.inr hpa
      · rw [Γ.g.pair_invol]; exact Or.inr hb
    · rcases hPq k h hq with rfl | rfl
      · exact Or.inl hpb
      · rw [Γ.g.pair_invol]; exact Or.inl ha
  have hC : ∀ k, (Γ.g.field k).quarkLike = true →
      (C (Γ.g.vtx (Γ.g.pair k)) ↔ C (Γ.g.vtx k)) := fun k hq =>
    ⟨fun h => by have := hC1 _ (by rw [hql]; exact hq) h; rwa [Γ.g.pair_invol] at this,
      hC1 k hq⟩
  have hpdf' : t.factorTerm.kin.pdf = none := hpdf
  have hpp : ∀ hL hR, PairProj.gluon hL hR ∈ t.factorTerm.pairProj →
      (Γ.g.field hL).quarkLike = false ∧ (Γ.g.field hR).quarkLike = false := fun hL hR h => by
    obtain ⟨_, _, e, -⟩ := hpq _ h
    cases e
  unfold preIntegrand
  generalize t.factorTerm = s at hpdf' hpp ⊢
  simp only [hpdf']
  have hcol : ∀ (ρL ρR : Fin 4) (σ : Assign Γ) (k k' : Fin Γ.g.nH), Γ.g.vtx k = N →
      Γ.g.vtx k' = N → (Γ.g.field k).quarkLike = true → (Γ.g.field k').quarkLike = true →
      col3 (Γ.g.field k) (σ k).2 ≠ col3 (Γ.g.field k') (σ k').2 →
      (∏ v, vertexFactor s σ L ρL ρR v) *
        ((∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges s),
          lineFactor s σ L η h) * (s.pairProj.map (pairFactor s σ L η)).prod) = 0 := by
    intro ρL ρR σ k k' hk hk' q q' hne
    by_cases h1 : col3 (Γ.g.field a) (σ a).2 = col3 (Γ.g.field (Γ.g.pair a)) (σ (Γ.g.pair a)).2
    swap
    · rw [linesPairs_eq_zero_of_col hwf s σ L η hpp hqa h1, mul_zero]
    by_cases h2 : col3 (Γ.g.field b) (σ b).2 = col3 (Γ.g.field (Γ.g.pair b)) (σ (Γ.g.pair b)).2
    swap
    · rw [linesPairs_eq_zero_of_col hwf s σ L η hpp hqb h2, mul_zero]
    have h3 : (∏ v, vertexFactor s σ L ρL ρR v) ≠ 0 →
        col3 (Γ.g.field b) (σ b).2 = col3 (Γ.g.field (Γ.g.pair a)) (σ (Γ.g.pair a)).2 := by
      intro h0
      rcases hP with e | e
      · -- self-contraction: `b` sits at `N`, so it is `a` or its own partner
        rcases hNq b (hb.trans e) hqb with r | r
        · rw [r, h1]
        · exact absurd r.symm (hwf.no_external b)
      · obtain ⟨hO, hI, vO, vI, ⟨g, fO, fI⟩, hc⟩ := vertexFactor_photon_ne_zero s σ L ρL ρR P e
          (fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ P) h))
        have hOI : hO ≠ hI := fun h => by rw [h, fI] at fO; exact absurd fO (by simp)
        rcases hPq hO vO (by rw [fO]; rfl) with rfl | rfl <;>
          rcases hPq hI vI (by rw [fI]; rfl) with rfl | rfl
        · exact absurd rfl hOI
        · exact hc
        · exact hc.symm
        · exact absurd rfl hOI
    by_cases h0 : (∏ v, vertexFactor s σ L ρL ρR v) = 0
    · rw [h0, zero_mul]
    exfalso
    have h4 := h1.trans ((h3 h0).symm.trans h2)
    rcases hNq k hk q with rfl | rfl <;> rcases hNq k' hk' q' with rfl | rfl
    exacts [hne rfl, hne h4, hne h4.symm, hne rfl]
  have hPh : ∀ w, C w → w ≠ N → (Γ.g.kind w).photonFlavor.isSome := by
    rintro w (rfl | rfl) hw
    · exact absurd rfl hw
    · exact hP.resolve_left hw
  rcases hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · have h0 : ∀ ρL ρR, ∑ σ : Assign Γ, (∏ v, vertexFactor s σ L ρL ρR v) *
        (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges s),
          lineFactor s σ L η h) * (s.pairProj.map (pairFactor s σ L η)).prod = 0 :=
      fun ρL ρR => by
        simpa using sum_quarkLoop_eq_zero hwf s L η ρL ρR C (Or.inl rfl) hN hPh hC (hcol ρL ρR)
          (fun _ => 1) (fun _ => rfl)
    simp [h0]
  · have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    have hT : ∀ σ, targetFactor t (colShift (fun k => C (Γ.g.vtx k)) σ) L vT =
        targetFactor t σ L vT := by
      intro σ
      unfold targetFactor
      refine congrArg (_ * ·) (targetFactorOn_congr t L _ fun k hk =>
        colShift_of_not _ σ fun h => ?_)
      have hk' : Γ.g.vtx k = vT := by
        have hmem := (mem_targetFactorEdges t vT k).mp hk
        simpa [hList] using hmem
      exact hCT _ h (hk' ▸ hvT')
    have h0 : ∀ ρL ρR, ∑ σ : Assign Γ, (∏ v, vertexFactor s σ L ρL ρR v) *
        (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges s),
          lineFactor s σ L η h) * (s.pairProj.map (pairFactor s σ L η)).prod *
          targetFactor t σ L vT = 0 :=
      fun ρL ρR => sum_quarkLoop_eq_zero hwf s L η ρL ρR C (Or.inl rfl) hN hPh hC (hcol ρL ρR)
        (fun σ => targetFactor t σ L vT) hT
    simp [h0]

/-! ### The same graphs in `d` dimensions: the loop is off the target's chain -/

/-- **[P5.V.d2]** The walk along the fermion flow never enters a set of vertices closed under
quark lines. -/
theorem vtx_notMem_of_mem_walkQuark (C : Fin Γ.g.nV → Prop)
    (hC : ∀ k, (Γ.g.field k).quarkLike = true → (C (Γ.g.vtx (Γ.g.pair k)) ↔ C (Γ.g.vtx k))) :
    ∀ (n : ℕ) (h : Fin Γ.g.nH), ¬ C (Γ.g.vtx h) → ∀ q ∈ walkQuark n h, ¬ C (Γ.g.vtx q)
  | 0, _, _, q, hq => by simp [walkQuark] at hq
  | n + 1, h, hh, q, hq => by
    rcases e : nextQuark h with _ | h'
    · simp [walkQuark, e] at hq
    have hv : ¬ C (Γ.g.vtx h') := by
      unfold nextQuark at e
      dsimp only at e
      split at e
      · cases e
      split at e
      · rename_i g hg
        unfold findField at e
        have hm := List.mem_of_getElem? e
        simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        rw [hm.1]
        exact fun h1 => hh ((hC h (by rw [hg]; rfl)).mp h1)
      · cases e
    simp only [walkQuark, e, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hv
    · exact vtx_notMem_of_mem_walkQuark C hC n h' hv q hq

/-- **[P5.V.d2]** A vertex on a set closed under quark lines that avoids the target is off the
open chain [GE.E24], so there is no open chain. -/
theorem openChain_eq_none_of_closed (t : Term Γ) (C : Fin Γ.g.nV → Prop)
    (hC : ∀ k, (Γ.g.field k).quarkLike = true → (C (Γ.g.vtx (Γ.g.pair k)) ↔ C (Γ.g.vtx k)))
    (hCT : ∀ w, C w → Γ.g.kind w ≠ .target) {w : Fin Γ.g.nV} (hw : C w) :
    openChain t = none := by
  unfold openChain
  split
  · rfl
  rename_i vT hvT
  have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  split
  · rfl
  rename_i h0 hh0
  rw [ite_eq_right_iff]
  intro h
  exfalso
  have hall := (Bool.and_eq_true _ _ ▸ h).2
  rw [List.all_eq_true] at hall
  have := hall w (List.mem_finRange w)
  have hv0 : Γ.g.vtx h0 = vT := by
    have := List.mem_of_find?_eq_some hh0
    simpa [hList] using this
  have hoff := vtx_notMem_of_mem_walkQuark C hC Γ.g.nH h0
    (fun h => hCT _ h (hv0 ▸ hvT'))
  simp only [List.tail_cons, Bool.or_eq_true, beq_iff_eq, hCT w hw, false_or, Bool.and_eq_true,
    List.any_eq_true] at this
  obtain ⟨⟨q, hq, hqw⟩, -⟩ := this
  exact hoff q hq (hqw ▸ hw)

/-- **[P5.V.d2]** As `openChain_eq_none_of_closed`, for the chains [GE.E24n]. -/
theorem openChains_eq_none_of_closed (t : Term Γ) (C : Fin Γ.g.nV → Prop)
    (hC : ∀ k, (Γ.g.field k).quarkLike = true → (C (Γ.g.vtx (Γ.g.pair k)) ↔ C (Γ.g.vtx k)))
    (hCT : ∀ w, C w → Γ.g.kind w ≠ .target) {w : Fin Γ.g.nV} (hw : C w) :
    openChains t = none := by
  unfold openChains
  split
  · rfl
  rename_i vT hvT
  have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  rw [ite_eq_right_iff]
  intro h
  exfalso
  have hall := (Bool.and_eq_true _ _ ▸ h).2
  rw [List.all_eq_true] at hall
  have := hall w (List.mem_finRange w)
  simp only [Bool.or_eq_true, beq_iff_eq, hCT w hw, false_or, Bool.and_eq_true,
    List.any_eq_true, List.mem_map, List.mem_filter] at this
  obtain ⟨⟨hs, ⟨h0, ⟨hh0, -⟩, rfl⟩, q, hq, hqw⟩, -⟩ := this
  have hv0 : Γ.g.vtx h0 = vT := by simpa [hList] using hh0
  exact vtx_notMem_of_mem_walkQuark C hC Γ.g.nH h0 (fun h => hCT _ h (hv0 ▸ hvT')) q
    (by simpa using hq) (hqw ▸ hw)

/-- **[P5.V.d2]** The `d`-dimensional pre-integrand [GE.E26] vanishes on a graph with a closed
quark loop off the target's chain and no target gluon. The evaluator gives `0` because the loop is
outside its chain scope; for the loops of `preIntegrand_eq_zero_of_quarkLoop` this agrees with the
colour trace `Tr tᵃ = 0`. -/
theorem preIntegrandD_eq_zero_of_closed (t : Term Γ) (hpdf : t.kin.pdf = none)
    (C : Fin Γ.g.nV → Prop)
    (hC : ∀ k, (Γ.g.field k).quarkLike = true → (C (Γ.g.vtx (Γ.g.pair k)) ↔ C (Γ.g.vtx k)))
    (hCT : ∀ w, C w → Γ.g.kind w ≠ .target) {w : Fin Γ.g.nV} (hw : C w)
    (hfed : ∀ h, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target → Γ.g.field h ≠ .gluon)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = 0 := by
  have hpc : pairChain t = none := by
    unfold pairChain
    split
    · rfl
    · rw [openChain_eq_none_of_closed _ C hC hCT hw]
  rw [preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_eq_none_of_closed t C hC hCT hw)]
  simp [preIntegrandMCD, openChains_eq_none_of_closed t C hC hCT hw,
    preIntegrandPPD_of_pairChain_none t hpc (openChainG_eq_none_of_noFed t hfed)]

end GE

variable {th : QCDTheory}

/-- **[P5.V.d2]** A DIS or PDF term whose `d`-dimensional DIS pre-integrand vanishes has
vanishing UV-subtracted dim-reg value `termEvalD − termUVValueD` (radial functional). -/
theorem termEvalD_sub_termUVValueD_eq_zero_of_preIntegrandD {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (h0 : t.kin.pdf = none → ∀ r H η d, GE.preIntegrandD (t.withRes r) H η d = 0) (ε : ℂ) :
    GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε = 0 := by
  by_cases h1 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = true
  · simp only [termUVValueD, h1, ite_true, sub_self]
  · have h1' : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = false := by
      simpa using h1
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at h1'
    obtain ⟨⟨hpc, hpdf⟩, hct⟩ := h1'
    have hU : termUVValueD (th := th) radialDimReg t ε = 0 := by
      exact termUVValueD_radial_eq_zero_of_preIntegrandD t (by simp [hpc, hpdf, hct]) (h0 hpdf) ε
    rw [hU, sub_zero, GE.termEvalD_of_pdfCt_none _ _ hpc]
    exact GE.termEvalDBare_radial_eq_zero t (h0 hpdf) ε

/-- **[P5.V.d2]** Terms of the DIS remainder are DIS terms (no PDF kinematics). -/
theorem supportedTerms_pdf_none (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) :
    ∀ t ∈ spacelikeWitnessSupportedTerms f (regionRemainderExpr th ct T Γ i x Q μr),
      t.kin.pdf = none := by
  classical
  intro t ht
  have ht' := (Finset.mem_filter.mp ht).1
  rcases hR : GE.routing Γ with _ | R
  · rw [regionRemainderExpr_eq_zero_of_routing_none ct T i x Q μr hR] at ht'
    simp at ht'
  · rw [(regionRemainderExpr_support_fields th ct T Γ i x Q μr hR t ht').2.1]
    rfl

/-- **[P5.V.d2]** The witness clause for the order-two tadpole graphs without open input: the
hypothesis `hpe` of `dimRegContinuity_spacelikeWitness_of_tadpole` holds because the pair
projections sit on quark lines (`regionRemainderExpr_pairProj_quark_orderTwo`), while the lines at
a three-gluon or ghost vertex are gluon or ghost lines. -/
theorem dimRegContinuity_spacelikeWitness_of_tadpole'
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf) (s₀ : Fin G.nV → Bool)
    (hD : (⟨G, s₀⟩ : CutGraph th.nf).IsDIS) (hct : ∀ v, (G.kind v).ctOrder = none)
    (htq : ∀ h, G.kind (G.vtx h) = .target →
      ∃ f', G.field h = .quark f' ∨ G.field h = .antiquark f')
    {v u : Fin G.nV} {f' : Fin th.nf} (hvu : v ≠ u) (hv : G.kind v = .qqg f')
    (hu : G.kind u = .ggg ∨ G.kind u = .ghost)
    (hrest : ∀ w, w ≠ v → w ≠ u → (G.kind w).gPower = 0) :
    DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  classical
  refine dimRegContinuity_spacelikeWitness_of_tadpole ren f k i x μr G s₀ hD hct htq hvu hv hu
    hrest fun s Q t ht h hh hm => ?_
  have hP := regionRemainderExpr_pairProj_quark_orderTwo th ren.ct
    (spacelikeQuarkTarget th.nf f) hD hct htq hrest s i x Q μr t (Finset.mem_filter.mp ht).1
  have hq := quarkLike_of_mem_pairEdges (Γ := ⟨G, s⟩) hD.wf (t := t.factorTerm) hP hm
  obtain ⟨sig, hsig⟩ : ∃ sig, (G.kind u).signature = some sig := by
    rcases hu with hu | hu <;> simp [hu, VertexKind.signature]
  have hmem := field_mem_signature_of_isDIS hD h (sig := sig) (by rw [← hsig, ← hh])
  rcases hu with hu | hu <;> rw [hu] at hsig <;>
    simp only [VertexKind.signature, Option.some.injEq] at hsig <;> subst hsig <;>
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem <;>
    revert hq hmem <;> change (G.field h).quarkLike = true → _ <;> cases G.field h <;>
    simp [FieldKind.quarkLike]

end DISFact
