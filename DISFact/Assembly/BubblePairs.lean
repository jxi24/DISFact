import DISFact.Assembly.DimRegTermLimit
import DISFact.Graphs.LowOrderBubbleColor
import DISFact.Regions.TargetTop

/-!
# Gluon pair projections of the remainder terms ([R.15c.1], B61)

The collinear approximation [RG.11.d8] projects gluon pairs only on gluon attachments, so every
gluon pair projection of a term of the remainder expression [R.15c.1.h21] sits on gluon lines.
This is the hypothesis of [R.15c.1.h82] on the pair projections.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {nf : ℕ}

/-- **[R.15c.1.h83]** Gluon pair projections on gluon half-edges (a property of a term). -/
def PairGluonWF {Γ : CutGraph nf} (u : GE.Term Γ) : Prop :=
  ∀ hL hR, GE.PairProj.gluon hL hR ∈ u.pairProj →
    Γ.g.field hL = .gluon ∧ Γ.g.field hR = .gluon

/-- **[R.15c.1.h83] The approximation keeps gluon pair projections on gluon lines:** the gluon
pair it adds joins two gluon attachments [RG.11.d14]. -/
theorem approxTerm_pairGluonWF {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (ht : PairGluonWF t) : ∀ u ∈ (approxTerm A t).support, PairGluonWF u := by
  classical
  have hg : ∀ s g, g ∈ physGluonAttach Γ A s → Γ.g.field g = .gluon := by
    intro s g hgm
    simp only [physGluonAttach, gluonAttach, Finset.mem_filter] at hgm
    exact hgm.1.2
  have hmem : approxTerm A t ∈ Finsupp.supported ℂ ℂ {u | PairGluonWF u} := by
    unfold approxTerm
    split
    · refine Finsupp.single_mem_supported ℂ _ fun hL hR h => ?_
      rcases mem_addPair_pairProj h with h | h
      · exact absurd h (by simp)
      · exact ht hL hR h
    · split_ifs
      · exact Submodule.sum_mem _ fun gl hgl => Submodule.sum_mem _ fun gr hgr =>
          Finsupp.single_mem_supported ℂ _ fun hL hR h => by
            rcases mem_addPair_pairProj h with h | h
            · simp only [GE.PairProj.gluon.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨hg _ _ hgl, hg _ _ hgr⟩
            · exact ht hL hR h
      · exact Finsupp.single_mem_supported ℂ _ (by
          simpa [PairGluonWF, kGluonsExcept, momProj, onShellHard] using ht)
    · exact Finsupp.single_mem_supported ℂ _ (by
        simpa [PairGluonWF, kGluonsExcept, momProj, onShellHard] using ht)
  intro u hu
  exact (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15c.1.h84] Remainder terms keep gluon pair projections on gluon lines** ([R.15c.1.h20]
with [R.15c.1.h83]; the graph term has no pair projection). -/
theorem regionRemainderExpr_pairGluonWF (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) :
    ∀ u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support, PairGluonWF u := by
  set S : AddSubgroup (GE.GraphExpr Γ) :=
    (Finsupp.supported ℂ ℂ {u : GE.Term Γ | PairGluonWF u}).toAddSubgroup
  have hT : ∀ R' : Region Γ, ∀ m ∈ S, (approx T Γ R' x Q).toAddMonoidHom m ∈ S := by
    intro R' m hm
    have hm' : m ∈ Finsupp.supported ℂ ℂ {u : GE.Term Γ | PairGluonWF u} := hm
    change approx T Γ R' x Q m ∈ Finsupp.supported ℂ ℂ _
    rw [approx, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
    have huP : PairGluonWF u := (Finsupp.mem_supported ℂ m).mp hm' hu
    exact (Finsupp.mem_supported ℂ _).2 fun v hv => approxTerm_pairGluonWF R'.A u huP v hv
  have hΓ : GE.disExpr th ct T Γ i x Q μr ∈ S := by
    change _ ∈ Finsupp.supported ℂ ℂ _
    rw [GE.disExpr, hR]
    exact Finsupp.single_mem_supported ℂ _ (by simp [PairGluonWF, GE.Term.base])
  have hmem : regionRemainderExpr th ct T Γ i x Q μr ∈
      Finsupp.supported ℂ ℂ {u : GE.Term Γ | PairGluonWF u} :=
    Subtraction.remainder_mem S _ hT hΓ
  exact fun u hu => (Finsupp.mem_supported ℂ _).mp hmem hu

/-- **[R.15c.1.h180]** At order at most one, a region cannot have gluon attachments on
both hard sides. Each hard end would be an inner vertex carrying a power of the coupling. -/
theorem no_opposite_gluonAttach_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) (r : Region Γ) {gl gr : Fin Γ.g.nH}
    (hl : gl ∈ gluonAttach Γ r.A true) (hr : gr ∈ gluonAttach Γ r.A false) : False := by
  have hardEnd (s : Bool) (e : Fin Γ.g.nH) (he : e ∈ gluonAttach Γ r.A s) :
      Γ.Inner (Γ.g.vtx (Γ.g.pair e)) ∧ Γ.side (Γ.g.vtx (Γ.g.pair e)) = s := by
    simp only [gluonAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    refine ⟨⟨fun ht => he.1.2.1 (r.property.target_mem _ ht), ?_⟩, he.1.2.2⟩
    cases hp : (Γ.g.kind (Γ.g.vtx (Γ.g.pair e))).photonFlavor with
    | none => rfl
    | some f =>
      have hq := CutGraph.isQuarkLike_of_photon hD.wf hp (e := e) rfl
      simp [he.2, CutGraph.isQuarkLike] at hq
  obtain ⟨il, sl⟩ := hardEnd true gl hl
  obtain ⟨ir, sr⟩ := hardEnd false gr hr
  have hne : Γ.g.vtx (Γ.g.pair gl) ≠ Γ.g.vtx (Γ.g.pair gr) := by
    intro h
    simp [h, sr] at sl
  have := GE.two_le_gPower_of_ne hne (hD.one_le_gPower_of_inner il)
    (hD.one_le_gPower_of_inner ir)
  omega

/-- **[R.15c.1.h187]** The quark attachments of a vertex set containing the target have even
total cardinality.
Each hard vertex has even quark degree, and each internal hard quark line contributes twice. -/
private theorem even_card_quarkAttach_of_target_mem {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (A : Finset (Fin Γ.g.nV)) (hA : ∀ v, Γ.g.kind v = .target → v ∈ A) :
    Even ((quarkAttach Γ A true).card + (quarkAttach Γ A false).card) := by
  classical
  let q := Finset.univ.filter fun h => (Γ.g.field h).quarkLike = true
  let hard := q.filter fun h => Γ.g.vtx h ∈ Aᶜ
  have hhard : Even hard.card := by
    rw [show hard.card = _ from
      (Finset.sum_card_fiberwise_eq_card_filter q Aᶜ Γ.g.vtx).symm]
    apply Finset.even_sum
    intro v hv
    have hnt : Γ.g.kind v ≠ .target := fun h => (Finset.mem_compl.mp hv) (hA v h)
    obtain ⟨sig, hs, -⟩ := VertexKind.signature_card_le _ hnt
    have hf : q.filter (fun h => Γ.g.vtx h = v) =
        (Γ.g.halfEdgesAt v).filter fun h => (Γ.g.field h).quarkLike = true := by
      ext h
      simp [q, FGraph.halfEdgesAt, and_comm]
    rw [hf, FGraph.card_filter_quarkLike hD.wf hs (hD.no_pdfOp _), Nat.even_iff]
    exact ((Γ.g.kind v).quarkLike_facts hs (hD.wf.ct_pos v) (hD.no_pdfOp v)).1
  let inside := hard.filter fun h => Γ.g.vtx (Γ.g.pair h) ∉ A
  let boundary := hard.filter fun h => Γ.g.vtx (Γ.g.pair h) ∈ A
  let swap := Function.Involutive.toPerm _ Γ.g.pair_invol
  have hswap (h : Fin Γ.g.nH) : swap h = Γ.g.pair h := rfl
  have hpart : inside.card + boundary.card = hard.card := by
    simpa [inside, boundary] using Finset.card_filter_add_card_filter_not
      (s := hard) (fun h => Γ.g.vtx (Γ.g.pair h) ∉ A)
  have hi : Even inside.card := by
    let smaller := fun h => h < Γ.g.pair h
    have heq : (inside.filter smaller).card = (inside.filter fun h => ¬ smaller h).card := by
      apply Finset.card_equiv swap
      intro h
      have hne := hD.wf.no_external h
      have hlt : h < Γ.g.pair h ↔ ¬ Γ.g.pair h < h := by omega
      simp only [hswap, smaller, inside, hard, q,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Γ.g.pair_invol,
        hD.wf.dual, FieldKind.quarkLike_dual]
      tauto
    have hc := Finset.card_filter_add_card_filter_not (s := inside) smaller
    exact ⟨_, hc.symm.trans (congrArg ((inside.filter smaller).card + ·) heq.symm)⟩
  have hb (s : Bool) : (quarkAttach Γ A s).card =
      (boundary.filter fun h => Γ.side (Γ.g.vtx h) = s).card := by
    apply Finset.card_equiv swap
    intro h
    simp only [hswap, boundary, hard, q, quarkAttach,
      CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Γ.g.pair_invol, hD.wf.dual, FieldKind.quarkLike_dual]
    cases Γ.g.field h <;> simp [CutGraph.isQuarkLike, FieldKind.quarkLike] <;> tauto
  rw [hb true, hb false]
  have hc := Finset.card_filter_add_card_filter_not (s := boundary) (fun h => Γ.side (Γ.g.vtx h) = true)
  simp only [Bool.not_eq_true] at hc
  rw [hc, Nat.even_iff]
  rw [Nat.even_iff] at hi hhard
  omega

/-- **[R.15c.1.h181]** The number of quark attachments on the two sides together is even. -/
theorem even_card_quarkAttach {Γ : CutGraph nf} (hD : Γ.IsDIS) (r : Region Γ) :
    Even ((quarkAttach Γ r.A true).card + (quarkAttach Γ r.A false).card) :=
  even_card_quarkAttach_of_target_mem hD r.A r.property.target_mem

/-- **[R.15c.1.h182]** Each side of a low-order DIS region has exactly one quark attachment.
The two counts are at most one and have even sum. If both vanished, both sides would
have a gluon attachment, excluded by [R.15c.1.h180]. -/
theorem quarkAttach_card_one_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (r : Region Γ) (s : Bool) : (quarkAttach Γ r.A s).card = 1 := by
  have hle (b : Bool) : (quarkAttach Γ r.A b).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    obtain ⟨hx, hqx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hqy⟩ := Finset.mem_filter.mp hy
    exact r.property.attach_one_quark b x hx y hy hqx hqy
  have hg (b : Bool) (hz : (quarkAttach Γ r.A b).card = 0) : (gluonAttach Γ r.A b).Nonempty := by
    obtain ⟨h, hh⟩ := r.property.attach_nonempty b
    have hnq : ¬ CutGraph.isQuarkLike (Γ.g.field h) := by
      intro hq
      have hm : h ∈ quarkAttach Γ r.A b := Finset.mem_filter.mpr ⟨hh, hq⟩
      simp [Finset.card_eq_zero.mp hz] at hm
    have hp := r.property.attach_parton b h hh
    exact ⟨h, Finset.mem_filter.mpr ⟨hh, by
      cases he : Γ.g.field h <;> simp_all [CutGraph.isQuarkLike, CutGraph.isParton]⟩⟩
  have hpos : ¬ ((quarkAttach Γ r.A true).card = 0 ∧ (quarkAttach Γ r.A false).card = 0) := by
    rintro ⟨hl, hr⟩
    obtain ⟨gl, hgl⟩ := hg true hl
    obtain ⟨gr, hgr⟩ := hg false hr
    exact no_opposite_gluonAttach_lowOrder hD hk r hgl hgr
  obtain ⟨n, hn⟩ := even_card_quarkAttach hD r
  have hl := hle true
  have hr := hle false
  cases s <;> omega

/-- **[R.15c.1.h184]** At order at most one, a region is either the target vertex set or
contains the sole inner vertex. In the latter case, every hard vertex is a photon vertex. -/
theorem region_target_or_hard_photon_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) (r : Region Γ) :
    r.A = Finset.univ.filter (fun v => Γ.g.kind v = .target) ∨
      ∀ v ∉ r.A, (Γ.g.kind v).photonFlavor ≠ none := by
  classical
  by_cases h : ∃ a ∈ r.A, Γ.Inner a
  · obtain ⟨a, ha, hi⟩ := h
    right
    intro v hv hp
    have hne : a ≠ v := fun e => hv (e ▸ ha)
    have hvi : Γ.Inner v := ⟨fun ht => hv (r.property.target_mem v ht), hp⟩
    have := GE.two_le_gPower_of_ne hne (hD.one_le_gPower_of_inner hi)
      (hD.one_le_gPower_of_inner hvi)
    omega
  · left
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, r.property.target_mem v⟩
    intro hv
    by_contra hnt
    cases hp : (Γ.g.kind v).photonFlavor with
    | none => exact h ⟨v, hv, hnt, hp⟩
    | some f => exact r.property.current_not_mem v f hp hv

/-- **[R.15c.1.h183a]** At order at most one the quark pairs of any two regions share a half-edge
[RG.11.d7d]: there is at most one inner vertex, on one side of the cut. -/
theorem sharesEnd_quarkAttach_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (r r' : Region Γ) {a b a' b' : Fin Γ.g.nH}
    (hL : quarkAttach Γ r.A true = {a}) (hR : quarkAttach Γ r.A false = {b})
    (hL' : quarkAttach Γ r'.A true = {a'}) (hR' : quarkAttach Γ r'.A false = {b'}) :
    sharesEnd (Γ := Γ) (.quark a b) (.quark a' b') = true := by
  classical
  have photon (S : Region Γ) (v : Fin Γ.g.nV) (hv : v ∈ S.A) : (Γ.g.kind v).photonFlavor = none := by
    cases hp : (Γ.g.kind v).photonFlavor with
    | none => rfl
    | some f => exact absurd hv (S.property.current_not_mem v f hp)
  have uniq (v w : Fin Γ.g.nV) (hv : Γ.Inner v) (hw : Γ.Inner w) : v = w := by
    by_contra hne
    have := GE.two_le_gPower_of_ne hne (hD.one_le_gPower_of_inner hv) (hD.one_le_gPower_of_inner hw)
    omega
  have side (S : Region Γ) : ∃ s₀, ∀ v ∈ S.A,
      v ∉ Finset.univ.filter (fun v => Γ.g.kind v = .target) → Γ.side v = s₀ := by
    have inn (v : Fin Γ.g.nV) (hv : v ∈ S.A)
        (hn : v ∉ Finset.univ.filter (fun v => Γ.g.kind v = .target)) : Γ.Inner v :=
      ⟨fun h => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), photon S v hv⟩
    by_cases h : ∃ w, Γ.Inner w
    · obtain ⟨w, hw⟩ := h
      exact ⟨Γ.side w, fun v hv hn => by rw [uniq v w (inn v hv hn) hw]⟩
    · exact ⟨true, fun v hv hn => absurd ⟨v, inn v hv hn⟩ h⟩
  have sub (S : Region Γ) : Finset.univ.filter (fun v => Γ.g.kind v = .target) ⊆ S.A := fun v hv =>
    S.property.target_mem v (Finset.mem_filter.1 hv).2
  rcases region_target_or_hard_photon_lowOrder hD hk r with h | h
  · obtain ⟨s₀, hs⟩ := side r'
    rw [← h] at hs
    exact sharesEnd_of_side (by rw [h]; exact sub r') hs hL hR hL' hR'
  · rcases region_target_or_hard_photon_lowOrder hD hk r' with h' | h'
    · obtain ⟨s₀, hs⟩ := side r
      rw [← h'] at hs
      rw [sharesEnd_comm]
      exact sharesEnd_of_side (by rw [h']; exact sub r) hs hL' hR' hL hR
    · have e : r.A = r'.A := by
        ext v
        exact ⟨fun hv => by_contra fun hn => h' v hn (photon r v hv),
          fun hv => by_contra fun hn => h v hn (photon r' v hv)⟩
      rw [e, hL'] at hL
      rw [sharesEnd_quark, decide_eq_true_eq]
      exact Or.inl (Finset.singleton_injective hL).symm

/-- **[R.15c.1.h183]** A low-order DIS remainder term is the base graph term or carries
the single quark pair of some region. B65 (n) preserves its ends under further approximations. -/
theorem regionRemainderExpr_pairProj_lowOrder (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (i : StructFn) (x Q μr : ℝ) {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R)
    {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support) :
    u = { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R } ∨
      ∃ (r : Region Γ) (hl hr : Fin Γ.g.nH), u.pairProj = [.quark hl hr] ∧
        hl ∈ quarkAttach Γ r.A true ∧ hr ∈ quarkAttach Γ r.A false := by
  classical
  let projected (ps : List (GE.PairProj Γ)) := ∃ (r : Region Γ) (hl hr : Fin Γ.g.nH),
    ps = [.quark hl hr] ∧ hl ∈ quarkAttach Γ r.A true ∧ hr ∈ quarkAttach Γ r.A false
  let base := { GE.Term.base (GE.disKin th ct T i x Q μr) R with uvSub := GE.uvSubsOf R }
  let P : Set (GE.Term Γ) := {t | t = base ∨ projected t.pairProj}
  let S := Finsupp.supported ℂ ℂ P
  have step (r : Region Γ) (t : GE.Term Γ) (ht : t ∈ P) : approxTerm r.A t ∈ S := by
    obtain ⟨hl, hL⟩ := Finset.card_eq_one.mp (quarkAttach_card_one_lowOrder hD hk r true)
    obtain ⟨hr, hR'⟩ := Finset.card_eq_one.mp (quarkAttach_card_one_lowOrder hD hk r false)
    simp only [approxTerm, hL, hR', Finset.toList_singleton]
    apply Finsupp.single_mem_supported
    right
    change projected (addPair (.quark hl hr) _).pairProj
    rcases ht with h | ⟨r₁, a, b, hp, ha, hb⟩
    · have h0 : t.pairProj = [] := by rw [h]; rfl
      exact ⟨r, hl, hr, addPair_pairProj_of_nil _ h0, by simp [hL], by simp [hR']⟩
    · obtain ⟨a', hA⟩ := Finset.card_eq_one.mp (quarkAttach_card_one_lowOrder hD hk r₁ true)
      obtain ⟨b', hB⟩ := Finset.card_eq_one.mp (quarkAttach_card_one_lowOrder hD hk r₁ false)
      have ea : a = a' := by rw [hA] at ha; exact Finset.mem_singleton.1 ha
      have eb : b = b' := by rw [hB] at hb; exact Finset.mem_singleton.1 hb
      have hs := sharesEnd_quarkAttach_lowOrder hD hk r r₁ hL hR' hA hB
      rw [← ea, ← eb] at hs
      have hm : GE.PairProj.quark a b ∈ t.pairProj := by rw [hp]; exact List.mem_singleton_self _
      exact ⟨r₁, a, b, (addPair_pairProj_of_shared hm hs).trans hp, ha, hb⟩
  have hA (r : Region Γ) (m : GE.GraphExpr Γ) (hm : m ∈ S) : approx T Γ r x Q m ∈ S := by
    rw [approx, Finsupp.linearCombination_apply]
    exact S.sum_mem fun t ht => S.smul_mem _ (step r t ((Finsupp.mem_supported ℂ m).mp hm ht))
  have hbase : GE.disExpr th ct T Γ i x Q μr ∈ S := by
    rw [GE.disExpr, hR]
    exact Finsupp.single_mem_supported ℂ _ (Or.inl rfl)
  have hrem : regionRemainderExpr th ct T Γ i x Q μr ∈ S :=
    Subtraction.remainder_mem S.toAddSubgroup _ hA hbase
  exact (Finsupp.mem_supported ℂ _).mp hrem hu

/-- **[R.15c.1.h185]** When a low-order region contains more than the target, a cut quark
line joins the photon vertices at the hard ends of its two quark attachments. -/
theorem exists_cut_of_quarkAttach_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) (r : Region Γ)
    (hA : r.A ≠ Finset.univ.filter (fun v => Γ.g.kind v = .target))
    {hl hr : Fin Γ.g.nH} (hlmem : hl ∈ quarkAttach Γ r.A true)
    (hrmem : hr ∈ quarkAttach Γ r.A false) :
    ∃ e, Γ.g.vtx e = Γ.g.vtx (Γ.g.pair hl) ∧
      Γ.g.vtx (Γ.g.pair e) = Γ.g.vtx (Γ.g.pair hr) ∧
      Γ.IsCut e ∧ CutGraph.isQuarkLike (Γ.g.field e) := by
  have hp := (region_target_or_hard_photon_lowOrder hD hk r).resolve_left hA
  obtain ⟨fl, fr, vl, vr, hne, hfl, hfr, hsl, hsr, huniq⟩ := hD.currents
  have hard (v : Fin Γ.g.nV) (hv : v ∉ r.A) : v = vl ∨ v = vr := by
    cases hf : (Γ.g.kind v).photonFlavor with
    | none => exact (hp v hv hf).elim
    | some f => exact huniq v f hf
  simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
    true_and] at hlmem hrmem
  have hlv : Γ.g.vtx (Γ.g.pair hl) = vl := by
    refine (hard _ hlmem.1.2.1).resolve_right ?_
    intro h
    have hs := hlmem.1.2.2
    simp [h, hsr] at hs
  have hrv : Γ.g.vtx (Γ.g.pair hr) = vr := by
    refine (hard _ hrmem.1.2.1).resolve_left ?_
    intro h
    have hs := hrmem.1.2.2
    simp [h, hsl] at hs
  have hlA := r.property.current_not_mem vl fl hfl
  have hrA := r.property.current_not_mem vr fr hfr
  have path := r.property.H_connected vl (Finset.mem_compl.mpr hlA) vr (Finset.mem_compl.mpr hrA)
  obtain ⟨a, b, ⟨-, hb, e, hea, heb⟩, hal, hbl⟩ :=
    CutGraph.exists_boundary_step path (· = vl) rfl hne.symm
  have hel := hea.trans hal
  have her := heb.trans ((hard b (Finset.mem_compl.mp hb)).resolve_left hbl)
  refine ⟨e, hel.trans hlv.symm, her.trans hrv.symm, ?_,
    CutGraph.isQuarkLike_of_photon hD.wf hfr her⟩
  exact ⟨fun h => hlA (r.property.target_mem vl (hel ▸ h)),
    fun h => hrA (r.property.target_mem vr (her ▸ h)), by rw [hel, her, hsl, hsr]; decide⟩

/-- **[R.15c.1.h186]** For a low-order region larger than the target, the two hard photon
vertices have exactly the attachment half-edge and the cut half-edge apiece. -/
theorem hard_halfEdges_of_quarkAttach_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) (r : Region Γ)
    (hA : r.A ≠ Finset.univ.filter (fun v => Γ.g.kind v = .target))
    {hl hr : Fin Γ.g.nH} (hlmem : hl ∈ quarkAttach Γ r.A true)
    (hrmem : hr ∈ quarkAttach Γ r.A false) :
    ∃ e, Γ.IsCut e ∧
      Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair hl)) = {Γ.g.pair hl, e} ∧
      Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair hr)) = {Γ.g.pair hr, Γ.g.pair e} := by
  classical
  obtain ⟨e, hL, hR, hcut, -⟩ := exists_cut_of_quarkAttach_lowOrder hD hk r hA hlmem hrmem
  have hp := (region_target_or_hard_photon_lowOrder hD hk r).resolve_left hA
  simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
    true_and] at hlmem hrmem
  have legs (v : Fin Γ.g.nV) (hv : v ∉ r.A) (a b : Fin Γ.g.nH)
      (ha : Γ.g.vtx a = v) (hb : Γ.g.vtx b = v) (hne : a ≠ b) :
      Γ.g.halfEdgesAt v = {a, b} := by
    have hnt : Γ.g.kind v ≠ .target := fun ht => hv (r.property.target_mem v ht)
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ hnt
    have hsigCard := ((Γ.g.kind v).gPower_facts hsig (hD.wf.ct_pos v) (hD.no_pdfOp v)).2.1
      (Option.isSome_iff_ne_none.mpr (hp v hv))
    have hcard : (Γ.g.halfEdgesAt v).card = 2 := by
      rcases hD.wf.signature v sig hsig with h | ⟨f, hf, -⟩
      · rw [← hsigCard, ← h, Multiset.card_map, Finset.card_val]
      · exact absurd hf (hD.no_pdfOp v f)
    have hsub : ({a, b} : Finset _) ⊆ Γ.g.halfEdgesAt v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [FGraph.halfEdgesAt, ha]
      · obtain rfl := Finset.mem_singleton.mp hz
        simp [FGraph.halfEdgesAt, hb]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
  have hneL : Γ.g.pair hl ≠ e := by
    intro he
    have hv := congrArg (Γ.g.vtx ∘ Γ.g.pair) he
    simp only [Function.comp_apply, Γ.g.pair_invol, hR] at hv
    exact hrmem.1.2.1 (hv ▸ hlmem.1.1)
  have hneR : Γ.g.pair hr ≠ Γ.g.pair e := by
    intro he
    have hv := congrArg (Γ.g.vtx ∘ Γ.g.pair) he
    simp only [Function.comp_apply, Γ.g.pair_invol, hL] at hv
    exact hlmem.1.2.1 (hv ▸ hrmem.1.1)
  exact ⟨e, hcut, legs _ hlmem.1.2.1 _ _ rfl hL hneL, legs _ hrmem.1.2.1 _ _ rfl hR hneR⟩

/-- **[R.15c.1.h188]** At least one of the opposite-side quark attachments of a low-order
region ends at the target. Otherwise the uncut attachments would require two inner vertices. -/
theorem quarkAttach_one_at_target_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) (r : Region Γ) {hl hr : Fin Γ.g.nH}
    (hlmem : hl ∈ quarkAttach Γ r.A true) (hrmem : hr ∈ quarkAttach Γ r.A false) :
    Γ.g.kind (Γ.g.vtx hl) = .target ∨ Γ.g.kind (Γ.g.vtx hr) = .target := by
  have inner (s : Bool) {h : Fin Γ.g.nH} (hm : h ∈ quarkAttach Γ r.A s)
      (ht : Γ.g.kind (Γ.g.vtx h) ≠ .target) :
      Γ.Inner (Γ.g.vtx h) ∧ Γ.side (Γ.g.vtx h) = s := by
    obtain ⟨ha, hq⟩ := Finset.mem_filter.mp hm
    have hu := r.property.attach_not_cut s h ha hq
    simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hht : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target :=
      fun ht' => ha.2.1 (r.property.target_mem _ ht')
    have hp : (Γ.g.kind (Γ.g.vtx h)).photonFlavor = none := by
      cases hf : (Γ.g.kind (Γ.g.vtx h)).photonFlavor with
      | none => rfl
      | some f => exact (r.property.current_not_mem _ f hf ha.1).elim
    refine ⟨⟨ht, hp⟩, ?_⟩
    by_contra hs
    exact hu ⟨ht, hht, fun hside => hs (hside.trans ha.2.2)⟩
  by_contra hn
  have hlt := fun hl => hn (Or.inl hl)
  have hrt := fun hr => hn (Or.inr hr)
  obtain ⟨hil, hsl⟩ := inner true hlmem hlt
  obtain ⟨hir, hsr⟩ := inner false hrmem hrt
  have hne : Γ.g.vtx hl ≠ Γ.g.vtx hr := by
    intro he
    simp [he, hsr] at hsl
  have := GE.two_le_gPower_of_ne hne (hD.one_le_gPower_of_inner hil)
    (hD.one_le_gPower_of_inner hir)
  omega

/-- **[R.15c.1.h189]** If a low-order DIS graph has a region, each side has exactly one
quark-like target leg. The parity count applies to the target vertex set itself. -/
theorem targetQuark_card_one_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (r : Region Γ) (s : Bool) :
    ((Γ.targetLegs s).filter fun h => CutGraph.isQuarkLike (Γ.g.field h)).card = 1 := by
  classical
  let A := Finset.univ.filter fun v => Γ.g.kind v = .target
  have hA (v : Fin Γ.g.nV) : v ∈ A ↔ Γ.g.kind v = .target := by simp [A]
  have hlegs (b : Bool) : quarkAttach Γ A b =
      (Γ.targetLegs b).filter fun h => CutGraph.isQuarkLike (Γ.g.field h) := by
    ext h
    simp only [quarkAttach, CutGraph.attachments, CutGraph.targetLegs, Finset.mem_filter,
      Finset.mem_univ, true_and, hA]
    constructor
    · rintro ⟨⟨ht, -, hs⟩, hq⟩
      exact ⟨⟨ht, hs⟩, hq⟩
    · rintro ⟨⟨ht, hs⟩, hq⟩
      exact ⟨⟨ht, hD.wf.no_target_selfloop h ht, hs⟩, hq⟩
  have hle (b : Bool) : (quarkAttach Γ A b).card ≤ 1 := by
    rw [hlegs b, Finset.card_le_one]
    intro h hh h' hh'
    exact r.property.target_one_quark b h (Finset.mem_filter.mp hh).1 h'
      (Finset.mem_filter.mp hh').1 (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hh').2
  obtain ⟨hl, hlmem⟩ := Finset.card_pos.mp (quarkAttach_card_one_lowOrder hD hk r true ▸ Nat.one_pos)
  obtain ⟨hr, hrmem⟩ := Finset.card_pos.mp (quarkAttach_card_one_lowOrder hD hk r false ▸ Nat.one_pos)
  have hpos (b : Bool) {h : Fin Γ.g.nH} (hm : h ∈ quarkAttach Γ r.A b)
      (ht : Γ.g.kind (Γ.g.vtx h) = .target) : 0 < (quarkAttach Γ A b).card := by
    rw [hlegs b]
    apply Finset.card_pos.mpr
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm
    exact ⟨h, Finset.mem_filter.mpr ⟨by simp [CutGraph.targetLegs, ht, hm.1.2.2], hm.2⟩⟩
  obtain ⟨n, hn⟩ := even_card_quarkAttach_of_target_mem hD A (fun v => (hA v).mpr)
  have hleL := hle true
  have hleR := hle false
  rw [← hlegs s]
  rcases quarkAttach_one_at_target_lowOrder hD hk r hlmem hrmem with ht | ht
  · have := hpos true hlmem ht
    cases s <;> omega
  · have := hpos false hrmem ht
    cases s <;> omega

/-- **[R.15c.1.h190]** The target-leg length and species guards of [GE.E24] hold for low-order DIS graphs
with a region: two quark-like legs, with any other legs gluons whose other ends are off the target. -/
theorem openChain_target_guards_lowOrder {Γ : CutGraph nf} (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (r : Region Γ) {vT : Fin Γ.g.nV} (ht : Γ.g.kind vT = .target) :
    ((GE.hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).length = 2 ∧
      ((GE.hList Γ vT).all fun h => match Γ.g.field h with
        | .quark _ | .antiquark _ => true
        | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
        | _ => false) = true := by
  classical
  obtain ⟨t, htgt⟩ := hD.exists_target
  have htarget (v : Fin Γ.g.nV) : Γ.g.kind v = .target ↔ v = vT :=
    (htgt v).trans (by rw [(htgt vT).mp ht])
  constructor
  · let S := (Γ.g.halfEdgesAt vT).filter fun h => (Γ.g.field h).quarkLike = true
    have hs (b : Bool) : (S.filter fun h => Γ.side (Γ.g.vtx (Γ.g.pair h)) = b) =
        (Γ.targetLegs b).filter fun h => CutGraph.isQuarkLike (Γ.g.field h) := by
      ext h
      simp only [S, FGraph.halfEdgesAt, CutGraph.targetLegs, Finset.mem_filter,
        Finset.mem_univ, true_and, htarget]
      cases Γ.g.field h <;> simp [FieldKind.quarkLike, CutGraph.isQuarkLike, and_comm]
    have hc := Finset.card_filter_add_card_filter_not (s := S)
      (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h)) = true)
    simp only [Bool.not_eq_true, hs, targetQuark_card_one_lowOrder hD hk r] at hc
    have hnodup : ((GE.hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).Nodup :=
      ((List.nodup_finRange _).filter _).filter _
    have hset : ((GE.hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).toFinset = S := by
      ext h
      simp [S, FGraph.halfEdgesAt, GE.hList, and_comm]
    rw [← List.toFinset_card_of_nodup hnodup, hset, ← hc]
  · rw [List.all_eq_true]
    intro h hh
    have hv : Γ.g.vtx h = vT := by simpa [GE.hList] using hh
    have ht' := (htarget _).mpr hv
    have hg := r.property.target_no_ghost (Γ.side (Γ.g.vtx (Γ.g.pair h))) h
      (by simp [CutGraph.targetLegs, ht'])
    have he := hD.leg_ne_eikonal ht'
    have hn := hD.wf.no_target_selfloop h ht'
    cases hf : Γ.g.field h <;> simp_all [CutGraph.isGhostLike]

end DISFact
