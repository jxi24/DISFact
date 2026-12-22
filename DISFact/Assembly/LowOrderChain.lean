import DISFact.Graphs.LowOrderBubble
import DISFact.Assembly.BubblePairs
import DISFact.Graphs.BridgeSpin

/-!
# Quark-chain coverage for low-order DIS graphs
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15c.1.h191]** At order at most one, every non-target vertex is a current or a
quark-gluon vertex. An inner vertex with only gluon and ghost legs cannot reach a current
without passing through the target. -/
theorem lowOrder_nonTarget_kind (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {v : Fin Γ.g.nV} (hv : Γ.g.kind v ≠ .target) :
    ∃ f, Γ.g.kind v = .current f ∨ Γ.g.kind v = .qqg f := by
  have hbad (hi : Γ.Inner v) (hq : ∀ h, Γ.g.vtx h = v →
      ¬ CutGraph.isQuarkLike (Γ.g.field h)) : False := by
    obtain ⟨w, f, hw, hp⟩ := hD.photon_reach v hv
    have hvw : v ≠ w := by
      intro e
      rw [← e, hi.2] at hw
      cases hw
    obtain ⟨a, b, ⟨-, hbt, e, hea, heb⟩, hav, hbv⟩ :=
      CutGraph.exists_boundary_step hp (· = v) rfl hvw.symm
    have hbp : (Γ.g.kind b).photonFlavor ≠ none := by
      intro h
      have := GE.two_le_gPower_of_ne hbv (hD.one_le_gPower_of_inner ⟨hbt, h⟩)
        (hD.one_le_gPower_of_inner hi)
      omega
    cases h : (Γ.g.kind b).photonFlavor with
    | none => exact hbp h
    | some f => exact hq e (hea.trans hav) (CutGraph.isQuarkLike_of_photon hD.wf h heb)
  have hsig (s : Multiset (FieldKind nf)) (hs : (Γ.g.kind v).signature = some s)
      {h : Fin Γ.g.nH} (he : Γ.g.vtx h = v) : Γ.g.field h ∈ s := by
    rcases hD.wf.signature v _ hs with hs' | ⟨a, ha, _⟩
    · rw [← hs']
      exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, he])
    · exact (hD.no_pdfOp _ _ ha).elim
  have hle := (Γ.g.gPower_kind_le v).trans hk
  have hct := hD.wf.ct_pos v
  have heik := hD.no_eikonal v
  have hpdf := hD.no_pdfOp v
  cases hvk : Γ.g.kind v with
  | current f => exact ⟨f, Or.inl rfl⟩
  | qqg f => exact ⟨f, Or.inr rfl⟩
  | ggg =>
    refine (hbad ⟨hv, by simp [hvk, VertexKind.photonFlavor]⟩ fun h he => ?_).elim
    have hf := hsig _ (by rw [hvk]; rfl) he
    simp [CutGraph.isQuarkLike, show Γ.g.field h = .gluon by simpa using hf]
  | ghost =>
    refine (hbad ⟨hv, by simp [hvk, VertexKind.photonFlavor]⟩ fun h he => ?_).elim
    have hf : Γ.g.field h ∈ ({.ghost, .antighost, .gluon} : Multiset (FieldKind nf)) :=
      hsig _ (by rw [hvk]; rfl) he
    intro hq
    cases hh : Γ.g.field h <;> simp_all [CutGraph.isQuarkLike]
  | _ => simp_all [VertexKind.gPower, VertexKind.ctOrder] <;> omega

/-- **[R.15c.1.h192]** Each non-target vertex has a unique quark and a unique antiquark slot,
of the same flavor. -/
theorem lowOrder_quark_slots (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {v : Fin Γ.g.nV} (hv : Γ.g.kind v ≠ .target) :
    ∃ (f : Fin nf) (q a : Fin Γ.g.nH), Γ.g.vtx q = v ∧ Γ.g.vtx a = v ∧
      Γ.g.field q = .quark f ∧ Γ.g.field a = .antiquark f ∧
      ∀ h, Γ.g.vtx h = v → (Γ.g.field h).quarkLike → h = q ∨ h = a := by
  classical
  obtain ⟨f, hc | hc⟩ := lowOrder_nonTarget_kind hD hk hv
  all_goals
    have hs := hD.wf.signature v _ (by rw [hc]; rfl)
    rcases hs with hs | ⟨b, h, _⟩
    · have hq : FieldKind.quark f ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by rw [hs]; simp
      have ha : FieldKind.antiquark f ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by rw [hs]; simp
      obtain ⟨q, hqv, hq⟩ := Multiset.mem_map.mp hq
      obtain ⟨a, hav, ha⟩ := Multiset.mem_map.mp ha
      have hinj := Multiset.inj_on_of_nodup_map (f := Γ.g.field)
        (s := (Γ.g.halfEdgesAt v).val) (by rw [hs]; simp)
      refine ⟨f, q, a, by simpa [FGraph.halfEdgesAt] using hqv,
        by simpa [FGraph.halfEdgesAt] using hav, hq, ha, fun h hh hlike => ?_⟩
      have hm : h ∈ (Γ.g.halfEdgesAt v).val := by simp [FGraph.halfEdgesAt, hh]
      have hf := Multiset.mem_map_of_mem Γ.g.field hm
      rw [hs] at hf
      rcases (show Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f by
        cases he : Γ.g.field h <;> simp_all [FieldKind.quarkLike]) with he | he
      · exact Or.inl (hinj h hm q hqv (he.trans hq.symm))
      · exact Or.inr (hinj h hm a hav (he.trans ha.symm))
    · exact (hD.no_pdfOp _ _ h).elim

namespace GE

/-- **[R.15c.1.h193]** At a non-target vertex, the quark walk has a unique next edge,
with the same quark flavor as the incoming edge. -/
theorem nextQuark_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {h : Fin Γ.g.nH} {f : Fin nf} (hf : Γ.g.field h = .quark f)
    (ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) :
    ∃ q, nextQuark h = some q ∧ Γ.g.vtx q = Γ.g.vtx (Γ.g.pair h) ∧
      Γ.g.field q = .quark f := by
  obtain ⟨g, q, a, hqv, hav, hq, ha, hu⟩ := lowOrder_quark_slots hD hk ht
  have hp : Γ.g.field (Γ.g.pair h) = .antiquark f := by rw [hD.wf.dual, hf]; rfl
  have hpa : Γ.g.pair h = a := (hu _ rfl (by simp [hp, FieldKind.quarkLike])).resolve_left
    (fun e => by simp [e, hq] at hp)
  have hfg : f = g := by simpa [hpa, ha] using hp.symm
  subst g
  refine ⟨q, ?_, hqv, hq⟩
  rw [nextQuark, ite_eq_right ht, hf]
  unfold findField
  let L := (hList Γ (Γ.g.vtx (Γ.g.pair h))).filter fun j => Γ.g.field j = .quark f
  change L[0]? = some q
  have hm (j : Fin Γ.g.nH) : j ∈ L ↔ j = q := by
    simp only [L, List.mem_filter, hList, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hf⟩
      exact (hu j hv (by simp [hf, FieldKind.quarkLike])).resolve_right
        (fun e => by simp [e, ha] at hf)
    · rintro rfl
      exact ⟨hqv, hq⟩
  have hne : q ∈ L := (hm q).mpr rfl
  revert hm hne
  cases L with
  | nil => simp
  | cons j js =>
    intro hm _
    simpa using (hm j).mp (List.mem_cons_self ..)

/-- **[R.15c.1.h194]** Two quark steps ending at the same half-edge entered its vertex
by the same antiquark slot. Every successful step ends off the target. -/
theorem nextQuark_inj_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {h k q : Fin Γ.g.nH} (hh : nextQuark h = some q) (hks : nextQuark k = some q) :
    h = k ∧ Γ.g.kind (Γ.g.vtx q) ≠ .target := by
  obtain ⟨hhv, f, hhf⟩ := nextQuark_spec' h q hh
  obtain ⟨hkv, g, hkf⟩ := nextQuark_spec' k q hks
  have ht : Γ.g.kind (Γ.g.vtx q) ≠ .target := by
    intro ht
    simp [nextQuark, ← hhv, ht] at hh
  obtain ⟨u, b, a, hbv, hav, hb, ha, hu⟩ := lowOrder_quark_slots hD hk ht
  have ha' (i : Fin Γ.g.nH) (hi : Γ.g.vtx (Γ.g.pair i) = Γ.g.vtx q)
      {p : Fin nf} (hf : Γ.g.field i = .quark p) : Γ.g.pair i = a := by
    have hd : Γ.g.field (Γ.g.pair i) = .antiquark p := by rw [hD.wf.dual, hf]; rfl
    exact (hu _ hi (by simp [hd, FieldKind.quarkLike])).resolve_left
      (fun e => by simp [e, hb] at hd)
  exact ⟨by rw [← Γ.g.pair_invol h, ha' h hhv.symm hhf, ← ha' k hkv.symm hkf,
    Γ.g.pair_invol], ht⟩

/-- **[R.15c.1.h195]** Every half-edge in a walk tail has a predecessor on the walk. -/
theorem walkQuark_exists_pred (n : ℕ) {h q : Fin Γ.g.nH} (hq : q ∈ walkQuark n h) :
    ∃ p ∈ h :: walkQuark n h, nextQuark p = some q := by
  induction n generalizing h with
  | zero => simp [walkQuark] at hq
  | succ n ih =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs] at hq
    | some k =>
      simp only [walkQuark, hs, List.mem_cons] at hq ⊢
      rcases hq with rfl | hq
      · exact ⟨h, Or.inl rfl, hs⟩
      · obtain ⟨p, hp, hps⟩ := ih hq
        exact ⟨p, Or.inr (List.mem_cons.mp hp), hps⟩

/-- **[R.15c.1.h196]** A quark walk at low order has no repeated edge if it does not
return to its starting edge. In particular, a walk starting on the target has no repeats. -/
theorem walkQuark_nodup_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (n : ℕ)
    {h : Fin Γ.g.nH} (hh : h ∉ walkQuark n h) : (h :: walkQuark n h).Nodup := by
  induction n generalizing h with
  | zero => simp [walkQuark]
  | succ n ih =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs]
    | some k =>
      rw [walkQuark, hs] at hh ⊢
      refine List.nodup_cons.mpr ⟨hh, ih fun hk' => ?_⟩
      obtain ⟨p, hp, hps⟩ := walkQuark_exists_pred n hk'
      exact hh ((nextQuark_inj_lowOrder hD hk hps hs).1 ▸ hp)

/-- **[R.15c.1.h197]** A walk that stops before its fuel runs out has a final half-edge
with no next step, and every successful step from the walk stays on it. -/
theorem walkQuark_closed_of_short (n : ℕ) (h : Fin Γ.g.nH)
    (hlen : (walkQuark n h).length < n) :
    (∀ k, (h :: walkQuark n h).getLast? = some k → nextQuark k = none) ∧
    (∀ p ∈ h :: walkQuark n h, ∀ q, nextQuark p = some q → q ∈ h :: walkQuark n h) := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs]
    | some k =>
      simp only [walkQuark, hs, List.length_cons, Nat.succ_lt_succ_iff] at hlen
      obtain ⟨hend, hstep⟩ := ih k hlen
      simp only [walkQuark, hs, List.getLast?_cons_cons]
      refine ⟨hend, fun p hp q hq => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · simp_all
      · exact List.mem_cons_of_mem _ (hstep p hp q hq)

/-- **[R.15c.1.h198]** A low-order quark walk starting at the target is simple, preserves
its flavor, and ends at the target within the half-edge fuel budget. -/
theorem target_walk_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {h : Fin Γ.g.nH} {f : Fin nf} (ht : Γ.g.kind (Γ.g.vtx h) = .target)
    (hf : Γ.g.field h = .quark f) :
    let hs := h :: walkQuark Γ.g.nH h
    hs.Nodup ∧
      (∀ q ∈ hs, Γ.g.field q = .quark f) ∧
      (∀ q, hs.getLast? = some q → Γ.g.kind (Γ.g.vtx (Γ.g.pair q)) = .target) ∧
      (∀ p ∈ hs, ∀ q, nextQuark p = some q → q ∈ hs) := by
  have hn : h ∉ walkQuark Γ.g.nH h := by
    intro hm
    obtain ⟨p, _, hp⟩ := walkQuark_exists_pred _ hm
    exact (nextQuark_inj_lowOrder hD hk hp hp).2 ht
  have hd := walkQuark_nodup_lowOrder hD hk _ hn
  have hlen := hd.length_le_of_subset (l₂ := List.finRange Γ.g.nH) fun x _ => List.mem_finRange x
  simp only [List.length_cons, List.length_finRange] at hlen
  obtain ⟨hend, hstep⟩ := walkQuark_closed_of_short Γ.g.nH h (by omega)
  have hfl (n : ℕ) (a : Fin Γ.g.nH) (ha : Γ.g.field a = .quark f) :
      ∀ q ∈ a :: walkQuark n a, Γ.g.field q = .quark f := by
    induction n generalizing a with
    | zero => simpa [walkQuark] using ha
    | succ n ih =>
      by_cases ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) = .target
      · simpa [walkQuark, nextQuark, ht] using ha
      · obtain ⟨b, hb, _, hbf⟩ := nextQuark_lowOrder hD hk ha ht
        intro q hq
        rw [walkQuark, hb] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ha
        · exact ih b hbf q hq
  refine ⟨hd, hfl _ _ hf, fun q hq => ?_, hstep⟩
  by_contra ht'
  obtain ⟨b, hb, _, _⟩ := nextQuark_lowOrder hD hk
    (hfl _ _ hf q (List.mem_of_getLast? hq)) ht'
  rw [hend q hq] at hb
  cases hb

/-- **[R.15c.1.h199]** Off the photon bubble, every quark half-edge belongs to a walk from
the target. Uncovered quark lines would give a conserved circulation vanishing at the target. -/
theorem quark_mem_target_walk_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {q : Fin Γ.g.nH} {f : Fin nf}
    (hq : Γ.g.field q = .quark f) :
    ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      Γ.g.field h = .quark f ∧ q ∈ h :: walkQuark Γ.g.nH h := by
  classical
  let P (q : Fin Γ.g.nH) := ∃ (h : Fin Γ.g.nH) (g : Fin nf),
    Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .quark g ∧ q ∈ h :: walkQuark Γ.g.nH h
  let c (h : Fin Γ.g.nH) : ℚ := if P h then 0 else 1
  let flow (h : Fin Γ.g.nH) : ℚ :=
    match Γ.g.field h with
    | .quark _ => c h
    | .antiquark _ => -c (Γ.g.pair h)
    | _ => 0
  have hclosed {p j : Fin Γ.g.nH} (hs : nextQuark p = some j) : P p ↔ P j := by
    constructor
    · rintro ⟨h, g, ht, hf, hm⟩
      exact ⟨h, g, ht, hf, (target_walk_lowOrder hD hk ht hf).2.2.2 p hm j hs⟩
    · rintro ⟨h, g, ht, hf, hm⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ((nextQuark_inj_lowOrder hD hk hs hs).2 ht).elim
      · obtain ⟨k, hkm, hks⟩ := walkQuark_exists_pred _ hm
        obtain rfl := (nextQuark_inj_lowOrder hD hk hks hs).1
        exact ⟨h, g, ht, hf, hkm⟩
  have hp (h : Fin Γ.g.nH) : flow (Γ.g.pair h) = -flow h := by
    cases he : Γ.g.field h <;> simp [flow, hD.wf.dual, he, FieldKind.dual, Γ.g.pair_invol]
  have hrow (v : Fin Γ.g.nV) (hvt : Γ.g.kind v ≠ .target) :
      ∑ h ∈ Γ.g.halfEdgesAt v, flow h = 0 := by
    obtain ⟨g, b, a, hbv, hav, hb, ha, hu⟩ := lowOrder_quark_slots hD hk hvt
    have hf : Γ.g.field (Γ.g.pair a) = .quark g := by rw [hD.wf.dual, ha]; rfl
    have hv : Γ.g.vtx (Γ.g.pair (Γ.g.pair a)) = v := by rw [Γ.g.pair_invol, hav]
    obtain ⟨k, hks, hkv, hkf⟩ := nextQuark_lowOrder hD hk hf (fun h => hvt (hv ▸ h))
    have hkb : k = b := (hu k (hkv.trans hv) (by simp [hkf, FieldKind.quarkLike])).resolve_right
      (fun e => by simp [e, ha] at hkf)
    have hc : c (Γ.g.pair a) = c b := by simp [c, hclosed (hkb ▸ hks)]
    have hne : b ≠ a := by intro e; simp [e, ha] at hb
    have hz (h : Fin Γ.g.nH) (hm : h ∈ Γ.g.halfEdgesAt v) :
        flow h = (if h = b then c b else 0) + (if h = a then -c b else 0) := by
      by_cases hb' : h = b
      · subst h; simp [flow, hb, hne]
      by_cases ha' : h = a
      · subst h; simp [flow, ha, hne.symm, hc]
      have hnl : ¬ (Γ.g.field h).quarkLike := fun hl =>
        (hu h (by simpa [FGraph.halfEdgesAt] using hm) hl).elim hb' ha'
      cases he : Γ.g.field h <;>
        simp_all [flow, FieldKind.quarkLike]
    rw [Finset.sum_congr rfl hz, Finset.sum_add_distrib]
    simp [FGraph.halfEdgesAt, hbv, hav]
  have hsum : ∑ h, flow h = 0 := by
    have hs : ∑ h, flow (Γ.g.pair h) = ∑ h, flow h :=
      Fintype.sum_equiv (Function.Involutive.toPerm _ Γ.g.pair_invol) _ _ fun _ => rfl
    simp only [hp, Finset.sum_neg_distrib] at hs
    linarith
  obtain ⟨vT, ht⟩ := hD.exists_target
  have htrow : ∑ h ∈ Γ.g.halfEdgesAt vT, flow h = 0 := by
    rw [← hsum, ← Finset.sum_fiberwise Finset.univ Γ.g.vtx flow]
    refine (Finset.sum_eq_single_of_mem (f := fun v => ∑ h ∈ Γ.g.halfEdgesAt v, flow h)
      vT (Finset.mem_univ _) (fun v _ hv => ?_)).symm
    exact hrow v (fun h => hv ((ht v).mp h))
  have htneg (h : Fin Γ.g.nH) (hk : Γ.g.kind (Γ.g.vtx h) = .target) : flow h ≤ 0 := by
    cases hf : Γ.g.field h with
    | quark g =>
      have hP : P h := ⟨h, g, hk, hf, List.mem_cons_self ..⟩
      simp [flow, hf, c, hP]
    | antiquark g => simp only [flow, hf, c]; split <;> norm_num
    | _ => simp [flow, hf]
  have htn (h : Fin Γ.g.nH) (hh : h ∈ Γ.g.halfEdgesAt vT) : flow h ≤ 0 :=
    htneg h ((ht _).mpr (by simpa [FGraph.halfEdgesAt] using hh))
  have hfzero := circulation_eq_zero_lowOrder hD hk hbub flow hp
    (fun v => by
      by_cases h : Γ.g.kind v = .target
      · exact (ht v).mp h ▸ htrow
      · exact hrow v h)
    (fun h hh => (Finset.sum_eq_zero_iff_of_nonpos htn).mp htrow h
      (by simp [FGraph.halfEdgesAt, (ht _).mp hh]))
  have hc0 : c q = 0 := by simpa [flow, hq] using congrFun hfzero q
  have hPq : P q := by by_contra h; simp [c, h] at hc0
  obtain ⟨h, g, ht', hg, hm⟩ := hPq
  have hg' := (target_walk_lowOrder hD hk ht' hg).2.1 q hm
  have : g = f := by simpa [hq] using hg'.symm
  subst g
  exact ⟨h, ht', hg, hm⟩

/-- **[R.15c.1.h201]** In a low-order DIS graph with a region and no photon bubble, the open
chain contains every outgoing quark half-edge and its two ends exhaust the target quark slots. -/
theorem openChain_cover_of_region_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (r : Region Γ) (t : Term Γ)
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) :
    ∃ (h k : Fin Γ.g.nH) (f : Fin nf),
      let hs := h :: walkQuark Γ.g.nH h
      Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.g.field h = .quark f ∧
        openChain t = some hs ∧ hs.getLast? = some k ∧
        (∀ q, (∃ g, Γ.g.field q = .quark g) → q ∈ hs) ∧
        (∀ q, Γ.g.kind (Γ.g.vtx q) = .target → (Γ.g.field q).quarkLike →
          q = h ∨ q = Γ.g.pair k) := by
  classical
  obtain ⟨vT, ht⟩ := hD.exists_target
  have hvT := (ht vT).mpr rfl
  obtain ⟨fl, fr, vl, vr, _, hl, _, _, _, _⟩ := hD.currents
  have hvl : Γ.g.kind vl ≠ .target := by intro e; simp [e, VertexKind.photonFlavor] at hl
  obtain ⟨g, q, _, _, _, hq, _, _⟩ := lowOrder_quark_slots hD hk hvl
  obtain ⟨h, hh, hf, _⟩ := quark_mem_target_walk_lowOrder hD hk hbub hq
  let hs := h :: walkQuark Γ.g.nH h
  have hhs : hs ≠ [] := by simp [hs]
  let k := hs.getLast hhs
  have hlast : hs.getLast? = some k := List.getLast?_eq_some_getLast hhs
  obtain ⟨_, hfields, hend, _⟩ := target_walk_lowOrder hD hk hh hf
  have hkT := hend k hlast
  have hka : Γ.g.field (Γ.g.pair k) = .antiquark g := by
    rw [hD.wf.dual, hfields k (List.mem_of_getLast? hlast)]
    rfl
  have hne : h ≠ Γ.g.pair k := fun e => by simp [e, hka] at hf
  obtain ⟨hcard, hall⟩ := openChain_target_guards_lowOrder hD hk r hvT
  let qs := (hList Γ vT).filter fun j => (Γ.g.field j).quarkLike
  have hqs : qs.toFinset = {h, Γ.g.pair k} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [qs, hList, (ht _).mp hh, hf, FieldKind.quarkLike]
      · simp [qs, hList, (ht _).mp hkT, hka, FieldKind.quarkLike]
    · have hnodup : qs.Nodup := ((List.nodup_finRange _).filter _).filter _
      have hlen : qs.length = 2 := hcard
      rw [List.toFinset_card_of_nodup hnodup, hlen, Finset.card_pair hne]
  have hstart (j : Fin Γ.g.nH) (hj : Γ.g.kind (Γ.g.vtx j) = .target)
      {f : Fin nf} (hf' : Γ.g.field j = .quark f) : j = h := by
    have hm : j ∈ qs.toFinset := by
      simp [qs, hList, (ht _).mp hj, hf', FieldKind.quarkLike]
    rw [hqs] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right fun e => by simp [e, hka] at hf'
  have hmem (q : Fin Γ.g.nH) (hq : ∃ g, Γ.g.field q = .quark g) : q ∈ hs := by
    obtain ⟨g, hg⟩ := hq
    obtain ⟨j, hj, hjf, hm⟩ := quark_mem_target_walk_lowOrder hD hk hbub hg
    obtain rfl := hstart j hj hjf
    exact hm
  have hcover (v : Fin Γ.g.nV) (hv : Γ.g.kind v ≠ .target) :
      ∃ q ∈ hs.tail, Γ.g.vtx q = v := by
    obtain ⟨g, q, _, hqv, _, hq, _, _⟩ := lowOrder_quark_slots hD hk hv
    rcases List.mem_cons.mp (hmem q ⟨g, hq⟩) with rfl | hm
    · exact (hv (hqv ▸ hh)).elim
    · exact ⟨q, hm, hqv⟩
  have hfindT : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT := by
    cases he : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
    | none =>
      have := List.find?_eq_none.mp he vT (List.mem_finRange vT)
      simp [hvT] at this
    | some v =>
      exact congrArg some ((ht v).mp (by simpa using List.find?_some he))
  let isQ := fun j : Fin Γ.g.nH => match Γ.g.field j with | .quark _ => true | _ => false
  have hfind : (hList Γ vT).find? isQ = some h := by
    cases he : (hList Γ vT).find? isQ with
    | none =>
      have := List.find?_eq_none.mp he h (by simp [hList, (ht _).mp hh])
      simp [isQ, hf] at this
    | some j =>
      have hj : Γ.g.vtx j = vT := by simpa [hList] using List.mem_of_find?_eq_some he
      have hjQ := List.find?_some he
      cases hjf : Γ.g.field j <;> simp [isQ, hjf] at hjQ
      exact congrArg some (hstart j (hj.symm ▸ hvT) hjf)
  have hends (q : Fin Γ.g.nH) (hqt : Γ.g.kind (Γ.g.vtx q) = .target)
      (hq : (Γ.g.field q).quarkLike) : q = h ∨ q = Γ.g.pair k := by
    have hm : q ∈ qs.toFinset := by simp [qs, hList, (ht _).mp hqt, hq]
    simpa [hqs] using hm
  have hvertices : ((List.finRange Γ.g.nV).all fun v => Γ.g.kind v == .target ||
      ((hs.tail.any fun j => Γ.g.vtx j == v) &&
        match Γ.g.kind v with
        | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
        | _ => false)) = true := by
    apply List.all_eq_true.mpr
    intro v _
    by_cases hvt : Γ.g.kind v = .target
    · simp [hvt]
    · obtain ⟨q, hqm, hqv⟩ := hcover v hvt
      have hq : (hs.tail.any fun j => Γ.g.vtx j == v) = true :=
        List.any_eq_true.mpr ⟨q, hqm, by simp [hqv]⟩
      obtain ⟨f, hv | hv⟩ := lowOrder_nonTarget_kind hD hk hvt <;> simp [hv, hq]
  refine ⟨h, k, g, hh, hf, ?_, hlast, hmem, hends⟩
  -- Evaluate the guards of [GE.E24] with the unique target quark slot.
  change ((hList Γ vT).find? fun j => match Γ.g.field j with
    | .quark _ => true | _ => false) = some h at hfind
  change ((hList Γ vT).filter fun j => match Γ.g.field j with
    | .quark _ | .antiquark _ => true | _ => false).length = 2 at hcard
  simp only [openChain, hfindT]
  erw [hfind]
  simp only [← show hs = h :: walkQuark Γ.g.nH h from rfl, hp, hpdf, hlast, hkT]
  erw [hcard, hall, hvertices]
  rfl

/-- **[R.15c.1.h200]** A low-order DIS graph with a region, off the photon bubble, has one
open chain covering every non-target vertex. The unprojected DIS term passes [GE.E24]. -/
theorem openChain_of_region_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (r : Region Γ) (t : Term Γ)
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) :
    ∃ (h : Fin Γ.g.nH) (f : Fin nf), Γ.g.kind (Γ.g.vtx h) = .target ∧
      Γ.g.field h = .quark f ∧ openChain t = some (h :: walkQuark Γ.g.nH h) := by
  obtain ⟨h, _, f, ht, hf, hc, _, _, _⟩ :=
    openChain_cover_of_region_lowOrder hD hk hbub r t hp hpdf
  exact ⟨h, f, ht, hf, hc⟩

/-- **[R.15c.1.h202]** Oppositely oriented quark attachments on distinct lines give an ordered
pair of positions on the open chain when one attachment is at the target. -/
theorem pairPosAt_of_target_end_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (r : Region Γ) (t : Term Γ)
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    {ho hi : Fin Γ.g.nH} {fo fi : Fin nf}
    (hqo : Γ.g.field ho = .quark fo) (hqi : Γ.g.field hi = .antiquark fi)
    (hne : ho ≠ Γ.g.pair hi)
    (ht : Γ.g.kind (Γ.g.vtx ho) = .target ∨ Γ.g.kind (Γ.g.vtx hi) = .target) :
    ∃ hs a b, openChain t = some hs ∧ pairPosAt hs ho hi = some (a, b) := by
  obtain ⟨h, k, f, hh, hf, hc, hlast, hmem, hends⟩ :=
    openChain_cover_of_region_lowOrder hD hk hbub r t hp hpdf
  let hs := h :: walkQuark Γ.g.nH h
  have hnd : hs.Nodup := (target_walk_lowOrder hD hk hh hf).1
  have hfk := (target_walk_lowOrder hD hk hh hf).2.1 k (List.mem_of_getLast? hlast)
  have hka : Γ.g.field (Γ.g.pair k) = .antiquark f := by rw [hD.wf.dual, hfk]; rfl
  have hqip : Γ.g.field (Γ.g.pair hi) = .quark fi := by rw [hD.wf.dual, hqi]; rfl
  have hom : ho ∈ hs := hmem ho ⟨fo, hqo⟩
  have him : Γ.g.pair hi ∈ hs := hmem _ ⟨fi, hqip⟩
  have hidx : hs.idxOf ho < hs.idxOf (Γ.g.pair hi) := by
    have hneq : hs.idxOf ho ≠ hs.idxOf (Γ.g.pair hi) :=
      fun he => hne ((List.idxOf_inj hom).mp he)
    rcases ht with hto | hti
    · have hoh := (hends ho hto (by simp [hqo, FieldKind.quarkLike])).resolve_right
        (fun e => by simp [e, hka] at hqo)
      have hz : hs.idxOf ho = 0 := by simp [hs, hoh]
      rw [hz] at hneq ⊢
      exact Nat.pos_of_ne_zero hneq.symm
    · have hik := (hends hi hti (by simp [hqi, FieldKind.quarkLike])).resolve_left
        (fun e => by simp [e, hf] at hqi)
      have hlen : hs.length - 1 < hs.length := by simp [hs]
      change hs.getLast? = some k at hlast
      have hk : hs[hs.length - 1] = k := by
        simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlen,
          Option.some.injEq] using hlast
      have hiidx : hs.idxOf (Γ.g.pair hi) = hs.length - 1 := by
        rw [hik, Γ.g.pair_invol, ← hk, hnd.idxOf_getElem]
      have holt := List.idxOf_lt_length_of_mem hom
      rw [hiidx] at hneq ⊢
      exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt holt) hneq
  exact ⟨hs, hs.idxOf ho, hs.idxOf (Γ.g.pair hi), hc, by simp [pairPosAt, hom, him, hidx]⟩

/-- **[R.15c.1.h203]** The single quark projection of a low-order region is accepted by
[GE.E24u]. Expanded regions have ordered attachment positions on the underlying chain. -/
theorem pairChain_of_region_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (r : Region Γ) (t : Term Γ)
    (hpdf : t.kin.pdf = none) {hl hr : Fin Γ.g.nH} (hp : t.pairProj = [.quark hl hr])
    (hlmem : hl ∈ quarkAttach Γ r.A true) (hrmem : hr ∈ quarkAttach Γ r.A false) :
    ∃ hs, pairChain t = some hs := by
  let u : Term Γ := { t with pairProj := [] }
  have hpdfu : u.kin.pdf = none := hpdf
  have htends := quarkAttach_one_at_target_lowOrder hD hk r hlmem hrmem
  have hL := Finset.mem_filter.mp hlmem
  have hR := Finset.mem_filter.mp hrmem
  simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and] at hL hR
  have hneq : hl ≠ hr := by
    intro he
    simpa [he, hR.1.2.2] using hL.1.2.2
  have hnp : hl ≠ Γ.g.pair hr := fun he => hR.1.2.1 (he ▸ hL.1.1)
  have accept {hs : List (Fin Γ.g.nH)} (hc : openChain u = some hs)
      (ha : pairOnTargets hs t.pairProj = true ∨ (pairCuts hs t.pairProj).isSome = true) :
      pairChain t = some hs := by
    unfold pairChain
    have hne : t.pairProj.isEmpty = false := by simp [hp]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (match openChain u with
      | some hs => if pairOnTargets hs t.pairProj || (pairCuts hs t.pairProj).isSome
        then some hs else none
      | none => none) = some hs
    rw [hc]
    rcases ha with ha | ha <;> simp [ha]
  by_cases hrA : r.A = Finset.univ.filter (fun v => Γ.g.kind v = .target)
  · obtain ⟨h, k, f, _, _, hc, hlast, _, hends⟩ :=
      openChain_cover_of_region_lowOrder hD hk hbub r u rfl hpdfu
    have htL : Γ.g.kind (Γ.g.vtx hl) = .target := by simpa [hrA] using hL.1.1
    have htR : Γ.g.kind (Γ.g.vtx hr) = .target := by simpa [hrA] using hR.1.1
    have hqL : (Γ.g.field hl).quarkLike := by
      cases hf : Γ.g.field hl <;>
        simpa [hf, FieldKind.quarkLike, CutGraph.isQuarkLike] using hL.2
    have hqR : (Γ.g.field hr).quarkLike := by
      cases hf : Γ.g.field hr <;>
        simpa [hf, FieldKind.quarkLike, CutGraph.isQuarkLike] using hR.2
    refine ⟨_, accept hc (Or.inl ?_)⟩
    rcases hends hl htL hqL with heL | heL <;>
      rcases hends hr htR hqR with heR | heR
    · exact (hneq (heL.trans heR.symm)).elim
    · simp [hp, pairOnTargets, hlast, heL, heR]
    · simp [hp, pairOnTargets, hlast, heL, heR]
    · exact (hneq (heL.trans heR.symm)).elim
  · obtain ⟨e, _, hleft, hright⟩ := hard_halfEdges_of_quarkAttach_lowOrder hD hk r hrA hlmem hrmem
    have dualSlots {v : Fin Γ.g.nV} {a b : Fin Γ.g.nH}
        (hv : Γ.g.kind v ≠ .target) (he : Γ.g.halfEdgesAt v = {a, b}) :
        Γ.g.field b = (Γ.g.field a).dual := by
      obtain ⟨f, q, p, hqv, hpv, hq, hp, _⟩ := lowOrder_quark_slots hD hk hv
      have hqm : q = a ∨ q = b := by
        have hm : q ∈ Γ.g.halfEdgesAt v := by simp [FGraph.halfEdgesAt, hqv]
        simpa [he] using hm
      have hpm : p = a ∨ p = b := by
        have hm : p ∈ Γ.g.halfEdgesAt v := by simp [FGraph.halfEdgesAt, hpv]
        simpa [he] using hm
      rcases hqm with rfl | rfl <;> rcases hpm with rfl | rfl <;>
        simp_all [FieldKind.dual]
    have hel := dualSlots (fun hv => hL.1.2.1 (r.property.target_mem _ hv)) hleft
    have her := dualSlots (fun hv => hR.1.2.1 (r.property.target_mem _ hv)) hright
    rw [← hD.wf.dual, Γ.g.pair_invol] at hel her
    have hdual : Γ.g.field hr = (Γ.g.field hl).dual := by
      rw [← her, hD.wf.dual, hel]
    have cuts {hs : List (Fin Γ.g.nH)} {a b : ℕ}
        (hpos : pairPos hs (.quark hl hr) = some (a, b)) :
        (pairCuts hs t.pairProj).isSome = true := by
      simp [hp, pairCuts, hpos, pairNested]
    cases hlf : Γ.g.field hl with
    | quark f =>
      have hrf : Γ.g.field hr = .antiquark f := by simpa [hlf, FieldKind.dual] using hdual
      obtain ⟨hs, a, b, hc, hpos⟩ :=
        pairPosAt_of_target_end_lowOrder hD hk hbub r u rfl hpdfu hlf hrf hnp htends
      exact ⟨hs, accept hc (Or.inr (cuts (by simpa [pairPos, pairFlow, hlf] using hpos)))⟩
    | antiquark f =>
      have hrf : Γ.g.field hr = .quark f := by simpa [hlf, FieldKind.dual] using hdual
      have hnp' : hr ≠ Γ.g.pair hl := fun he => hnp (by rw [he, Γ.g.pair_invol])
      obtain ⟨hs, a, b, hc, hpos⟩ :=
        pairPosAt_of_target_end_lowOrder hD hk hbub r u rfl hpdfu hrf hlf hnp' htends.symm
      exact ⟨hs, accept hc (Or.inr (cuts (by simpa [pairPos, pairFlow, hlf] using hpos)))⟩
    | _ => simp_all [CutGraph.isQuarkLike]

/-- **[R.15c.1.h204]** A low-order DIS graph has only quark-like and gluon lines, and each
gluon line has a target end. -/
theorem line_species_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) :
    (∀ h, (Γ.g.field h).quarkLike ∨ Γ.g.field h = .gluon) ∧
      ∀ h, Γ.g.field h = .gluon →
        Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
  classical
  have slots {h : Fin Γ.g.nH} (hnt : Γ.g.kind (Γ.g.vtx h) ≠ .target) :
      (Γ.g.field h).quarkLike ∨
        Γ.g.field h = .gluon ∧ 0 < (Γ.g.kind (Γ.g.vtx h)).gPower ∧
        ∀ j, Γ.g.vtx j = Γ.g.vtx h → Γ.g.field j = .gluon → j = h := by
    have hm : h ∈ (Γ.g.halfEdgesAt (Γ.g.vtx h)).val := by simp [FGraph.halfEdgesAt]
    have hf := Multiset.mem_map_of_mem Γ.g.field hm
    obtain ⟨f, hs | hs⟩ := lowOrder_nonTarget_kind hD hk hnt
    · rcases hD.wf.signature _ _ (by rw [hs]; rfl) with he | ⟨a, ha, _⟩
      · rw [he] at hf
        exact Or.inl (by
          cases hh : Γ.g.field h <;> simp_all [FieldKind.quarkLike])
      · exact (hD.no_pdfOp _ a ha).elim
    · rcases hD.wf.signature _ _ (by rw [hs]; rfl) with he | ⟨a, ha, _⟩
      · rw [he] at hf
        rcases (show (Γ.g.field h).quarkLike ∨ Γ.g.field h = .gluon by
          cases hh : Γ.g.field h <;> simp_all [FieldKind.quarkLike]) with hq | hg
        · exact Or.inl hq
        · refine Or.inr ⟨hg, by simp [hs, VertexKind.gPower], fun j hj hgj => ?_⟩
          have hinj := Multiset.inj_on_of_nodup_map (f := Γ.g.field)
            (s := (Γ.g.halfEdgesAt (Γ.g.vtx h)).val) (by rw [he]; simp)
          exact hinj j (by simp [FGraph.halfEdgesAt, hj]) h hm (hgj.trans hg.symm)
      · exact (hD.no_pdfOp _ a ha).elim
  refine ⟨fun h => ?_, fun h hf => ?_⟩
  · by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · rcases slots (hD.wf.no_target_selfloop h ht) with hq | ⟨hg, _, _⟩
      · exact Or.inl (by simpa only [hD.wf.dual, FieldKind.quarkLike_dual] using hq)
      · exact Or.inr (by
          rw [hD.wf.dual] at hg
          cases hh : Γ.g.field h <;> simp_all [FieldKind.dual])
    · exact (slots ht).imp id And.left
  · by_contra! ht
    have hfp : Γ.g.field (Γ.g.pair h) = .gluon := by rw [hD.wf.dual, hf]; rfl
    obtain ⟨_, hpos, huniq⟩ := (slots ht.1).resolve_left (by simp [hf, FieldKind.quarkLike])
    obtain ⟨_, hpos', _⟩ :=
      (slots ht.2).resolve_left (by simp [hfp, FieldKind.quarkLike])
    by_cases hv : Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx h
    · exact hD.wf.no_external h (huniq _ hv hfp)
    · have := two_le_gPower_of_ne hv hpos' hpos
      omega

/-- **[R.15c.1.h205]** The gluon lines of a low-order DIS graph are all target lines. -/
theorem innerGluonReps_nil_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) :
    innerGluonReps (Γ := Γ) = [] := by
  rw [innerGluonReps, List.filter_eq_nil_iff]
  intro h hh
  simp only [gluonReps, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq] at hh
  have hf : Γ.g.field h = .gluon := hh.2
  rcases (line_species_lowOrder hD hk).2 h hf with ht | ht <;> simp [ht]

/-- **[R.15c.1.h206]** The number of quark-like slots at the target is twice the number of
outgoing quark slots. Pairing balances the global counts, and each non-target vertex is balanced. -/
theorem target_quark_count_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {vT : Fin Γ.g.nV} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT) :
    ((hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).length =
      2 * ((hList Γ vT).filter fun h => match Γ.g.field h with
        | .quark _ => true | _ => false).length := by
  classical
  let isQ : FieldKind nf → Bool := fun f => match f with | .quark _ => true | _ => false
  let isA : FieldKind nf → Bool := fun f => match f with | .antiquark _ => true | _ => false
  let qs := Finset.univ.filter fun h => isQ (Γ.g.field h)
  let aqs := Finset.univ.filter fun h => isA (Γ.g.field h)
  let qCount := fun v : Fin Γ.g.nV => (qs.filter fun h => Γ.g.vtx h = v).card
  let aCount := fun v : Fin Γ.g.nV => (aqs.filter fun h => Γ.g.vtx h = v).card
  have htot : qs.card = aqs.card := by
    apply Finset.card_equiv (Function.Involutive.toPerm _ Γ.g.pair_invol)
    intro h
    change h ∈ qs ↔ Γ.g.pair h ∈ aqs
    cases hf : Γ.g.field h <;> simp [qs, aqs, hD.wf.dual, hf, isQ, isA, FieldKind.dual]
  have hfiber (s : Finset (Fin Γ.g.nH)) :
      ∑ v : Fin Γ.g.nV, (s.filter fun h => Γ.g.vtx h = v).card = s.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter s Finset.univ Γ.g.vtx
  have hcount (p : FieldKind nf → Bool) (v : Fin Γ.g.nV) :
      ((Γ.g.halfEdgesAt v).val.map Γ.g.field).countP (fun f => p f = true) =
        ((Finset.univ.filter fun h => p (Γ.g.field h)).filter fun h => Γ.g.vtx h = v).card := by
    rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
    congr 1
    ext h
    simp [FGraph.halfEdgesAt, and_comm]
  have hlocal (v : Fin Γ.g.nV) (hv : v ≠ vT) : qCount v = aCount v := by
    change (qs.filter fun h => Γ.g.vtx h = v).card = (aqs.filter fun h => Γ.g.vtx h = v).card
    rw [← hcount isQ v, ← hcount isA v]
    obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk (fun he => hv ((ht _).mp he))
    all_goals
      rcases hD.wf.signature v _ (by rw [hf]; rfl) with he | ⟨a, ha, _⟩
      · rw [he]
        simp [isQ, isA, Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      · exact (hD.no_pdfOp _ a ha).elim
  have htotal : ∑ v, qCount v = ∑ v, aCount v := (hfiber qs).trans (htot.trans (hfiber aqs).symm)
  have hrest : ∑ v ∈ Finset.univ.erase vT, qCount v =
      ∑ v ∈ Finset.univ.erase vT, aCount v :=
    Finset.sum_congr rfl fun v hv => hlocal v (Finset.ne_of_mem_erase hv)
  have htcount : qCount vT = aCount vT := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ vT),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ vT), hrest] at htotal
    exact Nat.add_left_cancel htotal
  have hlToSet (p : FieldKind nf → Bool) :
      ((hList Γ vT).filter fun h => p (Γ.g.field h)).toFinset =
        (Finset.univ.filter fun h => p (Γ.g.field h)).filter fun h => Γ.g.vtx h = vT := by
    ext h
    simp [hList, and_comm]
  have hnodup (p : FieldKind nf → Bool) :
      ((hList Γ vT).filter fun h => p (Γ.g.field h)).Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  have hu : ((hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).toFinset =
      (qs.filter fun h => Γ.g.vtx h = vT) ∪ (aqs.filter fun h => Γ.g.vtx h = vT) := by
    rw [hlToSet]
    ext h
    simp only [qs, aqs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hf : Γ.g.field h <;> simp [isQ, isA, FieldKind.quarkLike]
  have hd : Disjoint (qs.filter fun h => Γ.g.vtx h = vT) (aqs.filter fun h => Γ.g.vtx h = vT) := by
    rw [Finset.disjoint_left]
    intro h hq ha
    cases hf : Γ.g.field h <;> simp_all [qs, aqs, isQ, isA]
  change ((hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).length =
    2 * ((hList Γ vT).filter fun h => isQ (Γ.g.field h)).length
  rw [← List.toFinset_card_of_nodup (hnodup FieldKind.quarkLike),
    ← List.toFinset_card_of_nodup (hnodup isQ), hu, Finset.card_union_of_disjoint hd, hlToSet]
  change qCount vT + aCount vT = 2 * qCount vT
  omega

/-- **[R.15c.1.h207]** For every unprojected low-order DIS term off the photon bubble, the
chains enumerated by [GE.E24n] cover all non-target vertices and pass its guards. -/
theorem openChains_of_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (t : Term Γ) (hp : t.pairProj = [])
    (hpdf : t.kin.pdf = none) : ∃ hss, openChains t = some hss := by
  obtain ⟨vT, ht⟩ := hD.exists_target
  have hvT := (ht vT).mpr rfl
  have hfindT : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT := by
    cases he : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
    | none => simpa [hvT] using List.find?_eq_none.mp he vT (List.mem_finRange vT)
    | some v => exact congrArg some ((ht v).mp (by simpa using List.find?_some he))
  let isQ : Fin Γ.g.nH → Bool := fun h => match Γ.g.field h with
    | .quark _ => true | _ => false
  let starts := (hList Γ vT).filter isQ
  let hss := starts.map fun h => h :: walkQuark Γ.g.nH h
  have start_mem (h : Fin Γ.g.nH) : h ∈ starts ↔
      Γ.g.kind (Γ.g.vtx h) = .target ∧ ∃ f, Γ.g.field h = .quark f := by
    simp only [starts, hList, List.mem_filter, List.mem_finRange, true_and,
      ← ht (Γ.g.vtx h)]
    cases hf : Γ.g.field h <;> simp [isQ, hf]
  have cover (v : Fin Γ.g.nV) (hv : Γ.g.kind v ≠ .target) :
      ∃ hs ∈ hss, ∃ q ∈ hs.tail, Γ.g.vtx q = v := by
    obtain ⟨f, q, _, hqv, _, hqf, _, _⟩ := lowOrder_quark_slots hD hk hv
    obtain ⟨h, hh, hf, hqm⟩ := quark_mem_target_walk_lowOrder hD hk hbub hqf
    have hstart : h ∈ starts := (start_mem h).mpr ⟨hh, f, hf⟩
    refine ⟨h :: walkQuark Γ.g.nH h, List.mem_map_of_mem hstart, q, ?_, hqv⟩
    rcases List.mem_cons.mp hqm with rfl | hqm
    · exact (hv (hqv ▸ hh)).elim
    · exact hqm
  have hn : starts.isEmpty = false := by
    obtain ⟨fl, fr, vl, vr, _, hl, _, _, _, _⟩ := hD.currents
    have hvl : Γ.g.kind vl ≠ .target := by intro e; simp [e, VertexKind.photonFlavor] at hl
    obtain ⟨hs, hm, _⟩ := cover vl hvl
    obtain ⟨h, hh, _⟩ := List.mem_map.mp hm
    simpa [List.isEmpty_iff] using List.ne_nil_of_mem hh
  have hcount : ((hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).length =
      2 * starts.length := target_quark_count_lowOrder hD hk ht
  have hg : ((hList Γ vT).all fun h => match Γ.g.field h with
      | .quark _ | .antiquark _ => true
      | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
      | _ => false) = true := by
    apply List.all_eq_true.mpr
    intro h hm
    have hh : Γ.g.kind (Γ.g.vtx h) = .target := (ht _).mpr (by simpa [hList] using hm)
    have hnt := hD.wf.no_target_selfloop h hh
    have hs := (line_species_lowOrder hD hk).1 h
    cases hf : Γ.g.field h <;> simp_all [FieldKind.quarkLike]
  have hlast : (hss.all fun hs => match hs.getLast? with
      | some k => Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) == .target
      | none => false) = true := by
    apply List.all_eq_true.mpr
    intro hs hm
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ht', f, hf⟩ := (start_mem h).mp hh
    have hend := (target_walk_lowOrder hD hk ht' hf).2.2.1
    cases he : (h :: walkQuark Γ.g.nH h).getLast? with
    | none => simp at he
    | some k => simp [hend k he]
  have hcov : ((List.finRange Γ.g.nV).all fun v =>
      Γ.g.kind v == .target ||
        (hss.any (fun hs => hs.tail.any fun h => Γ.g.vtx h == v) &&
          match Γ.g.kind v with
          | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
          | _ => false)) = true := by
    apply List.all_eq_true.mpr
    intro v _
    by_cases hv : Γ.g.kind v = .target
    · simp [hv]
    · obtain ⟨hs, hhs, q, hq, hqv⟩ := cover v hv
      have ha : (hss.any fun hs => hs.tail.any fun j => Γ.g.vtx j == v) = true :=
        List.any_eq_true.mpr ⟨hs, hhs, List.any_eq_true.mpr ⟨q, hq, by simp [hqv]⟩⟩
      obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk hv <;> simp [hf, ha]
  refine ⟨hss, ?_⟩
  simp only [openChains, hfindT]
  change (if (!starts.isEmpty &&
      (((hList Γ vT).filter fun h => (Γ.g.field h).quarkLike).length == 2 * starts.length) &&
      ((hList Γ vT).all fun h => match Γ.g.field h with
        | .quark _ | .antiquark _ => true
        | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
        | _ => false) && t.pairProj.isEmpty && t.kin.pdf.isNone &&
      (hss.all fun hs => match hs.getLast? with
        | some k => Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) == .target
        | none => false) &&
      (innerGluonReps (Γ := Γ)).all (fun h =>
        hss.any fun hs => (hs.tail.any fun j => Γ.g.vtx j == Γ.g.vtx h) &&
          (hs.tail.any fun j => Γ.g.vtx j == Γ.g.vtx (Γ.g.pair h))) &&
      (List.finRange Γ.g.nV).all (fun v => Γ.g.kind v == .target ||
        (hss.any (fun hs => hs.tail.any fun h => Γ.g.vtx h == v) &&
          match Γ.g.kind v with
          | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
          | _ => false)))
      then some hss else none) = some hss
  simp [hn, hcount, hg, hp, hpdf, hlast, innerGluonReps_nil_lowOrder hD hk, hcov]

/-- **[R.15c.1.h208]** Every routing coordinate of a low-order DIS graph off the photon bubble
has a target component. The free minus integrations therefore use ordinary Lebesgue integrals. -/
theorem virtFree_eq_false_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (t : Term Γ) (j : FreeLoop t) :
    virtFree t j = false := by
  classical
  suffices ht : tgtLoop t j.1 = true by simp [virtFree, ht]
  by_contra h
  have hzero (q : Fin Γ.g.nH) (hq : Γ.g.kind (Γ.g.vtx q) = .target) :
      t.route.loopCoeff q j.1 = 0 := by
    by_contra hc
    exact h (List.any_eq_true.mpr ⟨q, List.mem_finRange _, by simp [hq, hc]⟩)
  have hker : (Pi.single j.1 (1 : ℚ)) = 0 :=
    ker_targetRows_lowOrder hD hk hbub t.route _ fun q hq => by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = j.1 <;> simp [hi, hzero q hq]
  have he := congrFun hker j.1
  simp at he

/-- **[R.15c.1.h209]** Every non-final outgoing half-edge in a quark walk has a successor. -/
theorem walkQuark_next_of_mem_dropLast (n : ℕ) {h p : Fin Γ.g.nH}
    (hp : p ∈ (h :: walkQuark n h).dropLast) : ∃ q, nextQuark p = some q := by
  induction n generalizing h with
  | zero => simp [walkQuark] at hp
  | succ n ih =>
    cases he : nextQuark h with
    | none => simp [walkQuark, he] at hp
    | some q =>
      simp only [walkQuark, he, List.dropLast_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨q, he⟩
      · exact ih hp

/-- **[R.15c.1.h210]** The free Dirac labels on a single target walk are the interior
quark junctions together with the non-target ends of the gluon lines. The two lists contain
each free half-edge once. -/
theorem freeHE_target_walk_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {h k : Fin Γ.g.nH} {f : Fin nf} (ht : Γ.g.kind (Γ.g.vtx h) = .target)
    (hf : Γ.g.field h = .quark f)
    (hmem : ∀ q, (∃ g, Γ.g.field q = .quark g) → q ∈ h :: walkQuark Γ.g.nH h)
    (hlast : (h :: walkQuark Γ.g.nH h).getLast? = some k) :
    let hs := h :: walkQuark Γ.g.nH h
    let cs := hs.tail ++ hs.dropLast.map Γ.g.pair
    let gl := (List.finRange Γ.g.nH).filter fun g =>
      Γ.g.kind (Γ.g.vtx g) != .target && Γ.g.field g == .gluon
    freeHE (Γ := Γ) = (gl ++ cs).toFinset ∧ (gl ++ cs).Nodup := by
  classical
  let hs := h :: walkQuark Γ.g.nH h
  let cs := hs.tail ++ hs.dropLast.map Γ.g.pair
  let gl := (List.finRange Γ.g.nH).filter fun g =>
    Γ.g.kind (Γ.g.vtx g) != .target && Γ.g.field g == .gluon
  obtain ⟨hnd, hq, hkT, _⟩ := target_walk_lowOrder hD hk ht hf
  have hQ (j : Fin Γ.g.nH) (hj : j ∈ hs.tail) :
      Γ.g.field j = .quark f ∧ Γ.g.kind (Γ.g.vtx j) ≠ .target := by
    obtain ⟨p, _, hp⟩ := walkQuark_exists_pred _ hj
    exact ⟨hq _ ((List.tail_sublist hs).subset hj), (nextQuark_inj_lowOrder hD hk hp hp).2⟩
  have hA (j : Fin Γ.g.nH) (hj : j ∈ hs.dropLast.map Γ.g.pair) :
      Γ.g.field j = .antiquark f ∧ Γ.g.kind (Γ.g.vtx j) ≠ .target := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    obtain ⟨q, hstep⟩ := walkQuark_next_of_mem_dropLast _ hp
    obtain ⟨hv, _, _⟩ := nextQuark_spec' p q hstep
    exact ⟨by rw [hD.wf.dual, hq _ (List.mem_of_mem_dropLast hp)]; rfl,
      fun he => (nextQuark_inj_lowOrder hD hk hstep hstep).2 (hv.symm ▸ he)⟩
  have hG (j : Fin Γ.g.nH) : j ∈ gl ↔
      Γ.g.kind (Γ.g.vtx j) ≠ .target ∧ Γ.g.field j = .gluon := by simp [gl]
  have hcs (j : Fin Γ.g.nH) : j ∈ cs →
      (Γ.g.field j).quarkLike ∧ Γ.g.kind (Γ.g.vtx j) ≠ .target := by
    intro hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨hfj, hjT⟩ := hQ j hj
      exact ⟨by simp [hfj, FieldKind.quarkLike], hjT⟩
    · obtain ⟨hfj, hjT⟩ := hA j hj
      exact ⟨by simp [hfj, FieldKind.quarkLike], hjT⟩
  constructor
  · ext j
    change j ∈ freeHE ↔ j ∈ (gl ++ cs).toFinset
    rw [List.mem_toFinset, List.mem_append, hG]
    simp only [freeHE, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjt, hspin⟩
      cases he : Γ.g.field j with
      | quark g =>
        rcases List.mem_cons.mp (hmem j ⟨g, he⟩) with rfl | hj
        · exact (hjt ht).elim
        · exact Or.inr (List.mem_append_left _ hj)
      | antiquark g =>
        have hd : Γ.g.field (Γ.g.pair j) = .quark g := by rw [hD.wf.dual, he]; rfl
        have hp := hmem _ ⟨g, hd⟩
        have hne : Γ.g.pair j ≠ k := by
          intro heq
          apply hjt
          rw [← Γ.g.pair_invol j, heq]
          exact hkT _ hlast
        have hpd : Γ.g.pair j ∈ hs.dropLast :=
          List.mem_dropLast_of_mem_of_ne_getLast? hp (by
            rw [show hs.getLast? = some k from hlast]
            exact fun he => hne (Option.some.inj he))
        exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨_, hpd, Γ.g.pair_invol j⟩))
      | gluon => exact Or.inl ⟨hjt, rfl⟩
      | _ => simp [he, isSpinful] at hspin
    · rintro (⟨hjt, hfj⟩ | hj)
      · exact ⟨hjt, by simp [hfj, isSpinful]⟩
      · obtain ⟨hfj, hjt⟩ := hcs j hj
        exact ⟨hjt, by cases he : Γ.g.field j <;> simp_all [FieldKind.quarkLike, isSpinful]⟩
  · change (gl ++ cs).Nodup
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).filter _, ?_, ?_⟩
    · change (hs.tail ++ hs.dropLast.map Γ.g.pair).Nodup
      rw [List.nodup_append]
      refine ⟨hnd.sublist (List.tail_sublist _),
        (hnd.sublist (List.dropLast_sublist _)).map
          (Function.Involutive.injective Γ.g.pair_invol), ?_⟩
      intro j hqj b haj he
      subst b
      have hfj := (hQ j hqj).1
      simpa [hfj] using (hA j haj).1
    · intro j hgj b hcj he
      subst b
      have hg := (hG j).1 hgj
      simpa [hg.2, FieldKind.quarkLike] using (hcs j hcj).1

end GE

namespace Chain

/-- **[R.15c.1.h211]** Eliminating paired Lorentz labels from a word without transverse atoms
leaves only slashed vectors. The length of the label list bounds the number of steps. -/
theorem elimN_labelFree_of_paired {V : Type*} (d : ℂ) (n : ℕ) (t : FTerm V)
    (labels : List ℕ) (hnd : labels.Nodup) (hlen : labels.length ≤ n)
    (hlt : ltCount t.2 = 0) (hc : ∀ a, labelCount a t.2 = if a ∈ labels then 2 else 0) :
    ∀ u ∈ elimN d n t, labelFree u.2 = true := by
  have finish (w : List (Atom V)) (ht : ltCount w = 0)
      (hcounts : ∀ a, labelCount a w = 0) : labelFree w = true := by
    apply List.all_eq_true.mpr
    intro a ha
    cases a with
    | vec v => rfl
    | idx k =>
      have hp : 0 < labelCount k w := List.countP_pos_iff.mpr ⟨_, ha, by simp [Atom.hasLabel]⟩
      rw [hcounts] at hp
      omega
    | lT =>
      have hp : 0 < ltCount w := List.countP_pos_iff.mpr ⟨_, ha, rfl⟩
      omega
  induction n generalizing t labels with
  | zero =>
    have hz : labels = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    intro u hu
    obtain rfl : u = t := by simpa [elimN] using hu
    exact finish _ hlt (by simpa [hz] using hc)
  | succ n ih =>
    cases hp : pickLabel t.2 with
    | none =>
      intro u hu
      obtain rfl : u = t := by simpa [elimN, hp] using hu
      exact finish _ hlt (pickLabel_none hp)
    | some a =>
      have hpos := pickLabel_pos hp
      have ha : a ∈ labels := by by_contra he; simp [hc, he] at hpos
      obtain ⟨L, M, R, hsplit, hw, hL, hM, hR⟩ :=
        splitPair_spec a (by rw [hc, if_pos ha])
      intro u hu
      simp only [elimN, hp, List.mem_flatMap, elimTerm, hsplit, List.mem_map] at hu
      obtain ⟨v, ⟨z, hz, rfl⟩, hv⟩ := hu
      have hperm := cpair_perm d M z hz
      refine ih _ (labels.erase a) (hnd.erase a) ?_ ?_ ?_ u hv
      · rw [List.length_erase_of_mem ha]; omega
      · rw [hw] at hlt
        simpa only [ltCount, List.countP_append, List.countP_cons, hperm.countP_eq,
          Atom.isLT, Bool.false_eq_true, ite_false, add_zero, Nat.add_assoc] using hlt
      · intro k
        have hck := hc k
        rw [hw] at hck
        simp only [labelCount, List.countP_append, List.countP_cons] at hck ⊢
        rw [hperm.countP_eq]
        by_cases he : k = a
        · subst k
          simp only [labelCount] at hL hM hR
          rw [ite_eq_right hnd.not_mem_erase, hL, hM, hR]
        · have hka : (Atom.idx a : Atom V).hasLabel k = false :=
            by simp [Atom.hasLabel, Ne.symm he]
          rw [hka] at hck
          simpa only [Bool.false_eq_true, ite_false, add_zero, List.mem_erase_of_ne he,
            Nat.add_assoc] using hck

/-- **[R.15c.1.h212]** The extra-dimensional reduction succeeds on flat words with no transverse
atoms and only paired Lorentz labels. -/
theorem uncrossSplitEps_of_paired_no_lt {V : Type*} (n nb e₁ e₂ : V) (d : ℂ)
    (ts : List (FTerm V)) (labels : List ℕ) (hnd : labels.Nodup)
    (h : ∀ t ∈ ts, ltCount t.2 = 0 ∧ labels.length ≤ t.2.length ∧
      ∀ a, labelCount a t.2 = if a ∈ labels then 2 else 0) :
    ∃ w₀ w₁, uncrossSplitEps n nb e₁ e₂ d ts = some (w₀, w₁) := by
  have hmap : ts.mapM (cdrTermEps n nb e₁ e₂ d) =
      some (ts.map fun t => ([t], ([] : List (FTerm V)))) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have ht := (h t (List.mem_cons_self ..)).1
      simp [List.mapM_cons, cdrTermEps, ht, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
  have h₀ : ((ts.map fun t => ([t], ([] : List (FTerm V)))).map Prod.fst).flatten = ts := by
    clear h hmap
    induction ts <;> simp_all
  have h₁ : ((ts.map fun t => ([t], ([] : List (FTerm V)))).map Prod.snd).flatten = [] := by
    clear h hmap
    induction ts <;> simp_all
  have hfree : (ts.flatMap fun t => elimN d t.2.length t).all
      (fun u => labelFree u.2) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨hz, hl, hc⟩ := h t ht
    exact elimN_labelFree_of_paired d _ t labels hnd hl hz hc u hu
  refine ⟨ts.flatMap (fun t => elimN d t.2.length t), [], ?_⟩
  unfold uncrossSplitEps
  rw [hmap]
  dsimp only
  rw [h₀, h₁]
  simp only [List.flatMap_nil, List.append_nil, hfree, ↓reduceIte]

end Chain

namespace GE

open Chain in
/-- **[R.15c.1.h213]** At `d = 4`, a flat line with paired labels and no transverse atom in
its nonzero terms evaluates to the four-dimensional contraction. Zero coefficients are removed
by [GE.E24g], as approved in B58. -/
theorem flatMatD_four_of_paired_no_lt (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ))) (labels : List ℕ) (x : ℕ → Fin 4 → ℂ)
    (hnd : labels.Nodup) (h : ∀ t ∈ ts, t.1 ≠ 0 →
      ltCount t.2 = 0 ∧ labels.length ≤ t.2.length ∧
        ∀ a, labelCount a t.2 = if a ∈ labels then 2 else 0) :
    flatMatD H 4 ts = semF labels (fun y => fval0 y ts) x := by
  classical
  let ps := ts.filter fun t => decide (t.1 ≠ 0)
  have hps (t : FTerm (Fin 4 → ℂ)) (ht : t ∈ ps) :=
    h t (List.mem_filter.mp ht).1 (by simpa using (List.mem_filter.mp ht).2)
  obtain ⟨w₀, w₁, hw⟩ :=
    uncrossSplitEps_of_paired_no_lt FourD.nP FourD.nM FourD.e1 FourD.e2 4 ps labels hnd hps
  have hf : flatMatD H 4 ts = flatMatD H 4 ps := by
    simp only [flatMatD, ps, List.filter_filter, Bool.and_self]
  have hv (y : ℕ → Fin 4 → ℂ) : fval0 y ps = fval0 y ts := by
    change fval0 y (ts.filter fun t => decide (t.1 ≠ 0)) = fval0 y ts
    clear hps hw h hf ps
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [fval0] at ih ⊢
      have ih' : fsum (DiracModelD.rules 4) y 0 (ts.filter fun t => !decide (t.1 = 0)) =
          fsum (DiracModelD.rules 4) y 0 ts := by simpa using ih
      by_cases ht : t.1 = 0 <;> simp [ht, fsum_cons, ih']
  rw [hf, flatMatD_four_semF_fval0 H hx ps hw labels x hnd
    (fun t ht _ => (hps t ht).2.2) (fun t ht _ => (hps t ht).2.1)]
  rw [show (fun y => fval0 y ps) = fun y => fval0 y ts from funext hv]

open Chain in
/-- **[R.15c.1.h214]** At the tree split, every nonzero word of a quark line consists only of
slashed vectors. In particular the line contributes no Lorentz labels to [GE.E24f]. -/
theorem quarkLineD_labelFree_of_dir_zero (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0)
    (η : ℝ) (ho : Fin Γ.g.nH) :
    ∀ s ∈ quarkLineD t H η ho, s.1 ≠ 0 → labelFree s.2 = true := by
  have hmat (M : Matrix (Fin 4) (Fin 4) ℂ) :
      ∀ s ∈ matLine M, s.1 ≠ 0 → labelFree s.2 = true := by
    intro s hs _
    unfold matLine at hs
    split_ifs at hs
    · obtain rfl : s = (1, []) := by simpa [fone] using hs
      rfl
    · rw [List.mem_ofFn'] at hs
      obtain ⟨I, rfl⟩ := hs
      simp [labelFree]
  have hmom (h : Fin Γ.g.nH) (v : LC) :
      ∀ s ∈ momLine t H h v, s.1 ≠ 0 → labelFree s.2 = true := by
    intro s hs hn
    simp only [momLine, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rfl
    · exact (hn (by simp [hd, ltCoeff_dir_zero])).elim
  have hmul {xs ys : List (FTerm (Fin 4 → ℂ))}
      (ha : ∀ s ∈ xs, s.1 ≠ 0 → labelFree s.2 = true)
      (hb : ∀ s ∈ ys, s.1 ≠ 0 → labelFree s.2 = true) :
      ∀ s ∈ fmul xs ys, s.1 ≠ 0 → labelFree s.2 = true := by
    intro s hs hn
    simp only [fmul, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨a, ha', b, hb', rfl⟩ := hs
    have hleft := ha a ha' (fun hz => hn (by simp [hz]))
    have hright := hb b hb' (fun hz => hn (by simp [hz]))
    simp only [labelFree, List.all_append] at hleft hright ⊢
    rw [hleft, hright]
    rfl
  have hsm (c : ℂ) {xs : List (FTerm (Fin 4 → ℂ))}
      (hx : ∀ s ∈ xs, s.1 ≠ 0 → labelFree s.2 = true) :
      ∀ s ∈ fsmul c xs, s.1 ≠ 0 → labelFree s.2 = true := by
    intro s hs hn
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    exact hx u hu (fun hz => hn (by simp [hz]))
  have hone : ∀ s ∈ (fone : List (FTerm (Fin 4 → ℂ))), s.1 ≠ 0 → labelFree s.2 = true := by
    simp [fone, labelFree]
  unfold quarkLineD
  refine hmul (hmat _) (hmul ?_ (hmat _))
  rcases t.res ho with _ | _ | _ | g <;> dsimp only <;> split_ifs <;>
    first
    | exact hone
    | exact hmom _ _
    | exact hsm _ hone
    | exact hsm _ (hmom _ _)

open Chain in
/-- **[R.15c.1.h215]** The full flat reduction [GE.E24g] of a quark line at the tree split
and at `d = 4` equals the four-dimensional quark-line matrix. -/
theorem flatMatD_quarkLineD_four_tree (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ho : Fin Γ.g.nH) :
    flatMatD ⟨0, L, 0, true⟩ 4 (quarkLineD t ⟨0, L, 0, true⟩ η ho) =
      quarkLineMat t L η ho := by
  let H : HardSplit Γ := ⟨0, L, 0, true⟩
  have hc (s : FTerm (Fin 4 → ℂ)) (hs : s ∈ quarkLineD t H η ho) (hn : s.1 ≠ 0) :
      ltCount s.2 = 0 ∧ ([] : List ℕ).length ≤ s.2.length ∧
        ∀ a, labelCount a s.2 = if a ∈ ([] : List ℕ) then 2 else 0 := by
    have hword := quarkLineD_labelFree_of_dir_zero t (H := H) rfl η ho s hs hn
    have hvec {a : Atom (Fin 4 → ℂ)} (ha : a ∈ s.2) : ∃ v, a = .vec v := by
      have hh := List.all_eq_true.mp hword a ha
      cases a with
      | vec v => exact ⟨v, rfl⟩
      | idx _ => cases hh
      | lT => cases hh
    refine ⟨List.countP_eq_zero.mpr fun a ha => ?_, Nat.zero_le _, fun k => ?_⟩
    · obtain ⟨v, rfl⟩ := hvec ha
      simp [Atom.isLT]
    · simp only [List.not_mem_nil, ite_false, labelCount, List.countP_eq_zero]
      intro a ha
      obtain ⟨v, rfl⟩ := hvec ha
      simp [Atom.hasLabel]
  have hb := flatMatD_four_of_paired_no_lt H rfl (quarkLineD t H η ho)
    [] (fun _ => 0) List.nodup_nil hc
  exact hb.trans (fval0_quarkLineD _ t (H := H) rfl η ho)

open Chain in
/-- **[R.15c.1.h216]** In an ordered product of flat lines, a nonzero word inherits the
absence of transverse atoms and the sum of the label counts of the factors. -/
theorem foldr_fmul_labelCount {V ι : Type*} (is : List ι)
    (f : ι → List (FTerm V)) (n : ι → ℕ → ℕ)
    (hf : ∀ i ∈ is, ∀ w ∈ f i, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 = n i a) :
    ∀ w ∈ (is.map f).foldr fmul fone, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 = (is.map fun i => n i a).sum := by
  induction is with
  | nil => simp [fone, ltCount, labelCount]
  | cons i is ih =>
    intro w hw hn
    simp only [List.map_cons, List.foldr_cons, fmul, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨v, hv, u, hu, rfl⟩ := hw
    have hv' := hf i List.mem_cons_self v hv (fun h => hn (by simp [h]))
    have hu' := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) u hu
      (fun h => hn (by simp [h]))
    refine ⟨?_, fun a => ?_⟩
    · simpa only [ltCount, List.countP_append, Nat.zero_add] using
        congrArg₂ (· + ·) hv'.1 hu'.1
    · simpa only [labelCount, List.countP_append, List.map_cons, List.sum_cons] using
        congrArg₂ (· + ·) (hv'.2 a) (hu'.2 a)

open Chain in
/-- **[R.15c.1.h217]** At a supported low-order vertex, only the metric photon mode contributes
a Lorentz label. The momentum-mode vector need not be identified. -/
theorem vertexLineD_labelCount_of_vtxOK (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} (hv : VtxOK t ch v) :
    ∀ w ∈ vertexLineD t pm ch v, ltCount w.2 = 0 ∧ ∀ a,
      labelCount a w.2 =
        match pm, Γ.g.kind v with
        | .metric, .current _ => if a = Γ.g.nH then 1 else 0
        | _, _ => 0 := by
  intro w hw
  rcases hv with ⟨f, hf⟩ | ⟨f, hg, r, μ, hf, hgl, hfind⟩
  · cases pm <;>
      simp only [vertexLineD, hf, fsmul, List.map_cons, List.map_nil, List.mem_singleton] at hw <;>
      subst w <;> simp [hf, ltCount, labelCount, Atom.isLT, Atom.hasLabel, @eq_comm _ Γ.g.nH]
  · simp only [vertexLineD, hf, hgl, hfind, ite_self, fsmul, List.map_cons, List.map_nil,
      List.mem_singleton] at hw
    subst w
    cases pm <;> simp [hf, ltCount, labelCount, Atom.isLT, Atom.hasLabel]

open Chain in
/-- **[R.15c.1.h219]** At the chain end of a target gluon, the selected flat line slashes the
target spin label. The choice has coefficient one and is independent of representative order. -/
theorem find_tgtGluonEntry_of_chain_end (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (μ : Fin Γ.g.nH → Fin 4) {g : Fin Γ.g.nH} (hg : Γ.g.field g = .gluon)
    (hnt : Γ.g.kind (Γ.g.vtx g) ≠ .target) :
    ∃ r, ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μ)).find?
        (fun e => e.1 == g || Γ.g.pair e.1 == g) =
      some (r, (1, GEnd.lin [(1, [Atom.vec (basisSlot (μ (Γ.g.pair g)))])],
        GEnd.lin [(1, [Atom.vec (basisSlot (μ (Γ.g.pair g)))])])) := by
  classical
  let ch := (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μ)
  have ht := ((line_species_lowOrder hD hk).2 g hg).resolve_left hnt
  have hgp : Γ.g.field (Γ.g.pair g) = .gluon := by rw [hD.wf.dual, hg]; rfl
  have hrep {r : Fin Γ.g.nH} (hr : r < Γ.g.pair r) (hf : Γ.g.field r = .gluon)
      (hT : Γ.g.kind (Γ.g.vtx r) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) = .target) :
      r ∈ tgtGluonReps (Γ := Γ) := by
    rcases hT with hT | hT <;> simp [tgtGluonReps, gluonReps, hr, hf, hT]
  change ∃ r, ch.find? _ = _
  cases he : ch.find? (fun e => e.1 == g || Γ.g.pair e.1 == g) with
  | none =>
    have hn := List.find?_eq_none.mp he
    rcases lt_or_gt_of_ne (Ne.symm (hD.wf.no_external g)) with hh | hh
    · exact (hn (tgtGluonEntry μ g)
        (List.mem_map_of_mem (hrep hh hg (Or.inr ht))) (by simp [tgtGluonEntry])).elim
    · have hh' : Γ.g.pair g < Γ.g.pair (Γ.g.pair g) := by rwa [Γ.g.pair_invol]
      exact (hn (tgtGluonEntry μ (Γ.g.pair g))
        (List.mem_map_of_mem (hrep hh' hgp (Or.inl ht)))
        (by simp [tgtGluonEntry, Γ.g.pair_invol])).elim
  | some e =>
    have hp := List.find?_some he
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    change (r == g || Γ.g.pair r == g) = true at hp
    simp only [Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with hp | hp
    · subst hp
      exact ⟨r, by simp [tgtGluonEntry, hnt]⟩
    · have er : r = Γ.g.pair g := by rw [← hp, Γ.g.pair_invol]
      subst r
      exact ⟨Γ.g.pair g, by simp [tgtGluonEntry, ht, Γ.g.pair_invol]⟩

/-- **[R.15c.1.h220]** Every non-target vertex of a low-order DIS graph has a supported
four-dimensional vertex line, with the gluon choice supplied by its target end. -/
theorem vtxOK_tgtGluonEntries_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (t : Term Γ) (μ : Fin Γ.g.nH → Fin 4) {v : Fin Γ.g.nV}
    (hv : Γ.g.kind v ≠ .target) :
    VtxOK t ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μ)) v := by
  obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk hv
  · exact Or.inl ⟨f, hf⟩
  have hh : ∃ g, Γ.g.vtx g = v ∧ Γ.g.field g = .gluon := by
    rcases hD.wf.signature v _ (by rw [hf]; rfl) with hs | ⟨a, ha, _⟩
    · have hm : FieldKind.gluon ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by rw [hs]; simp
      obtain ⟨g, hgv, hg⟩ := Multiset.mem_map.mp hm
      exact ⟨g, by simpa [FGraph.halfEdgesAt] using hgv, hg⟩
    · exact (hD.no_pdfOp v a ha).elim
  obtain ⟨g, hgv, hg⟩ := hh
  subst hgv
  have hs := findField_gluon_of_emission hD.wf g hg (Or.inl ⟨f, hf⟩)
  obtain ⟨r, hr⟩ := find_tgtGluonEntry_of_chain_end hD hk μ hg hv
  exact Or.inr ⟨f, g, r, μ (Γ.g.pair g), hf, hs, hr⟩

open Chain in
/-- **[R.15c.1.h221]** At the tree split, every nonzero word of a chain line whose interior
vertices are supported ([R.15c.1.h220]) has no transverse atom; its Lorentz labels are those
of the metric photon vertices along the chain ([R.15c.1.h214], [R.15c.1.h216],
[R.15c.1.h217]). -/
theorem chainLineD_labelCount_tree (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hok : ∀ ho ∈ rest, VtxOK t ch (Γ.g.vtx ho)) :
    ∀ w ∈ chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest) ch, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 =
        (rest.map fun ho => match pm, Γ.g.kind (Γ.g.vtx ho) with
          | .metric, .current _ => if a = Γ.g.nH then 1 else 0
          | _, _ => 0).sum := by
  classical
  let H : HardSplit Γ := ⟨0, L, 0, true⟩
  let vc : Fin Γ.g.nH → ℕ → ℕ := fun ho a => match pm, Γ.g.kind (Γ.g.vtx ho) with
    | .metric, .current _ => if a = Γ.g.nH then 1 else 0
    | _, _ => 0
  let is : List (Fin Γ.g.nH × Bool) :=
    (rest.reverse.flatMap fun ho => [(ho, false), (ho, true)]) ++ [(h0, false)]
  let f : Fin Γ.g.nH × Bool → List (FTerm (Fin 4 → ℂ)) := fun i =>
    if i.2 then vertexLineD t pm ch (Γ.g.vtx i.1) ++ ctVertexLineD t H pm i.1
    else quarkLineD t H η i.1
  let n : Fin Γ.g.nH × Bool → ℕ → ℕ := fun i a => if i.2 then vc i.1 a else 0
  have he : chainElemsD t H η pm (h0 :: rest) ch = is.map f := by
    simp [chainElemsD, is, f, List.map_flatMap]
  have hq (ho : Fin Γ.g.nH) : ∀ w ∈ quarkLineD t H η ho, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 = 0 := by
    intro w hw hn
    have hword := quarkLineD_labelFree_of_dir_zero t (H := H) rfl η ho w hw hn
    have hvec {x : Atom (Fin 4 → ℂ)} (hx : x ∈ w.2) : ∃ v, x = .vec v := by
      have hh := List.all_eq_true.mp hword x hx
      cases x with
      | vec v => exact ⟨v, rfl⟩
      | idx _ => cases hh
      | lT => cases hh
    refine ⟨List.countP_eq_zero.mpr fun x hx => ?_,
      fun a => List.countP_eq_zero.mpr fun x hx => ?_⟩
    · obtain ⟨v, rfl⟩ := hvec hx
      simp [Atom.isLT]
    · obtain ⟨v, rfl⟩ := hvec hx
      simp [Atom.hasLabel]
  have hf : ∀ i ∈ is, ∀ w ∈ f i, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 = n i a := by
    rintro ⟨ho, b⟩ hi w hw hn
    cases b
    · exact hq ho w hw hn
    · have hmem : ho ∈ rest := by simpa [is] using hi
      have hv := hok ho hmem
      have hct : ctVertexLineD t H pm ho = [] := by
        rcases hv with ⟨g, hg⟩ | ⟨g, -, -, -, hg, -⟩ <;> simp [ctVertexLineD, hg]
      have hw' : w ∈ vertexLineD t pm ch (Γ.g.vtx ho) := by
        simpa [f, hct] using hw
      exact vertexLineD_labelCount_of_vtxOK t pm ch hv w hw'
  have hs (a : ℕ) : ∀ l : List (Fin Γ.g.nH),
      ((l.flatMap fun ho => [(ho, false), (ho, true)]).map fun i => n i a).sum =
        (l.map fun ho => vc ho a).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.flatMap_cons, n, ih]
  intro w hw hn
  simp only [chainLineD, fsmul, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  have hu' : u ∈ (is.map f).foldr fmul fone := by
    rw [← he]
    exact hu
  obtain ⟨h1, h2⟩ := foldr_fmul_labelCount is f n hf u hu' (fun h => hn (by simp [h]))
  refine ⟨h1, fun a => (h2 a).trans ?_⟩
  change _ = (rest.map fun ho => vc ho a).sum
  simp only [is, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hs]
  simp [n, List.sum_reverse]

/-- **[R.15c.1.h218]** The graph-side quark line reads the outgoing-flow matrix entry in
either choice of representative, with the same line colour factor. -/
theorem lineFactor_quark_of_pair (hD : Γ.IsDIS) (t : Term Γ) (σ : Assign Γ)
    (L : FullLoop Γ) (η : ℝ) {q : Fin Γ.g.nH} {f : Fin nf}
    (hq : Γ.g.field q = .quark f) {h : Fin Γ.g.nH} (hh : h = q ∨ h = Γ.g.pair q) :
    lineFactor t σ L η h =
      quarkLineMat t L η q (spinOf σ (Γ.g.pair q)) (spinOf σ q) * lineColor σ h := by
  rcases hh with rfl | hh
  · simp only [lineFactor, lineColor, hq, spinOf, ↓reduceIte]
    first
    | (generalize hx : (if (match Γ.g.field h with | .quark _ => true | _ => false) = true then h else Γ.g.pair h) = x
       have hxq : x = h := by rw [← hx]; simp [hq]
       subst hxq
       first | (congr 1 <;> first | rfl | exact if_congr eq_comm rfl rfl) | rw [if_congr eq_comm rfl rfl])
    | (generalize hx : @ite (Fin Γ.g.nH) (_ = true) (instDecidableEqBool _ true) h (Γ.g.pair h) = x
       have hxq : x = h := by rw [← hx]; simp [hq]
       subst hxq
       first | (congr 1 <;> first | rfl | exact if_congr eq_comm rfl rfl) | rw [if_congr eq_comm rfl rfl])
  · have hq2 : q = Γ.g.pair h := by rw [hh, Γ.g.pair_invol]
    subst hq2
    have ha : Γ.g.field h = .antiquark f := by
      have := hD.wf.dual (Γ.g.pair h)
      rw [Γ.g.pair_invol, hq] at this
      exact this
    have hc : col3 (Γ.g.field (Γ.g.pair (Γ.g.pair h))) (σ (Γ.g.pair (Γ.g.pair h))).2 =
        col3 (Γ.g.field h) (σ h).2 :=
      congrArg (fun x => col3 (Γ.g.field x) (σ x).2) (Γ.g.pair_invol h)
    simp only [lineFactor, lineColor, ha, spinOf]
    generalize hx : (if (match Γ.g.field h with | .quark _ => true | _ => false) = true then h
      else Γ.g.pair h) = x
    have hxq : x = Γ.g.pair h := by rw [← hx]; simp [ha]
    subst hxq
    rw [hc]
    first | simp only [Bool.false_eq_true, ↓reduceIte] | rfl | simp

end GE

end DISFact
