import DISFact.Graphs.LowOrderBubble
import DISFact.Assembly.BubblePairs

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
  obtain ⟨hend, hstep⟩ := walkQuark_closed_of_short _ h (by omega)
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
    have hs := (Function.Involutive.toPerm _ Γ.g.pair_invol).sum_comp flow
    change ∑ h, flow (Γ.g.pair h) = ∑ h, flow h at hs
    simp only [hp, Finset.sum_neg_distrib] at hs
    linarith
  obtain ⟨vT, ht⟩ := hD.exists_target
  have htrow : ∑ h ∈ Γ.g.halfEdgesAt vT, flow h = 0 := by
    rw [← hsum, ← Finset.sum_fiberwise Finset.univ Γ.g.vtx flow]
    refine (Finset.sum_eq_single vT (fun v _ hv => ?_) (by simp)).symm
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

/-- **[R.15c.1.h200]** A low-order DIS graph with a region, off the photon bubble, has one
open chain covering every non-target vertex. The unprojected DIS term passes [GE.E24]. -/
theorem openChain_of_region_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (r : Region Γ) (t : Term Γ)
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) :
    ∃ (h : Fin Γ.g.nH) (f : Fin nf), Γ.g.kind (Γ.g.vtx h) = .target ∧
      Γ.g.field h = .quark f ∧ openChain t = some (h :: walkQuark Γ.g.nH h) := by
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
  have hlast : hs.getLast? = some k := List.getLast?_eq_getLast hhs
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
    · rw [List.toFinset_card_of_nodup (((List.nodup_finRange _).filter _).filter _),
        hcard, Finset.card_pair hne]
  have hstart (j : Fin Γ.g.nH) (hj : Γ.g.kind (Γ.g.vtx j) = .target)
      {f : Fin nf} (hf' : Γ.g.field j = .quark f) : j = h := by
    have hm : j ∈ qs.toFinset := by
      simp [qs, hList, (ht _).mp hj, hf', FieldKind.quarkLike]
    rw [hqs] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right fun e => by simp [e, hka] at hf'
  have hcover (v : Fin Γ.g.nV) (hv : Γ.g.kind v ≠ .target) :
      ∃ q ∈ hs.tail, Γ.g.vtx q = v := by
    obtain ⟨g, q, _, hqv, _, hq, _, _⟩ := lowOrder_quark_slots hD hk hv
    obtain ⟨j, hj, hjf, hm⟩ := quark_mem_target_walk_lowOrder hD hk hbub hq
    obtain rfl := hstart j hj hjf
    rcases List.mem_cons.mp hm with rfl | hm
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
  refine ⟨h, g, hh, hf, ?_⟩
  unfold openChain
  rw [hfindT, hfind]
  simp only [← show hs = h :: walkQuark Γ.g.nH h from rfl, hcard, hall, hp, hpdf, hlast, hkT]
  simp only [List.isEmpty_nil, Option.isNone_none, beq_self_eq_true, Bool.and_true,
    Bool.true_and, ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_false]
  apply List.all_eq_true.mpr
  intro v _
  by_cases hvt : Γ.g.kind v = .target
  · simp [hvt]
  · obtain ⟨q, hqm, hqv⟩ := hcover v hvt
    have hq : (hs.tail.any fun j => Γ.g.vtx j == v) = true := by
      exact List.any_eq_true.mpr ⟨q, hqm, by simp [hqv]⟩
    obtain ⟨f, hv | hv⟩ := lowOrder_nonTarget_kind hD hk hvt <;> simp [hv, hq]

end GE

end DISFact
