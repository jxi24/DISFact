import DISFact.Assembly.LowOrderChain

/-!
# Chain matrices at `d = 4` for low-order DIS graphs ([R.15c.1] tree branch)

[R.15c.1.h213] applied per photon mode to the chain matrices [GE.E24q] of the open chains
[GE.E24n]: with the photon label contracted inside the chain (`ρ = none`) and with the photon
index fixed to a basis slot (`ρ = some r`, the photon joins two chains).
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

/-- **[R.15c.1.h222]** Every half-edge in a quark walk sits at a non-target vertex: the walk
stops when it reaches the target. -/
theorem walkQuark_vtx_ne_target {n : ℕ} {h q : Fin Γ.g.nH} (hq : q ∈ walkQuark n h) :
    Γ.g.kind (Γ.g.vtx q) ≠ .target := by
  obtain ⟨p, -, hp⟩ := walkQuark_exists_pred n hq
  unfold nextQuark at hp
  by_cases ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair p)) = .target
  · simp [ht] at hp
  · simp only [ht, ↓reduceIte] at hp
    split at hp
    · rw [(findField_spec' _ _ _ hp).1]; exact ht
    · cases hp

/-- **[R.15c.1.h227]** Every open chain [GE.E24n] is a target quark half-edge followed by its
quark walk. -/
theorem openChains_mem_walk {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) {hs : List (Fin Γ.g.nH)} (hm : hs ∈ hss) :
    ∃ h0, hs = h0 :: walkQuark Γ.g.nH h0 := by
  unfold openChains at h
  split at h
  · cases h
  · dsimp only at h
    split_ifs at h
    injection h with h
    subst h
    obtain ⟨h0, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨h0, rfl⟩

/-- **[R.15c.1.h227]** The interior vertices of an open chain [GE.E24n] are not the target
([R.15c.1.h222]). -/
theorem openChains_tail_ne_target {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) {hs : List (Fin Γ.g.nH)} (hm : hs ∈ hss) :
    ∀ ho ∈ hs.tail, Γ.g.kind (Γ.g.vtx ho) ≠ .target := by
  obtain ⟨h0, rfl⟩ := openChains_mem_walk h hm
  exact fun ho hho => walkQuark_vtx_ne_target hho

/-- **[R.15c.1.h223]** Number of metric photon (current) vertices along a chain tail: the
count of the photon label `nH` in a chain line at the tree split ([R.15c.1.h221]). -/
def photonLabelsOn (pm : PhotonMode) (rest : List (Fin Γ.g.nH)) : ℕ :=
  (rest.map fun ho => match pm, Γ.g.kind (Γ.g.vtx ho) with
    | .metric, .current _ => 1
    | _, _ => 0).sum

open Chain in
/-- **[R.15c.1.h223]** [R.15c.1.h221] for a low-order chain with non-target interior vertices
and the target gluon entries [GE.E24m]: no transverse atom, and the only label is the photon
label `nH`, counted by [R.15c.1.h223] `photonLabelsOn`. -/
theorem chainLineD_counts_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) (hrest : ∀ ho ∈ rest, Γ.g.kind (Γ.g.vtx ho) ≠ .target) :
    ∀ w ∈ chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)), w.1 ≠ 0 →
      ltCount w.2 = 0 ∧
        ∀ a, labelCount a w.2 = if a = Γ.g.nH then photonLabelsOn pm rest else 0 := by
  intro w hw hw0
  obtain ⟨hlt, hc⟩ := chainLineD_labelCount_tree t L η pm h0 rest _
    (fun ho hm => vtxOK_tgtGluonEntries_lowOrder hD hk t μT (hrest ho hm)) w hw hw0
  refine ⟨hlt, fun a => ?_⟩
  rw [hc a, photonLabelsOn]
  split_ifs with ha
  · subst ha
    congr 1
  · apply List.sum_eq_zero
    simp only [List.mem_map]
    rintro _ ⟨ho, -, rfl⟩
    generalize Γ.g.kind (Γ.g.vtx ho) = k
    cases pm <;> cases k <;> simp

/-- **[R.15c.1.h224]** At low order a chain has no inner gluon lines of its own. -/
theorem chainGluonReps_nil_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hs : List (Fin Γ.g.nH)) : chainGluonReps (Γ := Γ) hs = [] := by
  simp [chainGluonReps, innerGluonReps_nil_lowOrder hD hk]

open Chain in
/-- **[R.15c.1.h225]** [R.15c.1.h213] for the chain matrix [GE.E24q] with the photon label
contracted inside the chain (`ρ = none`), at low order, the tree split and `d = 4`: the labels
are `[]` (no metric photon vertex on the chain) or `[nH]` (both photon vertices on it). -/
theorem chainMatMD_none_four_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) (hrest : ∀ ho ∈ rest, Γ.g.kind (Γ.g.vtx ho) ≠ .target)
    (labels : List ℕ) (x : ℕ → Fin 4 → ℂ)
    (hlab : (labels = [] ∧ photonLabelsOn pm rest = 0) ∨
      (labels = [Γ.g.nH] ∧ photonLabelsOn pm rest = 2)) :
    chainMatMD t ⟨0, L, 0, true⟩ η 4 pm (h0 :: rest) μT none =
      semF labels (fun y => fval0 y (chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))) x := by
  rw [chainMatMD, chainGluonReps_nil_lowOrder hD hk]
  simp only [List.map_nil, List.sections, List.flatMap_singleton, List.nil_append]
  apply flatMatD_four_of_paired_no_lt _ rfl _ labels x
  · rcases hlab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · intro w hw hw0
    obtain ⟨hlt, hc⟩ := chainLineD_counts_lowOrder hD hk t L η pm h0 rest μT hrest w hw hw0
    rcases hlab with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
    · exact ⟨hlt, by simp, fun a => by simp [hc a, hN]⟩
    · refine ⟨hlt, ?_, fun a => by simp [hc a, hN]⟩
      have h2 := hc Γ.g.nH
      simp only [hN, ite_true] at h2
      have hle : labelCount Γ.g.nH w.2 ≤ w.2.length := List.countP_le_length
      simp only [List.length_singleton]
      omega

open Chain in
/-- **[R.15c.1.h226]** [R.15c.1.h213] for the chain matrix [GE.E24q] with the photon index
fixed to the basis slot `e_r` (`ρ = some r`, [GE.E24p]), at low order, the tree split and
`d = 4`: no label is left, so the flat reduction is the plain four-dimensional value. -/
theorem chainMatMD_some_four_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) (hrest : ∀ ho ∈ rest, Γ.g.kind (Γ.g.vtx ho) ≠ .target)
    (r : Fin 4) (x : ℕ → Fin 4 → ℂ) :
    chainMatMD t ⟨0, L, 0, true⟩ η 4 pm (h0 :: rest) μT (some r) =
      fval0 x (photonSubst Γ.g.nH r (chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))) := by
  rw [chainMatMD, chainGluonReps_nil_lowOrder hD hk]
  simp only [List.map_nil, List.sections, List.flatMap_singleton, List.nil_append]
  refine (flatMatD_four_of_paired_no_lt _ rfl _ [] x List.nodup_nil ?_).trans rfl
  intro w hw hw0
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  obtain ⟨hlt, hc⟩ := chainLineD_counts_lowOrder hD hk t L η pm h0 rest μT hrest w₀ hw₀ hw0
  refine ⟨?_, by simp, fun a => ?_⟩
  · rw [ltCount, List.countP_map, ← hlt, ltCount]
    apply List.countP_congr
    intro y _
    cases y with
    | idx k => by_cases hk' : k = Γ.g.nH <;> simp [hk', Atom.isLT]
    | _ => simp [Atom.isLT]
  · simp only [List.not_mem_nil, ite_false]
    rw [labelCount, List.countP_map, List.countP_eq_zero]
    intro y hy
    by_cases ha : a = Γ.g.nH
    · cases y with
      | idx k => by_cases hk' : k = Γ.g.nH <;> simp [hk', Atom.hasLabel_iff, ha]
      | _ => simp [Atom.hasLabel_iff]
    · have h0' : labelCount a w₀.2 = 0 := by simp [hc a, ha]
      rw [labelCount, List.countP_eq_zero] at h0'
      have := h0' y hy
      cases y with
      | idx k => by_cases hk' : k = Γ.g.nH <;> simp_all [Atom.hasLabel_iff]
      | _ => simp_all [Atom.hasLabel_iff]

/-- **[R.15c.1.h228]** At low order, the metric photon labels on a chain with non-target
interior vertices are its photon vertices [GE.E24s] (no current counterterm,
[R.15c.1.h191]). -/
theorem photonLabelsOn_metric_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hs : List (Fin Γ.g.nH)) (hrest : ∀ ho ∈ hs.tail, Γ.g.kind (Γ.g.vtx ho) ≠ .target) :
    photonLabelsOn .metric hs.tail = photonCount (Γ := Γ) hs := by
  rw [photonLabelsOn, photonCount]
  generalize hs.tail = rest at hrest ⊢
  induction rest with
  | nil => rfl
  | cons ho rest ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons,
      ih fun h hh => hrest h (List.mem_cons_of_mem _ hh)]
    obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk (hrest ho (by simp))
    · simp [hf]; omega
    · simp [hf]

/-- **[R.15c.1.h228]** In the momentum mode no chain line carries a photon label. -/
theorem photonLabelsOn_momenta (rest : List (Fin Γ.g.nH)) :
    photonLabelsOn (Γ := Γ) .momenta rest = 0 := by
  rw [photonLabelsOn]
  apply List.sum_eq_zero
  simp

open Chain in
/-- **[R.15c.1.h229]** Fixing the photon index to `e_r` [GE.E24p] is evaluating with the
photon label vector set to `e_r`. -/
theorem fval0_photonSubst (n : ℕ) (r : Fin 4) (x : ℕ → Fin 4 → ℂ)
    (ts : List (FTerm (Fin 4 → ℂ))) :
    fval0 x (photonSubst n r ts) = fval0 (Function.update x n (basisSlot r)) ts := by
  simp only [fval0, fsum, photonSubst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, wordEnv, List.map_map]
  congr 3
  funext a
  cases a with
  | idx k => by_cases hkn : k = n <;> simp [hkn, Atom.vecOf]
  | _ => simp [Atom.vecOf]

/-- **[R.15c.1.h230]** A walk step lands on a quark half-edge. -/
theorem nextQuark_field {p q : Fin Γ.g.nH} (hp : nextQuark p = some q) :
    ∃ f, Γ.g.field q = .quark f := by
  obtain ⟨-, f, hf⟩ := nextQuark_spec' p q hp
  unfold nextQuark at hp
  by_cases ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair p)) = .target
  · simp [ht] at hp
  · simp only [ht, ↓reduceIte, hf] at hp
    exact ⟨f, (findField_spec' _ _ _ hp).2⟩

/-- **[R.15c.1.h230]** The predecessor of a half-edge on a walk of `n + 1` steps lies on the
walk of `n` steps (or is its start). -/
theorem walkQuark_exists_pred_succ (n : ℕ) {h q : Fin Γ.g.nH}
    (hq : q ∈ walkQuark (n + 1) h) : ∃ p ∈ h :: walkQuark n h, nextQuark p = some q := by
  induction n generalizing h with
  | zero =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs] at hq
    | some k =>
      simp only [walkQuark, hs, List.mem_singleton] at hq
      exact ⟨h, by simp, by rw [hq]; exact hs⟩
  | succ n ih =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs] at hq
    | some k =>
      rw [walkQuark, hs] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨h, by simp, hs⟩
      · obtain ⟨p, hp, hps⟩ := ih hq
        refine ⟨p, ?_, hps⟩
        rw [walkQuark, hs]
        exact List.mem_cons_of_mem _ hp

/-- **[R.15c.1.h230]** At low order, two quark walks from target half-edges that share a
half-edge start at the same half-edge (the walk step is injective, [R.15c.1.h194]). -/
theorem walkQuark_target_unique (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) {h h' : Fin Γ.g.nH}
    (hh : Γ.g.kind (Γ.g.vtx h) = .target) (hh' : Γ.g.kind (Γ.g.vtx h') = .target)
    (n m : ℕ) {q : Fin Γ.g.nH} (hq : q ∈ walkQuark n h) (hq' : q ∈ walkQuark m h') :
    h = h' := by
  induction n generalizing q with
  | zero => simp [walkQuark] at hq
  | succ n ih =>
    obtain ⟨p, hp, hpq⟩ := walkQuark_exists_pred_succ n hq
    obtain ⟨p', hp', hpq'⟩ := walkQuark_exists_pred m hq'
    have hpp := (nextQuark_inj_lowOrder hD hk hpq hpq').1
    subst hpp
    rcases List.mem_cons.mp hp with hph | hp
    · rcases List.mem_cons.mp hp' with e | hp'
      · rw [← hph, e]
      · exact absurd (hph ▸ hh) (walkQuark_vtx_ne_target hp')
    · rcases List.mem_cons.mp hp' with e | hp'
      · exact absurd (e ▸ hh') (walkQuark_vtx_ne_target hp)
      · exact ih hp hp'

/-- **[R.15c.1.h231]** Shape of the open chains [GE.E24n]: walks from distinct target quark
half-edges that cover every non-target vertex. -/
theorem openChains_spec {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) :
    ∃ starts : List (Fin Γ.g.nH), starts.Nodup ∧
      (∀ h0 ∈ starts, Γ.g.kind (Γ.g.vtx h0) = .target) ∧
      hss = starts.map (fun h0 => h0 :: walkQuark Γ.g.nH h0) ∧
      ∀ v, Γ.g.kind v ≠ .target → ∃ hs ∈ hss, ∃ ho ∈ hs.tail, Γ.g.vtx ho = v := by
  unfold openChains at h
  split at h
  · cases h
  · rename_i vT hvT
    dsimp only at h
    split_ifs at h with hc
    injection h with h
    subst h
    have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    refine ⟨_, ((List.nodup_finRange _).filter _).filter _, fun h0 hh0 => ?_, rfl,
      fun v hv => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hh0
      rw [hh0.1.2]; exact hvT'
    · simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have := hc.2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or, Bool.and_eq_true,
        List.any_eq_true] at this
      obtain ⟨⟨hs, hm, hon⟩, -⟩ := this
      exact ⟨hs, hm, hon⟩

/-- **[R.15c.1.h232]** A list of half-edges at pairwise distinct vertices whose vertex set is
`{v, w}` with `v ≠ w` has length two. -/
theorem length_eq_two_of_vtx {F : List (Fin Γ.g.nH)} {v w : Fin Γ.g.nV} (hvw : v ≠ w)
    (hF : F.Nodup) (hinj : ∀ q ∈ F, ∀ q' ∈ F, Γ.g.vtx q = Γ.g.vtx q' → q = q')
    (hmem : ∀ u, (∃ q ∈ F, Γ.g.vtx q = u) ↔ u = v ∨ u = w) : F.length = 2 := by
  classical
  have hl : F.length = (F.map Γ.g.vtx).length := by simp
  rw [hl, ← List.toFinset_card_of_nodup (List.Nodup.map_on hinj hF)]
  have : (F.map Γ.g.vtx).toFinset = {v, w} := by
    ext u
    simp [List.mem_toFinset, List.mem_map, hmem]
  rw [this, Finset.card_pair hvw]

/-- **[R.15c.1.h232]** At low order the photon counts [GE.E24s] of the open chains add up
to two: each photon vertex of `IsDIS.currents` lies on exactly one chain, once. -/
theorem photonCount_sum_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) {t : Term Γ}
    {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss) :
    (hss.map fun hs => photonCount (Γ := Γ) hs).sum = 2 := by
  classical
  obtain ⟨starts, hnd, htgt, rfl, hcov⟩ := openChains_spec h
  obtain ⟨f, f', v, w, hvw, hv, hw, -, -, huniq⟩ := hD.currents
  have hvT : Γ.g.kind v ≠ .target := fun e => by simp [e] at hv
  obtain ⟨hs, hm, x, -, -⟩ := hcov v hvT
  -- the sum is the photon count of the concatenated walks
  have hsum : ∀ (s : List (Fin Γ.g.nH)),
      ((s.map fun h0 => h0 :: walkQuark Γ.g.nH h0).map fun hs => photonCount (Γ := Γ) hs).sum =
        photonCount (Γ := Γ) (x :: s.flatMap fun h0 => walkQuark Γ.g.nH h0) := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.flatMap_cons]
      simp [photonCount, List.filter_append]
  rw [hsum, photonCount, List.tail_cons]
  set L := starts.flatMap fun h0 => walkQuark Γ.g.nH h0 with hL
  have hmemL : ∀ q ∈ L, ∃ h0 ∈ starts, q ∈ walkQuark Γ.g.nH h0 := by
    intro q hq; simpa [hL] using hq
  have hLnd : L.Nodup := by
    rw [hL, List.nodup_flatMap]
    refine ⟨fun h0 hh0 => ?_, hnd.imp_of_mem fun ha hb hab => ?_⟩
    · have hn : h0 ∉ walkQuark Γ.g.nH h0 := fun hm =>
        walkQuark_vtx_ne_target hm (htgt h0 hh0)
      exact (List.nodup_cons.mp (walkQuark_nodup_lowOrder hD hk _ hn)).2
    · intro q h1 h2
      exact hab (walkQuark_target_unique hD hk (htgt _ ha) (htgt _ hb) _ _ h1 h2)
  -- every half-edge of `L` is the outgoing quark at a non-target vertex
  have hq : ∀ q ∈ L, (∃ g, Γ.g.field q = .quark g) ∧ Γ.g.kind (Γ.g.vtx q) ≠ .target := by
    intro q hq
    obtain ⟨h0, -, hq0⟩ := hmemL q hq
    obtain ⟨p, -, hp⟩ := walkQuark_exists_pred _ hq0
    exact ⟨nextQuark_field hp, walkQuark_vtx_ne_target hq0⟩
  have hinjL : ∀ q ∈ L, ∀ q' ∈ L, Γ.g.vtx q = Γ.g.vtx q' → q = q' := by
    intro q hqL q' hqL' he
    obtain ⟨⟨g, hg⟩, hnt⟩ := hq q hqL
    obtain ⟨⟨g', hg'⟩, -⟩ := hq q' hqL'
    obtain ⟨_, b, a, hbv, hav, hb, ha, hu⟩ := lowOrder_quark_slots hD hk hnt
    have e1 := (hu q rfl (by simp [hg, FieldKind.quarkLike])).resolve_right
      (fun e => by simp [e, ha] at hg)
    have e2 := (hu q' he.symm (by simp [hg', FieldKind.quarkLike])).resolve_right
      (fun e => by simp [e, ha] at hg')
    rw [e1, e2]
  apply length_eq_two_of_vtx hvw (hLnd.filter _)
  · intro q hq1 q' hq2 he
    exact hinjL q (List.mem_of_mem_filter hq1) q' (List.mem_of_mem_filter hq2) he
  · intro u
    constructor
    · rintro ⟨q, hqF, rfl⟩
      rw [List.mem_filter] at hqF
      obtain ⟨g, hc | hc⟩ := lowOrder_nonTarget_kind hD hk (hq q hqF.1).2
      · exact huniq _ g (by simp [hc])
      · have := hqF.2
        simp [hc] at this
    · intro hu
      have hph : ∃ g, (Γ.g.kind u).photonFlavor = some g := by
        rcases hu with rfl | rfl
        exacts [⟨f, hv⟩, ⟨f', hw⟩]
      obtain ⟨g, hg⟩ := hph
      have huT : Γ.g.kind u ≠ .target := fun e => by simp [e] at hg
      obtain ⟨hs, hm, ho, hho, rfl⟩ := hcov u huT
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hm
      refine ⟨ho, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨h0, hh0, hho⟩, ?_⟩, rfl⟩
      obtain ⟨g', hc | hc⟩ := lowOrder_nonTarget_kind hD hk huT
      · simp [hc]
      · simp [hc] at hg

/-- **[R.15c.1.h233]** At low order, if one open chain carries both photon vertices, every
open chain carries zero or two ([R.15c.1.h232]). -/
theorem photonCount_zero_or_two_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) {t : Term Γ}
    {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss)
    (hany : ∃ hs₀ ∈ hss, 2 ≤ photonCount (Γ := Γ) hs₀) {hs : List (Fin Γ.g.nH)}
    (hm : hs ∈ hss) : photonCount (Γ := Γ) hs = 0 ∨ photonCount (Γ := Γ) hs = 2 := by
  classical
  have hsum := photonCount_sum_lowOrder hD hk h
  obtain ⟨hs₀, hm₀, h2⟩ := hany
  have hle : ∀ c ∈ hss, photonCount (Γ := Γ) c ≤ 2 := fun c hc => by
    have := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun c : List (Fin Γ.g.nH) => photonCount (Γ := Γ) c) hc)
    rw [hsum] at this
    exact this
  by_cases he : hs = hs₀
  · subst he; exact Or.inr (le_antisymm (hle _ hm) h2)
  · left
    have hp := ((List.perm_cons_erase hm₀).map fun c => photonCount (Γ := Γ) c).sum_eq
    rw [hsum, List.map_cons, List.sum_cons] at hp
    have h3 := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun c : List (Fin Γ.g.nH) => photonCount (Γ := Γ) c) ((List.mem_erase_of_ne he).mpr hm))
    omega

open Chain in
/-- **[R.15c.1.h234]** The amplitude of the open chains [GE.E24t] at low order, the tree split
and `d = 4`, chain by chain ([R.15c.1.h225], [R.15c.1.h226], [R.15c.1.h229], [R.15c.1.h233]):
metric part with both photon vertices on one chain: that chain contracts the photon label `nH`
in four dimensions, the others are plain values; photon joining two chains: the four
basis slots of the photon label; momentum part: plain values. -/
theorem multiChainAmpD_four_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss)
    (σ : Assign Γ) (x : ℕ → Fin 4 → ℂ) :
    multiChainAmpD t ⟨0, L, 0, true⟩ η 4 hss σ =
      (-(photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) *
        (if hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) then
          (hss.map fun hs => chainEntryD
            (semF (if photonCount (Γ := Γ) hs = 2 then [Γ.g.nH] else [])
              (fun y => fval0 y (chainLineD t ⟨0, L, 0, true⟩ η .metric hs
                ((tgtGluonReps (Γ := Γ)).map
                  (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)))) x) σ hs).prod
        else ∑ ρ : Fin 4, DiracModel4.η ρ *
          (hss.map fun hs => chainEntryD (fval0 (Function.update x Γ.g.nH (basisSlot ρ))
            (chainLineD t ⟨0, L, 0, true⟩ η .metric hs
              ((tgtGluonReps (Γ := Γ)).map
                (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)))) σ hs).prod) +
      (photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 *
        (hss.map fun hs => chainEntryD (fval0 x (chainLineD t ⟨0, L, 0, true⟩ η .momenta hs
          ((tgtGluonReps (Γ := Γ)).map
            (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)))) σ hs).prod := by
  have hshape : ∀ hs ∈ hss, ∃ h0 rest, hs = h0 :: rest ∧
      ∀ ho ∈ rest, Γ.g.kind (Γ.g.vtx ho) ≠ .target := fun hs hm => by
    obtain ⟨h0, rfl⟩ := openChains_mem_walk h hm
    exact ⟨h0, _, rfl, fun ho hho => walkQuark_vtx_ne_target hho⟩
  rw [multiChainAmpD]
  dsimp only
  congr 2
  · split_ifs with hany
    · have hany' : ∃ hs₀ ∈ hss, 2 ≤ photonCount (Γ := Γ) hs₀ := by
        obtain ⟨hs₀, hm₀, h2⟩ := List.any_eq_true.mp hany
        exact ⟨hs₀, hm₀, of_decide_eq_true h2⟩
      refine congrArg List.prod (List.map_congr_left fun hs hm => ?_)
      have h02 := photonCount_zero_or_two_lowOrder hD hk h hany' hm
      obtain ⟨h0, rest, rfl, hrest⟩ := hshape hs hm
      have hc := photonLabelsOn_metric_lowOrder hD hk (h0 :: rest) hrest
      simp only [List.tail_cons] at hc
      by_cases h2 : photonCount (Γ := Γ) (h0 :: rest) = 2
      · rw [ite_eq_left h2, chainMatMD_none_four_lowOrder hD hk t L η .metric h0 rest _ hrest
          [Γ.g.nH] x (Or.inr ⟨rfl, hc.trans h2⟩)]
      · rw [ite_eq_right h2, chainMatMD_none_four_lowOrder hD hk t L η .metric h0 rest _ hrest
          [] x (Or.inl ⟨rfl, hc.trans (h02.resolve_right h2)⟩)]
    · refine Finset.sum_congr rfl fun ρ _ => congrArg _ (congrArg List.prod
        (List.map_congr_left fun hs hm => ?_))
      obtain ⟨h0, rest, rfl, hrest⟩ := hshape hs hm
      rw [chainMatMD_some_four_lowOrder hD hk t L η .metric h0 rest _ hrest ρ x,
        fval0_photonSubst]
  · refine congrArg List.prod (List.map_congr_left fun hs hm => ?_)
    obtain ⟨h0, rest, rfl, hrest⟩ := hshape hs hm
    rw [chainMatMD_none_four_lowOrder hD hk t L η .momenta h0 rest _ hrest [] x
      (Or.inl ⟨rfl, photonLabelsOn_momenta rest⟩)]
    rfl

open Chain in
/-- **[R.15c.1.h235]** A low-order chain line without photon label does not depend on the
vector of the photon label `nH` ([R.15c.1.h223]). -/
theorem fval0_update_chainLineD_of_zero (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) (hrest : ∀ ho ∈ rest, Γ.g.kind (Γ.g.vtx ho) ≠ .target)
    (h0c : photonLabelsOn pm rest = 0) (x : ℕ → Fin 4 → ℂ) (v : Fin 4 → ℂ) :
    fval0 (Function.update x Γ.g.nH v) (chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))) =
      fval0 x (chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))) := by
  have hc := chainLineD_counts_lowOrder hD hk t L η pm h0 rest μT hrest
  simp only [fval0, fsum]
  congr 1
  apply List.map_congr_left
  intro w hw
  by_cases hw0 : w.1 = 0
  · simp [hw0]
  · have hl : labelCount Γ.g.nH w.2 = 0 := by rw [(hc w hw hw0).2, ite_eq_left rfl, h0c]
    rw [wordEnv_update (DiracModelD.rules 4) Γ.g.nH v x 0 w.2 hl]

/-- **[R.15c.1.h235]** The chain entry [GE.E24r] is linear in the chain matrix. -/
theorem chainEntryD_sum_smul (c : Fin 4 → ℂ) (M : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (σ : Assign Γ) (hs : List (Fin Γ.g.nH)) :
    chainEntryD (∑ μ, c μ • M μ) σ hs = ∑ μ, c μ * chainEntryD (M μ) σ hs := by
  unfold chainEntryD
  split <;> simp [Matrix.sum_apply]

/-- **[R.15c.1.h236]** A product over factors of which those with weight `2` are
contractions `Σ_μ c_μ G_i(μ)` and those with weight `0` do not depend on `μ`, with weights
adding up to two, is the contraction of the product. -/
theorem prod_contract_of_sum_two {ι : Type*} (l : List ι) (n : ι → ℕ) (E : ι → ℂ)
    (G : ι → Fin 4 → ℂ) (c : Fin 4 → ℂ) (hl : (l.map n).sum = 2)
    (h : ∀ i ∈ l, (n i = 2 ∧ E i = ∑ μ, c μ * G i μ) ∨ (n i = 0 ∧ ∀ μ, E i = G i μ)) :
    (l.map E).prod = ∑ μ, c μ * (l.map fun i => G i μ).prod := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons] at hl
    rcases h a (by simp) with ⟨ha2, hE⟩ | ⟨ha0, hE⟩
    · have hz : ∀ i ∈ l, ∀ μ, E i = G i μ := by
        intro i hi
        have hni : n i = 0 :=
          List.sum_eq_zero_iff.mp (by omega) _ (List.mem_map_of_mem (f := n) hi)
        rcases h i (List.mem_cons_of_mem _ hi) with ⟨h2, -⟩ | ⟨-, hG⟩
        · omega
        · exact hG
      simp only [List.map_cons, List.prod_cons, hE, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [List.map_congr_left (fun i hi => hz i hi μ), mul_assoc]
    · rw [List.map_cons, List.prod_cons,
        ih (by omega) fun i hi => h i (List.mem_cons_of_mem _ hi), Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [List.map_cons, List.prod_cons, hE μ]
      ring

open Chain in
/-- **[R.15c.1.h237]** The amplitude of the open chains [GE.E24t] at low order, the tree split
and `d = 4` ([R.15c.1.h234]) with the metric part in the single form
`Σ_ρ η^{ρρ} ∏_c M_c(e_ρ)` in both photon placements ([R.15c.1.h233], [R.15c.1.h235],
[R.15c.1.h236]). -/
theorem multiChainAmpD_four_lowOrder_contract (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (t : Term Γ) (L : FullLoop Γ) (η : ℝ) {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) (σ : Assign Γ) (x : ℕ → Fin 4 → ℂ) :
    multiChainAmpD t ⟨0, L, 0, true⟩ η 4 hss σ =
      (-(photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) *
        ∑ ρ : Fin 4, DiracModel4.η ρ *
          (hss.map fun hs => chainEntryD (fval0 (Function.update x Γ.g.nH (basisSlot ρ))
            (chainLineD t ⟨0, L, 0, true⟩ η .metric hs
              ((tgtGluonReps (Γ := Γ)).map
                (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)))) σ hs).prod +
      (photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 *
        (hss.map fun hs => chainEntryD (fval0 x (chainLineD t ⟨0, L, 0, true⟩ η .momenta hs
          ((tgtGluonReps (Γ := Γ)).map
            (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)))) σ hs).prod := by
  rw [multiChainAmpD_four_lowOrder hD hk t L η h σ x]
  congr 2
  split_ifs with hany
  · have hany' : ∃ hs₀ ∈ hss, 2 ≤ photonCount (Γ := Γ) hs₀ := by
      obtain ⟨hs₀, hm₀, h2⟩ := List.any_eq_true.mp hany
      exact ⟨hs₀, hm₀, of_decide_eq_true h2⟩
    refine prod_contract_of_sum_two hss (fun hs => photonCount (Γ := Γ) hs) _ _ _
      (photonCount_sum_lowOrder hD hk h) fun hs hm => ?_
    have h02 := photonCount_zero_or_two_lowOrder hD hk h hany' hm
    obtain ⟨h0, rest, rfl⟩ := openChains_mem_walk h hm
    have hrest : ∀ ho ∈ walkQuark Γ.g.nH h0, Γ.g.kind (Γ.g.vtx ho) ≠ .target :=
      fun ho hho => walkQuark_vtx_ne_target hho
    have hc := photonLabelsOn_metric_lowOrder hD hk (h0 :: walkQuark Γ.g.nH h0) hrest
    simp only [List.tail_cons] at hc
    rcases h02 with h0' | h2
    · refine Or.inr ⟨h0', fun μ => ?_⟩
      simp only [h0', OfNat.zero_ne_ofNat, ite_false]
      rw [fval0_update_chainLineD_of_zero hD hk t L η .metric h0 _ _ hrest (hc.trans h0')]
      rfl
    · refine Or.inl ⟨h2, ?_⟩
      simp only [h2, ite_true]
      exact chainEntryD_sum_smul _ _ σ _
  · rfl

/-- **[R.15c.1.h238]** At low order the tails of the open chains [GE.E24n] list every
non-target vertex exactly once, by its outgoing quark half-edge ([R.15c.1.h230],
[R.15c.1.h231]). -/
theorem openChains_tails_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) {t : Term Γ}
    {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss) :
    (hss.flatMap List.tail).Nodup ∧
      (∀ q ∈ hss.flatMap List.tail, ∀ q' ∈ hss.flatMap List.tail,
        Γ.g.vtx q = Γ.g.vtx q' → q = q') ∧
      (∀ q ∈ hss.flatMap List.tail, Γ.g.kind (Γ.g.vtx q) ≠ .target) ∧
      ∀ v, Γ.g.kind v ≠ .target → ∃ q ∈ hss.flatMap List.tail, Γ.g.vtx q = v := by
  classical
  obtain ⟨starts, hnd, htgt, rfl, hcov⟩ := openChains_spec h
  have hLeq : ∀ s : List (Fin Γ.g.nH),
      (s.map fun h0 => h0 :: walkQuark Γ.g.nH h0).flatMap List.tail =
        s.flatMap fun h0 => walkQuark Γ.g.nH h0 := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, List.tail_cons]
  rw [hLeq]
  have hmemL : ∀ q ∈ starts.flatMap (fun h0 => walkQuark Γ.g.nH h0),
      ∃ h0 ∈ starts, q ∈ walkQuark Γ.g.nH h0 := by
    intro q hq; simpa using hq
  have hq : ∀ q ∈ starts.flatMap (fun h0 => walkQuark Γ.g.nH h0),
      (∃ g, Γ.g.field q = .quark g) ∧ Γ.g.kind (Γ.g.vtx q) ≠ .target := by
    intro q hq
    obtain ⟨h0, -, hq0⟩ := hmemL q hq
    obtain ⟨p, -, hp⟩ := walkQuark_exists_pred _ hq0
    exact ⟨nextQuark_field hp, walkQuark_vtx_ne_target hq0⟩
  refine ⟨?_, ?_, fun q hq' => (hq q hq').2, fun v hv => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun h0 hh0 => ?_, hnd.imp_of_mem fun ha hb hab => ?_⟩
    · have hn : h0 ∉ walkQuark Γ.g.nH h0 := fun hm =>
        walkQuark_vtx_ne_target hm (htgt h0 hh0)
      exact (List.nodup_cons.mp (walkQuark_nodup_lowOrder hD hk _ hn)).2
    · intro q h1 h2
      exact hab (walkQuark_target_unique hD hk (htgt _ ha) (htgt _ hb) _ _ h1 h2)
  · intro q hqL q' hqL' he
    obtain ⟨⟨g, hg⟩, hnt⟩ := hq q hqL
    obtain ⟨⟨g', hg'⟩, -⟩ := hq q' hqL'
    obtain ⟨_, b, a, hbv, hav, hb, ha, hu⟩ := lowOrder_quark_slots hD hk hnt
    have e1 := (hu q rfl (by simp [hg, FieldKind.quarkLike])).resolve_right
      (fun e => by simp [e, ha] at hg)
    have e2 := (hu q' he.symm (by simp [hg', FieldKind.quarkLike])).resolve_right
      (fun e => by simp [e, ha] at hg')
    rw [e1, e2]
  · obtain ⟨hs, hm, ho, hho, rfl⟩ := hcov v hv
    obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hm
    exact ⟨ho, List.mem_flatMap.mpr ⟨h0, hh0, hho⟩, rfl⟩

/-- **[R.15c.1.h239]** At low order a product over the vertices regroups as the target vertex
times the vertices along the open chains, in chain order ([R.15c.1.h238]). -/
theorem prod_vertices_openChains {M : Type*} [CommMonoid M] (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) {vT : Fin Γ.g.nV} (hvT : Γ.g.kind vT = .target)
    (F : Fin Γ.g.nV → M) :
    ∏ v, F v = F vT * ((hss.flatMap List.tail).map fun q => F (Γ.g.vtx q)).prod := by
  classical
  obtain ⟨hnd, hinj, hnt, hcov⟩ := openChains_tails_lowOrder hD hk h
  obtain ⟨vT', hT⟩ := hD.exists_target
  have hT' : ∀ v, Γ.g.kind v = .target ↔ v = vT := fun v =>
    (hT v).trans (by rw [(hT vT).mp hvT])
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ vT)]
  congr 1
  have e : ((hss.flatMap List.tail).map fun q => F (Γ.g.vtx q)) =
      ((hss.flatMap List.tail).map Γ.g.vtx).map F := by simp [List.map_map, Function.comp_def]
  rw [e, ← List.prod_toFinset F (List.Nodup.map_on hinj hnd)]
  congr 1
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, List.mem_toFinset, List.mem_map]
  constructor
  · intro hv; exact hcov v (fun e => hv ((hT' v).mp e))
  · rintro ⟨q, hq, rfl⟩ e; exact hnt q hq ((hT' _).mpr e)

/-- **[R.15c.1.h240]** Every open chain [GE.E24n] starts at a target half-edge of quark field. -/
theorem openChains_head_quark {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) {hs : List (Fin Γ.g.nH)} (hm : hs ∈ hss) :
    ∃ h0, hs = h0 :: walkQuark Γ.g.nH h0 ∧ Γ.g.kind (Γ.g.vtx h0) = .target ∧
      ∃ f, Γ.g.field h0 = .quark f := by
  unfold openChains at h
  split at h
  · cases h
  · rename_i vT hvT
    dsimp only at h
    split_ifs at h with hc
    injection h with h
    subst h
    have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hmem, hq⟩ := List.mem_filter.mp hh0
    have hv : Γ.g.vtx h0 = vT := by simpa [hList] using hmem
    refine ⟨h0, rfl, hv ▸ hvT', ?_⟩
    split at hq <;> first | exact ⟨_, by assumption⟩ | cases hq

/-- **[R.15c.1.h240]** Every target half-edge of quark field starts an open chain. -/
theorem openChains_complete (hD : Γ.IsDIS) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) {h0 : Fin Γ.g.nH} {f : Fin nf}
    (ht : Γ.g.kind (Γ.g.vtx h0) = .target) (hf : Γ.g.field h0 = .quark f) :
    h0 :: walkQuark Γ.g.nH h0 ∈ hss := by
  unfold openChains at h
  split at h
  · cases h
  · rename_i vT hvT
    dsimp only at h
    split_ifs at h with hc
    injection h with h
    subst h
    have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    obtain ⟨vT', hT⟩ := hD.exists_target
    have hv : Γ.g.vtx h0 = vT := ((hT _).mp ht).trans ((hT _).mp hvT').symm
    refine List.mem_map.mpr ⟨h0, ?_, rfl⟩
    simp [hList, hv, hf]

/-- **[R.15c.1.h252]** The outgoing half-edges of all open chains occur only once. -/
theorem openChains_flatten_nodup (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) {t : Term Γ}
    {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss) : hss.flatten.Nodup := by
  obtain ⟨starts, hnd, htgt, hss_eq, -⟩ := openChains_spec h
  rw [hss_eq, List.nodup_flatten, List.pairwise_map]
  refine ⟨fun l hl => ?_, hnd.imp_of_mem fun ha hb hab => ?_⟩
  · obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hl
    exact walkQuark_nodup_lowOrder hD hk _ fun hm =>
      walkQuark_vtx_ne_target hm (htgt h0 hh0)
  · intro q hq1 hq2
    rcases List.mem_cons.mp hq1 with e1 | hq1 <;> rcases List.mem_cons.mp hq2 with e2 | hq2
    · exact hab (e1.symm.trans e2)
    · exact walkQuark_vtx_ne_target hq2 (e1 ▸ htgt _ ha)
    · exact walkQuark_vtx_ne_target hq1 (e2 ▸ htgt _ hb)
    · exact hab (walkQuark_target_unique hD hk (htgt _ ha) (htgt _ hb) _ _ hq1 hq2)

/-- **[R.15c.1.h241]** At low order off the photon bubble, a product over the lines (one
representative `h < pair h` each) regroups as the quark lines along the open chains [GE.E24n]
(each read at its outgoing quark half-edge) times the gluon lines ([R.15c.1.h199],
[R.15c.1.h204], [R.15c.1.h240]). -/
theorem prod_lines_openChains {M : Type*} [CommMonoid M] (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 1) (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ}
    {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss) (G : Fin Γ.g.nH → M) :
    ∏ x ∈ Finset.univ.filter (fun x : Fin Γ.g.nH => x < Γ.g.pair x), G x =
      (hss.flatten.map fun q => G (min q (Γ.g.pair q))).prod *
        ∏ x ∈ Finset.univ.filter (fun x : Fin Γ.g.nH => x < Γ.g.pair x ∧
          Γ.g.field x = .gluon), G x := by
  classical
  have hqa : ∀ x f, Γ.g.field x = .quark f → Γ.g.field (Γ.g.pair x) = .antiquark f :=
    fun x f hx => by rw [hD.wf.dual, hx]; rfl
  have haq : ∀ x f, Γ.g.field x = .antiquark f → Γ.g.field (Γ.g.pair x) = .quark f :=
    fun x f hx => by rw [hD.wf.dual, hx]; rfl
  have hQnd := openChains_flatten_nodup hD hk h
  have hQq : ∀ q ∈ hss.flatten, ∃ f, Γ.g.field q = .quark f := by
    intro q hq
    obtain ⟨hs, hm, hqs⟩ := List.mem_flatten.mp hq
    obtain ⟨h0, rfl, -, hf0⟩ := openChains_head_quark h hm
    rcases List.mem_cons.mp hqs with rfl | hqs
    · exact hf0
    · obtain ⟨p, -, hp⟩ := walkQuark_exists_pred _ hqs
      exact nextQuark_field hp
  have hQall : ∀ q f, Γ.g.field q = .quark f → q ∈ hss.flatten := by
    intro q f hq
    obtain ⟨h0, ht0, hf0, hq0⟩ := quark_mem_target_walk_lowOrder hD hk hbub hq
    exact List.mem_flatten.mpr ⟨_, openChains_complete hD h ht0 hf0, hq0⟩
  have hne : ∀ q ∈ hss.flatten, q ≠ Γ.g.pair q := fun q hq e => by
    obtain ⟨f, hf⟩ := hQq q hq
    have := hqa q f hf
    rw [← e, hf] at this
    cases this
  -- the representative of the line of `q`
  have hinj : ∀ q ∈ hss.flatten, ∀ q' ∈ hss.flatten,
      min q (Γ.g.pair q) = min q' (Γ.g.pair q') → q = q' := by
    intro q hq q' hq' he
    obtain ⟨f, hf⟩ := hQq q hq
    obtain ⟨f', hf'⟩ := hQq q' hq'
    rcases min_choice q (Γ.g.pair q) with e1 | e1 <;>
      rcases min_choice q' (Γ.g.pair q') with e2 | e2 <;> rw [e1, e2] at he
    · exact he
    · have := hqa _ _ hf'; rw [← he, hf] at this; cases this
    · have := hqa _ _ hf; rw [he, hf'] at this; cases this
    · have := congrArg Γ.g.pair he; rwa [Γ.g.pair_invol, Γ.g.pair_invol] at this
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun x : Fin Γ.g.nH => x < Γ.g.pair x) (fun x => Γ.g.field x = .gluon),
    Finset.filter_filter, mul_comm]
  congr 1
  have e : (hss.flatten.map fun q => G (min q (Γ.g.pair q))) =
      (hss.flatten.map fun q => min q (Γ.g.pair q)).map G := by
    simp [List.map_map, Function.comp_def]
  rw [e, ← List.prod_toFinset G (List.Nodup.map_on hinj hQnd), Finset.filter_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hr, hg⟩
    rcases (line_species_lowOrder hD hk).1 r with hql | hgl
    · revert hql
      cases hfr : Γ.g.field r with
      | quark f =>
        intro _
        refine ⟨r, hQall r f hfr, min_eq_left hr.le⟩
      | antiquark f =>
        intro _
        refine ⟨Γ.g.pair r, hQall _ f (haq r f hfr), ?_⟩
        rw [Γ.g.pair_invol]; exact min_eq_right hr.le
      | _ => simp [FieldKind.quarkLike]
    · exact absurd hgl hg
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨f, hf⟩ := hQq q hq
    rcases lt_or_gt_of_ne (hne q hq) with hlt | hlt
    · rw [min_eq_left hlt.le]; exact ⟨hlt, by rw [hf]; simp⟩
    · rw [min_eq_right hlt.le, Γ.g.pair_invol]
      exact ⟨hlt, by rw [hqa q f hf]; simp⟩

end GE

end DISFact
