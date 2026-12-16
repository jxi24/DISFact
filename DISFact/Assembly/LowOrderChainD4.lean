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

end GE

end DISFact
