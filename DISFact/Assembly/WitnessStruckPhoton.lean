import DISFact.Assembly.WitnessStruckCoord
import DISFact.Assembly.RouteAvoid

/-!
# The photon path of the struck-line graph [P5.V.d2]

The regions of a struck-line graph contain no vertex but the target, because `q` can avoid them ([GE.7u]) and every photon
path passes `x, p, q, y`. So the search [GE.7c'] off `⋃_R A(R)` reaches both photon vertices, and the routing [GE.7] is the
canonical one ([R.15a.3.p2.v83]) with the coordinates of `StruckGraph.exists_basis`.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The half-edges at the first photon vertex. -/
theorem StruckGraph.at_x (S : StruckGraph Γ f T p q x y a b c g l r) {h : Fin Γ.g.nH} (hh : Γ.g.vtx h = x) :
    h = a ∨ h = Γ.g.pair l := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨-, -, nTx, -⟩, ⟨-, npx, -⟩, ⟨nqx, -⟩, nxy⟩ := hn
  have no : ∀ {k : Fin Γ.g.nH} {w : Fin Γ.g.nV}, h = k → Γ.g.vtx k = w → w ≠ x → False := by
    rintro k w rfl e hw
    exact hw (e.symm.trans hh)
  rcases (S.half_edges h).2 with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact .inl e
  · exact (no e S.legs.Vp.vo npx).elim
  · exact (no e S.legs.Vq.vo nqx).elim
  · exact (no e S.legs.Vp.vg npx).elim
  · exact (no e S.lT nTx).elim
  · exact (no e S.ry (Ne.symm nxy)).elim
  · exact (no e S.legs.Vp.vi npx).elim
  · exact (no e S.legs.Vq.vi nqx).elim
  · exact (no e S.cy (Ne.symm nxy)).elim
  · exact (no e S.legs.Vq.vg nqx).elim
  · exact .inr e
  · exact (no e S.rT nTx).elim

/-- **[P5.V.d2]** The half-edges at the second photon vertex. -/
theorem StruckGraph.at_y (S : StruckGraph Γ f T p q x y a b c g l r) {h : Fin Γ.g.nH} (hh : Γ.g.vtx h = y) :
    h = r ∨ h = Γ.g.pair c := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨-, -, -, nTy⟩, ⟨-, -, npy⟩, ⟨-, nqy⟩, nxy⟩ := hn
  have no : ∀ {k : Fin Γ.g.nH} {w : Fin Γ.g.nV}, h = k → Γ.g.vtx k = w → w ≠ y → False := by
    rintro k w rfl e hw
    exact hw (e.symm.trans hh)
  rcases (S.half_edges h).2 with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact (no e S.ax nxy).elim
  · exact (no e S.legs.Vp.vo npy).elim
  · exact (no e S.legs.Vq.vo nqy).elim
  · exact (no e S.legs.Vp.vg npy).elim
  · exact (no e S.lT nTy).elim
  · exact .inl e
  · exact (no e S.legs.Vp.vi npy).elim
  · exact (no e S.legs.Vq.vi nqy).elim
  · exact .inr e
  · exact (no e S.legs.Vq.vg nqy).elim
  · exact (no e S.lx nxy).elim
  · exact (no e S.rT nTy).elim

/-- **[P5.V.d2]** The regions of a struck-line graph contain no vertex but the target. -/
theorem StruckGraph.regionUnion_subset (S : StruckGraph Γ f T p q x y a b c g l r) {R : MomentumRouting Γ}
    (hA : R.QAvoids Γ.regionUnion) : Γ.regionUnion ⊆ {T} := by
  intro w hw
  rw [Finset.mem_singleton]
  have hT : T ∈ Γ.regionUnion := by
    obtain ⟨A, hA'⟩ := (CutGraph.mem_regionUnion w).mp hw
    exact (CutGraph.mem_regionUnion T).mpr ⟨A, A.2.target_mem T S.kT⟩
  have src : ∀ v, Γ.g.kind v = .current f → qSource Γ v ≠ 0 := by
    intro v hv
    unfold qSource
    rw [hv]
    simp only [VertexKind.photonFlavor, Option.isSome_some, if_true]
    split <;> decide
  have z : ∀ {h v}, Γ.g.vtx h = v → v ∈ Γ.regionUnion → R.qCoeff h = 0 := by
    rintro h v rfl hv
    exact hA h hv
  have z' : ∀ {h v}, Γ.g.vtx (Γ.g.pair h) = v → v ∈ Γ.regionUnion → R.qCoeff h = 0 := by
    intro h v e hv
    have h1 := z e hv
    rw [R.pair_q, neg_eq_zero] at h1
    exact h1
  have noX : R.qCoeff a = 0 → False := by
    intro ha
    refine src x S.kx ((R.cons_q x).symm.trans (Finset.sum_eq_zero fun h hh => ?_))
    rcases S.at_x (Finset.mem_filter.mp hh).2 with e | e
    · rw [e]; exact ha
    · rw [e]; exact z' (by rw [Γ.g.pair_invol]; exact S.lT) hT
  have noY : R.qCoeff c = 0 → False := by
    intro hc
    refine src y S.ky ((R.cons_q y).symm.trans (Finset.sum_eq_zero fun h hh => ?_))
    rcases S.at_y (Finset.mem_filter.mp hh).2 with e | e
    · rw [e]; exact z' S.rT hT
    · rw [e, R.pair_q, hc, neg_zero]
  rcases S.cover w with e | e | e | e | e
  · exact e
  · exact (noX (z' S.legs.Vp.vi (e ▸ hw))).elim
  · exact (noY (z S.legs.Vq.vo (e ▸ hw))).elim
  · exact (noX (z S.ax (e ▸ hw))).elim
  · exact (noY (z' S.cy (e ▸ hw))).elim

/-- **[P5.V.d2]** The photon search [GE.7c'] off a set with no vertex but the target reaches both photon vertices. -/
theorem StruckGraph.photon_reach (S : StruckGraph Γ f T p q x y a b c g l r) {A : Finset (Fin Γ.g.nV)}
    (hA : A ⊆ {T}) {v : Fin Γ.g.nV} (hv : v = x ∨ v = y) :
    Canon.bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ A) && decide (Γ.g.vtx (Γ.g.pair h) ∉ A)) (Canon.rootInit Γ)
      Γ.g.nV v ≠ none := by
  have hV : 3 ≤ Γ.g.nV := by
    have h := S.nodup.length_le_card
    simp only [List.length_cons, List.length_nil, Fintype.card_fin] at h
    omega
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, -⟩ := hn
  have ok : ∀ {h : Fin Γ.g.nH} {u w : Fin Γ.g.nV}, Γ.g.vtx h = u → Γ.g.vtx (Γ.g.pair h) = w → T ≠ u → T ≠ w →
      (decide (Γ.g.vtx h ∉ A) && decide (Γ.g.vtx (Γ.g.pair h) ∉ A)) = true := by
    rintro h u w rfl rfl h1 h2
    have m : ∀ v, T ≠ v → v ∉ A := fun v h3 h4 => h3 (Finset.mem_singleton.mp (hA h4)).symm
    simp [m _ h1, m _ h2]
  have pa : Γ.g.vtx (Γ.g.pair (Γ.g.pair a)) = x := by rw [Γ.g.pair_invol]; exact S.ax
  have pb : Γ.g.vtx (Γ.g.pair (Γ.g.pair b)) = p := by rw [Γ.g.pair_invol]; exact S.legs.Vp.vo
  have pc : Γ.g.vtx (Γ.g.pair (Γ.g.pair c)) = q := by rw [Γ.g.pair_invol]; exact S.legs.Vq.vo
  have r0 : ∀ {w}, Canon.isRoot Γ w = true → Canon.rootInit Γ w ≠ none := by
    intro w h; simp [Canon.rootInit, h]
  rcases S.root with h | h
  · have hp := Canon.bfsFrom_succ_grow (fun h => decide (Γ.g.vtx h ∉ A) && decide (Γ.g.vtx (Γ.g.pair h) ∉ A))
      (Canon.rootInit Γ) (n := 0) (Γ.g.pair a) (ok S.legs.Vp.vi pa nTp nTx) S.legs.Vp.vi pa (r0 h)
    have hq := Canon.bfsFrom_succ_grow _ _ (Γ.g.pair b) (ok S.legs.Vq.vi pb nTq nTp) S.legs.Vq.vi pb hp
    have hy := Canon.bfsFrom_succ_grow _ _ (Γ.g.pair c) (ok S.cy pc nTy nTq) S.cy pc hq
    rcases hv with e | e
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (Nat.zero_le _) (r0 h)
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ hV hy
  · have hq := Canon.bfsFrom_succ_grow (fun h => decide (Γ.g.vtx h ∉ A) && decide (Γ.g.vtx (Γ.g.pair h) ∉ A))
      (Canon.rootInit Γ) (n := 0) c (ok S.legs.Vq.vo S.cy nTq nTy) S.legs.Vq.vo S.cy (r0 h)
    have hp := Canon.bfsFrom_succ_grow _ _ b (ok S.legs.Vp.vo S.legs.Vq.vi nTp nTq) S.legs.Vp.vo S.legs.Vq.vi hq
    have hx := Canon.bfsFrom_succ_grow _ _ a (ok S.ax S.legs.Vp.vi nTx nTp) S.ax S.legs.Vp.vi hp
    rcases hv with e | e
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ hV hx
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (Nat.zero_le _) (r0 h)

/-- **[P5.V.d2] The hypothesis `hS` of `exists_basis_routing`:** the canonical routing off `⋃_R A(R)` exists. -/
theorem StruckGraph.canonical_isSome (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 2) {R : MomentumRouting Γ} (hR : routing Γ = some R) :
    (canonicalRoutingAvoiding Γ Γ.regionUnion).isSome = true := by
  have hV : 0 < Γ.g.nV := lt_of_le_of_lt (Nat.zero_le _) T.isLt
  have hsub := S.regionUnion_subset (routing_qAvoids_regionUnion hD hk R hR)
  have hq : ∑ v, qSource Γ v = 0 := by
    have h1 : ∑ v, qSource Γ v = ∑ v, ∑ h ∈ Γ.g.halfEdgesAt v, R.qCoeff h :=
      Finset.sum_congr rfl fun v _ => (R.cons_q v).symm
    rw [h1, Canon.sum_halfEdgesAt]
    exact Canon.sum_pair_antisymm _ R.pair_q
  have hreach : ∀ v, qSource Γ v ≠ 0 → v = x ∨ v = y := by
    intro v hv
    rcases S.cover v with e | e | e | e | e
    · exact (hv (by unfold qSource; rw [e, S.kT]; simp [VertexKind.photonFlavor])).elim
    · exact (hv (by unfold qSource; rw [e, S.legs.Vp.kind]; simp [VertexKind.photonFlavor])).elim
    · exact (hv (by unfold qSource; rw [e, S.legs.Vq.kind]; simp [VertexKind.photonFlavor])).elim
    · exact .inl e
    · exact .inr e
  obtain ⟨r', hr⟩ := Canon.root_exists (Γ := Γ) hV
  have hlen := Canon.chords_length S.legs.wf hV r' (Canon.up_isTree S.legs.wf r' hr)
  unfold canonicalRoutingAvoiding
  rw [dite_eq_left hlen, dite_eq_left (Canon.checks_avoiding S.legs.wf hV hq _
    (fun v hv => S.photon_reach hsub (hreach v hv)) hlen)]
  rfl

/-- **[P5.V.d2]** `StruckBasis` for the routing [GE.7] of every struck-line graph, without the hypothesis `hS`. -/
theorem StruckGraph.exists_basis_of_routing (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (hk : Γ.g.gPower ≤ 2) (hL : Γ.g.loops = 2) {R : MomentumRouting Γ} (hR : routing Γ = some R) :
    ∃ jg jt, StruckBasis R a g jg jt ∧ (R.coord jg = g ∨ R.coord jg = Γ.g.pair g) ∧
      R.coord jt ≠ b ∧ R.coord jt ≠ Γ.g.pair b :=
  S.exists_basis_routing hD hL (S.canonical_isSome hD hk hR) hR

end GE

end DISFact
