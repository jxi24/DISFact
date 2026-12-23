import DISFact.Assembly.WitnessStruckRouting
import DISFact.Graphs.QuarkFirst

/-!
# The coordinates of the struck-line graph [P5.V.d2] (B94 item 4 (A))

In the canonical routing the two chords of a struck-line graph are the gluon ([GE.7b9]) and one target leg, for every
labelling, so `StruckBasis` holds. The photon tree [GE.7c'] is not searched along quark lines first: in some labellings
the photon momentum runs through the gluon (`exists_qCoeff_gluon_ne_zero`). No value depends on that since B126 (B).
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** One more sweep reaches the vertices with an allowed line to a visited one. -/
theorem Canon.bfsFrom_succ_grow (allowed : Fin Γ.g.nH → Bool) (init : Canon.VisMap Γ) {n : ℕ} {v w : Fin Γ.g.nV}
    (h : Fin Γ.g.nH) (ha : allowed h = true) (hv : Γ.g.vtx h = v) (hw : Γ.g.vtx (Γ.g.pair h) = w)
    (h0 : Canon.bfsFrom Γ allowed init n w ≠ none) : Canon.bfsFrom Γ allowed init (n + 1) v ≠ none := by
  subst hv hw
  exact Canon.bfsStep_grow allowed _ h ha h0

/-- **[P5.V.d2]** Visited vertices stay visited. -/
theorem Canon.bfsFrom_ne_none_of_le (allowed : Fin Γ.g.nH → Bool) (init : Canon.VisMap Γ) {v : Fin Γ.g.nV} {m n : ℕ}
    (hmn : m ≤ n) (h0 : Canon.bfsFrom Γ allowed init m v ≠ none) : Canon.bfsFrom Γ allowed init n v ≠ none := by
  induction n, hmn using Nat.le_induction with
  | base => exact h0
  | succ n _ ih =>
    change Canon.bfsStep Γ allowed _ v ≠ none
    rw [Canon.bfsStep_mono allowed _ v ih]
    exact ih

/-- **[P5.V.d2]** The root of the search is one of the two photon vertices. -/
theorem StruckGraph.root (S : StruckGraph Γ f T p q x y a b c g l r) :
    Canon.isRoot Γ x = true ∨ Canon.isRoot Γ y = true := by
  unfold Canon.isRoot
  cases h : ((List.finRange Γ.g.nV).find? fun u =>
      (Γ.g.kind u).photonFlavor.isSome && Canon.hasOffTargetLine Γ u).or
    ((List.finRange Γ.g.nV).find? fun u => (Γ.g.kind u).photonFlavor.isSome) with
  | none =>
    have h1 := List.find?_eq_none.mp (Option.or_eq_none_iff.mp h).2 x (List.mem_finRange _)
    rw [S.kx] at h1
    exact absurd rfl h1
  | some v =>
    have h1 : (Γ.g.kind v).photonFlavor.isSome = true := by
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · have h2 : ((Γ.g.kind v).photonFlavor.isSome && Canon.hasOffTargetLine Γ v) = true :=
          List.find?_some (p := fun u => (Γ.g.kind u).photonFlavor.isSome && Canon.hasOffTargetLine Γ u) h
        exact (Bool.and_eq_true_iff.mp h2).1
      · exact List.find?_some (p := fun u => (Γ.g.kind u).photonFlavor.isSome) h
    rcases S.cover v with e | e | e | e | e
    · rw [e, S.kT] at h1; cases h1
    · rw [e, S.legs.Vp.kind] at h1; cases h1
    · rw [e, S.legs.Vq.kind] at h1; cases h1
    · left; exact beq_iff_eq.mpr e.symm
    · right; exact beq_iff_eq.mpr e.symm

/-- **[P5.V.d2]** The quark pass [GE.7b7] reaches every vertex but the target. -/
theorem StruckGraph.quarkSeed_ne_none (S : StruckGraph Γ f T p q x y a b c g l r) {v : Fin Γ.g.nV} (hv : v ≠ T) :
    Canon.quarkSeed Γ v ≠ none := by
  have hV : 3 ≤ Γ.g.nV := by
    have h := S.nodup.length_le_card
    simp only [List.length_cons, List.length_nil, Fintype.card_fin] at h
    omega
  have kx : Γ.g.kind x ≠ .target := by rw [S.kx]; simp
  have ky : Γ.g.kind y ≠ .target := by rw [S.ky]; simp
  have kp : Γ.g.kind p ≠ .target := by rw [S.legs.Vp.kind]; simp
  have kq : Γ.g.kind q ≠ .target := by rw [S.legs.Vq.kind]; simp
  have ok : ∀ {h : Fin Γ.g.nH} {u w : Fin Γ.g.nV}, (Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f) →
      Γ.g.vtx h = u → Γ.g.vtx (Γ.g.pair h) = w → Γ.g.kind u ≠ .target → Γ.g.kind w ≠ .target →
      (Canon.isQuarkLine Γ h && !Canon.atTarget Γ h) = true := by
    rintro h u w hf rfl rfl h1 h2
    rcases hf with e | e <;> simp [Canon.isQuarkLine, Canon.atTarget, e, h1, h2]
  have fc' : Γ.g.field (Γ.g.pair c) = .antiquark f := by rw [S.legs.wf.dual, S.legs.Vq.fo]; rfl
  have pa : Γ.g.vtx (Γ.g.pair (Γ.g.pair a)) = x := by rw [Γ.g.pair_invol]; exact S.ax
  have pb : Γ.g.vtx (Γ.g.pair (Γ.g.pair b)) = p := by rw [Γ.g.pair_invol]; exact S.legs.Vp.vo
  have pc : Γ.g.vtx (Γ.g.pair (Γ.g.pair c)) = q := by rw [Γ.g.pair_invol]; exact S.legs.Vq.vo
  have r0 : ∀ {w}, Canon.isRoot Γ w = true → Canon.rootInit Γ w ≠ none := by
    intro w h; simp [Canon.rootInit, h]
  unfold Canon.quarkSeed
  rcases S.root with h | h
  · have hp := Canon.bfsFrom_succ_grow (fun h => Canon.isQuarkLine Γ h && !Canon.atTarget Γ h) (Canon.rootInit Γ)
      (n := 0) (Γ.g.pair a) (ok (.inr S.legs.Vp.fi) S.legs.Vp.vi pa kp kx) S.legs.Vp.vi pa (r0 h)
    have hq := Canon.bfsFrom_succ_grow _ _ (Γ.g.pair b) (ok (.inr S.legs.Vq.fi) S.legs.Vq.vi pb kq kp)
      S.legs.Vq.vi pb hp
    have hy := Canon.bfsFrom_succ_grow _ _ (Γ.g.pair c) (ok (.inr fc') S.cy pc ky kq) S.cy pc hq
    rcases S.cover v with e | e | e | e | e
    · exact absurd e hv
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (by omega) hp
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (by omega) hq
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (Nat.zero_le _) (r0 h)
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ hV hy
  · have hq := Canon.bfsFrom_succ_grow (fun h => Canon.isQuarkLine Γ h && !Canon.atTarget Γ h) (Canon.rootInit Γ)
      (n := 0) c (ok (.inl S.legs.Vq.fo) S.legs.Vq.vo S.cy kq ky) S.legs.Vq.vo S.cy (r0 h)
    have hp := Canon.bfsFrom_succ_grow _ _ b (ok (.inl S.legs.Vp.fo) S.legs.Vp.vo S.legs.Vq.vi kp kq)
      S.legs.Vp.vo S.legs.Vq.vi hq
    have hx := Canon.bfsFrom_succ_grow _ _ a (ok (.inl S.legs.fa) S.ax S.legs.Vp.vi kx kp) S.ax S.legs.Vp.vi hp
    rcases S.cover v with e | e | e | e | e
    · exact absurd e hv
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (by omega) hp
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (by omega) hq
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ hV hx
    · rw [e]; exact Canon.bfsFrom_ne_none_of_le _ _ (Nat.zero_le _) (r0 h)

/-- **[P5.V.d2]** The gluon is a chord. -/
theorem StruckGraph.gluon_off_tree (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) :
    Canon.isTree Γ g = false := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, -, -⟩, -⟩ := hn
  refine Canon.not_isTree_of_quarkSeed (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) ?_ ?_ ?_ ?_
  · rw [S.legs.Vp.vg]; exact S.quarkSeed_ne_none (Ne.symm nTp)
  · rw [S.legs.Vq.vg]; exact S.quarkSeed_ne_none (Ne.symm nTq)
  · simp [Canon.isQuarkLine, S.legs.Vp.fg]
  · simp [Canon.isQuarkLine, S.legs.Vq.fg]

/-- **[P5.V.d2]** One of the two target legs is a chord. -/
theorem StruckGraph.leg_off_tree (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) :
    Canon.isTree Γ l = false ∨ Canon.isTree Γ r = false := by
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨-, -, nTx, nTy⟩, -⟩ := hn
  have key : ∀ {v h}, v ≠ T → Γ.g.vtx (Γ.g.pair h) = T → Canon.up Γ v ≠ some h := by
    intro v h hv hk hu
    have h1 := (Canon.up_isQuarkLine hW (S.quarkSeed_ne_none hv) hu).2
    simp [Canon.atTarget, hk, S.kT] at h1
  by_contra hh
  simp only [not_or, Bool.not_eq_false] at hh
  obtain ⟨tl, tr⟩ := hh
  unfold Canon.isTree at tl tr
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at tl tr
  rw [S.lT, S.lx] at tl
  rw [S.ry, S.rT] at tr
  have h1 := tl.resolve_right (key (Ne.symm nTx) (by rw [Γ.g.pair_invol]; exact S.lT))
  have h2 := tr.resolve_left (key (Ne.symm nTy) S.rT)
  have h3 : l = Γ.g.pair r := Option.some.inj (h1.symm.trans h2)
  have h4 := S.fl
  rw [h3, S.legs.wf.dual, S.fr] at h4
  cases h4

/-- **[P5.V.d2] `StruckBasis` for every labelling:** in the canonical routing [GE.7p'], whatever `q` avoids, the
coordinates are the gluon and a target leg. The last three clauses are the input of `StruckBasis.solveLoops_length`. -/
theorem StruckGraph.exists_basis (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS) (hL : Γ.g.loops = 2)
    {A : Finset (Fin Γ.g.nV)} {R : MomentumRouting Γ} (hR : canonicalRoutingAvoiding Γ A = some R) :
    ∃ jg jt, StruckBasis R a g jg jt ∧ (R.coord jg = g ∨ R.coord jg = Γ.g.pair g) ∧
      R.coord jt ≠ b ∧ R.coord jt ≠ Γ.g.pair b := by
  unfold canonicalRoutingAvoiding at hR
  split at hR
  swap
  · cases hR
  rename_i hlen
  split at hR
  swap
  · cases hR
  obtain rfl := Option.some.inj hR
  have hmem : ∀ h, Canon.isTree Γ h = false →
      ∃ j, Canon.coord hlen j = h ∨ Canon.coord hlen j = Γ.g.pair h := by
    intro h hh
    have h1 : ∃ k ∈ Canon.chords Γ, k = h ∨ k = Γ.g.pair h := by
      rcases lt_or_gt_of_ne (S.legs.wf.no_external h).symm with e | e
      · refine ⟨h, ?_, .inl rfl⟩
        simp only [Canon.chords, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨List.mem_finRange _, e, hh⟩
      · refine ⟨Γ.g.pair h, ?_, .inr rfl⟩
        simp only [Canon.chords, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Canon.isTree_pair, Γ.g.pair_invol]
        exact ⟨List.mem_finRange _, e, hh⟩
    obtain ⟨k, hk, hk'⟩ := h1
    obtain ⟨n, hn⟩ := List.get_of_mem hk
    refine ⟨⟨n.1, hlen ▸ n.2⟩, ?_⟩
    have e : Canon.coord hlen ⟨n.1, hlen ▸ n.2⟩ = k := hn
    rw [e]
    exact hk'
  obtain ⟨jg, hg⟩ := hmem g (S.gluon_off_tree hD)
  have ht : ∃ jt, Canon.coord hlen jt = l ∨ Canon.coord hlen jt = Γ.g.pair l ∨ Canon.coord hlen jt = r ∨
      Canon.coord hlen jt = Γ.g.pair r := by
    rcases S.leg_off_tree hD with h | h
    · obtain ⟨j, e | e⟩ := hmem l h
      exacts [⟨j, .inl e⟩, ⟨j, .inr (.inl e)⟩]
    · obtain ⟨j, e | e⟩ := hmem r h
      exacts [⟨j, .inr (.inr (.inl e))⟩, ⟨j, .inr (.inr (.inr e))⟩]
  obtain ⟨jt, ht⟩ := ht
  have tk : ∀ {h}, h = l ∨ h = Γ.g.pair l ∨ h = r ∨ h = Γ.g.pair r →
      Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
    rintro h (rfl | rfl | rfl | rfl)
    · left; rw [S.lT, S.kT]
    · right; rw [Γ.g.pair_invol, S.lT, S.kT]
    · right; rw [S.rT, S.kT]
    · left; rw [S.rT, S.kT]
  have off : ∀ {h u w}, Γ.g.vtx h = u → Γ.g.vtx (Γ.g.pair h) = w → Γ.g.kind u ≠ .target →
      Γ.g.kind w ≠ .target → Canon.coord hlen jt ≠ h := by
    rintro h u w rfl rfl h1 h2 e
    rcases tk ht with h3 | h3 <;> rw [e] at h3
    exacts [h1 h3, h2 h3]
  have kp : Γ.g.kind p ≠ .target := by rw [S.legs.Vp.kind]; simp
  have kq : Γ.g.kind q ≠ .target := by rw [S.legs.Vq.kind]; simp
  have ne : jg ≠ jt := by
    rintro rfl
    rcases hg with e | e
    · exact off S.legs.Vp.vg S.legs.Vq.vg kp kq e
    · exact off S.legs.Vq.vg (by rw [Γ.g.pair_invol]; exact S.legs.Vp.vg) kq kp e
  have two : ∀ j, j = jg ∨ j = jt := by
    intro j
    have h1 := j.2
    have h2 := jg.2
    have h3 := jt.2
    have h4 : jg.1 ≠ jt.1 := fun e => ne (Fin.ext e)
    rw [Fin.ext_iff, Fin.ext_iff]
    omega
  exact ⟨jg, jt, S.basis_of_coord _ two ne hg ht, hg, off S.legs.Vp.vo S.legs.Vq.vi kp kq,
    off S.legs.Vq.vi (by rw [Γ.g.pair_invol]; exact S.legs.Vp.vo) kq kp⟩

/-- **[P5.V.d2] (TODO)** The routing [GE.7] of a struck-line graph is the canonical one off `⋃_R A(R)`. True because a photon
path off `⋃_R A(R)` exists ([GE.7t]) and can only be `x, p, q, y`, so the photon tree reaches both currents and the checks
[GE.7o] hold ([GE.7q.h63] proves them for the empty avoided set). -/
theorem StruckGraph.canonicalRoutingAvoiding_isSome (_S : StruckGraph Γ f T p q x y a b c g l r) (_hD : Γ.IsDIS)
    (_hg : Γ.g.gPower ≤ 2) : (canonicalRoutingAvoiding Γ Γ.regionUnion).isSome = true := by
  sorry

/-- **[P5.V.d2]** `StruckBasis` for the routing [GE.7] used by the graph values. -/
theorem StruckGraph.exists_basis_routing (S : StruckGraph Γ f T p q x y a b c g l r) (hD : Γ.IsDIS)
    (hL : Γ.g.loops = 2) (hg : Γ.g.gPower ≤ 2) {R : MomentumRouting Γ} (hR : routing Γ = some R) :
    ∃ jg jt, StruckBasis R a g jg jt ∧ (R.coord jg = g ∨ R.coord jg = Γ.g.pair g) ∧
      R.coord jt ≠ b ∧ R.coord jt ≠ Γ.g.pair b := by
  obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp (S.canonicalRoutingAvoiding_isSome hD hg)
  have h : routing Γ = some R' := by
    unfold routing
    rw [ite_eq_right (by simp [Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase]), hR']
  obtain rfl := Option.some.inj (h.symm.trans hR)
  exact S.exists_basis hD hL hR'

/-! ### The photon tree may use the gluon (B126) -/

/-- **[P5.V.d2]** A labelling of the struck-line graph, real cut. Vertices: `0` target, `1`, `2` currents, `3`, `4`
quark-gluon. Lines, by their quark ends: `l = 0`, `a = 2`, `g = 4`, `b = 6`, `c = 8`, `r = 10`. -/
abbrev struckRealLabelled (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 1, 1, 3, 3, 4, 3, 4, 4, 2, 2, 0]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .gluon, .gluon, .quark f, .antiquark f,
        .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, true, false]

set_option maxRecDepth 20000 in
/-- **[P5.V.d2] The photon momentum may run through the gluon** (B126): in this labelling the photon tree [GE.7c'] off
the target reaches the second quark-gluon vertex through the gluon `4`, not through the quark `6`. -/
theorem exists_qCoeff_gluon_ne_zero :
    ∃ R ∈ canonicalRoutingAvoiding (struckRealLabelled (0 : Fin 1)) {0}, R.qCoeff 4 = 1 ∧ R.qCoeff 6 = 0 := by
  decide

end GE

end DISFact
