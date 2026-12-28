import DISFact.Assembly.HardKernelRelabelValue
import DISFact.Assembly.OrderTwoRegions

/-!
# The two-cut graphs of a quark target ([P4.h13.x1])

`sum_twoCut`: over the order-two DIS graphs with two cut lines, the partonic quark value [G.37.E33] is `5! 12!` times the
sum over the four representatives. A graph without region is allowed here, so the classification [P4.h10.a] is not used; instead:
* `disOneLoop_eq_zero`: the value is `0` without an open quark chain through all vertices [GE.E24];
* `cutCount_shape`: for a single chain of two currents and two gluon vertices, two cut lines leave the four shapes;
* counterterm graphs have one cut line.
-/

namespace DISFact.HardKernelReal

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Zero values -/

/-- **[P4.h13.x3]** The endpoint value of `0`. -/
theorem endpointRegAny_zero : DR.endpointRegAny (fun _ => (0 : ℂ)) 1 = 0 := by
  have h := DR.endpointRegAny_smul_betaGen (p₀ := 1) (p₁ := 0) (q₀ := 1) (q₁ := 0) (ε := 0)
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
    (by constructor <;> norm_num [DR.affExp]) (by norm_num [DR.affExp]) (by norm_num [DR.affExp]) 0
    (g := fun _ => (0 : ℂ)) (fun x _ => by simp)
  rw [h, zero_mul]

/-- **[P4.h13.x3]** No numerator, no two-particle value. -/
theorem disTwoBody_zero (t : Term Γ) (f : Fin nf) (h : ∀ H d, quarkDISNumerator t H 0 d = 0)
    (a b e : Fin Γ.g.nH) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (z : ℝ) (ε : ℂ) :
    disTwoBody t (.quark f) a b e L c z ε = 0 := by
  have hs : ∀ (s : ℂ) (x : ℝ), DR.sphereIntegral s x (fun _ => 0) = 0 := by
    intro s x; simp [DR.sphereIntegral]
  have he : DR.endpointDR (fun _ _ => (0 : ℂ)) 1 ε = 0 := endpointRegAny_zero
  unfold disTwoBody twoParticleCut
  simp only [h, hs, he, mul_zero, ite_self]

/-- **[P4.h13.x4.all]** A two-cut graph without an open quark chain has the value `0`. -/
theorem disOneLoop_eq_zero_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hc2 : (cutReps (Γ := Γ)).length = 2)
    (hchain : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), openChain (Term.base k R) = none)
    (Q μ : ℝ) (ε : ℂ) : disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hc2
  have key : ∀ P : ℂ → ℝ → ℂ, (∀ z, P ε z = 0) →
      (⟨DR.endpointDR P 1 ε, P ε, 0⟩ : CoeffFn) = 0 := by
    intro P h
    have hP : P ε = fun _ => 0 := funext h
    change (⟨DR.endpointRegAny (P ε) 1, P ε, 0⟩ : CoeffFn) = 0
    rw [hP, endpointRegAny_zero]; rfl
  unfold disOneLoop
  split_ifs with hQ hcond
  · rcases hR : routing Γ with _ | R
    · rfl
    · dsimp only
      split_ifs
      · unfold disCutCt
        rw [hab]
        split_ifs
        · rfl
        · split <;> first | rfl | simp_all
      · rw [hab]
        rcases hS : hardShape R with _ | ⟨j, c⟩ | _
        · rfl
        · refine key _ fun z => ?_
          split_ifs with hz
          · split
            · rw [disTwoBody_zero _ f (fun H d => ?_), zero_div]
              unfold quarkDISNumerator
              have h := hchain (disTerm th ct R sf Q μ z hQ hz.1).kin R
              change openChain (disTerm th ct R sf Q μ z hQ hz.1) = none at h
              rw [h]
            · rfl
          · rfl
        · rfl
  · rfl
  · rfl

/-- **[P4.h13.x4]** A two-cut graph without an open quark chain has the value `0`. -/
theorem disOneLoop_eq_zero {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {Γ : CutGraph th.nf}
    (hc2 : (cutReps (Γ := Γ)).length = 2)
    (hchain : ∀ (k : Kin th.nf) (R : MomentumRouting Γ), openChain (Term.base k R) = none)
    (Q μ : ℝ) (ε : ℂ) : disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = 0 :=
  disOneLoop_eq_zero_all .F2 ct f hc2 hchain Q μ ε

/-! ### The open chain -/

/-- **[P4.h13.x5]** What an open chain [GE.E24] says: it starts at a quark leg of the target and its walk meets every
other vertex, and these are `qqg`, current and quark counterterm vertices. -/
theorem openChain_cover {t : Term Γ} {hs : List (Fin Γ.g.nH)} (hoc : openChain t = some hs) :
    ∃ h0 g, Γ.g.kind (Γ.g.vtx h0) = .target ∧ Γ.g.field h0 = .quark g ∧
      ∀ v, Γ.g.kind v ≠ .target → (∃ h ∈ walkQuark Γ.g.nH h0, Γ.g.vtx h = v) ∧
        ((∃ g, Γ.g.kind v = .qqg g) ∨ (∃ g, Γ.g.kind v = .current g) ∨ (∃ g j, Γ.g.kind v = .ctQuark g j) ∨
          ∃ g j, Γ.g.kind v = .ctCurrent g j) := by
  unfold openChain at hoc
  split at hoc
  · exact absurd hoc (by simp)
  rename_i vT hvT
  split at hoc
  · exact absurd hoc (by simp)
  rename_i h0 hh0
  dsimp only at hoc
  split_ifs at hoc with hc
  simp only [Bool.and_eq_true] at hc
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have hm : Γ.g.vtx h0 = vT := by
    have := List.mem_of_find?_eq_some hh0
    simpa [hList] using this
  obtain ⟨g, hg⟩ : ∃ g, Γ.g.field h0 = .quark g := by
    have h := List.find?_some hh0
    split at h
    · exact ⟨_, by assumption⟩
    · cases h
  refine ⟨h0, g, by rw [hm, hT], hg, fun v hv => ?_⟩
  have h := List.all_eq_true.1 hc.2 v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact absurd h hv
  · refine ⟨?_, ?_⟩
    · obtain ⟨h, hh, he⟩ := List.any_eq_true.1 h1
      exact ⟨h, hh, by simpa using he⟩
    · split at h2
      · exact .inl ⟨_, by assumption⟩
      · exact .inr (.inl ⟨_, by assumption⟩)
      · exact .inr (.inr (.inl ⟨_, _, by assumption⟩))
      · exact .inr (.inr (.inr ⟨_, _, by assumption⟩))
      · cases h2

/-- **[P4.h13.x6]** The vertex after `w` along the flow `n`, `j` steps. -/
def stepn (n : Fin 4 → Fin 5) : ℕ → Fin 5 → Fin 5
  | 0, w => w
  | j + 1, w => stepn n j (Fin.cases 0 n w)

/-- **[P4.h13.x6]** The slot half-edge has the slot's vertex and species. -/
theorem findField_spec {v : Fin Γ.g.nV} {φ : FieldKind nf} {k : ℕ} {h : Fin Γ.g.nH}
    (e : findField Γ v φ k = some h) : Γ.g.vtx h = v ∧ Γ.g.field h = φ := by
  have hm := List.mem_of_getElem? e
  rw [List.mem_filter] at hm
  exact ⟨by simpa [hList] using hm.1, by simpa using hm.2⟩

/-- **[P4.h13.x7]** The walk along the quark line follows the flow of the skeleton. -/
theorem walk_vertices (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5}
    {J : Bool} {s : Fin 5 → Bool} (H : HasSkel Γ V F n J s) :
    ∀ (m : ℕ) (h : Fin Γ.g.nH) (g : Fin nf) (w : Fin 5), Γ.g.field h = .quark g → Γ.g.vtx (Γ.g.pair h) = V w →
      ∀ a ∈ walkQuark m h, ∃ j < m, Γ.g.vtx a = V (stepn n j w)
  | 0, _, _, _, _, _, a, ha => by simp [walkQuark] at ha
  | m + 1, h, g, w, hg, hw, a, ha => by
    rcases hn : nextQuark h with _ | h'
    · simp [walkQuark, hn] at ha
    · have hn' := hn
      unfold nextQuark at hn'
      dsimp only at hn'
      split_ifs at hn' with hT
      rw [hg] at hn'
      obtain ⟨v1, v2⟩ := findField_spec hn'
      simp only [walkQuark, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨0, Nat.succ_pos _, v1.trans hw⟩
      · have hw0 : w ≠ 0 := by
          rintro rfl
          exact hT (by rw [hw]; exact H.kind 0)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hw0
        obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
        have hv' : Γ.g.vtx h' = V i.succ := v1.trans hw
        have hmem := field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
          (fun a => by rw [H.kind]; exact hp a) hv'
        have hgF : g = F i := by
          rcases hall _ hmem with h1 | h1 | ⟨h1, -⟩ <;> rw [v2] at h1
          · exact FieldKind.quark.inj h1
          · cases h1
          · cases h1
        obtain ⟨j, hj, he⟩ := walk_vertices hwf H m h' g (n i) v2
          (H.quark i h' hv' (by rw [v2, hgF])) a ha
        exact ⟨j + 1, Nat.succ_lt_succ hj, he⟩

/-! ### Counting the cut lines -/

/-- **[P4.h13.x8]** The number of cut lines of a skeleton with joined gluons, by their left ends. -/
def cutCount (n : Fin 4 → Fin 5) (sx sy : Bool) : ℕ :=
  let s : Fin 5 → Bool := ![true, true, false, sx, sy]
  ∑ i : Fin 4, if s i.succ = true then
    (if n i ≠ 0 ∧ s (n i) = false then 1 else 0) +
      ((if skelPrev n i ≠ 0 ∧ s (skelPrev n i) = false then 1 else 0) +
        (if (i = 2 ∧ sy = false) ∨ (i = 3 ∧ sx = false) then 1 else 0)) else 0

/-- **[P4.h13.x9]** The four shapes. -/
def IsReal (n : Fin 4 → Fin 5) (sx sy : Bool) : Prop :=
  ∃ S ∈ [OrderTwoShape.ladder, .outer true false, .outer false true, .struck none],
    S.next false = n ∧ S.sides = (sx, sy)

instance (n : Fin 4 → Fin 5) (sx sy : Bool) : Decidable (IsReal n sx sy) := by
  unfold IsReal; infer_instance

/-- **[P4.h13.x9] Finite check:** a single chain from a left leg to a right leg with two cut lines.
The first vertex `w` is fed by the target (`skelPrev = 0`); without this closed cycles pass. -/
theorem cutCount_shape : ∀ (a b c d w : Fin 5) (sx sy : Bool),
    (![true, true, false, sx, sy] : Fin 5 → Bool) w = true →
    (∀ i : Fin 4, w = i.succ → skelPrev ![a, b, c, d] i = 0) →
    (∀ i : Fin 4, (![a, b, c, d] : Fin 4 → Fin 5) i = 0 →
      (![true, true, false, sx, sy] : Fin 5 → Bool) i.succ = false) →
    (∀ i j : Fin 4, (![a, b, c, d] : Fin 4 → Fin 5) i = ![a, b, c, d] j → ![a, b, c, d] i ≠ 0 → i = j) →
    (∀ i : Fin 4, ∃ j : Fin 12, i.succ = stepn ![a, b, c, d] j w) →
    cutCount ![a, b, c, d] sx sy = 2 →
    IsReal ![a, b, c, d] sx sy ∨ IsReal (swapNext ![a, b, c, d]) sy sx := by
  decide +kernel

/-- **[P4.h13.x10]** The left end of a cut line, as a number. -/
def cutInd (h : Fin Γ.g.nH) : ℕ :=
  if (Canon.isCut Γ h && Γ.side (Γ.g.vtx h) && Γ.g.field h != .eikonal) = true then 1 else 0

/-- **[P4.h13.x10]** -/
theorem length_cutReps : (cutReps (Γ := Γ)).length = ∑ h, cutInd (Γ := Γ) h := by
  have h1 : (cutReps (Γ := Γ)).length = (cutReps (Γ := Γ)).toFinset.card :=
    (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm
  have h2 : (cutReps (Γ := Γ)).toFinset = Finset.univ.filter fun h =>
      (Canon.isCut Γ h && Γ.side (Γ.g.vtx h) && Γ.g.field h != .eikonal) = true := by
    ext h; simp [cutReps]
  rw [h1, h2, Finset.card_filter]
  rfl

/-- **[P4.h13.x11]** The number of cut lines of a graph with a skeleton. -/
theorem length_cutReps_skel (hD : Γ.IsDIS) {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5}
    {sx sy : Bool} (H : HasSkel Γ V F n true ![true, true, false, sx, sy]) :
    (cutReps (Γ := Γ)).length = cutCount n sx sy := by
  classical
  have hwf := hD.wf
  have hT : ∀ w, Γ.g.kind (V w) = .target ↔ w = 0 := by
    intro w
    refine ⟨fun h => ?_, fun h => by rw [h]; exact H.kind 0⟩
    by_contra h0
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 h0
    rw [H.kind] at h
    exact skelKind_succ_ne F i h
  have hne : ∀ h, Γ.g.field h ≠ .eikonal := fun h e => by
    have hv := hD.no_eikonal (Γ.g.vtx h)
    obtain ⟨w, hw⟩ := H.bij.surjective (Γ.g.vtx h)
    by_cases h0 : w = 0
    · subst h0
      have hk : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target :=
        hwf.no_target_selfloop h (by rw [← hw]; exact H.kind 0)
      obtain ⟨w', hw'⟩ := H.bij.surjective (Γ.g.vtx (Γ.g.pair h))
      have h0' : w' ≠ 0 := by rintro rfl; exact hk (by rw [← hw']; exact H.kind 0)
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 h0'
      obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
      have hm := field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
        (fun a => by rw [H.kind]; exact hp a) hw'.symm
      rcases hall _ hm with h1 | h1 | ⟨h1, -⟩ <;> rw [hwf.dual, e] at h1 <;> cases h1
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 h0
      obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
      have hm := field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
        (fun a => by rw [H.kind]; exact hp a) hw.symm
      rcases hall _ hm with h1 | h1 | ⟨h1, -⟩ <;> rw [e] at h1 <;> cases h1
  let s : Fin 5 → Bool := ![true, true, false, sx, sy]
  -- the indicator from the vertex at the other end
  have ind : ∀ (h : Fin Γ.g.nH) (i : Fin 4) (w : Fin 5), Γ.g.vtx h = V i.succ → Γ.g.vtx (Γ.g.pair h) = V w →
      cutInd h = if s i.succ = true then (if w ≠ 0 ∧ s w = false then 1 else 0) else 0 := by
    intro h i w h1 h2
    have k1 : Γ.g.kind (V i.succ) ≠ .target := fun e => Fin.succ_ne_zero i ((hT _).1 e)
    have hs1 : Γ.side (V i.succ) = s i.succ := H.side _
    have hs2 : Γ.side (V w) = s w := H.side _
    unfold cutInd Canon.isCut
    rw [h1, h2, hs1, hs2]
    by_cases hw : w = 0
    · subst hw
      simp [H.kind 0, skelKind]
    · have k2 : Γ.g.kind (V w) ≠ .target := fun e => hw ((hT _).1 e)
      have hf := hne h
      cases ha : s i.succ <;> cases hb : s w <;> simp [k1, k2, hw, hf]
  let c : Fin 4 → FieldKind nf → ℕ := fun i φ => if s i.succ = true then
    (if φ = .quark (F i) then (if n i ≠ 0 ∧ s (n i) = false then 1 else 0) else
      if φ = .antiquark (F i) then (if skelPrev n i ≠ 0 ∧ s (skelPrev n i) = false then 1 else 0) else
        (if (i = 2 ∧ sy = false) ∨ (i = 3 ∧ sx = false) then 1 else 0)) else 0
  have hat : ∀ i : Fin 4, (∑ h ∈ Γ.g.halfEdgesAt (V i.succ), cutInd (Γ := Γ) h) =
      ∑ h ∈ Γ.g.halfEdgesAt (V i.succ), c i (Γ.g.field h) := by
    intro i
    refine Finset.sum_congr rfl fun h hh => ?_
    have hv : Γ.g.vtx h = V i.succ := by simpa [FGraph.halfEdgesAt] using hh
    obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
    have hm := field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) hv
    rcases hall _ hm with h1 | h1 | ⟨h1, rfl | rfl⟩
    · rw [ind h i (n i) hv (H.quark i h hv h1), h1]; simp [c]
    · rw [ind h i (skelPrev n i) hv (H.anti i h hv h1), h1]; simp [c]
    · rw [ind h 2 4 hv (H.gluX h hv h1), h1]; simp [c, s]
    · rw [ind h 3 3 hv (H.gluY h hv h1), h1]; simp [c, s]
  have h0 : (∑ h ∈ Γ.g.halfEdgesAt (V 0), cutInd (Γ := Γ) h) = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    have hv : Γ.g.vtx h = V 0 := by simpa [FGraph.halfEdgesAt] using hh
    unfold cutInd Canon.isCut
    rw [hv]
    simp [H.kind 0, skelKind]
  have hsum : (∑ h, cutInd (Γ := Γ) h) = ∑ v, ∑ h ∈ Γ.g.halfEdgesAt v, cutInd (Γ := Γ) h :=
    (Finset.sum_fiberwise Finset.univ Γ.g.vtx fun h => cutInd (Γ := Γ) h).symm
  rw [length_cutReps, hsum, ← (Equiv.ofBijective V H.bij).sum_comp, Fin.sum_univ_succ]
  simp only [Equiv.ofBijective_apply]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hat i]
  have hsig : ∀ sig, (skelKind F i.succ).signature = some sig →
      (∑ h ∈ Γ.g.halfEdgesAt (V i.succ), c i (Γ.g.field h)) = (sig.map (c i)).sum := by
    intro sig hs
    obtain ⟨-, -, -, hp, -⟩ := skel_sig F i
    have e := map_field_eq hwf (v := V i.succ) (sig := sig) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a)
    rw [← e, Multiset.map_map]
    rfl
  fin_cases i <;> rw [hsig _ rfl] <;> cases sx <;> cases sy <;> simp [c, s, add_comm, add_left_comm]

/-! ### The classification -/

/-- **[P4.h13.x12]** Relabelling keeps the number of cut lines. -/
theorem length_cutReps_of_mem {Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) :
    (cutReps (Γ := Γ)).length = (cutReps (Γ := Γ₀)).length := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  exact (cutReps_relabel_perm (Γ := Γ₀) (σV := σ.1) (σH := σ.2)).length_eq.trans (List.length_map ..)

/-- **[P4.h13.x12a]** The representatives of the four shapes. -/
theorem graph_cases {S : OrderTwoShape}
    (hS : S ∈ [OrderTwoShape.ladder, .outer true false, .outer false true, .struck none]) (f f' : Fin nf) :
    S.graph f f' false = ladderG f ∨ S.graph f f' false = outerLeftG f ∨
      S.graph f f' false = outerRightG f ∨ S.graph f f' false = struckG f := by
  obtain ⟨e1, e2, e3, e4⟩ := graph_eq f f'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [.inl e1, .inr (.inl e2), .inr (.inr (.inl e3)), .inr (.inr (.inr e4))]

/-- **[P4.h13.x12c]** Membership along one of four equalities. -/
theorem mem_labellings_of_eq {G A B C D : CutGraph nf} (h : G = A ∨ G = B ∨ G = C ∨ G = D)
    (hm : Γ ∈ labellings G) :
    Γ ∈ labellings A ∨ Γ ∈ labellings B ∨ Γ ∈ labellings C ∨ Γ ∈ labellings D := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [.inl hm, .inr (.inl hm), .inr (.inr (.inl hm)), .inr (.inr (.inr hm))]

set_option maxRecDepth 16384 in
/-- **[P4.h13.x12b]** A graph with the skeleton of one of the four shapes and a quark line of flavour `f`. -/
theorem mem_real_of_skel (hD : Γ.IsDIS) {f : Fin nf} {V' : Fin 5 → Fin Γ.g.nV} {F' : Fin 4 → Fin nf}
    {n' : Fin 4 → Fin 5} {a b : Bool} (H' : HasSkel Γ V' F' n' true ![true, true, false, a, b])
    (hF' : ∀ i k : Fin 4, n' i = k.succ → F' i = F' k) (hi : ∃ i, F' i = f) (hR : IsReal n' a b) :
    Γ ∈ labellings (ladderG f) ∨ Γ ∈ labellings (outerLeftG f) ∨ Γ ∈ labellings (outerRightG f) ∨
      Γ ∈ labellings (struckG f) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨S, hS, rfl, hs⟩ := hR
  have hfl := flav_eq S false hF'
  have hS' : S = .ladder ∨ S = .outer true false ∨ S = .outer false true ∨ S = .struck none := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hS
  have hj : S.joined = true := by rcases hS' with h | h | h | h <;> rw [h] <;> rfl
  have hconst : S.flav (F' 2) (F' 3) = fun _ => F' 2 := by
    rcases hS' with h | h | h | h <;> rw [h] <;> rfl
  have hF2 : F' 2 = f := by
    rw [hconst] at hfl
    rw [← hi, ← hfl]
  obtain ⟨hwf, V₀, H₀⟩ := S.graph_spec (F' 2) (F' 3) false
  have H'' : HasSkel Γ V' (S.flav (F' 2) (F' 3)) (S.next false) S.joined
      ![true, true, false, S.sides.1, S.sides.2] := by
    rw [hfl, hj, hs]; exact H'
  have hm := mem_labellings_of_hasSkel hwf hD.wf H₀ H''
  rw [hF2] at hm
  exact mem_labellings_of_eq (graph_cases hS f (F' 3)) hm

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 16384 in
/-- **[P4.h13.x16] The skeleton of an order-two graph** of a quark target with an open chain and without counterterms:
one quark line of flavour `f` from the left leg (first vertex `w0`) to the right leg, through both currents and both
quark–gluon vertices, whose gluons are joined. -/
theorem skel_of_openChain (hΓ : Γ ∈ disGraphs nf 2) {f : Fin nf} (hlegs : partonicTreeLegs Γ (.quark f)) {t : Term Γ}
    {hs : List (Fin Γ.g.nH)} (hoc : openChain t = some hs) (hct : ¬ hasCt (Γ := Γ) = true) :
    ∃ (V : Fin 5 → Fin Γ.g.nV) (F : Fin 4 → Fin nf) (n : Fin 4 → Fin 5) (a b : Bool) (w0 : Fin 5),
      HasSkel Γ V F n true ![true, true, false, a, b] ∧ (∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j) ∧
      (∀ i k : Fin 4, n i = k.succ → F i = F k) ∧ (∃ i, F i = f) ∧
      (![true, true, false, a, b] : Fin 5 → Bool) w0 = true ∧
      (∀ i : Fin 4, w0 = i.succ → skelPrev n i = 0) ∧
      (∀ i : Fin 4, n i = 0 → (![true, true, false, a, b] : Fin 5 → Bool) i.succ = false) ∧
      (∀ i : Fin 4, ∃ j : Fin 12, i.succ = stepn n j w0) := by
  classical
  obtain ⟨hD, h2⟩ : Γ.IsDIS ∧ Γ.g.gPower = 2 := (Set.Finite.mem_toFinset _).mp hΓ
  have pinv := Γ.g.pair_invol
  obtain ⟨h0, g0, hT0, hg0, hcov⟩ := openChain_cover hoc
  -- the target legs
  have hl := hlegs
  unfold partonicTreeLegs at hl
  dsimp only at hl
  have hmem : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      h ∈ (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target := fun h hh =>
    List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hh⟩
  have L1 : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      (Γ.g.field h = .quark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = true) ∨
      (Γ.g.field h = .antiquark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = false) := by
    intro h hh
    have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
        ({((Parton.quark f).toField, true), ((Parton.quark f).toField.dual, false)} :
          Multiset (FieldKind nf × Bool)) := by
      rw [← hl]
      exact Multiset.mem_coe.2 (List.mem_map.2 ⟨h, hmem h hh, rfl⟩)
    simpa [Parton.toField, FieldKind.dual, Prod.ext_iff] using hm
  have L2 : ∀ h h', Γ.g.kind (Γ.g.vtx h) = .target → Γ.g.kind (Γ.g.vtx h') = .target →
      Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx (Γ.g.pair h')) → h = h' := by
    intro h h' hh hh' he
    have hnd : (((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).map
        fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))).Nodup := by
      rw [← Multiset.coe_nodup, hl]
      simp
    refine List.inj_on_of_nodup_map hnd (hmem h hh) (hmem h' hh') ?_
    rcases L1 h hh with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases L1 h' hh' with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [a, b, a', b']
    · rw [b, b'] at he; cases he
    · rw [b, b'] at he; cases he
    · rw [a, b, a', b']
  -- two quark-gluon vertices
  have hkinds : ∀ v, Γ.g.kind v = .target ∨ (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g := by
    intro v
    by_cases hv : Γ.g.kind v = .target
    · exact .inl hv
    have hno : (Γ.g.kind v).ctOrder = none := by
      by_contra h
      exact hct (List.any_eq_true.mpr ⟨v, List.mem_finRange v, Option.isSome_iff_ne_none.2 h⟩)
    rcases (hcov v hv).2 with h | h | ⟨g, j, h⟩ | ⟨g, j, h⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · rw [h] at hno; simp [VertexKind.ctOrder] at hno
    · rw [h] at hno; simp [VertexKind.ctOrder] at hno
  have hcard : (Finset.univ.filter fun v => ∃ g, Γ.g.kind v = .qqg g).card = 2 := by
    rw [Finset.card_filter, ← h2]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases hkinds v with h | ⟨g, h⟩ | ⟨g, h⟩ <;> rw [h] <;> simp [VertexKind.gPower]
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨fx, hx⟩ : ∃ g, Γ.g.kind x = .qqg g := by
    have : x ∈ Finset.univ.filter fun v => ∃ g, Γ.g.kind v = .qqg g := by rw [hset]; simp
    exact (Finset.mem_filter.1 this).2
  obtain ⟨fy, hy⟩ : ∃ g, Γ.g.kind y = .qqg g := by
    have : y ∈ Finset.univ.filter fun v => ∃ g, Γ.g.kind v = .qqg g := by rw [hset]; simp
    exact (Finset.mem_filter.1 this).2
  have cover : ∀ w, Γ.g.kind w = .target ∨ (∃ f, Γ.g.kind w = .current f) ∨ w = x ∨ w = y := by
    intro w
    rcases hkinds w with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · have : w ∈ ({x, y} : Finset (Fin Γ.g.nV)) := by
        rw [← hset]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      exact .inr (.inr (by simpa using this))
  obtain ⟨u, hu⟩ := hD.exists_target
  have hut := (hu u).2 rfl
  obtain ⟨fp, fq, p, q, hpq, hp, hq, sp, sq, hcurr⟩ := hD.currents
  have hcurrent : ∀ {v f}, (Γ.g.kind v).photonFlavor = some f → Γ.g.kind v = .current f := by
    intro v f hv
    rcases cover v with h | ⟨g, h⟩ | h | h
    · rw [h] at hv; cases hv
    · rw [h] at hv ⊢; cases hv; rfl
    · rw [h, hx] at hv; cases hv
    · rw [h, hy] at hv; cases hv
  have kp := hcurrent hp
  have kq := hcurrent hq
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have hux : u ≠ x := by rintro rfl; rw [hut] at hx; cases hx
  have huy : u ≠ y := by rintro rfl; rw [hut] at hy; cases hy
  have hpx : p ≠ x := by rintro rfl; rw [kp] at hx; cases hx
  have hpy : p ≠ y := by rintro rfl; rw [kp] at hy; cases hy
  have hqx : q ≠ x := by rintro rfl; rw [kq] at hx; cases hx
  have hqy : q ≠ y := by rintro rfl; rw [kq] at hy; cases hy
  let V : Fin 5 → Fin Γ.g.nV := ![u, p, q, x, y]
  let F : Fin 4 → Fin nf := ![fp, fq, fx, fy]
  have hV : Function.Bijective V := by
    refine ⟨fun i j h => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd h hup | exact absurd h huq | exact absurd h hux | exact absurd h huy
        | exact absurd h hpq | exact absurd h hpx | exact absurd h hpy | exact absurd h hqx
        | exact absurd h hqy | exact absurd h hxy
        | exact absurd h.symm hup | exact absurd h.symm huq | exact absurd h.symm hux
        | exact absurd h.symm huy | exact absurd h.symm hpq | exact absurd h.symm hpx
        | exact absurd h.symm hpy | exact absurd h.symm hqx | exact absurd h.symm hqy
        | exact absurd h.symm hxy
    · rcases cover w with h | ⟨f, h⟩ | h | h
      · exact ⟨0, ((hu w).1 h).symm⟩
      · rcases hcurr w f (by rw [h]; rfl) with h' | h'
        exacts [⟨1, h'.symm⟩, ⟨2, h'.symm⟩]
      · exact ⟨3, h.symm⟩
      · exact ⟨4, h.symm⟩
  obtain ⟨n, J, H, hn, hF⟩ := exists_hasSkel hD.wf V F
    ![true, true, false, Γ.side x, Γ.side y] hV
    (by intro i; fin_cases i; exacts [hut, kp, kq, hx, hy])
    (by intro i; fin_cases i; exacts [hD.target_side u hut, sp, sq, rfl, rfl])
  -- the gluons are joined
  have hJ : J = true := by
    cases J with
    | true => rfl
    | false =>
      obtain ⟨sig, hs, -, hp, -, -, hgl, -⟩ := skel_sig F 2
      obtain ⟨h, hv, hf⟩ := exists_halfEdge hD.wf (v := V 3) (sig := sig) (φ := .gluon)
        (by rw [show V 3 = V (Fin.succ 2) from rfl, H.kind]; exact hs)
        (fun a => by rw [show V 3 = V (Fin.succ 2) from rfl, H.kind]; exact hp a) (hgl (.inl rfl))
      have hv' := H.gluX h hv hf
      have hk : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
        rw [hv']; exact H.kind 0
      have hd : Γ.g.field (Γ.g.pair h) = .gluon := by rw [hD.wf.dual, hf]; rfl
      rcases L1 _ hk with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [hd] at a <;> cases a
  subst hJ
  -- the first vertex of the chain
  obtain ⟨w0, hw0⟩ := H.bij.surjective (Γ.g.vtx (Γ.g.pair h0))
  have hw0T : w0 ≠ 0 := by
    rintro rfl
    exact hD.wf.no_target_selfloop h0 hT0 (by rw [← hw0]; exact H.kind 0)
  have hf0 : Γ.g.field h0 = .quark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true := by
    rcases L1 h0 hT0 with h | ⟨h, -⟩
    · exact h
    · rw [hg0] at h; cases h
  have hside0 : (![true, true, false, Γ.side x, Γ.side y] : Fin 5 → Bool) w0 = true := by
    rw [← H.side, hw0]; exact hf0.2
  have hstart : ∀ i : Fin 4, w0 = i.succ → skelPrev n i = 0 := by
    rintro i rfl
    obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
    have hd : Γ.g.field (Γ.g.pair h0) = .antiquark f := by rw [hD.wf.dual, hf0.1]; rfl
    have hm := field_mem hD.wf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) hw0.symm
    have hF : Γ.g.field (Γ.g.pair h0) = .antiquark (F i) := by
      rcases hall _ hm with h | h | ⟨h, -⟩
      · rw [hd] at h; cases h
      · exact h
      · rw [hd] at h; cases h
    have ha := H.anti i _ hw0.symm hF
    rw [pinv] at ha
    by_contra h0'
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h0'
    rw [← hk] at ha
    rw [ha, H.kind] at hT0
    exact skelKind_succ_ne F k hT0
  have hend : ∀ i : Fin 4, n i = 0 → (![true, true, false, Γ.side x, Γ.side y] : Fin 5 → Bool) i.succ = false := by
    intro i hi
    obtain ⟨sig, hs, -, hp, hqs, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hD.wf (v := V i.succ) (sig := sig) (φ := .quark (F i))
      (by rw [H.kind]; exact hs) (fun a => by rw [H.kind]; exact hp a) hqs
    have hv' := H.quark i h hv hf
    rw [hi] at hv'
    have hk : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by rw [hv']; exact H.kind 0
    have hd : Γ.g.field (Γ.g.pair h) = .antiquark (F i) := by rw [hD.wf.dual, hf]; rfl
    rcases L1 _ hk with ⟨a, -⟩ | ⟨-, a⟩
    · rw [hd] at a; cases a
    · rw [pinv, hv] at a
      rw [← H.side]; exact a
  have hnH : Γ.g.nH ≤ 12 := by
    have h1 : Γ.g.nH = ∑ v, (Γ.g.halfEdgesAt v).card := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin Γ.g.nH)))
        (t := (Finset.univ : Finset (Fin Γ.g.nV))) (f := Γ.g.vtx) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hc : ∀ i : Fin 4, (Γ.g.halfEdgesAt (V i.succ)).card = (![2, 2, 3, 3] : Fin 4 → ℕ) i := by
      intro i
      have hs : ∀ sig, (skelKind F i.succ).signature = some sig →
          (Γ.g.halfEdgesAt (V i.succ)).card = Multiset.card sig := by
        intro sig hs
        obtain ⟨-, -, -, hp, -⟩ := skel_sig F i
        have e := map_field_eq hD.wf (v := V i.succ) (sig := sig) (by rw [H.kind]; exact hs)
          (fun a => by rw [H.kind]; exact hp a)
        rw [← e, Multiset.card_map]
        rfl
      fin_cases i <;> rw [hs _ rfl] <;> rfl
    have ht : (Γ.g.halfEdgesAt (V 0)).card ≤ 2 := by
      have hi : Set.InjOn (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h))) (Γ.g.halfEdgesAt (V 0) : Set (Fin Γ.g.nH)) := by
        intro a ha b hb hab
        have ka : ∀ a ∈ (Γ.g.halfEdgesAt (V 0) : Set (Fin Γ.g.nH)), Γ.g.kind (Γ.g.vtx a) = .target := by
          intro a ha
          have : Γ.g.vtx a = V 0 := by simpa [FGraph.halfEdgesAt] using ha
          rw [this]; exact H.kind 0
        exact L2 a b (ka a ha) (ka b hb) hab
      have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool)) _
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hi
      simpa using this
    rw [h1, ← (Equiv.ofBijective V H.bij).sum_comp, Fin.sum_univ_succ]
    simp only [Equiv.ofBijective_apply, hc, Fin.sum_univ_four]
    simp
    omega
  have hreach : ∀ i : Fin 4, ∃ j : Fin 12, i.succ = stepn n j w0 := by
    intro i
    have hk : Γ.g.kind (V i.succ) ≠ .target := by rw [H.kind]; exact skelKind_succ_ne F i
    obtain ⟨h, hh, hv⟩ := (hcov _ hk).1
    obtain ⟨j, hj, he⟩ := walk_vertices hD.wf H _ h0 g0 w0 hg0 hw0.symm h hh
    exact ⟨⟨j, hj.trans_le hnH⟩, H.bij.injective (hv.symm.trans he)⟩
  -- the flavour
  have hflav : ∃ i, F i = f := by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hw0T
    refine ⟨i, ?_⟩
    obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
    have hm := field_mem hD.wf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) hw0.symm
    rw [hD.wf.dual, hf0.1] at hm
    rcases hall _ hm with h | h | ⟨h, -⟩
    · cases h
    · exact (FieldKind.antiquark.inj h).symm
    · cases h
  exact ⟨V, F, n, Γ.side x, Γ.side y, w0, H, hn, hF, hflav, hside0, hstart, hend, hreach⟩

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 16384 in
/-- **[P4.h13.x13] Two-cut graphs of a quark target with an open chain** are the labellings of the four
representatives. -/
theorem mem_labellings_twoCut (hΓ : Γ ∈ disGraphs nf 2) (hc2 : (cutReps (Γ := Γ)).length = 2) {f : Fin nf}
    (hlegs : partonicTreeLegs Γ (.quark f)) {t : Term Γ} {hs : List (Fin Γ.g.nH)}
    (hoc : openChain t = some hs) :
    Γ ∈ labellings (ladderG f) ∨ Γ ∈ labellings (outerLeftG f) ∨ Γ ∈ labellings (outerRightG f) ∨
      Γ ∈ labellings (struckG f) := by
  classical
  obtain ⟨hD, h2⟩ : Γ.IsDIS ∧ Γ.g.gPower = 2 := (Set.Finite.mem_toFinset _).mp hΓ
  have pinv := Γ.g.pair_invol
  obtain ⟨h0, g0, hT0, hg0, hcov⟩ := openChain_cover hoc
  -- the target legs
  have hl := hlegs
  unfold partonicTreeLegs at hl
  dsimp only at hl
  have hmem : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      h ∈ (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target := fun h hh =>
    List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hh⟩
  have L1 : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      (Γ.g.field h = .quark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = true) ∨
      (Γ.g.field h = .antiquark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = false) := by
    intro h hh
    have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
        ({((Parton.quark f).toField, true), ((Parton.quark f).toField.dual, false)} :
          Multiset (FieldKind nf × Bool)) := by
      rw [← hl]
      exact Multiset.mem_coe.2 (List.mem_map.2 ⟨h, hmem h hh, rfl⟩)
    simpa [Parton.toField, FieldKind.dual, Prod.ext_iff] using hm
  have L2 : ∀ h h', Γ.g.kind (Γ.g.vtx h) = .target → Γ.g.kind (Γ.g.vtx h') = .target →
      Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx (Γ.g.pair h')) → h = h' := by
    intro h h' hh hh' he
    have hnd : (((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).map
        fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))).Nodup := by
      rw [← Multiset.coe_nodup, hl]
      simp
    refine List.inj_on_of_nodup_map hnd (hmem h hh) (hmem h' hh') ?_
    rcases L1 h hh with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases L1 h' hh' with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [a, b, a', b']
    · rw [b, b'] at he; cases he
    · rw [b, b'] at he; cases he
    · rw [a, b, a', b']
  by_cases hct : hasCt (Γ := Γ) = true
  · exfalso
    have hkeep : Keep Γ := by
      rw [keep_iff]
      rintro s a ⟨⟨a1, a2⟩, -⟩ b ⟨⟨b1, b2⟩, -⟩
      exact L2 a b a1 b1 (a2.trans b2.symm)
    obtain ⟨v, hv, hpow⟩ := ctVertex_of_mem_disGraphs_two hΓ hct
    have hone : ∀ {Γ₀ : CutGraph nf}, (cutReps (Γ := Γ₀)).length = 1 → Γ ∉ labellings Γ₀ := by
      intro Γ₀ h1 hm
      rw [length_cutReps_of_mem hm, h1] at hc2
      exact absurd hc2 (by decide)
    rcases hv with ⟨g, hv | hv⟩ | hv
    · rcases mem_labellings_of_ctCurrent hD hkeep v g hv hpow with h | h | h | h
      all_goals
        refine hone ?_ h
        simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]
    · obtain ⟨left, anti, h⟩ := mem_labellings_ctStruck hD hkeep v g hv hpow
      refine hone ?_ h
      cases left <;> cases anti <;>
        simp (config := {decide := true}) [ctStruck, cutReps, Canon.isCut, List.finRange_succ, FieldKind.dual]
    · have hk := (hcov v (by rcases hv with h | h <;> rw [h] <;> simp)).2
      rcases hv with h | h <;> rw [h] at hk <;> simp at hk
  obtain ⟨V, F, n, a, b, w0, H, hn, hF, hflav, hside0, hstart, hend, hreach⟩ :=
    skel_of_openChain hΓ hlegs hoc hct
  rw [length_cutReps_skel hD H] at hc2
  have hnv : n = ![n 0, n 1, n 2, n 3] := by funext i; fin_cases i <;> rfl
  have hfin : IsReal n a b ∨ IsReal (swapNext n) b a := by
    rw [hnv] at hstart hend hn hreach hc2 ⊢
    exact cutCount_shape _ _ _ _ w0 _ _ hside0 hstart hend hn hreach hc2
  rcases hfin with h | h
  · exact mem_real_of_skel hD H hF hflav h
  · refine mem_real_of_skel hD (H.swap hn) (fun i k hik => ?_) ?_ h
    · refine hF _ _ ?_
      have hs : ∀ k : Fin 4, Equiv.swap (3 : Fin 5) 4 k.succ = (Equiv.swap (2 : Fin 4) 3 k).succ := by
        decide
      have hss : ∀ w : Fin 5, Equiv.swap (3 : Fin 5) 4 (Equiv.swap (3 : Fin 5) 4 w) = w := by decide
      rw [← hs, ← hik, swapNext, hss]
    · obtain ⟨i, hi⟩ := hflav
      exact ⟨Equiv.swap 2 3 i, by rw [Function.comp_apply, Equiv.swap_apply_self]; exact hi⟩

/-! ### The sum -/

/-- **[P4.h13.x14]** Each class has `5! 12!` labellings. -/
theorem card_labellings_real (f : Fin nf) :
    (labellings (ladderG f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (outerLeftG f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (outerRightG f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
    (labellings (struckG f)).card = Nat.factorial 5 * Nat.factorial 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply card_labellings_of_rigid_incidence
  all_goals intro a b; fin_cases a <;> fin_cases b <;> simp

/-- **[P4.h13.x15]** The neighbours of the two currents distinguish the classes. -/
def nbKind (Γ : CutGraph nf) (left : Bool) (φ : Bool) : Prop :=
  ∃ h, (∃ g, Γ.g.kind (Γ.g.vtx h) = .current g) ∧ Γ.side (Γ.g.vtx h) = left ∧
    (if φ then ∃ g, Γ.g.field h = .quark g else ∃ g, Γ.g.field h = .antiquark g) ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target

/-- **[P4.h13.x15]** Invariance. -/
theorem nbKind_of_mem {Γ₀ : CutGraph nf} (h : Γ ∈ labellings Γ₀) (left φ : Bool) :
    nbKind Γ left φ ↔ nbKind Γ₀ left φ := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h
  unfold nbKind
  constructor
  · rintro ⟨h, h1, h2, h3, h4⟩
    obtain ⟨h, rfl⟩ := σ.2.surjective h
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · simpa only [relabel_vtx, relabel_kind] using h1
    · simpa only [relabel_vtx, relabel_side] using h2
    · simpa only [relabel_field] using h3
    · simpa only [relabel_pair, relabel_vtx, relabel_kind] using h4
  · rintro ⟨h, h1, h2, h3, h4⟩
    refine ⟨σ.2 h, ?_, ?_, ?_, ?_⟩
    · simpa only [relabel_vtx, relabel_kind] using h1
    · simpa only [relabel_vtx, relabel_side] using h2
    · simpa only [relabel_field] using h3
    · simpa only [relabel_pair, relabel_vtx, relabel_kind] using h4

/-- **[P4.h13.x15]** Classes with different neighbours are disjoint. -/
theorem disjoint_of_nbKind {Γ₁ Γ₂ : CutGraph nf} (left φ : Bool) (h1 : ¬ nbKind Γ₁ left φ)
    (h2 : nbKind Γ₂ left φ) : Disjoint (labellings Γ₁) (labellings Γ₂) := by
  classical
  exact Finset.disjoint_left.2 fun _ h h' =>
    h1 ((nbKind_of_mem h _ _).1 ((nbKind_of_mem h' _ _).2 h2))

/-- **[P4.h13.x15]** Values on the representatives: whether the left current is next to the left leg, and the right
current next to the right leg. -/
theorem nbKind_real (f : Fin nf) :
    (¬ nbKind (ladderG f) true false ∧ ¬ nbKind (ladderG f) false true) ∧
    (¬ nbKind (outerLeftG f) true false ∧ nbKind (outerLeftG f) false true) ∧
    (nbKind (outerRightG f) true false ∧ ¬ nbKind (outerRightG f) false true) ∧
    (nbKind (struckG f) true false ∧ nbKind (struckG f) false true) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨h, h1, h2, h3, h4⟩; fin_cases h <;> simp at h1 h2 h3 h4
  · rintro ⟨h, h1, h2, h3, h4⟩; fin_cases h <;> simp at h1 h2 h3 h4
  · rintro ⟨h, h1, h2, h3, h4⟩; fin_cases h <;> simp at h1 h2 h3 h4
  · exact ⟨(4 : Fin 12), ⟨f, rfl⟩, rfl, ⟨f, rfl⟩, rfl⟩
  · exact ⟨(3 : Fin 12), ⟨f, rfl⟩, rfl, ⟨f, rfl⟩, rfl⟩
  · rintro ⟨h, h1, h2, h3, h4⟩; fin_cases h <;> simp at h1 h2 h3 h4
  · exact ⟨(3 : Fin 12), ⟨f, rfl⟩, rfl, ⟨f, rfl⟩, rfl⟩
  · exact ⟨(4 : Fin 12), ⟨f, rfl⟩, rfl, ⟨f, rfl⟩, rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- **[P4.h13.x1]** The two-cut order-two DIS graphs of a quark target: the sum of the pairings is `5! 12!` times the
sum over the four representatives. -/
theorem sum_twoCut_oneLoop (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ) {ε : ℂ}
    (hQ : 0 < Q) (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ) =
    ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (FR.pair (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) φ +
        FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) φ +
        FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) φ +
        FR.pair (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) φ) := by
  classical
  have h0 : ε ≠ 0 := by rintro rfl; simp at hε
  let g : CutGraph th.nf → ℂ := fun Γ => FR.pair (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ
  let s := (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2)
  have hsub : ∀ Γ₀ : CutGraph th.nf, Γ₀.IsDIS → Γ₀.g.gPower = 2 → (cutReps (Γ := Γ₀)).length = 2 →
      labellings Γ₀ ⊆ s := by
    intro Γ₀ hD hg hc Γ hΓ
    refine Finset.mem_filter.2 ⟨?_, (length_cutReps_of_mem hΓ).trans hc⟩
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hD.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans hg⟩
  have hgp : ∀ {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool},
      (realG f p hp sx sy).g.gPower = 2 := by
    intro p hp sx sy; simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have s1 := hsub (ladderG f) (isDIS_real f).1 hgp (by rw [(data_ladder f).cut]; rfl)
  have s2 := hsub (outerLeftG f) (isDIS_real f).2.1 hgp (by rw [(data_outerLeft f).cut]; rfl)
  have s3 := hsub (outerRightG f) (isDIS_real f).2.2.1 hgp (by rw [(data_outerRight f).cut]; rfl)
  have s4 := hsub (struckG f) (isDIS_real f).2.2.2 hgp (by rw [(data_struck f).cut]; rfl)
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := nbKind_real f
  have d12 := disjoint_of_nbKind (Γ₁ := ladderG f) (Γ₂ := outerLeftG f) false true b1 b2
  have d13 := disjoint_of_nbKind (Γ₁ := ladderG f) (Γ₂ := outerRightG f) true false a1 a3
  have d14 := disjoint_of_nbKind (Γ₁ := ladderG f) (Γ₂ := struckG f) true false a1 a4
  have d23 := disjoint_of_nbKind (Γ₁ := outerLeftG f) (Γ₂ := outerRightG f) true false a2 a3
  have d24 := disjoint_of_nbKind (Γ₁ := outerLeftG f) (Γ₂ := struckG f) true false a2 a4
  have d34 := disjoint_of_nbKind (Γ₁ := outerRightG f) (Γ₂ := struckG f) false true b3 b4
  have hU : (∑ Γ ∈ s, g Γ) = ∑ Γ ∈ labellings (ladderG f) ∪ (labellings (outerLeftG f) ∪
      (labellings (outerRightG f) ∪ labellings (struckG f))), g Γ := by
    symm
    refine Finset.sum_subset (Finset.union_subset s1 (Finset.union_subset s2 (Finset.union_subset s3 s4)))
      fun Γ hΓ hn => ?_
    obtain ⟨hΓ, hc⟩ := Finset.mem_filter.1 hΓ
    have hz : disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε = 0 := by
      by_cases hl : partonicTreeLegs Γ (.quark f)
      · refine disOneLoop_eq_zero ct f hc (fun k R => ?_) Q μ ε
        rcases ho : openChain (Term.base k R) with _ | hs
        · rfl
        · exfalso
          apply hn
          simp only [Finset.mem_union]
          exact mem_labellings_twoCut hΓ hc hl ho
      · unfold disOneLoop
        rw [dite_eq_left hQ, ite_eq_right fun h => hl h.2]
    change FR.pair _ φ = 0
    rw [hz]
    change FR.pair (⟨0, 0, 0⟩ : CoeffFn) φ = 0
    simp [FR.pair]
  have hcl : ∀ Γ₀ : CutGraph th.nf, (labellings Γ₀).card = Nat.factorial 5 * Nat.factorial 12 →
      (∀ σV σH, g (Γ₀.relabel σV σH) = g Γ₀) →
      (∑ Γ ∈ labellings Γ₀, g Γ) = ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * g Γ₀ := by
    intro Γ₀ hc hr
    rw [Finset.sum_congr rfl fun Γ hΓ => (by
      obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
      exact hr σV σH : g Γ = g Γ₀), Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_mul]
  obtain ⟨c1, c2, c3, c4⟩ := card_labellings_real f
  have g1 := hcl (ladderG f) c1 fun σV σH => by
    change FR.pair _ φ = FR.pair _ φ
    exact pair_relabel_ladder th ct f σV σH μ hQ h0 hNorm hε φ hφ
  have g2 := hcl (outerLeftG f) c2 fun σV σH => by
    change FR.pair _ φ = FR.pair _ φ
    exact pair_relabel_outerLeft th ct f σV σH μ hQ h0 hNorm hε φ hφ
  have g3 := hcl (outerRightG f) c3 fun σV σH => by
    change FR.pair _ φ = FR.pair _ φ
    exact pair_relabel_outerRight th ct f σV σH μ hQ h0 hNorm hε φ hφ
  have g4 := hcl (struckG f) c4 fun σV σH => by
    change FR.pair _ φ = FR.pair _ φ
    exact pair_relabel_struck th ct f σV σH μ hQ h0 hNorm hε φ hφ
  change (∑ Γ ∈ s, g Γ) = _ * (g (ladderG f) + g (outerLeftG f) + g (outerRightG f) + g (struckG f))
  rw [hU, Finset.sum_union (Finset.disjoint_union_right.2 ⟨d12, Finset.disjoint_union_right.2 ⟨d13, d14⟩⟩),
    Finset.sum_union (Finset.disjoint_union_right.2 ⟨d23, d24⟩), Finset.sum_union d34, g1, g2, g3, g4]
  ring

/-- **[P4.h13.x2] [G.37.R14.check] for `disOneLoop`** [G.37.E33]. -/
theorem realEmission_oneLoop (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ)
    {ε : ℂ} (hQ : 0 < Q) (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ) =
      (th.charge f : ℂ) ^ 2 * FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) φ := by
  have h0 : ε ≠ 0 := by rintro rfl; simp at hε
  rw [sum_twoCut_oneLoop th ct f μ hQ hε hNorm φ hφ, sum_pair_oneLoop th ct f μ hQ h0 hNorm hε φ hφ,
    ← mul_assoc, mul_one_div_cancel (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero 5)
      (by exact_mod_cast Nat.factorial_ne_zero 12)), one_mul]

/-- **[P4.h13.x2a] [G.37.R14.check]** (`PartonicEval.realEmission_agreement`, same statement up to unused hypotheses). -/
theorem realEmission_agreement' (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ)
    {ε : ℂ} (hQ : 0 < Q) (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ) =
      (th.charge f : ℂ) ^ 2 * FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) φ := by
  rw [← realEmission_oneLoop th ct f μ hQ hε hNorm φ hφ]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  have hg : Γ.g.gPower = 2 := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.1 hΓ).1).2
  simp [partonicDISValue, hg]

end DISFact.HardKernelReal
