import DISFact.Graphs.GluonPDFClassify

namespace DISFact.GluonPDF

open _root_.DISFact.GE Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The evaluator's species lookup at a cubic vertex succeeds
on all three slots and visits exactly the incident half-edges. -/
theorem cubic_lookup (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (seed : Fin Γ.g.nH) :
    ∃ a b c, slotHE Γ u [.gluon,.gluon,.gluon] 0 = some a ∧
      slotHE Γ u [.gluon,.gluon,.gluon] 1 = some b ∧
      slotHE Γ u [.gluon,.gluon,.gluon] 2 = some c ∧
      ∀ h, Γ.g.vtx h = u ↔ h = a ∨ h = b ∨ h = c := by
  obtain ⟨size, fields, _⟩ := cubic_spare ok u hu seed seed
  let L := (hList Γ u).filter fun h => Γ.g.field h = .gluon
  have mem (h) : h ∈ L ↔ Γ.g.vtx h = u := by
    simp only [L, hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨And.left, fun e => ⟨e, fields h e⟩⟩
  have eq : L.toFinset = Γ.g.halfEdgesAt u := by
    ext h
    simp [mem, FGraph.halfEdgesAt]
  have nd : L.Nodup := ((List.nodup_finRange _).filter _).filter _
  rw [← eq, List.toFinset_card_of_nodup nd] at size
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.mp size
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · change L[0]? = some a
    rw [e]; rfl
  · change L[1]? = some b
    rw [e]; rfl
  · change L[2]? = some c
    rw [e]; rfl
  · intro h
    rw [← mem, e]
    simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Type*}
  (B : LinearMap.BilinForm ℂ V) (g : ℝ) (σ : H → Adj) (x p : H → V)

/-- **[G.38]** Evaluate the UFO cubic vertex with all three arguments
read from the same ordered half-edges. -/
noncomputable def cubicAt (a b c : H) : ℂ :=
  ggg B g 1 ![σ a, σ b, σ c] ![x a, x b, x c] ![p a, p b, p c]

variable (sym : ∀ y z, B y z = B z y)
include sym

/-- **[G.38]** Cyclic rotation preserves the color and Lorentz factors. -/
theorem cubic_rotate (a b c : H) :
    cubicAt B g σ x p a b c = cubicAt B g σ x p b c a := by
  simp [cubicAt, ggg, V_36, VVV1]
  rw [SU3.su3.structConst_cyclic (σ a), sym (x b) (x a), sym (x c) (x a)]
  ring

/-- **[G.38]** The two minus signs from swapping the first two
color and Lorentz slots cancel in the generated rule. -/
theorem cubic_swap (a b c : H) :
    cubicAt B g σ x p a b c = cubicAt B g σ x p b a c := by
  simp [cubicAt, ggg, V_36, VVV1]
  rw [SU3.su3.structConst_swap (σ a) (σ b), sym (x b) (x a)]
  ring

omit sym in
/-- **[G.38]** Rotation and one swap generate the six orders of three
distinct labels. Keep the function abstract during case analysis. -/
private theorem reorder_three (F : H → H → H → ℂ)
    (rot : ∀ a b c, F a b c = F b c a) (sw : ∀ a b c, F a b c = F b a c)
    (a b c i j k : H)
    (hi : i = a ∨ i = b ∨ i = c) (hj : j = a ∨ j = b ∨ j = c)
    (hk : k = a ∨ k = b ∨ k = c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F a b c = F i j k := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> first
      | contradiction
      | rfl
      | exact rot _ _ _
      | exact (rot _ _ _).symm
      | exact sw _ _ _
      | exact (rot _ _ _).trans (sw _ _ _)
      | exact (rot _ _ _).symm.trans (sw _ _ _)

/-- **[G.38]** Any distinct triple drawn from an evaluator enumeration
gives the same cubic factor with the Q-UFO outgoing convention. -/
theorem cubic_reorder (a b c i j k : H)
    (hi : i = a ∨ i = b ∨ i = c) (hj : j = a ∨ j = b ∨ j = c)
    (hk : k = a ∨ k = b ∨ k = c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    cubicAt B g σ x p a b c = cubicAt B g σ x p i j k := by
  exact reorder_three (cubicAt B g σ x p) (cubic_rotate B g σ x p sym)
    (cubic_swap B g σ x p sym) a b c i j k hi hj hk ij ik jk

omit sym in
/-- **[G.38]** Slot reads with the zero fallback of [GE.E9]. -/
noncomputable def cubicRead {A : Type*} [Zero A] (u : Fin Γ.g.nV)
    (f : Fin Γ.g.nH → A) (i : ℕ) : A :=
  match slotHE Γ u [.gluon,.gluon,.gluon] i with
  | some h => f h
  | none => 0

/-- **[G.38]** Match the evaluator's bosonRule to any physical ordering
of the three incident legs on either side of the cut. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem cubic_rule (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (color : Fin Γ.g.nH → Adj) (pol mom : Fin Γ.g.nH → V)
    (i j k : Fin Γ.g.nH) (vi : Γ.g.vtx i = u) (vj : Γ.g.vtx j = u)
    (vk : Γ.g.vtx k = u) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    bosonRule B g 1 (Γ.side u) (Γ.g.kind u)
      (cubicRead (Γ := Γ) u color) (cubicRead (Γ := Γ) u pol) (cubicRead (Γ := Γ) u mom) =
      some ((if Γ.side u then 1 else -1 : ℂ) * cubicAt B g color pol mom i j k) := by
  obtain ⟨a,b,c,ha,hb,hc,cover⟩ := cubic_lookup ok u hu i
  rw [hu, ← cubic_reorder B g color pol mom sym a b c i j k
    ((cover i).mp vi) ((cover j).mp vj) ((cover k).mp vk) ij ik jk]
  simp [bosonRule, cubicAt, ggg, V_36, VVV1, cubicRead, ha, hb, hc]

/-- **[G.38]** For real exchange the evaluator may read the cubic legs
in cut, internal and target order. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem RealThreePorts.rule (ok : Γ.IsGluonPDF) (r : RealThreePorts Γ)
    (color : Fin Γ.g.nH → Adj) (pol mom : Fin Γ.g.nH → V) :
    bosonRule B g 1 (Γ.side (Γ.g.vtx r.i)) (Γ.g.kind (Γ.g.vtx r.i))
      (cubicRead (Γ := Γ) (Γ.g.vtx r.i) color) (cubicRead (Γ := Γ) (Γ.g.vtx r.i) pol)
      (cubicRead (Γ := Γ) (Γ.g.vtx r.i) mom) =
      some ((if Γ.side (Γ.g.vtx r.i) then 1 else -1 : ℂ) *
        cubicAt B g color pol mom (Γ.g.pair r.s.c) r.i r.ext) := by
  refine cubic_rule B g sym ok _ r.cubic color pol mom _ _ _ r.first rfl r.third ?_ ?_ ?_
  · intro e
    apply r.internal
    rw [← e]
    have h := r.physical
    unfold CutGraph.IsCut
    rw [Γ.g.pair_invol]
    exact ⟨h.2.1, h.1, Ne.symm h.2.2⟩
  · intro e
    have h := r.target'
    rw [← e, Γ.g.pair_invol] at h
    exact r.physical.1 h
  · intro e
    have h := r.target'
    rw [← e, r.linear] at h
    contradiction

/-- **[G.38]** For virtual exchange both contact partners precede the
target in the physical ordering of the UFO vertex. Old → new: with the factor `−1` of
[N.R3] right of the cut (B148 (A), project lead 2026-12-27). -/
theorem VirtualThree.rule (ok : Γ.IsGluonPDF) (r : VirtualThree Γ)
    (color : Fin Γ.g.nH → Adj) (pol mom : Fin Γ.g.nH → V) :
    bosonRule B g 1 (Γ.side r.u) (Γ.g.kind r.u)
      (cubicRead (Γ := Γ) r.u color) (cubicRead (Γ := Γ) r.u pol)
      (cubicRead (Γ := Γ) r.u mom) =
      some ((if Γ.side r.u then 1 else -1 : ℂ) *
        cubicAt B g color pol mom (Γ.g.pair r.s.b) (Γ.g.pair r.s.c) r.ext) := by
  have vb : Γ.g.vtx r.s.b = r.v := by
    have mem : r.s.b ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
    change r.s.b ∈ Γ.g.halfEdgesAt r.v at mem
    simpa [FGraph.halfEdgesAt] using mem
  refine cubic_rule B g sym ok _ r.cubic color pol mom _ _ _ r.first r.second r.incident ?_ ?_ ?_
  · intro e
    exact r.s.free.2 (by rw [← Γ.g.pair_invol r.s.c, ← e, Γ.g.pair_invol])
  · intro e
    have h := r.target
    rw [← e, Γ.g.pair_invol, vb, r.contact.1] at h
    contradiction
  · intro e
    have h := r.target
    rw [← e, Γ.g.pair_invol, r.s.free.1, r.contact.1] at h
    contradiction

omit sym in
/-- **[G.38]** For a self-loop the three GE.E6c lookups themselves
supply the covering enumeration used by the weighted cancellation. -/
theorem cubic_loop_lookup (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (weight : (Fin Γ.g.nH → Adj) → ℂ)
    (pol mom : (Fin Γ.g.nH → Adj) → Fin 3 → V) :
    ∃ slot : Fin 3 → Fin Γ.g.nH,
      (∀ i : Fin 3, slotHE Γ u [.gluon,.gluon,.gluon] i.val = some (slot i)) ∧
      graphWeight Γ * (∑ τ ∈ adjointAssignments Γ, weight τ *
        ggg B g 1 (fun k => τ (slot k)) (pol τ) (mom τ)) = 0 := by
  obtain ⟨h, vh, ph⟩ := loop
  obtain ⟨a,b,c,ha,hb,hc,cover⟩ := cubic_lookup ok u hu h
  let slot : Fin 3 → Fin Γ.g.nH := ![a,b,c]
  refine ⟨slot, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · apply cubic_loop_weighted B g slot _ weight pol mom
    apply cubic_loop_slots ok u slot _ ⟨h, vh, ph⟩
    intro z vz
    rcases (cover z).mp vz with e | e | e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩

end DISFact.GluonPDF
