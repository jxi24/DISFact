import DISFact.Graphs.GluonPDFReflection

namespace DISFact.GluonPDF

variable {nf : ℕ} {Γ : CutGraph nf} {v w : Fin Γ.g.nV}
variable (g : ℝ) (color : Fin Γ.g.nH → Fin (3 ^ 2 - 1))

/-- **[G.38]** Any incident gluon can be designated the cut slot c.
This transports the contractions to any half-edge numbering. -/
theorem slots_at_gluon (hv : Γ.g.IsGluonContact v) (h : Fin Γ.g.nH)
    (atV : Γ.g.vtx h = v) (gluon : Γ.g.field h = .gluon) :
    ∃ s : ContactSlots Γ v, s.c = h := by
  obtain ⟨s⟩ := contactSlots_exist (Γ := Γ) hv
  have hm : h ∈ (Γ.g.halfEdgesAt v).val := by
    change h ∈ Γ.g.halfEdgesAt v
    simp [FGraph.halfEdgesAt, atV]
  rw [s.cover] at hm
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with e | e | e
  · exact ⟨⟨s.c, s.b, s.a, s.cover.trans (Multiset.cons_swap _ _ _),
      s.hc, s.hb, s.ha⟩, e.symm⟩
  · exact ⟨s, e.symm⟩
  · rw [e, s.ha] at gluon
    contradiction

/-- **[G.38]** Leave slot c open for the cut gluon, with b on the target.
The order is local to the vertex and does not use numerical half-edge labels. -/
noncomputable def ContactSlots.openCut (s : ContactSlots Γ v) (p t x y : ℂ) : ℂ :=
  let z := contact g (color s.a) (color s.b) (color s.c) p t x y
  if Γ.side v then z else star z

/-- **[G.38]** Closing the open slot reproduces the graph evaluator for any
certified ordering, including the reverse of its chosen order. -/
theorem openCut_eq (h : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (P T : Fin Γ.g.nH → ℂ) :
    s.openCut g color (P s.b) (T s.b) (P s.c) (T s.c) =
      contactValue (Γ := Γ) g color P T h := by
  unfold contactValue
  exact eval_independent g color P T s _

/-- **[G.38]** The Wilson emission uses the gluon paired to the contact
and the outgoing and incoming adjoint indices in path order. -/
noncomputable def ContactSlots.mixedTensor (s : ContactSlots Γ v)
    (near far : Fin Γ.g.nH) (p t x y u _r : ℂ) : ℂ :=
  s.openCut g color p t x y *
    wilsonEmission (Γ.side (Γ.g.vtx (Γ.g.pair s.c))) g (color (Γ.g.pair s.c))
      (color far) (color (Γ.g.pair near)) u

/-- **[G.38]** Every labelling and either placement give zero, independently
of colors, the target field and the two Wilson indices. -/
theorem mixedTensor_zero (s : ContactSlots Γ v) (near far : Fin Γ.g.nH) (p t : ℂ) :
    unmarkedCut (s.mixedTensor g color near far p t) = 0 := by
  simp [unmarkedCut, ContactSlots.mixedTensor, ContactSlots.openCut, contact, wilsonEmission]

/-- **[G.38]** The transverse target density of [G.37.E15] in the exposed
(+,j) components, before its scalar spin and color normalization. The last
two terms are n⊗n̄ and n̄⊗n. -/
noncomputable def targetTransverse (F : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  unmarkedCut F + F 0 0 1 0 + F 1 0 0 0

/-- **[G.38]** At a double contact the physical cut projects onto j at
both ends. This leaves only target plus components, which the transverse
target density removes. The result holds separately for each color. -/
theorem doubleTensor_zero (s : ContactSlots Γ v) (r : ContactSlots Γ w) :
    targetTransverse (fun p t q u => unmarkedCut (fun x y a b =>
      s.openCut g color p t x y * r.openCut g color q u a b)) = 0 := by
  simp [targetTransverse, unmarkedCut, ContactSlots.openCut, contact]

/-- **[G.38]** With open target fields the color-contracted double contact
retains its plus-plus term. It cannot be dropped before target projection. -/
theorem doubleContact_unmarked (g : ℝ) (b d : Fin (3 ^ 2 - 1)) (p t q u : ℂ) :
    unmarkedCut (fun x y a e =>
      let P : Fin 8 → ℂ := ![p, q, p, x, 0, q, a, 0]
      let T : Fin 8 → ℂ := ![t, u, t, y, 0, u, e, 0]
      ∑ i, ∑ j, contactValue (Γ := doubleContact) g (cutColors i j b d) P T
        ((doubleContact_slots 1).mpr (Or.inl rfl)) *
        contactValue (Γ := doubleContact) g (cutColors i j b d) P T
        ((doubleContact_slots 2).mpr (Or.inr rfl))) =
    (if b = d then (3 : ℂ) else 0) * ((g * p) * star (g * q)) := by
  simp only [unmarkedCut, doubleContact_sum]
  simp

end DISFact.GluonPDF
