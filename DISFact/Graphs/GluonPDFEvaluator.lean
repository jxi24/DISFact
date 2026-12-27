import DISFact.Graphs.GluonPDFColor
import DISFact.Graphs.GluonPDFExample

namespace DISFact.GluonPDF

open scoped Multiset

variable {nf : ℕ} {Γ : CutGraph nf} {v : Fin Γ.g.nV}

/-- **[G.38]** A complete labelling of a local field-strength vertex.
The multiset equality accounts for all three distinct half-edges. -/
structure ContactSlots (Γ : CutGraph nf) (v : Fin Γ.g.nV) where
  b : Fin Γ.g.nH
  c : Fin Γ.g.nH
  a : Fin Γ.g.nH
  cover : (Γ.g.halfEdgesAt v).val = b ::ₘ c ::ₘ {a}
  hb : Γ.g.field b = .gluon
  hc : Γ.g.field c = .gluon
  ha : Γ.g.field a = .eikonal

/-- **[G.38]** The contact signature supplies all required labels. -/
theorem contactSlots_exist (h : Γ.g.IsGluonContact v) : Nonempty (ContactSlots Γ v) := by
  obtain ⟨b, mb, hb, rest⟩ := (Multiset.map_eq_cons Γ.g.field _ _ .gluon).mpr h.2
  obtain ⟨c, mc, hc, last⟩ := (Multiset.map_eq_cons Γ.g.field _ _ .gluon).mpr rest
  obtain ⟨a, ea, ha⟩ := Multiset.map_eq_singleton.mp last
  refine ⟨⟨b, c, a, ?_, hb, hc, ha⟩⟩
  rw [← Multiset.cons_erase mb, ← Multiset.cons_erase mc, ea]

variable (g : ℝ) (color : Fin Γ.g.nH → Fin (3 ^ 2 - 1)) (p t : Fin Γ.g.nH → ℂ)

/-- **[G.38]** Contract the incident fields on the amplitude or its conjugate. -/
noncomputable def ContactSlots.eval (s : ContactSlots Γ v) : ℂ :=
  let z := contact g (color s.a) (color s.b) (color s.c) (p s.b) (t s.b) (p s.c) (t s.c)
  if Γ.side v then z else star z

/-- **[G.38]** Choosing labels does not introduce a factor of two. -/
theorem eval_independent (s r : ContactSlots Γ v) :
    s.eval g color p t = r.eval g color p t := by
  have e := s.cover.symm.trans r.cover
  have m : s.b ∈ r.b ::ₘ r.c ::ₘ ({r.a} : Multiset _) := by
    rw [← e]
    simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with h | h | h
  · rw [h, Multiset.cons_inj_right] at e
    have k : s.c ∈ r.c ::ₘ ({r.a} : Multiset _) := by rw [← e]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at k
    rcases k with k | k
    · rw [k, Multiset.cons_inj_right] at e
      have l : s.a = r.a := by simpa using e
      simp only [ContactSlots.eval, h, k, l]
    · have := s.hc
      rw [k, r.ha] at this
      contradiction
  · rw [Multiset.cons_swap r.b r.c, h, Multiset.cons_inj_right] at e
    have k : s.c ∈ r.b ::ₘ ({r.a} : Multiset _) := by rw [← e]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at k
    rcases k with k | k
    · rw [k, Multiset.cons_inj_right] at e
      have l : s.a = r.a := by simpa using e
      unfold ContactSlots.eval
      rw [h, k, l, contact_swap g (color r.a) (color r.b) (color r.c)]
    · have := s.hc
      rw [k, r.ha] at this
      contradiction
  · have := s.hb
    rw [h, r.ha] at this
    contradiction

/-- **[G.38]** Local contribution defined only at a certified contact. -/
noncomputable def contactValue (h : Γ.g.IsGluonContact v) : ℂ :=
  (Classical.choice (contactSlots_exist (Γ := Γ) h)).eval g color p t

/-- **[G.38]** On the double-contact graph the two local factors use
different incident fields and only the right factor is conjugated. -/
theorem doubleContact_values (colors : Fin 8 → Fin (3 ^ 2 - 1)) (P T : Fin 8 → ℂ) :
    contactValue (Γ := doubleContact) g colors P T
        ((doubleContact_slots 1).mpr (Or.inl rfl)) *
    contactValue (Γ := doubleContact) g colors P T
        ((doubleContact_slots 2).mpr (Or.inr rfl)) =
    contact g (colors 4) (colors 2) (colors 3) (P 2) (T 2) (P 3) (T 3) *
    star (contact g (colors 7) (colors 5) (colors 6) (P 5) (T 5) (P 6) (T 6)) := by
  let left : ContactSlots doubleContact 1 := ⟨2, 3, 4, by decide, rfl, rfl, rfl⟩
  let right : ContactSlots doubleContact 2 := ⟨5, 6, 7, by decide, rfl, rfl, rfl⟩
  unfold contactValue
  rw [eval_independent g colors P T _ left, eval_independent g colors P T _ right]
  rfl

end DISFact.GluonPDF
