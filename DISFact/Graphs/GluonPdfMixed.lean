import DISFact.Graphs.GluonPdfCycles

/-! # [G.38] Exclusion of mixed cubic and quark vertices at order two -/

namespace DISFact.GE.GluonCycles

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The non-target vertices other than quark vertices have
only gluons and Wilson lines in this evaluator. -/
theorem nonQuarkFields (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (i : Fin Γ.g.nH) (nt : Γ.g.kind (Γ.g.vtx i) ≠ .target)
    (nq : ∀ g, Γ.g.kind (Γ.g.vtx i) ≠ .qqg g) :
    Γ.g.field i = .gluon ∨ Γ.g.field i = .eikonal := by
  have hm := incident (Γ := Γ) (i := i) rfl
  have h := hk (Γ.g.vtx i)
  cases hx : Γ.g.kind (Γ.g.vtx i) <;> rw [hx] at h <;> try contradiction
  case qqg g => exact (nq g hx).elim
  case pdfOp a =>
    cases a <;> try contradiction
    by_cases he : Γ.g.field i = .eikonal
    · exact .inr he
    have g := pdf.op_orient i hx he
    split at g <;> exact .inl g
  all_goals
    obtain ⟨s,hs⟩ : ∃ s, (Γ.g.kind (Γ.g.vtx i)).signature = some s := by rw [hx]; exact ⟨_,rfl⟩
    obtain hh | ⟨_,bad,_⟩ := pdf.wf.signature _ s hs
    · simp [hx,VertexKind.signature] at hs
      simp [hh,← hs] at hm
      tauto
    · rw [hx] at bad; contradiction

/-- **[G.38]** A target quark port would require a non-target antiquark port. -/
theorem no_quarks (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (nqq : ∀ x f, Γ.g.kind x ≠ .qqg f) : ∀ i f, Γ.g.field i ≠ .quark f := by
  intro i f hi
  by_cases ht : Γ.g.kind (Γ.g.vtx i) = .target
  · have h := nonQuarkFields pdf hk (Γ.g.pair i) (pdf.wf.no_target_selfloop i ht) (nqq _)
    simp [pdf.wf.dual,hi,FieldKind.dual] at h
  · obtain ⟨g,hg⟩ := quark_kind pdf.wf hk i f hi ht
    exact nqq _ g hg

/-- **[G.38]** Two distinct occupied ports of a cubic vertex leave
room for at most one further line. -/
private theorem last_port (wf : Γ.g.WellFormed) {y : Fin Γ.g.nV} (hy : Γ.g.kind y = .ggg)
    {a b i j : Fin Γ.g.nH} (ha : Γ.g.vtx a = y) (hb : Γ.g.vtx b = y)
    (hi : Γ.g.vtx i = y) (hj : Γ.g.vtx j = y)
    (ab : a ≠ b) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) : i = j := by
  have sig : (Γ.g.kind y).signature =
      some ({.gluon,.gluon,.gluon} : Multiset (FieldKind nf)) := by rw [hy]; rfl
  obtain hs | ⟨_,bad,_⟩ := wf.signature y _ sig
  case inr => rw [hy] at bad; cases bad
  have card := congrArg Multiset.card hs
  simp at card
  by_contra ne
  have sub : ({i,j,a,b} : Finset _) ⊆ Γ.g.halfEdgesAt y := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> simp [FGraph.halfEdgesAt, *]
  have le := Finset.card_le_card sub
  simp [ne,ia,ib,ja,jb,ab,card] at le

/-- **[G.38]** A quark vertex and a cubic gluon vertex exhaust order two.
The quark vertex cannot attach to the target alone. It must therefore
attach to the cubic vertex, making the pair a forbidden correction. -/
theorem no_mixed (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (power : Γ.g.gPower ≤ 2) {y : Fin Γ.g.nV} (hy : Γ.g.kind y = .ggg) :
    ∀ x f, Γ.g.kind x ≠ .qqg f := by
  intro x f hx
  have ne : x ≠ y := by rintro rfl; rw [hx] at hy; contradiction
  have all := exhaust (Γ := Γ) power ne (by rw [hx]; rfl) (by rw [hy]; rfl)
  have hn (z) : Γ.g.kind z ≠ .eikonalG := by
    intro h
    rcases all z (by rw [h]; exact Nat.one_ne_zero) with eq|eq
    · rw [eq,hx] at h; contradiction
    · rw [eq,hy] at h; contradiction
  have gx : Γ.LegVertexOK x := by simp [CutGraph.LegVertexOK,hx,VertexKind.photonFlavor]
  have gy : Γ.LegVertexOK y := by simp [CutGraph.LegVertexOK,hy,VertexKind.photonFlavor]
  have one : ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count .gluon = 1 :=
    by simp [slots pdf.wf hx]
  have exit (i) (hi : Γ.g.vtx i = x) (ho : Γ.g.vtx (Γ.g.pair i) ≠ x)
      (ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target) : Γ.g.field i = .gluon := by
    have hg := nonQuarkFields pdf hk (Γ.g.pair i) ht (by
      intro g h
      have eq := (all _ (by rw [h]; exact Nat.one_ne_zero)).resolve_left ho
      rw [eq,hy] at h
      contradiction)
    have m := incident (Γ := Γ) hi
    simp [slots pdf.wf hx] at m
    rw [pdf.wf.dual] at hg
    rcases m with h|h|h <;> simp [h,FieldKind.dual] at hg ⊢
  have nt (t) (ht : Γ.g.vtx t = x) : Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) ≠ .target := by
    intro h
    apply pdf.no_target_leg {x}
    refine ⟨fun z hz => (Finset.mem_singleton.mp hz).symm ▸ gx,
      ⟨x,by simp,?_⟩,⟨t,by simp [ht],h⟩,?_⟩
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
    · rintro i j ⟨hi,oi,ti⟩ ⟨hj,oj,tj⟩
      simp only [Finset.mem_singleton] at hi oi hj oj
      exact unique (Γ := Γ) one hi hj (exit i hi oi ti) (exit j hj oj tj)
  obtain ⟨a,ha,ay⟩ : ∃ a, Γ.g.vtx a = x ∧ Γ.g.vtx (Γ.g.pair a) = y := by
    by_contra! bad
    obtain ⟨t,ht,h⟩ := touches pdf hk {x} ⟨x,by simp⟩ hn (by
      intro i hi ho
      simp only [Finset.mem_singleton] at hi ho
      by_contra nz
      exact bad i hi ((all _ nz).resolve_left ho)) (by simp [gx])
    exact nt t (Finset.mem_singleton.mp ht) h
  let X : Finset (Fin Γ.g.nV) := {x,y}
  have mx : x ∈ X := by simp [X]
  have my : y ∈ X := by simp [X]
  have good (z) (hz : z ∈ X) : Γ.LegVertexOK z := by
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  obtain ⟨t,ht,h⟩ := touches pdf hk X ⟨x,mx⟩ hn (by
    intro i _ ho
    by_contra nz
    exact ho (by simpa only [X,Finset.mem_insert,Finset.mem_singleton] using all _ nz)) good
  have ty : Γ.g.vtx t = y := by
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at ht
    exact ht.resolve_left (fun eq => nt t eq h)
  have at' : Γ.g.pair a ≠ t := by
    rintro rfl
    rw [Γ.g.pair_invol,ha,hx] at h
    contradiction
  have rest (i) (hi : Γ.g.vtx i ∈ X) (oi : Γ.g.vtx (Γ.g.pair i) ∉ X)
      (ti : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target) :
      Γ.g.vtx i = y ∧ i ≠ Γ.g.pair a ∧ i ≠ t := by
    refine ⟨?_,fun eq => oi (by rw [eq,Γ.g.pair_invol,ha]; exact mx),
      fun eq => ti (eq.symm ▸ h)⟩
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hi
    apply hi.resolve_left
    intro ix
    have eq := unique (Γ := Γ) one ix ha
      (exit i ix (fun eq => oi (eq.symm ▸ mx)) ti)
      (exit a ha (by rw [ay]; exact ne.symm) (nt a ha))
    exact oi (by rw [eq,ay]; exact my)
  apply pdf.no_target_leg X
  refine ⟨good,⟨y,my,?_⟩,⟨t,ht,h⟩,?_⟩
  · intro z hz
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact .single ⟨mx,my,a,ha,ay⟩
    · exact .refl
  · rintro i j ⟨hi,oi,ti⟩ ⟨hj,oj,tj⟩
    obtain ⟨vi,ia,it⟩ := rest i hi oi ti
    obtain ⟨vj,ja,jt⟩ := rest j hj oj tj
    exact last_port pdf.wf hy ay ty vi vj at' ia it ja jt

end DISFact.GE.GluonCycles
