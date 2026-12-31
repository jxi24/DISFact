import DISFact.Graphs.GluonPdfContract
import DISFact.Graphs.GluonPdfPre
import Mathlib.Data.Multiset.Sections

/-! # [G.38] Reindexing independent sums of local Lorentz terms -/

namespace DISFact.GE.GluonNet

variable {α β γ δ : Type} {n nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Match lists through a common observable, retaining duplicates. -/
private theorem matchLists {xs : List α} {ys : List β} {f : α → γ} {g : β → γ}
    (h : (xs.map f).Perm (ys.map g)) :
    ∃ zs, List.Perm zs ys ∧ List.Forall₂ (fun x y => f x = g y) xs zs := by
  induction xs generalizing ys with
  | nil =>
    have := h.length_eq
    simp at this
    have := List.length_eq_zero_iff.mp this.symm
    subst ys
    exact ⟨[], .nil, .nil⟩
  | cons x xs ih =>
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (h.mem_iff.mp (List.mem_map_of_mem (List.mem_cons_self ..)))
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hy
    have p := List.perm_middle (a := y) (l₁ := a) (l₂ := b)
    have q := h.trans (p.map g)
    rw [List.map_cons,List.map_cons,he] at q
    obtain ⟨zs,hz,hr⟩ := ih q.cons_inv
    exact ⟨y :: zs,(hz.cons y).trans p.symm,.cons he.symm hr⟩

/-- **[G.38]** Mapping local alternatives commutes with picking one per block. -/
private theorem sections_map (f : α → β) (xs : List (List α)) :
    (xs.map (List.map f)).sections = xs.sections.map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sections,ih,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]

/-- **[G.38]** Unordered alternatives within unordered blocks. -/
def blocks (f : α → β) (xs : List (List α)) : Multiset (Multiset β) :=
  ↑(xs.map fun x => (↑(x.map f) : Multiset β))

/-- **[G.38]** Passing to all resolutions preserves equality of blocks. -/
private theorem sections_perm {xs : List (List α)} {ys : List (List β)}
    {f : α → γ} {g : β → γ} (h : blocks f xs = blocks g ys) :
    (xs.sections.map fun x => (↑(x.map f) : Multiset γ)).Perm
      (ys.sections.map fun y => (↑(y.map g) : Multiset γ)) := by
  have aux {A : Type} (k : A → γ) (zs : List (List A)) :
      Multiset.Sections (blocks k zs) = blocks k zs.sections := by
    simpa only [blocks,sections_map,List.map_map,Function.comp_def] using
      Multiset.coe_sections (zs.map (List.map k))
  exact Multiset.coe_eq_coe.mp ((aux f xs).symm.trans
    ((congrArg Multiset.Sections h).trans (aux g ys)))

/-- **[G.38]** Data for one alternative, with unordered metric legs. -/
noncomputable def signature (e : Equiv.Perm (Fin n)) (p : Piece n) :
    ℂ × Multiset (Fin n) × Multiset (Fin n × Fin n) × Multiset (Fin n × End) :=
  (p.coeff, ↑((ports p).map e), ↑((links [p]).map fun x => (e x.1,e x.2)),
    ↑(p.ends.map fun x => (e x.1,x.2)))

/-- **[G.38]** The signature records exactly the singleton wiring conditions. -/
private theorem single {e : Equiv.Perm (Fin n)} {p q : Piece n}
    (h : signature e p = signature (Equiv.refl _) q) : Wiring e [p] [q] := by
  simp [signature,Multiset.coe_eq_coe] at h
  constructor
  · simpa using h.1.symm
  · simpa using h.2.1.symm
  · simpa using h.2.2.1.symm
  · simpa using h.2.2.2.symm

/-- **[G.38]** Matching multisets of pieces yield the same contraction data. -/
private theorem bundle {e : Equiv.Perm (Fin n)} {xs ys : List (Piece n)}
    (h : (xs.map (signature e)).Perm (ys.map (signature (Equiv.refl _)))) : Wiring e xs ys := by
  obtain ⟨zs,hz,hr⟩ := matchLists h
  have a : Wiring e xs zs := by
    clear hz h
    induction hr with
    | nil => exact Wiring.of_perm e .nil
    | cons hp _ ih => exact (single hp).append ih
  constructor
  · exact (hz.symm.map Piece.coeff).prod_eq.trans a.coeff
  · exact (hz.symm.flatMap_right ports).trans a.usage
  · exact ((hz.symm.flatMap_right Piece.ties).flatMap_right _).trans a.ties
  · exact (hz.symm.flatMap_right Piece.ends).trans a.ends

/-- **[G.38]** Independent choices commute with recording both signatures. -/
private theorem pairMap (f : α → γ) (g : β → δ) (xs : List α) (ys : List β) :
    (xs.product ys).map (fun x => (f x.1,g x.2)) = (xs.map f).product (ys.map g) := by
  simp only [List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

/-- **[G.38]** A rejected resolution aborts the sum. -/
private noncomputable def addTerm (x y : Option ℂ) : Option ℂ := do
  let a ← x
  let b ← y
  return a + b

/-- **[G.38]** Reordering does not change a sum or hide a failure. -/
private theorem sum_perm {xs ys : List (Option ℂ)} (p : xs.Perm ys) :
    xs.foldr addTerm (some 0) = ys.foldr addTerm (some 0) := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (addTerm x) ih
  | swap a b xs =>
    simp only [List.foldr_cons]
    cases a <;> cases b <;> cases xs.foldr addTerm (some 0) <;> simp [addTerm,add_left_comm]
  | trans _ _ h k => exact h.trans k

/-- **[G.38]** Evaluate each summand before collecting successful resolutions. -/
private theorem collect (xs : List α) (c : α → Option β) (F : β → ℂ) :
    (xs.mapM c).map (fun ys => (ys.map F).sum) =
      (xs.map fun x => (c x).map F).foldr addTerm (some 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.map_cons,List.foldr_cons,← ih]
    cases c x <;> cases xs.mapM c <;> simp [addTerm]

/-- **[G.38]** Sum through a common key on the input resolutions. -/
private theorem sum_match {A B : Type} {xs : List α} {ys : List β}
    {f : α → γ} {g : β → γ} (h : (xs.map f).Perm (ys.map g))
    (c : α → Option A) (c' : β → Option B) (F : A → ℂ) (G : B → ℂ)
    (k : ∀ x ∈ xs, ∀ y, f x = g y → (c x).map F = (c' y).map G) :
    (xs.mapM c).map (fun zs => (zs.map F).sum) =
      (ys.mapM c').map (fun zs => (zs.map G).sum) := by
  rw [collect,collect]
  apply sum_perm
  obtain ⟨zs,hz,hr⟩ := matchLists h
  refine List.Perm.trans ?_ (hz.map (fun x => (c' x).map G))
  clear hz h
  induction hr with
  | nil => exact .nil
  | cons hp _ ih =>
    rw [List.map_cons,List.map_cons,k _ (List.mem_cons_self ..) _ hp]
    exact (ih (fun x hx => k x (List.mem_cons_of_mem _ hx))).cons _

/-- **[G.38]** The resolution stage of the Lorentz sum, after the local
operator, vertex and propagator alternatives have been generated. -/
noncomputable def resolutionSum (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (fixedV fixedL : List (Piece Γ.g.nH)) (vertices lines : List (List (Piece Γ.g.nH)))
    (F : GluonNetResult Γ → ℂ) : Option ℂ :=
  ((vertices.sections.product lines.sections).mapM fun x =>
    contract? H d hs (fixedV ++ x.1) (fixedL ++ x.2)).map fun zs =>
      (zs.map fun z => z.coeff * F z).sum

/-- **[G.38]** Transport preserves weighted observables including failure. -/
private theorem weighted {Δ : CutGraph nf} {e : Fin Γ.g.nH ≃ Fin Δ.g.nH}
    (F : GluonNetResult Γ → ℂ) (G : GluonNetResult Δ → ℂ)
    {u : Option (GluonNetResult Γ)} {w : Option (GluonNetResult Δ)}
    (hf : ∀ x y, u = some x → w = some y → Transport (Γ := Γ) (Δ := Δ) e x y → F x = G y)
    (r : Option.Rel (Transport e) u w) :
    u.map (fun z => z.coeff * F z) = w.map (fun z => z.coeff * G z) := by
  cases r with
  | none => rfl
  | some ht => simp only [Option.map_some,ht.1,hf _ _ rfl rfl ht]

/-- **[G.38]** Local block equality suffices for the full resolution sum.
Blocks, alternatives and metric legs can all be reordered independently.
Fermion transport is required only for successful input resolutions. -/
theorem resolutionSum_relabel_pairs (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (H : HardSplit Γ) (H' : HardSplit (Γ.relabel v e)) (hl : H'.lsq = H.lsq) (d : ℂ)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    {V L V' L' : List (List (Piece Γ.g.nH))}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (hv : blocks (signature e) V = blocks (signature (Equiv.refl _)) V')
    (hp : blocks (signature e) L = blocks (signature (Equiv.refl _)) L')
    (F : GluonNetResult Γ → ℂ) (G : GluonNetResult (Γ.relabel v e) → ℂ)
    (hf : ∀ z ∈ V.sections.product L.sections, ∀ z' : List (Piece Γ.g.nH) × List (Piece Γ.g.nH),
      Wiring e (vs ++ z.1) (vs' ++ z'.1) → Wiring e (ls ++ z.2) (ls' ++ z'.2) →
      ∀ x y, contract? H d xs (vs ++ z.1) (ls ++ z.2) = some x →
      contract? H' d ys (vs' ++ z'.1) (ls' ++ z'.2) = some y →
      Transport (Γ := Γ) (Δ := Γ.relabel v e) e x y → F x = G y) :
    resolutionSum H d xs vs ls V L F = resolutionSum H' d ys vs' ls' V' L' G := by
  have p := (sections_perm hv).product (sections_perm hp)
  rw [← pairMap,← pairMap] at p
  unfold resolutionSum
  refine sum_match p _ _ _ _ ?_
  intro x hx y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have r := contract_relabel v e H H' hl d h
    (a.append (bundle (Multiset.coe_eq_coe.mp h₁)))
    (b.append (bundle (Multiset.coe_eq_coe.mp h₂)))
  exact weighted F G (hf x hx y (a.append (bundle (Multiset.coe_eq_coe.mp h₁)))
    (b.append (bundle (Multiset.coe_eq_coe.mp h₂)))) r

/-- **[G.38]** Specialize to a condition on the original resolution alone.
Blocks, alternatives and metric legs can all be reordered independently.
Fermion transport is required only for successful input resolutions. -/
theorem resolutionSum_relabel_on (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (H : HardSplit Γ) (H' : HardSplit (Γ.relabel v e)) (hl : H'.lsq = H.lsq) (d : ℂ)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    {V L V' L' : List (List (Piece Γ.g.nH))}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (hv : blocks (signature e) V = blocks (signature (Equiv.refl _)) V')
    (hp : blocks (signature e) L = blocks (signature (Equiv.refl _)) L')
    (F : GluonNetResult Γ → ℂ) (G : GluonNetResult (Γ.relabel v e) → ℂ)
    (hf : ∀ z ∈ V.sections.product L.sections, ∀ x y,
      contract? H d xs (vs ++ z.1) (ls ++ z.2) = some x →
      Transport (Γ := Γ) (Δ := Γ.relabel v e) e x y → F x = G y) :
    resolutionSum H d xs vs ls V L F = resolutionSum H' d ys vs' ls' V' L' G := by
  exact resolutionSum_relabel_pairs v e H H' hl d h a b hv hp F G
    (fun z hz _ _ _ x y hx _ => hf z hz x y hx)

/-- **[G.38]** Local block equality suffices for the full resolution sum.
Blocks, alternatives and metric legs can all be reordered independently.
The remaining fermion factor must respect transport of Dirac slots. -/
theorem resolutionSum_relabel (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (H : HardSplit Γ) (H' : HardSplit (Γ.relabel v e)) (hl : H'.lsq = H.lsq) (d : ℂ)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    {V L V' L' : List (List (Piece Γ.g.nH))}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (hv : blocks (signature e) V = blocks (signature (Equiv.refl _)) V')
    (hp : blocks (signature e) L = blocks (signature (Equiv.refl _)) L')
    (F : GluonNetResult Γ → ℂ) (G : GluonNetResult (Γ.relabel v e) → ℂ)
    (hf : ∀ x y, Transport (Γ := Γ) (Δ := Γ.relabel v e) e x y → F x = G y) :
    resolutionSum H d xs vs ls V L F = resolutionSum H' d ys vs' ls' V' L' G := by
  exact resolutionSum_relabel_on v e H H' hl d h a b hv hp F G
    (fun _ _ x y _ => hf x y)

/-- **[G.38]** Factor the actual evaluator at the boundary between generating
local alternatives and contracting their independent product. -/
theorem lorentzNetD_eq_resolutionSum (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (hL hR : Fin Γ.g.nH) :
    lorentzNetD t H η d σ K hL hR = (do
      let μT := fun h => spin4 (Γ.g.field h) (σ h).1
      let op := gluonOpTerms t H K hL hR
      guard (H.extra || (List.finRange Γ.g.loops).all fun i => H.dir i == 0)
      let hs := (List.finRange Γ.g.nH).filter fun h =>
        Γ.g.field h == .gluon && !(Γ.g.kind (Γ.g.vtx h) == .target)
      let fixedV := hs.flatMap (fixedVertex Γ)
      let fixedL := hs.flatMap (targetEnd Γ μT)
      let vs := (List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .ggg
      let cubic ← vs.mapM fun v => (gggTermsD t H v).mapM fun x => cubic? (Γ := Γ) x
      let ops ← op.mapM (pair? hL hR)
      let lines ← (innerGluonReps (Γ := Γ)).mapM fun h =>
        (gluonTermsD t H η h).mapM (pair? h (Γ.g.pair h))
      resolutionSum H d hs fixedV fixedL (ops :: cubic) lines (gluonPdfFermions t H η d σ)) := by
  have bindMap {A B : Type} (x : Option A) (f : A → B) :
      x.map f = x.bind (fun a => pure (f a)) := by cases x <;> rfl
  simp only [lorentzNetD, gluonNetChoices?, Option.bind_eq_bind, Option.bind_assoc, resolutionSum, bindMap, List.product]

/-- **[G.38]** Without quark half-edges the fermion factor is independent
of the resolution, even with internal gluon lines and cubic vertices. -/
theorem fermions_no_quarks (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (net : GluonNetResult Γ)
    (hq : ∀ i f, Γ.g.field i ≠ .quark f) :
    gluonPdfFermions t H η d σ net = 1 := by
  have h : (List.finRange Γ.g.nH).filter (fun i =>
      match Γ.g.field i with | .quark _ => true | _ => false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    cases he : Γ.g.field i with
    | quark f => exact (hq i f he).elim
    | _ => simp
  unfold gluonPdfFermions
  erw [h]
  simp


/-- **[G.38]** Normalize every zero-coefficient propagator alternative
without changing multiplicities or treating failed choices as zero. -/
theorem resolutionSum_trim (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (vs ls : List (Piece Γ.g.nH)) (V L : List (List (Piece Γ.g.nH)))
    (F : GluonNetResult Γ → ℂ) :
    resolutionSum H d hs vs ls V (L.map (List.map trimZero)) F =
      resolutionSum H d hs vs ls V L F := by
  unfold resolutionSum
  rw [sections_map,collect,collect]
  simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def,contract_trim]

end DISFact.GE.GluonNet
