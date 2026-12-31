import DISFact.Graphs.GluonPdfCubic

/-! # [G.38] Absorbing local colour factors into Lorentz alternatives -/

namespace DISFact.GE.GluonNet

variable {n nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Colouring an alternative does not change any incidence test. -/
private theorem scale_head (l : ℝ) (d : ℂ) (hs : List (Fin n)) (p : Piece n)
    (vs ls : List (Piece n)) (z : ℂ) :
    scalarNet l d hs (paint z p :: vs) ls =
      (scalarNet l d hs (p :: vs) ls).map (z * ·) := by
  have h : scalarOnly ((paint z p :: vs) ++ ls) ↔ scalarOnly ((p :: vs) ++ ls) := Iff.rfl
  unfold scalarNet
  split
  · rename_i hx
    rw [ite_eq_left (h.mp hx)]
    exact evaluation_scale ..
  · rename_i hx
    rw [ite_eq_right (mt h.mpr hx)]
    rfl

/-- **[G.38]** Simultaneously scale a list of blocks. Each section
picks exactly one alternative from every block. -/
private theorem painted_sections (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (B : List (ℂ × List (Piece n))) :
    List.Forall₂ (fun xs ys => ∀ pre ls : List (Piece n),
      scalarNet l d hs (pre ++ xs) ls =
        (scalarNet l d hs (pre ++ ys) ls).map ((B.map Prod.fst).prod * ·))
      (B.map fun b => b.2.map (paint b.1)).sections (B.map Prod.snd).sections := by
  induction B with
  | nil =>
    refine .cons (fun pre ls => ?_) .nil
    simp
  | cons b B ih =>
    simp only [List.map_cons,List.sections,List.prod_cons]
    apply List.rel_flatMap ih
    intro xs ys h
    dsimp only
    rw [List.map_map]
    have same : List.Forall₂ (fun a c => a = c) b.2 b.2 := by
      generalize b.2 = zs
      induction zs with
      | nil => exact .nil
      | cons z zs ih => exact .cons rfl ih
    refine List.rel_map (fun p q hp => ?_) same
    subst q
    intro pre ls
    dsimp only [Function.comp]
    rw [scalarNet_perm l d hs List.perm_middle ls,scale_head]
    have aux := h (p :: pre) ls
    rw [List.cons_append,List.cons_append] at aux
    rw [aux,Option.map_map,scalarNet_perm l d hs (List.perm_middle (a := p) (l₁ := pre) (l₂ := ys)) ls]
    simp only [Function.comp_def,mul_assoc]

/-- **[G.38]** A common factor commutes with an optional finite sum. -/
private theorem sum_factor (z : ℂ) {xs ys : List (Option ℂ)}
    (h : List.Forall₂ (fun x y => x = y.map (z * ·)) xs ys) :
    xs.foldr addTerm (some 0) = (ys.foldr addTerm (some 0)).map (z * ·) := by
  induction h with
  | nil => simp
  | @cons x y xs ys h _ ih =>
    rw [List.foldr_cons,List.foldr_cons,h,ih]
    cases y <;> cases ys.foldr addTerm (some 0) <;> simp [addTerm,mul_add]

/-- **[G.38]** Flat optional sum form of the scalar evaluator. -/
theorem scalarSum_fold (l : ℝ) (d : ℂ) (hs : List (Fin n)) (vs ls : List (Piece n))
    (V L : List (List (Piece n))) :
    scalarSum l d hs vs ls V L =
    (V.sections.flatMap fun x => L.sections.map fun y =>
      scalarNet l d hs (vs ++ x) (ls ++ y)).foldr addTerm (some 0) := by
  have h := collect (V.sections.product L.sections)
    (fun z => scalarNet l d hs (vs ++ z.1) (ls ++ z.2)) id
  simpa only [scalarSum,List.map_id,Option.map_id,id_eq,List.product,List.map_flatMap,
    List.map_map,Function.comp_def] using h

/-- **[G.38]** Absorbing the product of vertex colours into the
individual alternatives is exact, including rejected contractions. -/
theorem scalarSum_paint (l : ℝ) (d : ℂ) (hs : List (Fin n)) (vs ls : List (Piece n))
    (B : List (ℂ × List (Piece n))) (L : List (List (Piece n))) :
    scalarSum l d hs vs ls (B.map fun b => b.2.map (paint b.1)) L =
      (scalarSum l d hs vs ls (B.map Prod.snd) L).map ((B.map Prod.fst).prod * ·) := by
  rw [scalarSum_fold,scalarSum_fold]
  apply sum_factor
  apply List.rel_flatMap (painted_sections l d hs B)
  intro x y h
  generalize L.sections = zs
  induction zs with
  | nil => exact .nil
  | cons z zs ih => exact .cons (h vs (ls ++ z)) ih

end DISFact.GE.GluonNet
