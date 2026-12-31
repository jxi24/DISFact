import DISFact.Graphs.GraphExpr

/-! # [G.38] Renaming shared Lorentz indices in the Dirac pipeline -/

namespace DISFact.Chain.Dummy

variable {V : Type} (p : Equiv.Perm ℕ)

/-- **[N.U1]** Rename only the dummy Lorentz indices. -/
def atom : Atom V → Atom V
  | .idx i => .idx (p i)
  | .vec v => .vec v
  | .lT => .lT

/-- **[N.U1]** Rename one flat term without changing its coefficient. -/
def term (t : FTerm V) : FTerm V := (t.1,t.2.map (atom p))

/-- **[N.U1]** Rename the word in a flat term. -/
private theorem snd (t : FTerm V) : (term p t).2 = t.2.map (atom p) := rfl

/-- **[N.U8]** The label list follows the permutation in word order. -/
private theorem labels (w : List (Atom V)) :
    (w.map (atom p)).filterMap Atom.label? = (w.filterMap Atom.label?).map p := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [List.filterMap_cons,atom,Atom.label?,ih]

/-- **[N.U8]** The first adjacent equal pair is unchanged. -/
private theorem inner : ∀ l : List ℕ, innermost (l.map p) = (innermost l).map p
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.map_cons,innermost,p.injective.eq_iff]
    split
    · rfl
    · exact inner (b :: l)

/-- **[N.U8]** Renaming preserves the order of pair elimination. -/
private theorem pick (w : List (Atom V)) :
    pickLabel (w.map (atom p)) = (pickLabel w).map p := by
  unfold pickLabel
  simp only [labels,inner,List.head?_map]
  cases innermost (w.filterMap Atom.label?) <;> rfl

/-- **[N.U7]** Equality tests commute with the permutation. -/
private theorem has (k : ℕ) (x : Atom V) : (atom p x).hasLabel (p k) = x.hasLabel k := by
  cases x <;> apply Bool.eq_iff_iff.mpr <;> simp [atom,Atom.hasLabel,p.injective.eq_iff]

/-- **[N.U11]** The transverse marker is fixed. -/
private theorem lt (x : Atom V) : (atom p x).isLT = x.isLT := by cases x <;> rfl

/-- **[G.38]** Helper for the index renaming (`splitLT_map`). -/
private theorem splitLT_map (w : List (Atom V)) :
    splitLT (w.map (atom p)) =
      (splitLT w).map fun ps => (ps.1.map (atom p), ps.2.map (atom p)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splitLT, lt, ih]
    split <;> simp [Option.map_map, Function.comp_def]

/-- **[G.38]** Helper for the index renaming (`splitLT2_map`). -/
private theorem splitLT2_map (w : List (Atom V)) :
    splitLT2 (w.map (atom p)) =
      (splitLT2 w).map fun x =>
        (x.1.map (atom p), x.2.1.map (atom p), x.2.2.map (atom p)) := by
  unfold splitLT2
  rw [splitLT_map]
  rcases splitLT w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some]
    rw [splitLT_map]
    rcases splitLT s with _ | ⟨M, R⟩ <;> rfl

/-- **[G.38]** Helper for the index renaming (`splitAux_map`). -/
private theorem splitAux_map (k : ℕ) (w : List (Atom V)) :
    splitAux (p k) (w.map (atom p)) =
      (splitAux k w).map fun ps => (ps.1.map (atom p), ps.2.map (atom p)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splitAux, has, ih]
    split <;> simp [Option.map_map, Function.comp_def]

/-- **[G.38]** Helper for the index renaming (`splitPair_map`). -/
private theorem splitPair_map (k : ℕ) (w : List (Atom V)) :
    splitPair (p k) (w.map (atom p)) =
      (splitPair k w).map fun x =>
        (x.1.map (atom p), x.2.1.map (atom p), x.2.2.map (atom p)) := by
  unfold splitPair
  rw [splitAux_map]
  rcases splitAux k w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some]
    rw [splitAux_map]
    rcases splitAux k s with _ | ⟨M, R⟩ <;> rfl

/-- **[G.38]** Helper for the index renaming (`cpairRev_map`). -/
private theorem cpairRev_map (d : ℂ) (R : List (Atom V)) :
    cpairRev d (R.map (atom p)) = (cpairRev d R).map (term p) := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    simp only [List.map_cons, cpairRev, ih, List.map_map, term, List.map_reverse,
      Function.comp_def, List.map_append, List.map_nil]

/-- **[G.38]** Helper for the index renaming (`cpair_map`). -/
private theorem cpair_map (d : ℂ) (M : List (Atom V)) :
    cpair d (M.map (atom p)) = (cpair d M).map (term p) := by
  rw [cpair, ← List.map_reverse, cpairRev_map, cpair]

/-- **[G.38]** Helper for the index renaming (`elimTerm_map`). -/
private theorem elimTerm_map (d : ℂ) (k : ℕ) (t : FTerm V) :
    elimTerm d (p k) (term p t) = (elimTerm d k t).map (term p) := by
  unfold elimTerm
  rw [snd, splitPair_map]
  rcases splitPair k t.2 with _ | ⟨L, M, R⟩
  · rfl
  · simp only [Option.map_some, cpair_map, List.map_map, Function.comp_def, term,
      List.map_append]

/-- **[G.38]** Elimination of Lorentz pairs commutes with renaming. -/
private theorem elimN_map (d : ℂ) : ∀ (n : ℕ) (t : FTerm V),
    elimN d n (term p t) = (elimN d n t).map (term p)
  | 0, t => rfl
  | n + 1, t => by
    simp only [elimN, snd, pick]
    rcases pickLabel t.2 with _ | k
    · rfl
    · simp only [Option.map_some, elimTerm_map, List.flatMap_map, List.map_flatMap, elimN_map d n]


/-- **[N.U11]** The transverse reduction allocates an unused index. -/
private theorem unused {k : ℕ} {w : List (Atom V)} (h : Atom.idx k ∈ w) :
    k ≠ freshLabel w := by
  have aux (l : List ℕ) (hk : k ∈ l) : k ≤ l.foldr max 0 := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rcases List.mem_cons.mp hk with rfl | hm
      · exact le_max_left _ _
      · exact le_trans (ih hm) (le_max_right _ _)
  have hb := aux (w.filterMap Atom.label?) (List.mem_filterMap.mpr ⟨_,h,rfl⟩)
  unfold freshLabel
  omega

/-- **[N.U11]** Adjust a permutation off the word to match the fresh
indices chosen independently by the two reductions. -/
private theorem extend (t : FTerm V) :
    ∃ q : Equiv.Perm ℕ, term q t = term p t ∧
      freshLabel (term q t).2 = q (freshLabel t.2) := by
  let q := p.trans (Equiv.swap (p (freshLabel t.2)) (freshLabel (term p t).2))
  have he : term q t = term p t := by
    unfold term
    refine congrArg (Prod.mk t.1) (List.map_congr_left ?_)
    intro x hx
    cases x with
    | vec => rfl
    | lT => rfl
    | idx i =>
      have hi : Atom.idx (p i) ∈ (term p t).2 := List.mem_map.mpr ⟨_,hx,rfl⟩
      exact congrArg Atom.idx (Equiv.swap_apply_of_ne_of_ne
        (p.injective.ne (unused hx)) (unused hi))
  exact ⟨q,he,by rw [he]; exact (Equiv.swap_apply_left ..).symm⟩

/-- **[N.U11]** A transverse pair has the same multiplicity after renaming. -/
private theorem count (w : List (Atom V)) : ltCount (w.map (atom p)) = ltCount w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ltCount,List.countP_cons,lt] at ih ⊢; rw [ih]

/-- **[N.U11]** Rename the two coefficient lists after CDR splitting. -/
private def parts (z : List (FTerm V) × List (FTerm V)) :=
  (z.1.map (term p),z.2.map (term p))

/-- **[N.U11]** The physical split commutes with a permutation matching
the fresh index. -/
private theorem cdr (n nb : V) (d : ℂ) (t : FTerm V)
    (h : freshLabel (term p t).2 = p (freshLabel t.2)) :
    cdrTerm n nb d (term p t) = (cdrTerm n nb d t).map (parts p) := by
  unfold cdrTerm
  rw [h]
  simp only [snd,count]
  split_ifs <;> try rfl
  rw [splitLT2_map]
  rcases splitLT2 t.2 with _ | ⟨L,M,R⟩
  · rfl
  · simp [parts,term,atom]

/-- **[N.E2]** The extra-dimensional split also commutes with a permutation
matching the fresh index. -/
private theorem eps (n nb a b : V) (d : ℂ) (t : FTerm V)
    (h : freshLabel (term p t).2 = p (freshLabel t.2)) :
    cdrTermEps n nb a b d (term p t) = (cdrTermEps n nb a b d t).map (parts p) := by
  unfold cdrTermEps
  rw [h]
  simp only [snd,count]
  split_ifs <;> try rfl
  rw [splitLT2_map]
  rcases splitLT2 t.2 with _ | ⟨L,M,R⟩
  · rfl
  · simp [parts,term,atom]

/-- **[N.U12]** A reduced list either fails the final check or is unchanged. -/
private def valid (ts : List (FTerm V)) := ts.all fun t => labelFree t.2

/-- **[N.U12]** Agreement on all observable results of the label check. -/
private def Agree (xs ys : List (FTerm V)) : Prop :=
  valid xs = valid ys ∧ (valid xs = true → xs = ys)

/-- **[N.U12]** Agreement is preserved by concatenation. -/
private theorem Agree.append {xs ys us vs : List (FTerm V)}
    (h : Agree xs ys) (g : Agree us vs) : Agree (xs ++ us) (ys ++ vs) := by
  have cat (a b : List (FTerm V)) : valid (a ++ b) = (valid a && valid b) := List.all_append
  refine ⟨by rw [cat,cat,h.1,g.1],fun hv => ?_⟩
  rw [cat,Bool.and_eq_true] at hv
  rw [h.2 hv.1,g.2 hv.2]

/-- **[N.U12]** A label-free word contains only fixed atoms. -/
private theorem free (w : List (Atom V)) :
    labelFree (w.map (atom p)) = labelFree w ∧
    (labelFree (w.map (atom p)) = true → w.map (atom p) = w) := by
  induction w with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons x w ih =>
    cases x <;> simp [atom,labelFree] at ih ⊢; exact ih


/-- **[N.U12]** Elimination produces the same checked list after renaming. -/
private theorem reduced (d : ℂ) (ts : List (FTerm V)) :
    Agree ((ts.map (term p)).flatMap fun t => elimN d t.2.length t)
      (ts.flatMap fun t => elimN d t.2.length t) := by
  simp only [List.flatMap_map,snd,List.length_map,elimN_map,← List.map_flatMap]
  generalize ts.flatMap _ = xs
  induction xs with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons t xs ih =>
    have one : Agree [term p t] [t] := by
      simpa [Agree,valid,term,Prod.ext_iff] using free p t.2
    exact one.append ih

/-- **[N.U12]** The two lists collected across all input terms. -/
private abbrev Parts (V : Type) := List (FTerm V) × List (FTerm V)

/-- **[N.U12]** Concatenate and eliminate one coefficient of the split. -/
private def run (d : ℂ) (f : Parts V → List (FTerm V)) (zs : List (Parts V)) :=
  (zs.map f).flatten.flatMap fun t => elimN d t.2.length t

/-- **[N.U12]** Combine independently chosen fresh permutations term by term. -/
private theorem gather (d : ℂ) (C : FTerm V → Option (Parts V))
    (hc : ∀ (q : Equiv.Perm ℕ) (t : FTerm V), freshLabel (term q t).2 = q (freshLabel t.2) →
      C (term q t) = (C t).map (parts q)) (ts : List (FTerm V)) :
    Option.Rel (fun xs ys => Agree (run d Prod.fst xs) (run d Prod.fst ys) ∧
      Agree (run d Prod.snd xs) (run d Prod.snd ys)) ((ts.map (term p)).mapM C) (ts.mapM C) := by
  induction ts with
  | nil =>
    apply Option.rel_some_some.mpr
    exact ⟨⟨rfl,fun _ => rfl⟩,⟨rfl,fun _ => rfl⟩⟩
  | cons t ts ih =>
    obtain ⟨q,eq,hq⟩ := extend p t
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,← eq,hc q t hq]
    cases C t with
    | none => constructor
    | some z =>
      generalize (ts.map (term p)).mapM C = a at ih ⊢
      generalize ts.mapM C = b at ih ⊢
      cases ih with
      | none => constructor
      | some h =>
        apply Option.rel_some_some.mpr
        simp only [run,List.map_cons,List.flatten_cons,List.flatMap_append,parts]
        exact ⟨(reduced q d z.1).append h.1,(reduced q d z.2).append h.2⟩

/-- **[N.U12]** Final validation of the pair of coefficient lists. -/
private def finish (d : ℂ) (zs : Option (List (Parts V))) : Option (Parts V) :=
  match zs with
  | none => none
  | some z =>
    let x := run d Prod.fst z
    let y := run d Prod.snd z
    if valid (x ++ y) then some (x,y) else none

/-- **[N.U12]** Passing both checks forces literal equality of both outputs. -/
private theorem finish_eq (d : ℂ) {xs ys : Option (List (Parts V))}
    (h : Option.Rel (fun a b => Agree (run d Prod.fst a) (run d Prod.fst b) ∧
      Agree (run d Prod.snd a) (run d Prod.snd b)) xs ys) :
    finish d xs = finish d ys := by
  cases h with
  | none => rfl
  | some ha =>
    dsimp only [finish]
    rw [← (ha.1.append ha.2).1]
    split
    · rename_i hv
      unfold valid at hv
      rw [List.all_append,Bool.and_eq_true] at hv
      rw [ha.1.2 hv.1,ha.2.2 hv.2]
    · rfl

/-- **[N.U12]** Renaming dummy indices preserves the physical CDR pipeline
including failure on unsupported words. -/
theorem uncross (n nb : V) (d : ℂ) (ts : List (FTerm V)) :
    uncrossSplit n nb d (ts.map (term p)) = uncrossSplit n nb d ts :=
  finish_eq d (gather p d (cdrTerm n nb d) (fun q => cdr q n nb d) ts)

/-- **[N.E2]** Renaming dummy indices preserves extra-dimensional CDR. -/
theorem uncrossEps (n nb a b : V) (d : ℂ) (ts : List (FTerm V)) :
    uncrossSplitEps n nb a b d (ts.map (term p)) = uncrossSplitEps n nb a b d ts :=
  finish_eq d (gather p d (cdrTermEps n nb a b d) (fun q => eps q n nb a b d) ts)

end DISFact.Chain.Dummy

namespace DISFact.GE

open Chain.Dummy

variable {nf : ℕ} {Γ : CutGraph nf} (p : Equiv.Perm ℕ)

/-- **[GE.E24h]** The complete Dirac evaluator, including removal of zero
terms, is independent of dummy index names. -/
theorem flatMatD_rename (H : HardSplit Γ) (d : ℂ)
    (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    flatMatD H d (ts.map (term p)) = flatMatD H d ts := by
  unfold flatMatD
  simp only [List.filter_map,uncrossEps,uncross]
  rfl

/-- **[GE.E20]** The product of flat lines respects dummy renaming. -/
theorem fmul_rename {V : Type} (ts us : List (Chain.FTerm V)) :
    fmul (ts.map (term p)) (us.map (term p)) = (fmul ts us).map (term p) := by
  simp only [fmul,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,term,
    List.map_append]

/-- **[GE.E20]** Multiplication by a scalar respects dummy renaming. -/
theorem fsmul_rename {V : Type} (c : ℂ) (ts : List (Chain.FTerm V)) :
    fsmul c (ts.map (term p)) = (fsmul c ts).map (term p) := by
  simp only [fsmul,List.map_map,Function.comp_def,term]

/-- **[GE.E20]** The product along a chain transports in its original order. -/
theorem fold_rename {V : Type} (xs : List (List (Chain.FTerm V))) :
    (xs.map (List.map (term p))).foldr fmul fone =
      (xs.foldr fmul fone).map (term p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldr_cons,ih,fmul_rename,List.foldr_cons]

/-- **[GE.E22]** A bare propagator has no dummy index of its own. -/
theorem quarkLineD_fixed (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (η : ℝ) (i : Fin Γ.g.nH) :
    (quarkLineD (Term.base k R) H η i).map (term p) = quarkLineD (Term.base k R) H η i := by
  have mat (j : Fin Γ.g.nH) : matLine ((Term.base k R).ins j) = fone := by
    change matLine 1 = _
    simp [matLine]
  unfold quarkLineD
  simp only [mat,Term.base_res,← fmul_rename]
  split_ifs <;> rfl

end DISFact.GE
