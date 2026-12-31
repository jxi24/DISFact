import DISFact.Graphs.GluonPdfDummy
import DISFact.Graphs.GluonPdfNet
import DISFact.Graphs.RelabelValue

/-! # [G.38] Reordering Lorentz components and their scalar endpoints -/

namespace DISFact.GE.GluonNet

/-- **[G.38]** One weighted Dirac word. -/
private abbrev WordTerm := Chain.FTerm (Fin 4 → ℂ)

/-- **[G.38]** Contribution of one ordered pair of words to a scalar path. -/
private noncomputable def dotTerm (l : ℝ) (x y : WordTerm) : Option ℂ :=
  let s : Option ℂ := match x.2, y.2 with
    | [.vec p], [.vec q] => some (DiracModel4.g p q)
    | [.lT], [.lT] => some (l : ℂ)
    | [.lT], [.vec _] | [.vec _], [.lT] => some 0
    | _, _ => none
  s.map fun r => x.1 * y.1 * r

/-- **[G.38]** Symmetry includes malformed words on either side. -/
private theorem dotTerm_symm (l : ℝ) (x y : WordTerm) : dotTerm l x y = dotTerm l y x := by
  have symm (a b : Fin 4 → ℂ) : DiracModel4.g a b = DiracModel4.g b a := by
    simp [DiracModel4.g, mul_comm]
  unfold dotTerm
  rw [mul_comm x.1 y.1]
  split <;> simp <;> split <;> grind

/-- **[G.38]** Addition with failure propagated on both sides. -/
private noncomputable def plus (x y : Option ℂ) : Option ℂ := do
  let a ← x
  let b ← y
  return a + b

/-- **[G.38]** Sum a list of partial contributions. -/
private noncomputable def total {α : Type} (f : α → Option ℂ) (xs : List α) : Option ℂ :=
  xs.foldr (fun x s => plus (f x) s) (some 0)

/-- **[G.38]** A sum of pairwise additions separates, including failure. -/
private theorem total_plus {α : Type} (f g : α → Option ℂ) (xs : List α) :
    total (fun x => plus (f x) (g x)) xs = plus (total f xs) (total g xs) := by
  induction xs with
  | nil => simp [total, plus]
  | cons x xs ih =>
    change plus (plus (f x) (g x)) (total _ xs) =
      plus (plus (f x) (total f xs)) (plus (g x) (total g xs))
    rw [ih]
    cases f x <;> cases g x <;> cases total f xs <;> cases total g xs <;>
      simp [plus, add_left_comm, add_comm]

/-- **[G.38]** Exchange two finite word sums. -/
private theorem total_swap (l : ℝ) (u v : GluonNetLine) :
    total (fun x => total (dotTerm l x) v) u = total (fun y => total (dotTerm l y) u) v := by
  induction u with
  | nil =>
    change some 0 = total (fun _ => some 0) v
    induction v with
    | nil => rfl
    | cons x v ih => change _ = plus (some 0) (total (fun _ => some 0) v); rw [← ih]; simp [plus]
  | cons x u ih =>
    change plus (total (dotTerm l x) v) (total (fun a => total (dotTerm l a) v) u) =
      total (fun y => plus (dotTerm l y x) (total (dotTerm l y) u)) v
    rw [ih, total_plus]
    exact congrArg (fun f => plus (total f v) _) (funext (dotTerm_symm l x))

/-- **[G.38]** The inner scalar loop at arbitrary accumulator. -/
private noncomputable def row (l : ℝ) (x : WordTerm) (v : GluonNetLine) (z : ℂ) : Option ℂ :=
  forIn v z fun (b,y) r => do
    let s : ℂ ← match x.2, y with
      | [.vec p], [.vec q] => some (DiracModel4.g p q)
      | [.lT], [.lT] => some (l : ℂ)
      | [.lT], [.vec _] | [.vec _], [.lT] => some 0
      | _, _ => none
    return .yield (r + x.1 * b * s)

/-- **[G.38]** Add the contribution of the first word to the accumulator. -/
private theorem row_cons (l : ℝ) (x y : WordTerm) (v : GluonNetLine) (z : ℂ) :
    row l x (y :: v) z = (dotTerm l x y).bind fun s => row l x v (z + s) := by
  obtain ⟨b,y⟩ := y
  simp only [row, List.forIn_cons, dotTerm]
  split <;> rfl

/-- **[G.38]** The outer scalar loop. -/
private noncomputable def rows (l : ℝ) (u v : GluonNetLine) (z : ℂ) : Option ℂ :=
  forIn u z fun x r => (row l x v r).bind fun a => some (.yield a)

/-- **[G.38]** The accumulator implementation agrees with the two loops. -/
private theorem scalar_rows (l : ℝ) (u v : GluonNetLine) :
    scalar? l u v = rows l u v 0 := by
  unfold scalar? rows
  simp only [bind_pure]
  congr 1

/-- **[G.38]** Splitting a scalar sum at the head word commutes with adding
the initial accumulator, including the two possible sources of failure. -/
private theorem total_step (z : ℂ) (x y : Option ℂ) :
    (x.bind fun a => plus (some (z + a)) y) = plus (some z) (plus x y) := by
  cases x <;> cases y <;> simp [plus, add_assoc]

/-- **[G.38]** Scalar products against one word sum over the opposite end. -/
private theorem row_total (l : ℝ) (x : WordTerm) (v : GluonNetLine) (z : ℂ) :
    row l x v z = plus (some z) (total (dotTerm l x) v) := by
  induction v generalizing z with
  | nil => simp [row, total, plus]
  | cons y v ih =>
    rw [row_cons]
    simp only [ih]
    exact total_step _ _ _

/-- **[G.38]** Both loops accumulate the finite double sum of the contributions. -/
private theorem rows_total (l : ℝ) (u v : GluonNetLine) (z : ℂ) :
    rows l u v z = plus (some z) (total (fun x => total (dotTerm l x) v) u) := by
  induction u generalizing z with
  | nil => simp [rows, total, plus]
  | cons x u ih =>
    have step : rows l (x :: u) v z = (row l x v z).bind (rows l u v) := by
      simp only [rows, List.forIn_cons]
      cases row l x v z <;> rfl
    rw [step, row_total]
    change _ = plus (some z) (plus (total (dotTerm l x) v)
      (total (fun y => total (dotTerm l y) v) u))
    rw [← total_step]
    cases total (dotTerm l x) v with
    | none => rfl
    | some a => exact ih (z + a)

/-- **[G.38]** Reversing a scalar path preserves the actual optional result
of the nested loops, even with regulated or unsupported words. -/
theorem scalar_symm (l : ℝ) (u v : GluonNetLine) : scalar? l u v = scalar? l v u := by
  rw [scalar_rows, scalar_rows, rows_total, rows_total, total_swap l u v]

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Scalar contribution of a component. Slot replacements
leave the coefficient alone. A cycle contributes the continued dimension. -/
noncomputable def weight (l : ℝ) (d : ℂ) : List End → Option ℂ
  | [] => some d
  | [.vec u,.vec v] => scalar? l u v
  | [_,_] => some 1
  | _ => none

/-- **[G.38]** Components do not depend on the enumeration of their ends. -/
theorem weight_perm (l : ℝ) (d : ℂ) {xs ys : List End} (p : xs.Perm ys) :
    weight l d xs = weight l d ys := by
  have len := p.length_eq
  match xs with
  | [] => rw [← List.Perm.eq_nil p.symm]
  | [a] =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len.symm
    cases a <;> cases b <;> rfl
  | [a,b] =>
    rcases List.perm_pair.mp p.symm with rfl|rfl
    · rfl
    · cases a <;> cases b <;> first | rfl | exact scalar_symm _ _ _
  | x :: y :: _ :: _ =>
    match ys with
    | [] | [_] | [_,_] => simp at len
    | a :: b :: _ :: _ => cases x <;> cases y <;> cases a <;> cases b <;> rfl

/-- **[G.38]** Multiply optional coefficients and propagate undefined contractions. -/
private noncomputable def times (x y : Option ℂ) : Option ℂ := do
  let a ← x
  let b ← y
  return a * b

/-- **[G.38]** Project one step of the network algorithm onto its coefficient. -/
private theorem consume_weight (l : ℝ) (d : ℂ) (r : Fin Γ.g.nH) (out : GluonNetResult Γ)
    (es : List (Fin Γ.g.nH × End)) :
    (consume? l d r out es).map GluonNetResult.coeff =
      times (some out.coeff) (weight l d (es.map Prod.snd)) := by
  match es with
  | [] => rfl
  | [(_,a)] => cases a <;> rfl
  | (_,a) :: (_,b) :: _ :: _ => cases a <;> cases b <;> rfl
  | [(_,a),(_,b)] =>
    cases a <;> cases b <;> simp [consume?, weight, times]

/-- **[G.38]** Scalar accumulation in a list of components. -/
private noncomputable def product (xs : List (Option ℂ)) : Option ℂ :=
  xs.foldr times (some 1)

/-- **[G.38]** The component accumulator is insensitive to traversal order. -/
private theorem product_perm {xs ys : List (Option ℂ)} (p : xs.Perm ys) :
    product xs = product ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (times a) ih
  | swap a b xs =>
    change times b (times a (product xs)) = times a (times b (product xs))
    cases a <;> cases b <;> cases product xs <;> simp [times, mul_left_comm]
  | trans _ _ h k => exact h.trans k

/-- **[G.38]** Scalar part of all the components, retaining every failure. -/
private theorem fold_weight (l : ℝ) (d : ℂ) (out : GluonNetResult Γ)
    (es : Fin Γ.g.nH → List (Fin Γ.g.nH × End)) (rs : List (Fin Γ.g.nH)) :
    (rs.foldlM (fun acc r => consume? l d r acc (es r)) out).map GluonNetResult.coeff =
      times (some out.coeff) (product (rs.map fun r => weight l d ((es r).map Prod.snd))) := by
  induction rs generalizing out with
  | nil => simp [product, times]
  | cons r rs ih =>
    let z := product (rs.map fun i => weight l d ((es i).map Prod.snd))
    have step := consume_weight l d r out (es r)
    rw [List.foldlM_cons]
    change _ = times _ (times (weight l d ((es r).map Prod.snd)) z)
    have assoc (a b c : Option ℂ) : times a (times b c) = times (times a b) c := by
      cases a <;> cases b <;> cases c <;> simp [times, mul_assoc]
    rw [assoc, ← step]
    cases consume? l d r out (es r) with
    | none => rfl
    | some next => exact ih next

variable {n : ℕ}

/-- **[G.38]** The algorithm visits a component once. -/
private theorem distinct_reps (xs : List (Fin n)) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp [List.mem_eraseDups], distinct_reps _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **[G.38]** Match the representative lists even if merging in another
order chose different names for every component. -/
private theorem reps_perm (f g : Fin n → Fin n) (e : Equiv.Perm (Fin n))
    (hf : ∀ i, f (f i) = f i)
    (eq : ∀ i j, g (e i) = g (e j) ↔ f i = f j)
    (xs ys : List (Fin n)) (p : ys.Perm (xs.map e)) :
    (ys.map g).eraseDups.Perm ((xs.map f).eraseDups.map fun i => g (e i)) := by
  have fix (i) (hi : i ∈ (xs.map f).eraseDups) : f i = i := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
    exact hf j
  apply (List.perm_ext_iff_of_nodup (distinct_reps _)
    ((distinct_reps _).map_on ?_)).mpr
  · intro r
    rw [List.mem_eraseDups, (p.map g).mem_iff]
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact List.mem_map.mpr ⟨f j,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩),
        (eq _ _).mpr (hf j)⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
      exact List.mem_map.mpr ⟨e j,List.mem_map.mpr ⟨j,hj,rfl⟩,(eq _ _).mpr (hf j).symm⟩
  · intro i hi j hj h
    exact (fix i hi).symm.trans (((eq i j).mp h).trans (fix j hj))

/-- **[G.38]** All ends of a component travel together, even when both
the component representative and the endpoint enumeration change. -/
private theorem ends_perm (f g : Fin n → Fin n) (e : Equiv.Perm (Fin n))
    (eq : ∀ i j, g (e i) = g (e j) ↔ f i = f j)
    (xs ys : List (Fin n × End)) (p : ys.Perm (xs.map fun x => (e x.1,x.2))) (i : Fin n) :
    ((ys.filter fun y => g y.1 == g (e i)).map Prod.snd).Perm
      ((xs.filter fun x => f x.1 == f i).map Prod.snd) := by
  refine ((p.filter _).map _).trans ?_
  rw [List.filter_map, List.map_map]
  have pred : (fun y : Fin n × End => g y.1 == g (e i)) ∘
      (fun x : Fin n × End => (e x.1,x.2)) = fun x => f x.1 == f i := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [eq])
  rw [pred]
  exact List.Perm.refl _

/-- **[G.38]** Transport the two kinds of ports together with their local scalar. -/
def Piece.rename (e : Equiv.Perm (Fin n)) (p : Piece n) : Piece n :=
  ⟨p.coeff, p.ties.map fun x => (e x.1,e x.2), p.ends.map fun x => (e x.1,x.2)⟩

/-- **[G.38]** Relabelling preserves incidence with multiplicity. -/
private theorem ports_rename (e : Equiv.Perm (Fin n)) (p : Piece n) :
    ports (p.rename e) = (ports p).map e := by
  simp only [ports, Piece.rename, List.map_append, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil]

/-- **[G.38]** Record both directions of each metric. -/
def links (ps : List (Piece n)) : List (Fin n × Fin n) :=
  (ps.flatMap Piece.ties).flatMap fun x => [x,x.swap]

/-- **[G.38]** Local data preserved by a relabelling. Metric orientations,
piece order and endpoint order may change independently. -/
structure Wiring (e : Equiv.Perm (Fin n)) (ps qs : List (Piece n)) : Prop where
  /-- **[G.38]** The two sides carry the same local weight. -/
  coeff : (qs.map Piece.coeff).prod = (ps.map Piece.coeff).prod
  /-- **[G.38]** Port usage includes multiplicities. -/
  usage : (qs.flatMap ports).Perm ((ps.flatMap ports).map e)
  /-- **[G.38]** Metric orientations are immaterial. -/
  ties : (links qs).Perm ((links ps).map fun x => (e x.1,e x.2))
  /-- **[G.38]** Each endpoint keeps its vector or slot marker. -/
  ends : (qs.flatMap Piece.ends).Perm ((ps.flatMap Piece.ends).map fun x => (e x.1,x.2))

/-- **[G.38]** Reordering renamed pieces preserves all local data. -/
theorem Wiring.of_perm (e : Equiv.Perm (Fin n)) {ps qs : List (Piece n)}
    (p : qs.Perm (ps.map (Piece.rename e))) : Wiring e ps qs := by
  constructor
  · rw [(p.map Piece.coeff).prod_eq, List.map_map]; rfl
  · refine (p.flatMap_right ports).trans ?_
    simp only [List.flatMap_map, List.map_flatMap, ports_rename]
    exact List.Perm.refl _
  · have h : (qs.flatMap Piece.ties).Perm
        ((ps.flatMap Piece.ties).map fun x => (e x.1,e x.2)) := by
      refine (p.flatMap_right Piece.ties).trans ?_
      rw [List.flatMap_map, List.map_flatMap]
      exact List.Perm.refl _
    unfold links
    refine (h.flatMap_right _).trans ?_
    rw [List.flatMap_map, List.map_flatMap]
    exact List.Perm.refl _
  · refine (p.flatMap_right Piece.ends).trans ?_
    rw [List.flatMap_map, List.map_flatMap]
    exact List.Perm.refl _

/-- **[G.38]** Join independently transported vertex and line pieces. -/
theorem Wiring.append {e : Equiv.Perm (Fin n)} {vs ls vs' ls' : List (Piece n)}
    (v : Wiring e vs vs') (p : Wiring e ls ls') : Wiring e (vs ++ ls) (vs' ++ ls') := by
  constructor
  · simp only [List.map_append, List.prod_append, v.coeff, p.coeff]
  · simpa only [List.flatMap_append, List.map_append] using v.usage.append p.usage
  · simpa only [links, List.flatMap_append, List.map_append] using v.ties.append p.ties
  · simpa only [List.flatMap_append, List.map_append] using v.ends.append p.ends

/-- **[G.38]** Either orientation of a metric joins its two ports. -/
private theorem link_eq (ps : List (Piece n)) (x : Fin n × Fin n) (hx : x ∈ links ps) :
    components (ps.flatMap Piece.ties) x.1 = components (ps.flatMap Piece.ties) x.2 := by
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl
  · exact components_tie _ hy
  · exact (components_tie _ hy).symm

/-- **[G.38]** The same component partition, allowing for reversed links. -/
theorem Wiring.partition {e : Equiv.Perm (Fin n)} {ps qs : List (Piece n)}
    (p : Wiring e ps qs) (i j : Fin n) :
    components (qs.flatMap Piece.ties) (e i) = components (qs.flatMap Piece.ties) (e j) ↔
    components (ps.flatMap Piece.ties) i = components (ps.flatMap Piece.ties) j := by
  refine components_relabel _ _ e ?_ ?_ i j
  · intro x hx
    exact link_eq qs (e x.1,e x.2) (p.ties.mem_iff.mpr (List.mem_map.mpr
      ⟨x,List.mem_flatMap.mpr ⟨x,hx,by simp⟩,rfl⟩))
  · intro x hx
    have h : x ∈ links qs := List.mem_flatMap.mpr ⟨x,hx,by simp⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (p.ties.mem_iff.mp h)
    simpa only [Equiv.symm_apply_apply] using link_eq ps y hy

/-- **[G.38]** Vertex or line coverage is independent of both enumeration orders. -/
theorem covers_rename (e : Equiv.Perm (Fin n)) {xs ys : List (Fin n)}
    {ps qs : List (Piece n)} (h : ys.Perm (xs.map e)) (p : Wiring e ps qs) :
    covers ys qs = covers xs ps := by
  have hp := p.usage
  unfold covers
  simp only [hp.length_eq, h.length_eq, List.length_map, h.all_eq, List.all_map,
    Function.comp_def, hp.count_eq, List.count_map_of_injective _ _ e.injective]

/-- **[G.38]** Component merging fixes each final representative. -/
private theorem fixed_rep (ts : List (Fin n × Fin n)) (i : Fin n) :
    components ts (components ts i) = components ts i :=
  components_factor ts (components ts) (fun _ hx => components_tie ts hx) i

/-- **[G.38]** The scalar projection of a resolved network, including both
incidence checks. -/
noncomputable def evaluation (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (vs ls : List (Piece n)) : Option ℂ := do
  guard (hs.eraseDups.length == hs.length && covers hs vs && covers hs ls)
  let ps := vs ++ ls
  let f := components (ps.flatMap Piece.ties)
  let es := ps.flatMap Piece.ends
  times (some (ps.map Piece.coeff).prod) (product ((hs.map f).eraseDups.map fun r =>
    weight l d ((es.filter fun x => f x.1 == r).map Prod.snd)))

/-- **[G.38]** The scalar projection of the program includes all cycles,
scalar paths, and failure checks, including for components with quark slots. -/
theorem contract_evaluation (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (vs ls : List (Piece Γ.g.nH)) :
    (contract? H d hs vs ls).map GluonNetResult.coeff = evaluation H.lsq d hs vs ls := by
  simp only [contract?, evaluation, guard]
  split
  · simp only [pure_bind]
    exact fold_weight _ _ _ (fun r => (vs ++ ls).flatMap Piece.ends |>.filter
      fun x => components ((vs ++ ls).flatMap Piece.ties) x.1 == r) _
  · rfl

/-- **[G.38]** The scalar result survives simultaneous changes of the
port numbering and of both enumerations. -/
theorem evaluation_relabel (l : ℝ) (d : ℂ) (e : Equiv.Perm (Fin n))
    {xs ys : List (Fin n)} {vs ls vs' ls' : List (Piece n)}
    (h : ys.Perm (xs.map e)) (v : Wiring e vs vs')
    (p : Wiring e ls ls') :
    evaluation l d ys vs' ls' = evaluation l d xs vs ls := by
  let ps := vs ++ ls
  let qs := vs' ++ ls'
  have perm := v.append p
  let f := components (ps.flatMap Piece.ties)
  let g := components (qs.flatMap Piece.ties)
  have eq := perm.partition
  have ends := perm.ends
  have coeff := perm.coeff
  have dedup : ys.eraseDups.length = xs.eraseDups.length := by
    have z := (reps_perm id id e (fun _ => rfl) (fun _ _ => e.injective.eq_iff) xs ys h).length_eq
    simpa using z
  have len : ys.length = xs.length := h.length_eq.trans (List.length_map ..)
  unfold evaluation
  rw [dedup, len, covers_rename e h v, covers_rename e h p]
  simp only [guard]
  split
  · simp only [pure_bind]
    refine congrArg₂ times (congrArg some coeff) (product_perm ?_)
    refine ((reps_perm f g e (fixed_rep _) eq xs ys h).map _).trans ?_
    rw [List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun i hi => ?_)
    apply weight_perm
    refine (ends_perm f g e eq _ _ ends i).trans ?_
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
    dsimp only [f]
    rw [fixed_rep]
  · rfl

/-- **[G.38]** Read a slot before choosing a numerical label. A slot
paired with a slot is represented by the marker `.slot`. -/
private def source (i : Fin n) : List (Fin n × End) → Option End
  | [(h,.slot),(k,.slot)] => if i = h ∨ i = k then some .slot else none
  | [(h,.slot),(_,.vec u)] | [(_,.vec u),(h,.slot)] =>
    if i = h then some (.vec u) else none
  | _ => none

/-- **[G.38]** Labelling a shared metric index uses the representative
of the component. External vectors are untouched. -/
noncomputable def assignSlot (r : Fin n) (old : Option GluonNetLine) :
    Option End → Option GluonNetLine
  | none => old
  | some .slot => some [(1, [.idx r.val])]
  | some (.vec u) => some u

/-- **[G.38]** The algorithm only writes the slots present in this component. -/
private theorem consume_slot (l : ℝ) (d : ℂ) (r i : Fin Γ.g.nH)
    (es : List (Fin Γ.g.nH × End)) (out next : GluonNetResult Γ)
    (ok : consume? l d r out es = some next) :
    next.slot i = assignSlot r (out.slot i) (source i es) := by
  match es with
  | [] => simp [consume?] at ok; subst next; rfl
  | [(_,a)] => cases a <;> cases ok
  | (_,a) :: (_,b) :: _ :: _ => cases a <;> cases b <;> cases ok
  | [(h,a),(k,b)] =>
    cases a <;> cases b
    · rename_i u v
      cases he : scalar? l u v <;> simp [consume?, he] at ok
      subst next
      rfl
    · simp [consume?] at ok
      subst next
      by_cases ki : i = k <;> simp [source, assignSlot, ki]
    · simp [consume?] at ok
      subst next
      by_cases hi : i = h <;> simp [source, assignSlot, hi]
    · simp [consume?] at ok
      subst next
      by_cases hi : i = h <;> by_cases ki : i = k <;>
        simp [source, assignSlot, Function.update_apply, hi, ki]

/-- **[G.38]** An unrelated component cannot write a slot. -/
private theorem source_other (f : Fin n → Fin n) (es : List (Fin n × End))
    (r i : Fin n) (hne : f i ≠ r) :
    source i (es.filter fun x => f x.1 == r) = none := by
  have no : ∀ x ∈ (es.filter fun x => f x.1 == r), i ≠ x.1 := by
    intro x hx he
    exact hne (he ▸ (beq_iff_eq.mp (List.mem_filter.mp hx).2))
  generalize es.filter (fun x => f x.1 == r) = ys at *
  match ys with
  | [] => rfl
  | [(_,a)] => cases a <;> rfl
  | (_,a) :: (_,b) :: _ :: _ => cases a <;> cases b <;> rfl
  | [(h,a),(k,b)] =>
    have hi := no (h,a) (by simp)
    have ki := no (k,b) (by simp)
    cases a <;> cases b <;> simp_all [source]

/-- **[G.38]** Reading one output slot needs only its own component. -/
private theorem fold_slot (l : ℝ) (d : ℂ) (f : Fin Γ.g.nH → Fin Γ.g.nH)
    (es : List (Fin Γ.g.nH × End)) (i : Fin Γ.g.nH) (rs : List (Fin Γ.g.nH))
    (out next : GluonNetResult Γ)
    (ok : rs.foldlM (fun acc r => consume? l d r acc (es.filter fun x => f x.1 == r))
      out = some next) :
    next.slot i = if f i ∈ rs then
      assignSlot (f i) (out.slot i) (source i (es.filter fun x => f x.1 == f i))
      else out.slot i := by
  induction rs generalizing out with
  | nil =>
    change some out = some next at ok
    cases ok; simp
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    cases hs : consume? l d r out (es.filter fun x => f x.1 == r) with
    | none => rw [hs] at ok; cases ok
    | some mid =>
      rw [hs] at ok
      rw [ih mid ok, consume_slot _ _ _ _ _ _ _ hs]
      by_cases he : f i = r
      · subst r
        cases source i (es.filter fun x => f x.1 == f i) with
        | none => simp [assignSlot]
        | some a => cases a <;> simp [assignSlot]
      · rw [source_other _ _ _ _ he]
        simp [assignSlot, he]

/-- **[G.38]** The opposite end of a slot does not depend on which end
appears first. -/
private theorem source_perm (i : Fin n) {xs ys : List (Fin n × End)} (p : xs.Perm ys) :
    source i xs = source i ys := by
  have len := p.length_eq
  match xs with
  | [] => rw [← List.Perm.eq_nil p.symm]
  | [a] => rw [List.perm_singleton.mp p.symm]
  | [(h,a),(k,b)] =>
    rcases List.perm_pair.mp p.symm with rfl|rfl
    · rfl
    · cases a <;> cases b <;> simp [source, or_comm]
  | (_,a) :: (_,b) :: _ :: _ =>
    match ys with
    | [] | [_] | [_,_] => simp at len
    | (_,x) :: (_,y) :: _ :: _ =>
      cases a <;> cases b <;> cases x <;> cases y <;> rfl

/-- **[G.38]** Relabelling both endpoints does not change the slot source. -/
private theorem source_map (e : Equiv.Perm (Fin n)) (i : Fin n) (xs : List (Fin n × End)) :
    source (e i) (xs.map fun x => (e x.1,x.2)) = source i xs := by
  match xs with
  | [] => rfl
  | [(_,a)] => cases a <;> rfl
  | [(_,a),(_,b)] => cases a <;> cases b <;> simp [source]
  | (_,a) :: (_,b) :: _ :: _ => cases a <;> cases b <;> rfl

/-- **[G.38]** Recover a replacement from the resolved network before
choosing the integer name of a shared Dirac index. -/
private def replacement (hs : List (Fin n)) (ps : List (Piece n)) (i : Fin n) : Option End :=
  let f := components (ps.flatMap Piece.ties)
  if f i ∈ hs.map f then source i ((ps.flatMap Piece.ends).filter fun x => f x.1 == f i)
  else none

/-- **[G.38]** The slot written by the program agrees with its component. -/
private theorem contract_slot (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (vs ls : List (Piece Γ.g.nH)) (net : GluonNetResult Γ)
    (ok : contract? H d hs vs ls = some net) (i : Fin Γ.g.nH) :
    net.slot i = assignSlot (components ((vs ++ ls).flatMap Piece.ties) i) none
      (replacement hs (vs ++ ls) i) := by
  simp only [contract?, guard] at ok
  split at ok
  · simp only [pure_bind] at ok
    rw [fold_slot H.lsq d (components ((vs ++ ls).flatMap Piece.ties))
      ((vs ++ ls).flatMap Piece.ends) i _ _ net ok]
    simp only [List.mem_eraseDups, replacement]
    split <;> rfl
  · cases ok

/-- **[G.38]** Transport the slot source, with the numerical name of a
shared dummy index supplied separately by the new component map. -/
private theorem replacement_relabel (e : Equiv.Perm (Fin n)) {xs ys : List (Fin n)}
    {ps qs : List (Piece n)} (h : ys.Perm (xs.map e)) (p : Wiring e ps qs)
    (i : Fin n) : replacement ys qs (e i) = replacement xs ps i := by
  let f := components (ps.flatMap Piece.ties)
  let g := components (qs.flatMap Piece.ties)
  have eq (a b : Fin n) : g (e a) = g (e b) ↔ f a = f b := p.partition a b
  have ends := p.ends
  have mem : g (e i) ∈ ys.map g ↔ f i ∈ xs.map f := by
    rw [(h.map g).mem_iff, List.map_map]
    simp only [List.mem_map, Function.comp_apply, eq]
  unfold replacement
  refine if_congr mem ?_ rfl
  rw [source_perm (e i) (ends.filter _), List.filter_map]
  have pred : (fun y : Fin n × End => g y.1 == g (e i)) ∘
      (fun x : Fin n × End => (e x.1,x.2)) = fun x => f x.1 == f i := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [eq])
  rw [pred, source_map]

/-- **[G.38]** A resolution transports its coefficient and all its Dirac
slots. Two slots share a dummy index after transport exactly when they
shared it before. The index itself may have a different integer name. -/
def Transport {Δ : CutGraph nf} (e : Fin Γ.g.nH ≃ Fin Δ.g.nH)
    (a : GluonNetResult Γ) (b : GluonNetResult Δ) : Prop :=
  a.coeff = b.coeff ∧ ∃ (f : Fin Γ.g.nH → Fin Γ.g.nH) (g : Fin Δ.g.nH → Fin Δ.g.nH),
    (∀ i j, g (e i) = g (e j) ↔ f i = f j) ∧
    ∀ i, ∃ s, a.slot i = assignSlot (f i) none s ∧ b.slot (e i) = assignSlot (g (e i)) none s

/-- **[G.38]** Full contraction of one resolution under arbitrary vertex
and half-edge permutations, including rejected inputs. -/
theorem contract_relabel (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (H : HardSplit Γ) (H' : HardSplit (Γ.relabel v e)) (hl : H'.lsq = H.lsq) (d : ℂ)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls') :
    Option.Rel (Transport (Γ := Γ) (Δ := Γ.relabel v e) e)
      (contract? H d xs vs ls) (contract? H' d ys vs' ls') := by
  have coeff := contract_evaluation H' d ys vs' ls'
  rw [hl] at coeff
  have c := coeff.trans ((evaluation_relabel _ _ e h a b).trans
    (contract_evaluation H d xs vs ls).symm)
  cases ha : contract? H d xs vs ls <;> cases hb : contract? H' d ys vs' ls' <;>
    rw [ha,hb] at c
  · constructor
  · cases c
  · cases c
  · apply Option.rel_some_some.mpr
    refine ⟨(Option.some.inj c).symm,components ((vs ++ ls).flatMap Piece.ties),
      components ((vs' ++ ls').flatMap Piece.ties),(a.append b).partition,?_⟩
    intro i
    refine ⟨_,contract_slot _ _ _ _ _ _ ha i,?_⟩
    erw [contract_slot H' d ys vs' ls' _ hb, replacement_relabel e h (a.append b)]
    rfl


/-- **[G.38]** Two finite label assignments with the same fibres are related
by a permutation of the natural numbers, including unused names. -/
private theorem extend_labels (f g : Fin n → ℕ) (h : ∀ i j, g i = g j ↔ f i = f j)
    (s : Finset (Fin n)) : ∃ p : Equiv.Perm ℕ, ∀ i ∈ s, p (f i) = g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.trans (Equiv.swap (p (f i)) (g i)),fun j hj => ?_⟩
    change Equiv.swap _ _ (p (f j)) = _
    by_cases he : f j = f i
    · rw [he,(h j i).mpr he,Equiv.swap_apply_left]
    have hm := hp j ((Finset.mem_insert.mp hj).resolve_left (by intro e; exact he (e ▸ rfl)))
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne he) (by rw [hm]; exact fun hji => he ((h j i).mp hji)),hm]

/-- **[G.38]** External lines carry no names that depend on the choice
of component representative. -/
def FixedEnds (ps : List (Piece n)) : Prop :=
  ∀ i u, (i,End.vec u) ∈ ps.flatMap Piece.ends →
    ∀ p : Equiv.Perm ℕ, u.map (Chain.Dummy.term p) = u

/-- **[G.38]** Any vector written to a slot came from an endpoint. -/
private theorem source_mem (i : Fin n) (xs : List (Fin n × End)) (u : GluonNetLine)
    (h : source i xs = some (.vec u)) : ∃ k, (k,End.vec u) ∈ xs := by
  match xs with
  | [] => contradiction
  | [(_,a)] => cases a <;> contradiction
  | [(_,a),(_,b)] =>
    cases a <;> cases b <;> simp [source] at h ⊢ <;> grind
  | (_,a) :: (_,b) :: _ :: _ => cases a <;> cases b <;> contradiction


/-- **[G.38]** One permutation transports every slot simultaneously,
including indices shared by different quark chains. -/
theorem contract_rename (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (d : ℂ)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (fixed : FixedEnds (vs ++ ls))
    {x : GluonNetResult Γ} {y : GluonNetResult (Γ.relabel v e)}
    (hx : contract? H d xs vs ls = some x) (hy : contract? J d ys vs' ls' = some y) :
    ∃ p : Equiv.Perm ℕ, ∀ i, y.slot (e i) = (x.slot i).map (List.map (Chain.Dummy.term p)) := by
  let f := components ((vs ++ ls).flatMap Piece.ties)
  let g := components ((vs' ++ ls').flatMap Piece.ties)
  obtain ⟨p,hp⟩ := extend_labels (fun i => (f i).val) (fun i => (g (e i)).val)
    (fun i j => by simp only [Fin.val_inj]; exact (a.append b).partition i j) Finset.univ
  refine ⟨p,fun i => ?_⟩
  erw [contract_slot H d xs vs ls x hx i,contract_slot J d ys vs' ls' y hy,
    replacement_relabel e h (a.append b)]
  cases hs : replacement xs (vs ++ ls) i with
  | none => rfl
  | some z =>
    cases z with
    | slot =>
      have eq := hp i (Finset.mem_univ _)
      change some [(1,[Chain.Atom.idx (g (e i)).val])] =
        some [(1,[Chain.Atom.idx (p (f i).val)])]
      rw [eq]
    | vec u =>
      dsimp only [replacement] at hs
      split at hs
      · obtain ⟨k,hk⟩ := source_mem _ _ _ hs
        exact congrArg some (fixed k u (List.mem_filter.mp hk).1 p).symm
      · contradiction

/-- **[G.38]** Forget numerical data while retaining the scalar evaluator's
word shape. Unsupported words remain unsupported. -/
private noncomputable def shapeTerm (t : WordTerm) : WordTerm :=
  (1,match t.2 with
      | [.vec _] => [.vec 0]
      | [.lT] => [.lT]
      | _ => [])

/-- **[G.38]** Shape alone determines whether a scalar summand exists. -/
private theorem shape_dot (l : ℝ) (x y : WordTerm) :
    (dotTerm l (shapeTerm x) (shapeTerm y)).isSome = (dotTerm l x y).isSome := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  match x,y with
  | [],_ => rfl
  | i :: _ :: _,_ => cases i <;> rfl
  | [x],[] => cases x <;> rfl
  | [x],[y] => cases x <;> cases y <;> rfl
  | [x],y :: _ :: _ => cases x <;> cases y <;> rfl

/-- **[G.38]** Partial sums exist exactly when all summands do. -/
private theorem total_some {α : Type} (f : α → Option ℂ) (xs : List α) :
    (total f xs).isSome = xs.all fun x => (f x).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,← ih]
    change (plus (f x) (total f xs)).isSome = _
    cases f x <;> cases total f xs <;> rfl

/-- **[G.38]** Removing numerical data preserves every scalar rejection. -/
private theorem shape_scalar (l : ℝ) (u v : GluonNetLine) :
    (scalar? l (u.map shapeTerm) (v.map shapeTerm)).isSome = (scalar? l u v).isSome := by
  rw [scalar_rows,scalar_rows,rows_total,rows_total]
  have add (a : Option ℂ) : (plus (some 0) a).isSome = a.isSome := by cases a <;> rfl
  simp only [add,total_some,List.all_map,Function.comp_def,shape_dot]

/-- **[G.38]** Keep slots and the shapes of all vector words. -/
noncomputable def shapeEnd : End → End
  | .slot => .slot
  | .vec u => .vec (u.map shapeTerm)

/-- **[G.38]** Shape also preserves the component valence check. -/
private theorem shape_weight (l : ℝ) (d : ℂ) (xs : List End) :
    (weight l d (xs.map shapeEnd)).isSome = (weight l d xs).isSome := by
  match xs with
  | [] => rfl
  | [a] => cases a <;> rfl
  | [a,b] => cases a <;> cases b <;> first | rfl | exact shape_scalar _ _ _
  | a :: b :: _ :: _ => cases a <;> cases b <;> rfl

/-- **[G.38]** Keep the coefficient, ties and ports of a piece. -/
noncomputable def shapePiece (p : Piece n) : Piece n :=
  { p with ends := p.ends.map fun x => (x.1,shapeEnd x.2) }

/-- **[G.38]** Only zero-weight pieces can discard their numerical data. -/
noncomputable def trimZero (p : Piece n) : Piece n :=
  if p.coeff = 0 then shapePiece p else p

/-- **[G.38]** A partial product fails exactly when a component fails. -/
private theorem product_some (xs : List (Option ℂ)) :
    (product xs).isSome = xs.all Option.isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,← ih]
    change (times x (product xs)).isSome = _
    cases x <;> cases product xs <;> rfl

/-- **[G.38]** Erasure preserves all port usage. -/
private theorem shape_ports (p : Piece n) : ports (shapePiece p) = ports p := by
  simp [ports,shapePiece,List.map_map,Function.comp_def]

/-- **[G.38]** The success flag of a complete resolution depends only
on the shapes of the endpoint words. -/
private theorem shape_eval (l : ℝ) (d : ℂ) (hs : List (Fin n)) (vs ls : List (Piece n)) :
    (evaluation l d hs (vs.map shapePiece) (ls.map shapePiece)).isSome =
      (evaluation l d hs vs ls).isSome := by
  have cov (ps : List (Piece n)) : covers hs (ps.map shapePiece) = covers hs ps := by
    simp only [covers,List.flatMap_map,shape_ports]
  have eq (xs : List (Fin n × End)) (f : Fin n → Fin n) (r : Fin n) :
      (((xs.map fun x => (x.1,shapeEnd x.2)).filter fun x => f x.1 == r).map Prod.snd) =
        ((xs.filter fun x => f x.1 == r).map Prod.snd).map shapeEnd := by
    simp only [List.filter_map,List.map_map,Function.comp_def]
  have ends (ps : List (Piece n)) : (ps.map shapePiece).flatMap Piece.ends =
      (ps.flatMap Piece.ends).map fun x => (x.1,shapeEnd x.2) := by
    rw [List.flatMap_map,List.map_flatMap]; rfl
  have ties (ps : List (Piece n)) :
      (ps.map shapePiece).flatMap Piece.ties = ps.flatMap Piece.ties := by
    rw [List.flatMap_map]; rfl
  have mul (a : ℂ) (b : Option ℂ) : (times (some a) b).isSome = b.isSome := by
    cases b <;> rfl
  simp only [evaluation,cov,← List.map_append,ends,ties,guard]
  split
  · simp only [pure_bind,mul,product_some,List.all_map,Function.comp_def,eq,shape_weight]
  · rfl


/-- **[G.38]** Numerical erasure is idempotent. -/
private theorem shape_twice (p : Piece n) : shapePiece (trimZero p) = shapePiece p := by
  have st (t : WordTerm) : shapeTerm (shapeTerm t) = shapeTerm t := by
    obtain ⟨c,w⟩ := t
    match w with
    | [] => rfl
    | [x] => cases x <;> rfl
    | x :: _ :: _ => cases x <;> rfl
  have se (x : End) : shapeEnd (shapeEnd x) = shapeEnd x := by
    cases x <;> simp [shapeEnd,List.map_map,Function.comp_def,st]
  unfold trimZero
  split
  · simp [shapePiece,List.map_map,Function.comp_def,se]
  · rfl

/-- **[G.38]** The total prefactor vanishes on any zero-weight piece. -/
private theorem zero_coeff (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (vs ls : List (Piece Γ.g.nH)) (hz : ((vs ++ ls).map Piece.coeff).prod = 0)
    (net : GluonNetResult Γ) (h : contract? H d hs vs ls = some net) : net.coeff = 0 := by
  have he := contract_evaluation H d hs vs ls
  rw [h,Option.map_some] at he
  simp only [evaluation,hz,guard] at he
  split at he
  · simp only [pure_bind,times] at he
    generalize product _ = z at he
    cases z <;> simp_all
  · contradiction

/-- **[G.38]** A zero-weight alternative may forget its numerical data
without dropping a failed resolution or changing a successful summand. -/
theorem contract_trim (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (vs fixed ls : List (Piece Γ.g.nH)) (F : GluonNetResult Γ → ℂ) :
    (contract? H d hs vs (fixed ++ ls.map trimZero)).map (fun x => x.coeff * F x) =
      (contract? H d hs vs (fixed ++ ls)).map (fun x => x.coeff * F x) := by
  by_cases hz : ∃ p ∈ ls, p.coeff = 0
  · have z : (ls.map Piece.coeff).prod = 0 := by
      obtain ⟨p,hp,hz⟩ := hz
      exact List.prod_eq_zero (List.mem_map.mpr ⟨p,hp,hz⟩)
    have cc : (ls.map trimZero).map Piece.coeff = ls.map Piece.coeff := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply,trimZero]
      split <;> rfl
    have eq (xs : List (Piece Γ.g.nH)) :
        (contract? H d hs vs xs).isSome =
          (evaluation H.lsq d hs (vs.map shapePiece) (xs.map shapePiece)).isSome := by
      rw [shape_eval,← contract_evaluation H d hs vs xs,Option.isSome_map]
    have success := (eq (fixed ++ ls.map trimZero)).trans (by
      rw [eq (fixed ++ ls)]
      simp only [List.map_append,List.map_map,Function.comp_def,shape_twice] :
      _ = (contract? H d hs vs (fixed ++ ls)).isSome)
    cases ha : contract? H d hs vs (fixed ++ ls.map trimZero) <;>
      cases hb : contract? H d hs vs (fixed ++ ls) <;> rw [ha,hb] at success <;> try contradiction
    · rw [Option.map_some,Option.map_some,
        zero_coeff _ _ _ _ _ (by simp only [List.map_append,List.prod_append,cc,z,mul_zero]) _ ha,
        zero_coeff _ _ _ _ _ (by simp only [List.map_append,List.prod_append,z,mul_zero]) _ hb,
        zero_mul,zero_mul]
  · have eq : ls.map trimZero = ls := by
      exact List.map_congr_left (g := id) (fun p hp => ite_eq_right (fun h => hz ⟨p,hp,h⟩))
        |>.trans (List.map_id _)
    rw [eq]

/-- **[G.38]** Change the sign of an optional coefficient, preserving rejection. -/
private noncomputable def opposite (x : Option ℂ) := x.map Neg.neg

/-- **[G.38]** Adding the negative of a scalar summand commutes with failure. -/
private theorem neg_addition (x y : Option ℂ) :
    plus (opposite x) (opposite y) = opposite (plus x y) := by
  cases x <;> cases y <;> simp [opposite,plus,add_comm]

/-- **[G.38]** Negate the first factor of a word pair. -/
private theorem neg_dot (l : ℝ) (x y : WordTerm) :
    dotTerm l (-1 * x.1,x.2) y = opposite (dotTerm l x y) := by
  unfold dotTerm opposite
  simp only [Option.map_map,Function.comp_def,neg_mul,one_mul]

/-- **[G.38]** The four words of a cubic endpoint change sign as a
group under reversal of the momentum difference. -/
theorem scalar_diff_swap (l : ℝ) (a b u : GluonNetLine) :
    scalar? l (b ++ fsmul (-1) a) u = opposite (scalar? l (a ++ fsmul (-1) b) u) := by
  let rowSum := fun x : WordTerm => total (dotTerm l x) u
  have assoc (x y z : Option ℂ) : plus x (plus y z) = plus (plus x y) z := by
    cases x <;> cases y <;> cases z <;> simp [plus,add_assoc]
  have zero (x : Option ℂ) : plus (some 0) x = x := by cases x <;> simp [plus]
  have cat (xs ys : GluonNetLine) :
      total rowSum (xs ++ ys) = plus (total rowSum xs) (total rowSum ys) := by
    induction xs with
    | nil => exact (zero _).symm
    | cons x xs ih =>
      change plus _ (total rowSum (xs ++ ys)) = plus (plus _ _) _
      rw [ih,assoc]
      rfl
  have negRow (x : WordTerm) : rowSum (-1 * x.1,x.2) = opposite (rowSum x) := by
    unfold rowSum
    clear cat
    induction u with
    | nil => simp [total,opposite]
    | cons y u ih =>
      simp only [total,List.foldr_cons,neg_dot] at ih ⊢
      rw [ih,neg_addition]
  have neg (xs : GluonNetLine) :
      total rowSum (fsmul (-1) xs) = opposite (total rowSum xs) := by
    induction xs with
    | nil => simp [total,opposite,fsmul]
    | cons x xs ih =>
      change plus (rowSum (-1 * x.1,x.2)) (total rowSum (fsmul (-1) xs)) =
        opposite (plus (rowSum x) (total rowSum xs))
      rw [negRow,ih,neg_addition]
  rw [scalar_rows,scalar_rows,rows_total,rows_total,zero,zero]
  change total rowSum _ = opposite (total rowSum _)
  rw [cat,cat,neg,neg]
  cases total rowSum a <;> cases total rowSum b <;> simp [plus,opposite]

/-- **[G.38]** No endpoint of the context is a quark slot. -/
def scalarOnly (ps : List (Piece n)) : Prop :=
  ∀ x ∈ ps.flatMap Piece.ends, x.2 ≠ End.slot

/-- **[G.38]** Reversing a cubic momentum difference inside a component
negates the optional weight, even at malformed valence. -/
private theorem diff_weight (l : ℝ) (d : ℂ) (a b : GluonNetLine)
    (xs : List End) (h : End.slot ∉ xs) :
    weight l d (.vec (b ++ fsmul (-1) a) :: xs) =
      opposite (weight l d (.vec (a ++ fsmul (-1) b) :: xs)) := by
  match xs with
  | [] => rfl
  | [.vec u] => exact scalar_diff_swap _ _ _ _
  | [.slot] => simp at h
  | x :: _ :: _ => cases x <;> rfl

/-- **[G.38]** A single sign in a list of independent components
negates their product. The representative list has no duplicates. -/
private theorem diff_product (i : Fin n) (f g : Fin n → Option ℂ)
    (here : f i = opposite (g i)) (away : ∀ j, j ≠ i → f j = g j)
    (rs : List (Fin n)) (nd : rs.Nodup) (mem : i ∈ rs) :
    product (rs.map f) = opposite (product (rs.map g)) := by
  induction rs with
  | nil => contradiction
  | cons j rs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    change times (f j) (product (rs.map f)) = opposite (times (g j) (product (rs.map g)))
    by_cases eq : j = i
    · subst j
      have he := List.map_congr_left (l := rs) (f := f) (g := g)
        (fun k hk => away k (fun e => hn (e ▸ hk)))
      rw [here,he]
      cases g i <;> cases product (rs.map g) <;> simp [times,opposite]
    · rw [away j eq,ih hd ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))]
      cases g j <;> cases product (rs.map g) <;> simp [times,opposite]


/-- **[G.38]** One cubic term, with its colour factor absorbed into
the scalar coefficient. -/
def leg (s : ℂ) (i j k : Fin n) (u : GluonNetLine) : Piece n :=
  ⟨s,[(i,j)],[(k,.vec u)]⟩

/-- **[G.38]** An actual network with a cubic endpoint, grouped by
the component containing that endpoint. -/
private noncomputable def legWeight (l : ℝ) (d : ℂ) (f : Fin n → Fin n)
    (es : List (Fin n × End)) (k : Fin n) (u : GluonNetLine) (r : Fin n) :=
  weight l d ((((k,End.vec u) :: es).filter fun x => f x.1 == r).map Prod.snd)

/-- **[G.38]** Simultaneously reversing a momentum difference and its
colour sign leaves the coefficient of an entire resolution unchanged. -/
theorem evaluation_leg_sign (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (vs ls : List (Piece n)) (h : scalarOnly (vs ++ ls))
    (s : ℂ) (i j k : Fin n) (hk : k ∈ hs) (a b : GluonNetLine) :
    evaluation l d hs (leg (-s) i j k (b ++ fsmul (-1) a) :: vs) ls =
      evaluation l d hs (leg s i j k (a ++ fsmul (-1) b) :: vs) ls := by
  let f := components ((i,j) :: (vs ++ ls).flatMap Piece.ties)
  let es := (vs ++ ls).flatMap Piece.ends
  let rs := (hs.map f).eraseDups
  let w := legWeight l d f es k
  have here : w (b ++ fsmul (-1) a) (f k) = opposite (w (a ++ fsmul (-1) b) (f k)) := by
    simp only [w,legWeight,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons]
    apply diff_weight
    intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    exact h x (List.mem_filter.mp hx).1 he
  have away (r : Fin n) (hr : r ≠ f k) :
      w (b ++ fsmul (-1) a) r = w (a ++ fsmul (-1) b) r := by
    simp [w,legWeight,Ne.symm hr]
  have prod := diff_product _ _ _ here away rs (distinct_reps _)
    (List.mem_eraseDups.mpr (List.mem_map_of_mem hk))
  have cov (t : ℂ) (u : GluonNetLine) :
      covers hs (leg t i j k u :: vs) = covers hs (leg s i j k (a ++ fsmul (-1) b) :: vs) := rfl
  unfold evaluation
  rw [cov (-s)]
  simp only [guard]
  split
  · simp only [pure_bind]
    let z := ((vs ++ ls).map Piece.coeff).prod
    change times (some (-s * z)) (product (rs.map (w (b ++ fsmul (-1) a)))) =
      times (some (s * z)) (product (rs.map (w (a ++ fsmul (-1) b))))
    rw [prod]
    cases product (rs.map (w (a ++ fsmul (-1) b))) <;> simp [times,opposite]
  · rfl

/-- **[G.38]** Multiplying one vertex coefficient scales a successful
resolution and leaves failure unchanged, even when the factor is zero. -/
theorem evaluation_scale (l : ℝ) (d : ℂ) (hs : List (Fin n)) (p : Piece n)
    (vs ls : List (Piece n)) (z : ℂ) :
    evaluation l d hs ({p with coeff := z * p.coeff} :: vs) ls =
      (evaluation l d hs (p :: vs) ls).map (z * ·) := by
  have cov : covers hs ({p with coeff := z * p.coeff} :: vs) = covers hs (p :: vs) := rfl
  unfold evaluation
  rw [cov]
  simp only [guard]
  split
  · have factor (a b : ℂ) (w : Option ℂ) :
        times (some (z * a * b)) w = (times (some (a * b)) w).map (z * ·) := by
      cases w <;> simp [times,mul_assoc]
    simp only [pure_bind,List.cons_append,List.map_cons,List.prod_cons,List.flatMap_cons]
    exact factor _ _ _
  · rfl

end DISFact.GE.GluonNet
