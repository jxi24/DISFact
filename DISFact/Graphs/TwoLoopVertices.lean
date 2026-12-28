import DISFact.Graphs.BridgeColor
import DISFact.Graphs.OneGluonColor
import DISFact.Graphs.GluonPDFColor

namespace DISFact.GE.TwoLoop

open Model.SM

variable {nf : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[GE.E25]** Ghost, antighost, gluon in the slot order of [N.R1]. -/
noncomputable def ghostColor (a : ℕ → Adj) : ℂ :=
  SU3.su3.structConst (a 0) (a 1) (a 2)

/-- **[GE.E25]** The three colour channels of [N.V.V_37], indexed in
the same order as the metric contractions VVVV1, VVVV3 and VVVV4. -/
noncomputable def quarticColor (a : ℕ → Adj) (i : Fin 3) : ℂ :=
  match i with
  | 0 => ∑ b, SU3.su3.structConst b (a 0) (a 1) * SU3.su3.structConst (a 2) (a 3) b
  | 1 => ∑ b, SU3.su3.structConst b (a 0) (a 2) * SU3.su3.structConst (a 1) (a 3) b
  | 2 => ∑ b, SU3.su3.structConst b (a 0) (a 3) * SU3.su3.structConst (a 1) (a 2) b

/-- **[N.R3]** The two momentum terms of UUV1, before momentum conservation. -/
def ghostLorentz (g : LinearMap.BilinForm ℂ V) (x p : ℕ → V) : ℂ :=
  g (x 2) (p 1) + g (x 2) (p 2)

/-- **[N.R3]** The signed metric products at a quartic vertex. The
channel index also selects the colour tensor at this vertex. -/
def quarticLorentz (g : LinearMap.BilinForm ℂ V) (x : ℕ → V) (i : Fin 3) : ℂ :=
  let a := g (x 0) (x 3) * g (x 1) (x 2)
  let b := g (x 0) (x 2) * g (x 1) (x 3)
  let c := g (x 0) (x 1) * g (x 2) (x 3)
  match i with
  | 0 => a - b
  | 1 => a - c
  | 2 => b - c

/-- **[N.R3]** Recombination gives V_35 on the left and its negative on the
right (B148 (A)), without reversing the ghost and antighost slots.
The closed ghost loop sign is separate from the vertex. -/
theorem ghost_rule (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool)
    (a : ℕ → Adj) (x p : ℕ → V) :
    bosonRule g G ee left (VertexKind.ghost (nf := nf)) a x p =
      some ((if left then 1 else -1) * (GC_10 G ee * ghostColor a * ghostLorentz g x p)) := by
  rfl

/-- **[N.R3]** Recombination gives V_37 with the conjugated coupling
on the right. Each colour tensor multiplies only its own Lorentz term. -/
theorem quartic_rule (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool)
    (a : ℕ → Adj) (x p : ℕ → V) :
    bosonRule g G ee left (VertexKind.gggg (nf := nf)) a x p =
      some ((if left then 1 else -1) *
        ∑ i : Fin 3, GC_12 G ee * quarticColor a i * quarticLorentz g x i) := by
  rw [Fin.sum_univ_three]
  rfl

variable {Γ : CutGraph nf}

/-- **[GE.E25]** One channel per quartic vertex. Other vertices carry
no index, so summing over these choices does not duplicate their weights. -/
abbrev Channels (G : CutGraph nf) :=
  {v : Fin G.g.nV // G.g.kind v = .gggg} → Fin 3

/-- **[GE.E25]** Adjoint labels in UFO slot order, with the same fallback
on an absent slot as the original colour factor. -/
def slotColor (σ : Assign Γ) (v : Fin Γ.g.nV) (l : List (FieldKind nf)) (i : ℕ) : Adj :=
  match slotHE Γ v l i with
  | some h => adjOf (Γ.g.field h) (σ h).2
  | none => 0

/-- **[GE.E25]** Candidate vertex colour with an explicit quartic
channel and the ordered ghost structure constant. -/
noncomputable def channelVertex (t : Term Γ) (σ : Assign Γ) (ch : Channels Γ)
    (v : Fin Γ.g.nV) : ℂ :=
  if hv : Γ.g.kind v = .gggg then
    quarticColor (slotColor σ v [.gluon, .gluon, .gluon, .gluon]) (ch ⟨v, hv⟩)
  else if Γ.g.kind v = .ghost then
    ghostColor (slotColor σ v [.ghost, .antighost, .gluon])
  else vertexColor t σ v

/-- **[GE.E25]** Proposed colour factor for a fixed channel assignment.
The Lorentz network must use the same assignment before the sum over it. -/
noncomputable def channelColorFactorD (t : Term Γ) (σ : Assign Γ) (ch : Channels Γ) : ℂ :=
  (∏ v, channelVertex t σ ch v) *
    ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineColor σ h

/-- **[GE.E25]** The candidate agrees pointwise with the existing evaluator
on the common domain, including graphs with three-gluon vertices. -/
theorem channelColorFactorD_eq (t : Term Γ) (σ : Assign Γ) (ch : Channels Γ)
    (noFour : ∀ v, Γ.g.kind v ≠ .gggg) (noGhost : ∀ v, Γ.g.kind v ≠ .ghost) :
    channelColorFactorD t σ ch = colorFactorD t σ := by
  rw [colorFactorD_eq_vertexLine]
  simp only [channelColorFactorD, channelVertex, dite_eq_right (noFour _), ite_eq_right (noGhost _)]

/-- **[GE.CZ2]** For a ghost tadpole whose two slots form a line,
the channel colour vanishes for each assignment. Unequal labels kill
the line delta and equal labels kill the antisymmetric vertex. -/
theorem pairedGhost_zero (t : Term Γ) (σ : Assign Γ) (ch : Channels Γ)
    (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ghost)
    (h : Fin Γ.g.nH) (ne : Γ.g.pair h ≠ h)
    (fh : Γ.g.field h = .ghost) (fp : Γ.g.field (Γ.g.pair h) = .antighost)
    (sh : slotHE Γ v [.ghost, .antighost, .gluon] 0 = some h)
    (sp : slotHE Γ v [.ghost, .antighost, .gluon] 1 = some (Γ.g.pair h)) :
    channelColorFactorD t σ ch = 0 := by
  let a := fun j => adjOf (Γ.g.field j) (σ j).2
  unfold channelColorFactorD
  by_cases eq : a h = a (Γ.g.pair h)
  · apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    have same : slotColor σ v [.ghost, .antighost, .gluon] 0 =
        slotColor σ v [.ghost, .antighost, .gluon] 1 := by
      simpa only [slotColor, sh, sp] using eq
    have vanish (b c : Adj) : SU3.su3.structConst b b c = 0 := by
      have e := SU3.su3.structConst_swap b b c
      linear_combination e / 2
    simp [channelVertex, hv, ghostColor, same, vanish]
  · apply mul_eq_zero_of_right
    rcases lt_or_gt_of_ne ne with lt | gt
    · apply Finset.prod_eq_zero (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (Γ.g.pair h), by rw [Γ.g.pair_invol]; exact lt⟩)
      have rev : a (Γ.g.pair h) ≠ a (Γ.g.pair (Γ.g.pair h)) := by
        rw [Γ.g.pair_invol]
        exact Ne.symm eq
      unfold a at rev
      simp [lineColor, fp, rev]
    · apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ h, gt⟩)
      unfold a at eq
      simp [lineColor, fh, eq]

/-- **[GE.E25]** Distribute the independent three-way choices over
exactly the quartic vertices. Every other vertex occurs once. -/
theorem sum_channels (four : Fin Γ.g.nV → Fin 3 → ℂ) (other : Fin Γ.g.nV → ℂ) :
    (∑ ch : Channels Γ, ∏ v, if h : Γ.g.kind v = .gggg then four v (ch ⟨v, h⟩)
      else other v) =
    ∏ v, if Γ.g.kind v = .gggg then ∑ i, four v i else other v := by
  let P := fun v => Γ.g.kind v = .gggg
  have splitProd (ch : Channels Γ) :
      (∏ v, if h : Γ.g.kind v = .gggg then four v (ch ⟨v, h⟩) else other v) =
      (∏ v : {v // P v}, four v (ch v)) * ∏ v : {v // ¬ P v}, other v := by
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      rw [dite_eq_left v.property]
    · apply Finset.prod_congr rfl
      intro v _
      rw [dite_eq_right v.property]
  simp only [splitProd, ← Finset.sum_mul]
  rw [← Fintype.prod_subtype_mul_prod_subtype P
    (fun v => if Γ.g.kind v = .gggg then ∑ i, four v i else other v)]
  have expand := Fintype.prod_sum (fun (v : {v // P v}) (i : Fin 3) => four v i)
  rw [← expand]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [ite_eq_left v.property]
  · apply Finset.prod_congr rfl
    intro v _
    rw [ite_eq_right v.property]

/-- **[N.R3]** Coupling and Lorentz part for each new vertex at a fixed
channel assignment. Other vertices retain their existing colour factor. -/
noncomputable def channelLorentz (g : LinearMap.BilinForm ℂ V) (G ee : ℝ)
    (ch : Channels Γ) (v : Fin Γ.g.nV) (x p : ℕ → V) : ℂ :=
  if h : Γ.g.kind v = .gggg then
    (if Γ.side v then 1 else -1) * GC_12 G ee * quarticLorentz g x (ch ⟨v, h⟩)
  else if Γ.g.kind v = .ghost then
    (if Γ.side v then 1 else -1) * GC_10 G ee * ghostLorentz g x p
  else 1

/-- **[GE.E25]** Pair the colour and Lorentz factors vertex by vertex,
leaving the channel-independent line product outside the sum. -/
theorem pair_products (C L : Channels Γ → Fin Γ.g.nV → ℂ) (lines : ℂ) :
    (∑ ch, ((∏ v, C ch v) * lines) * ∏ v, L ch v) =
      (∑ ch, ∏ v, C ch v * L ch v) * lines := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ch _ => ?_
  rw [Finset.prod_mul_distrib, mul_right_comm]

/-- **[GE.E25]** At fixed slot vectors and momenta, summing the matched
colour and Lorentz channels inserts the full UFO rules at every quartic
and ghost vertex. All other vertex colours and line deltas are unchanged. -/
theorem channel_recombination (t : Term Γ) (σ : Assign Γ)
    (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (x p : Fin Γ.g.nV → ℕ → V) :
    (∑ ch : Channels Γ, channelColorFactorD t σ ch *
      ∏ v, channelLorentz g G ee ch v (x v) (p v)) =
    (∏ v, if Γ.g.kind v = .gggg then
        (bosonRule g G ee (Γ.side v) (Γ.g.kind v)
          (slotColor σ v [.gluon, .gluon, .gluon, .gluon]) (x v) (p v)).getD 0
      else if Γ.g.kind v = .ghost then
        (bosonRule g G ee (Γ.side v) (Γ.g.kind v)
          (slotColor σ v [.ghost, .antighost, .gluon]) (x v) (p v)).getD 0
      else vertexColor t σ v) *
    ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineColor σ h := by
  let four := fun v i => (if Γ.side v then (1 : ℂ) else -1) *
    (GC_12 G ee * quarticColor (slotColor σ v [.gluon, .gluon, .gluon, .gluon]) i *
      quarticLorentz g (x v) i)
  let other := fun v => if Γ.g.kind v = .ghost then
    (if Γ.side v then (1 : ℂ) else -1) *
      (GC_10 G ee * ghostColor (slotColor σ v [.ghost, .antighost, .gluon]) *
        ghostLorentz g (x v) (p v)) else vertexColor t σ v
  have localRule (ch : Channels Γ) (v : Fin Γ.g.nV) :
      channelVertex t σ ch v * channelLorentz g G ee ch v (x v) (p v) =
        if h : Γ.g.kind v = .gggg then four v (ch ⟨v, h⟩) else other v := by
    by_cases h : Γ.g.kind v = .gggg
    · simp only [channelVertex, channelLorentz, dite_eq_left h, four]
      ring
    by_cases gh : Γ.g.kind v = .ghost <;>
      simp [channelVertex, channelLorentz, h, gh, other]
    ring
  unfold channelColorFactorD
  rw [pair_products (Γ := Γ) (channelVertex t σ)
    (fun ch v => channelLorentz g G ee ch v (x v) (p v))]
  have step (ch : Channels Γ) :
      (∏ v, channelVertex t σ ch v * channelLorentz g G ee ch v (x v) (p v)) =
        ∏ v, if h : Γ.g.kind v = .gggg then four v (ch ⟨v, h⟩) else other v :=
    Finset.prod_congr rfl fun v _ => localRule ch v
  simp only [step]
  rw [sum_channels (Γ := Γ) four other]
  apply congrArg (fun z : ℂ => z * _)
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : Γ.g.kind v = .gggg
  · rw [ite_eq_left h, ite_eq_left h, h, quartic_rule]
    simp only [Option.getD_some, four, Finset.mul_sum]
  rw [ite_eq_right h, ite_eq_right h]
  unfold other
  by_cases gh : Γ.g.kind v = .ghost
  · rw [ite_eq_left gh, ite_eq_left gh, gh, ghost_rule]
    rfl
  rw [ite_eq_right gh, ite_eq_right gh]

/-- **[GE.CZ2]** The ghost signature and loop condition force the first
two UFO slots to be the two ends of one line, in particle order. -/
theorem ghost_slots (wf : Γ.g.WellFormed) (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .ghost)
    (loop : ∀ h, Γ.g.vtx h = v → Γ.g.field h ≠ .gluon →
      Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = v) :
    ∃ h, Γ.g.field h = .ghost ∧ Γ.g.field (Γ.g.pair h) = .antighost ∧
      slotHE Γ v [.ghost, .antighost, .gluon] 0 = some h ∧
      slotHE Γ v [.ghost, .antighost, .gluon] 1 = some (Γ.g.pair h) := by
  have sig : (Γ.g.halfEdgesAt v).val.map Γ.g.field = {.ghost, .antighost, .gluon} := by
    rcases wf.signature v _ (by rw [hv]; rfl :
        (Γ.g.kind v).signature = some ({.ghost, .antighost, .gluon} : Multiset (FieldKind nf)))
      with s | ⟨_, op, _⟩
    · exact s
    · rw [hv] at op
      contradiction
  let ports := fun f : FieldKind nf => (hList Γ v).filter fun e => Γ.g.field e = f
  have len (f : FieldKind nf) :
      (ports f).length = ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count f := by
    rw [Multiset.count_map, FGraph.halfEdgesAt, Fin.univ_def]
    simp [ports, hList, eq_comm]
  obtain ⟨h, hh⟩ := List.length_eq_one_iff.mp
    (show (ports .ghost).length = 1 by rw [len, sig]; simp)
  have mem : h ∈ ports .ghost := by simp [hh]
  have facts : Γ.g.vtx h = v ∧ Γ.g.field h = .ghost := by simpa [ports, hList, and_comm] using mem
  have vp := (loop h facts.1 (by simp [facts.2])).2
  have fp : Γ.g.field (Γ.g.pair h) = .antighost := by rw [wf.dual, facts.2]; rfl
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp
    (show (ports .antighost).length = 1 by rw [len, sig]; simp)
  have mk : Γ.g.pair h ∈ ports .antighost := by simp [ports, hList, vp, fp]
  have eq : Γ.g.pair h = k := by simpa [hk] using mk
  refine ⟨h, facts.2, fp, ?_, ?_⟩
  · change (ports .ghost)[0]? = some h
    simp [hh]
  · change (ports .antighost)[0]? = some (Γ.g.pair h)
    simp [hk, eq]

/-- **[GE.CZ2]** A well-formed ghost tadpole vanishes for every
assignment and channel, even with an assignment-dependent weight. -/
theorem ghostTadpole_sum (wf : Γ.g.WellFormed) (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost)
    (loop : ∀ h, Γ.g.vtx h = v → Γ.g.field h ≠ .gluon →
      Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = v)
    (weight : Assign Γ → Channels Γ → ℂ) :
    (∑ σ : Assign Γ, ∑ ch : Channels Γ, channelColorFactorD t σ ch * weight σ ch) = 0 := by
  obtain ⟨h, fh, fp, sh, sp⟩ := ghost_slots wf v hv loop
  exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ch _ => by
    rw [pairedGhost_zero t σ ch v hv h (wf.no_external h) fh fp sh sp, zero_mul]

/-- **[GE.E25]** On the original domain the full channel sum has exactly
one summand, preserving the normalization of the old colour factor. -/
theorem sum_channelColorFactorD_eq (t : Term Γ) (σ : Assign Γ)
    (noFour : ∀ v, Γ.g.kind v ≠ .gggg) (noGhost : ∀ v, Γ.g.kind v ≠ .ghost) :
    (∑ ch : Channels Γ, channelColorFactorD t σ ch) = colorFactorD t σ := by
  let : Unique (Channels Γ) :=
    { default := fun _ => 0
      uniq := fun _ => funext fun v => (noFour v.val v.property).elim }
  rw [Fintype.sum_unique]
  exact channelColorFactorD_eq t σ _ noFour noGhost

open _root_.DISFact.GluonPDF

/-- **[GE.CZ1]** Infinitesimal adjoint action at one UFO slot, including
the ghost and antighost slots which both carry adjoint colour. -/
noncomputable def slotAction (e : Adj) (i : ℕ) (F : (ℕ → Adj) → ℂ) (a : ℕ → Adj) : ℂ :=
  act (L := fun _ : ℕ => Adj) i (adjointGenerator e) F a

/-- **[GE.CZ1]** The three slot actions on the ordered ghost tensor
cancel by the Jacobi identity. -/
theorem ghostColor_inv (e : Adj) (a : ℕ → Adj) :
    slotAction e 0 ghostColor a + slotAction e 1 ghostColor a +
      slotAction e 2 ghostColor a = 0 := by
  simpa [slotAction, act, ghostColor, adjointGenerator, Function.update] using!
    structConst_jacobi e (a 0) (a 1) (a 2)

/-- **[GE.CZ1]** One colour channel of the four-gluon rule with
explicit arguments for the two pairs of external labels. -/
noncomputable def pairedColor (x y z w : Adj) : ℂ :=
  ∑ b, SU3.su3.structConst b x y * SU3.su3.structConst z w b

/-- **[GE.CZ1]** The two actions on a contracted adjoint index cancel
because the generator is antisymmetric in its matrix indices. -/
theorem contracted_inv (e : Adj) (P Q : Adj → ℂ) :
    (∑ b, (∑ c, adjointGenerator e b c * P c) * Q b) +
      (∑ b, P b * ∑ c, adjointGenerator e b c * Q c) = 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [adjointGenerator_swap e b c]
  ring

/-- **[GE.CZ1]** Acting on the four external indices of a matched
pair of structure constants gives zero before the channel sum. -/
theorem pairedColor_inv (e x y z w : Adj) :
    (∑ c, adjointGenerator e x c * pairedColor c y z w) +
    (∑ c, adjointGenerator e y c * pairedColor x c z w) +
    (∑ c, adjointGenerator e z c * pairedColor x y c w) +
    (∑ c, adjointGenerator e w c * pairedColor x y z c) = 0 := by
  let M := adjointGenerator e
  have moveL (i : Adj) (P : Adj → Adj → ℂ) :
      (∑ c, M i c * ∑ b, P c b * SU3.su3.structConst z w b) =
        ∑ b, (∑ c, M i c * P c b) * SU3.su3.structConst z w b := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have moveR (i : Adj) (P : Adj → Adj → ℂ) :
      (∑ c, M i c * ∑ b, SU3.su3.structConst b x y * P c b) =
        ∑ b, SU3.su3.structConst b x y * ∑ c, M i c * P c b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  have left (b : Adj) :
      (∑ c, M x c * SU3.su3.structConst b c y) + (∑ c, M y c * SU3.su3.structConst b x c) =
        -(∑ c, M b c * SU3.su3.structConst c x y) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, ← add_assoc]
    exact structConst_jacobi e b x y
  have right (b : Adj) :
      (∑ c, M z c * SU3.su3.structConst c w b) + (∑ c, M w c * SU3.su3.structConst z c b) =
        -(∑ c, M b c * SU3.su3.structConst z w c) := by
    exact eq_neg_of_add_eq_zero_left (structConst_jacobi e z w b)
  unfold pairedColor
  rw [add_assoc (_ + _), moveL x (fun c b => SU3.su3.structConst b c y),
    moveL y (fun c b => SU3.su3.structConst b x c),
    moveR z (fun c b => SU3.su3.structConst c w b),
    moveR w (fun c b => SU3.su3.structConst z c b)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib (s := Finset.univ)
    (f := fun b => SU3.su3.structConst b x y * ∑ c, M z c * SU3.su3.structConst c w b)]
  simp only [← add_mul, ← mul_add, left, right, neg_mul, mul_neg, Finset.sum_neg_distrib,
    ← neg_add]
  exact neg_eq_zero.mpr (contracted_inv e
    (fun b => SU3.su3.structConst b x y) (fun b => SU3.su3.structConst z w b))

/-- **[GE.CZ1]** Each UFO colour channel is invariant in the original
slot order. No relation between the three Lorentz weights is needed. -/
theorem quarticColor_inv (e : Adj) (a : ℕ → Adj) (i : Fin 3) :
    let F := fun b => quarticColor b i
    slotAction e 0 F a + slotAction e 1 F a + slotAction e 2 F a + slotAction e 3 F a = 0 := by
  intro F
  fin_cases i
  · exact pairedColor_inv e (a 0) (a 1) (a 2) (a 3)
  · rw [add_right_comm (slotAction e 0 F a) (slotAction e 1 F a)]
    exact pairedColor_inv e (a 0) (a 2) (a 1) (a 3)
  · rw [add_right_comm (_ + _) _ _, add_right_comm (slotAction e 0 F a) (slotAction e 1 F a)]
    exact pairedColor_inv e (a 0) (a 3) (a 1) (a 2)

/-- **[GE.CZ1]** A scalar independent of the colour labels passes
through the slot action. -/
theorem slotAction_scale (e : Adj) (i : ℕ) (F : (ℕ → Adj) → ℂ) (a : ℕ → Adj) (k : ℂ) :
    slotAction e i (fun b => F b * k) a = slotAction e i F a * k := by
  simp only [slotAction, act, Finset.sum_mul, mul_assoc]

/-- **[GE.CZ1]** The ordered ghost vertex is invariant with its full
UFO momentum factor and coupling on either side of the cut. -/
theorem ghost_rule_inv (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool)
    (x p : ℕ → V) (e : Adj) (a : ℕ → Adj) :
    let F := fun b => (bosonRule g G ee left (VertexKind.ghost (nf := nf)) b x p).getD 0
    slotAction e 0 F a + slotAction e 1 F a + slotAction e 2 F a = 0 := by
  intro F
  have factor : F = fun b => ghostColor b *
      ((if left then 1 else -1) * GC_10 G ee * ghostLorentz g x p) := by
    funext b
    simp only [F, ghost_rule, Option.getD_some]
    ring
  rw [factor]
  simp only [slotAction_scale, ← add_mul, ghostColor_inv, zero_mul]

/-- **[GE.CZ1]** A weighted sum over the three channels is invariant
for arbitrary colour-independent Lorentz coefficients. -/
theorem weighted_quartic_inv (w : Fin 3 → ℂ) (e : Adj) (a : ℕ → Adj) :
    let F := fun b => ∑ i, quarticColor b i * w i
    slotAction e 0 F a + slotAction e 1 F a + slotAction e 2 F a + slotAction e 3 F a = 0 := by
  intro F
  have expand (k : ℕ) : slotAction e k F a =
      ∑ i, slotAction e k (fun b => quarticColor b i) a * w i := by
    simp only [F, slotAction, act, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp only [expand, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← add_mul, ← add_mul, ← add_mul, quarticColor_inv, zero_mul]

/-- **[GE.CZ1]** The full four-gluon UFO vertex is invariant, with
the same channel pairing and right-side conjugation as [N.R3]. -/
theorem quartic_rule_inv (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool)
    (x p : ℕ → V) (e : Adj) (a : ℕ → Adj) :
    let F := fun b => (bosonRule g G ee left (VertexKind.gggg (nf := nf)) b x p).getD 0
    slotAction e 0 F a + slotAction e 1 F a + slotAction e 2 F a + slotAction e 3 F a = 0 := by
  intro F
  let w := fun i => (if left then (1 : ℂ) else -1) * GC_12 G ee * quarticLorentz g x i
  have factor : F = fun b => ∑ i, quarticColor b i * w i := by
    funext b
    simp only [F, quartic_rule, Option.getD_some, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w
    ring
  rw [factor]
  exact weighted_quartic_inv w e a

end DISFact.GE.TwoLoop
