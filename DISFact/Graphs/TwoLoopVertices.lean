import DISFact.Graphs.BridgeColor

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

/-- **[N.R3]** Recombination gives V_35 on either side of the cut.
The closed ghost loop sign is separate from the vertex. -/
theorem ghost_rule (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool)
    (a : ℕ → Adj) (x p : ℕ → V) :
    bosonRule g G ee left (VertexKind.ghost (nf := nf)) a x p =
      some (GC_10 G ee * ghostColor a * ghostLorentz g x p) := by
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

end DISFact.GE.TwoLoop
