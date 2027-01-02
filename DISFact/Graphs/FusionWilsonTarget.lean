import DISFact.Graphs.FusionWilsonSum

/-!
# [GE.E32f1] D1 on the ordered pair implies target invariance

For two opposite gluons the two longitudinal equalities hold independently
at fixed momenta and colours. Transport them through the dependent spin
labels of the target factor. The proof does not need a particular routing,
diagonal colour, or exchange symmetry of the ordered pair.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E32f1]** The target matrix on opposite gluons, with independent
momenta and adjoint colours. -/
noncomputable def wilsonPairMatrix (T : TargetSubgraph nf) (p : Fin 2 → LC)
    (c d : Fin 8) (a b : Fin 4) : ℂ :=
  T.amp [(.gluon, true), (.gluon, false)] p
    (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons c (Fin.cons d finZeroElim))

/-- **[GE.E32f1]** The two covariant-slot equalities of D1 on opposite
gluons, kept as an explicit premise pending the H3 switch. -/
def WilsonPairD1 (T : TargetSubgraph nf) : Prop :=
  ∀ p c d, (∀ b, wilsonPairMatrix T p c d 0 b = wilsonPairMatrix T p c d 3 b) ∧
    (∀ a, wilsonPairMatrix T p c d a 0 = wilsonPairMatrix T p c d a 3)

/-- **[GE.E32f1]** Allowed changes of a single covariant spin index. -/
private def sameOrLongitudinal (a b : Fin 4) : Prop :=
  a = b ∨ a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0

/-- **[GE.E32f1]** A scalar function with equal longitudinal entries is
constant on the allowed changes. -/
private theorem sameOrLongitudinal.apply {a b : Fin 4} (h : sameOrLongitudinal a b)
    (F : Fin 4 → ℂ) (hf : F 0 = F 3) : F a = F b := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hf
  · exact hf.symm

/-- **[GE.E32f1]** The exchange preserves every spin up to a longitudinal
swap, also after the cast to the species of the ordered target leg. -/
private theorem flipWilson_cast (h e : Fin Γ.g.nH) (σ : Assign Γ)
    {f : FieldKind nf} (hf : Γ.g.field e = f) :
    sameOrLongitudinal
      (spin4 f (cast (congrArg FieldKind.spinIdx hf) (flipWilson h σ e).1))
      (spin4 f (cast (congrArg FieldKind.spinIdx hf) (σ e).1)) := by
  subst f
  by_cases he : e = h
  · have aux (g : FieldKind nf) (i : g.spinIdx) :
        sameOrLongitudinal (spin4 g (flipWilsonSpin g i)) (spin4 g i) := by
      cases g with
      | gluon =>
        change sameOrLongitudinal (flipWilsonIndex i) i
        have all : ∀ j, sameOrLongitudinal (flipWilsonIndex j) j := by
          unfold sameOrLongitudinal
          decide
        exact all i
      | _ => exact Or.inl rfl
    simp only [flipWilson, he, ↓reduceIte]
    exact aux _ (σ e).1
  · apply Or.inl
    simp [flipWilson, he]

/-- **[GE.E32f1]** Apply the two D1 equalities at the ordered slots. -/
private theorem wilsonPair_congr {T : TargetSubgraph nf}
    {legs : List (FieldKind nf × Bool)} (hs : legs = [(.gluon, true), (.gluon, false)])
    (d1 : WilsonPairD1 T) (p : Fin legs.length → LC)
    (x y : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (c : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (hx : ∀ j, sameOrLongitudinal (spin4 (legs.get j).1 (x j)) (spin4 (legs.get j).1 (y j))) :
    T.amp legs p x c = T.amp legs p y c := by
  subst legs
  have expand (z : (j : Fin 2) →
      ([(FieldKind.gluon (nf := nf), true), (.gluon, false)].get j).1.spinIdx) :
      T.amp [(.gluon, true), (.gluon, false)] p z c =
        wilsonPairMatrix T p (c 0) (c 1) (z 0) (z 1) := by
    unfold wilsonPairMatrix
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  rw [expand x, expand y]
  obtain ⟨hl, hr⟩ := d1 p (c 0) (c 1)
  exact ((hx 0).apply (fun a => wilsonPairMatrix T p (c 0) (c 1) a (x 1)) (hl _)).trans
    ((hx 1).apply (wilsonPairMatrix T p (c 0) (c 1) (y 0)) (hr _))

/-- **[GE.E32f1]** D1 implies the target exchange premise of
`pdfWilsonPre_zero` on an arbitrary labelling of the opposite gluon pair. -/
theorem targetFactor_flipWilson {t : Term Γ} {v : Fin Γ.g.nV}
    (legs : (targetFactorEdges t v).map (fun h =>
      (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) = [(.gluon, true), (.gluon, false)])
    (d1 : WilsonPairD1 t.kin.T) (h : Fin Γ.g.nH) (L : FullLoop Γ) (σ : Assign Γ) :
    targetFactor t (flipWilson h σ) L v = targetFactor t σ L v := by
  unfold targetFactor
  congr 1
  dsimp only [targetFactorOn]
  apply wilsonPair_congr legs d1
  intro j
  apply flipWilson_cast
  simp [List.get_eq_getElem]

end DISFact.GE
