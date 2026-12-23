import DISFact.Assembly.VertexClass
import DISFact.Assembly.CtGraphsRegroup

/-!
# [R.15a.3.p2] at `k = 2`: the vertex labelling classes are disjoint (ladder V8 of B62)

The four vertex skeletons of a flavor are told apart by their `qqg` target leg (side and field),
and from the `ctCurrent` handbags by its kind, as [R.15a.3.p2f.h26].
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2.v18]** The four vertex skeletons of flavor `f`. -/
def repVtx (f : Fin nf) : Fin 4 → CutGraph nf
  | 0 => vertexLeft f
  | 1 => antiVertexLeft f
  | 2 => vertexRight f
  | 3 => antiVertexRight f

/-- **[R.15a.3.p2.v18]** The side of the `qqg` target leg of `repVtx f c`. -/
def vSide : Fin 4 → Bool
  | 0 | 1 => true
  | 2 | 3 => false

/-- **[R.15a.3.p2.v18]** The field of the `qqg` vertex's half-edge paired to the target in
`repVtx f c`. -/
def vField (f : Fin nf) : Fin 4 → FieldKind nf
  | 0 | 3 => .antiquark f
  | 1 | 2 => .quark f

/-- **[R.15a.3.p2.v19]** Each vertex skeleton has its `qqg` target leg. -/
theorem hasCtLeg_repVtx (f : Fin nf) (c : Fin 4) :
    HasCtLeg (repVtx f c) (.qqg f) (vSide c) (vField f c) := by
  match c with
  | 0 => exact ⟨(3 : Fin 12), rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨(3 : Fin 12), rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨(2 : Fin 12), rfl, rfl, rfl, rfl⟩
  | 3 => exact ⟨(2 : Fin 12), rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v20]** The only `qqg` target leg of a vertex skeleton is its own. -/
theorem hasCtLeg_repVtx_qqg {f g : Fin nf} {c : Fin 4} {s : Bool} {a : FieldKind nf}
    (h : HasCtLeg (repVtx f c) (.qqg g) s a) : g = f ∧ s = vSide c ∧ a = vField f c := by
  obtain ⟨e, he, rfl, ht, rfl⟩ := h
  match c with
  | 0 | 1 | 2 | 3 =>
    fin_cases e <;> simp_all [repVtx, vSide, vField, FieldKind.dual]

/-- **[R.15a.3.p2.v21]** The `ctCurrent` (and `ctQuark`) handbags have no `qqg` target leg. -/
theorem not_hasCtLeg_repAll_qqg {f g : Fin nf} {c : Fin 8} {s : Bool} {a : FieldKind nf} :
    ¬ HasCtLeg (repAll f c) (.qqg g) s a := by
  rintro ⟨e, he, -, -, -⟩
  match c with
  | 0 | 1 | 4 | 5 => fin_cases e <;> simp_all [repAll]
  | 2 | 3 | 6 | 7 => fin_cases e <;> simp_all [repAll]

/-- **[R.15a.3.p2.v22]** `HasCtLeg` transports to the labellings. -/
theorem hasCtLeg_of_mem_labellings {Γ₀ Γ : CutGraph nf} (hΓ : Γ ∈ labellings Γ₀)
    (k : VertexKind nf) (s : Bool) (a : FieldKind nf) : HasCtLeg Γ k s a ↔ HasCtLeg Γ₀ k s a := by
  classical
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  exact hasCtLeg_relabel _ _ _ k s a

/-- **[R.15a.3.p2.v23]** Labelling classes of different vertex skeletons are disjoint. -/
theorem eq_of_mem_labellings_repVtx {Γ : CutGraph nf} {f f' : Fin nf} {c c' : Fin 4}
    (h : Γ ∈ labellings (repVtx f c)) (h' : Γ ∈ labellings (repVtx f' c')) :
    f' = f ∧ c' = c := by
  obtain ⟨h1, h2, h3⟩ := hasCtLeg_repVtx_qqg ((hasCtLeg_of_mem_labellings h' _ _ _).mp
    ((hasCtLeg_of_mem_labellings h _ _ _).mpr (hasCtLeg_repVtx f c)))
  refine ⟨h1.symm, ?_⟩
  subst h1
  fin_cases c <;> fin_cases c' <;> simp_all [vSide, vField]

/-- **[R.15a.3.p2.v24]** A vertex labelling class is disjoint from the counterterm handbags'
classes. -/
theorem not_mem_labellings_repAll_of_repVtx {Γ : CutGraph nf} {f f' : Fin nf} {c : Fin 4}
    {c' : Fin 8} (h : Γ ∈ labellings (repVtx f c)) : Γ ∉ labellings (repAll f' c') := fun h' =>
  not_hasCtLeg_repAll_qqg ((hasCtLeg_of_mem_labellings h' _ _ _).mp
    ((hasCtLeg_of_mem_labellings h _ _ _).mpr (hasCtLeg_repVtx f c)))

end DISFact.CtGraphs
