import DISFact.Graphs.BridgeLine

/-!
# Bridge layer (b4): internal spin sums along a chain ([R.15c.1], B61)

The Dirac sum [R.15c.1.h142] sums the internal spin labels of a DIS term over the assignments
that project to a target-spin assignment `σ`. This file turns that fibre sum into a sum over spin
functions `s : half-edges → Fin 4` that are free on the non-target half-edges with a spin label
and fixed (to `σ`'s labels) elsewhere ([R.15c.1.h166]–[R.15c.1.h168]), and proves the abstract
contraction rule behind the matrix product along a chain: summing the junction labels of an
alternating product of matrix entries gives the entry of the ordered matrix product
([R.15c.1.h169]–[R.15c.1.h171]). A label fixed by a `δ` (the identity line factor of a target
gluon line) is eliminated by [R.15c.1.h172].
-/

namespace DISFact

open Finset

variable {nf : ℕ}

namespace GE

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **[R.15c.1.h166] Free spin functions:** the spin functions equal to `s0` off the free set
`F`. -/
def freeSet (s0 : ι → Fin 4) (F : Finset ι) : Finset (ι → Fin 4) :=
  univ.filter fun s => ∀ h, h ∉ F → s h = s0 h

/-- **[R.15c.1.h166]** -/
theorem mem_freeSet {s0 s : ι → Fin 4} {F : Finset ι} :
    s ∈ freeSet s0 F ↔ ∀ h, h ∉ F → s h = s0 h := by
  simp [freeSet]

/-- **[R.15c.1.h166]** No free label: the one function `s0`. -/
theorem freeSet_empty (s0 : ι → Fin 4) : freeSet s0 ∅ = {s0} := by
  ext s
  simp [mem_freeSet, funext_iff]

/-- **[R.15c.1.h167] Summing one free label:** the sum over the free spin functions is the sum
over those with one label `e` fewer of the sum over the value at `e`. -/
theorem sum_freeSet_erase (s0 : ι → Fin 4) {F : Finset ι} {e : ι} (he : e ∈ F)
    (G : (ι → Fin 4) → ℂ) :
    ∑ s ∈ freeSet s0 F, G s =
      ∑ s ∈ freeSet s0 (F.erase e), ∑ x : Fin 4, G (Function.update s e x) := by
  refine Eq.trans ?_ (Finset.sum_product' (freeSet s0 (F.erase e)) Finset.univ
    (fun s x => G (Function.update s e x)))
  refine Finset.sum_nbij' (fun s => (Function.update s e (s0 e), s e))
    (fun p => Function.update p.1 e p.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_product]
    refine ⟨mem_freeSet.2 fun h hh => ?_, Finset.mem_univ _⟩
    by_cases hhe : h = e
    · rw [hhe]
      exact Function.update_self _ _ _
    · show Function.update s e (s0 e) h = s0 h
      rw [Function.update_of_ne hhe]
      exact mem_freeSet.1 hs h fun hF => hh (Finset.mem_erase.2 ⟨hhe, hF⟩)
  · intro p hp
    refine mem_freeSet.2 fun h hh => ?_
    have hhe : h ≠ e := fun h' => hh (h' ▸ he)
    rw [Function.update_of_ne hhe]
    exact mem_freeSet.1 (Finset.mem_product.1 hp).1 h fun hF => hh (Finset.mem_of_mem_erase hF)
  · intro s _
    dsimp only
    rw [Function.update_idem, Function.update_eq_self]
  · intro p hp
    have h0 : p.1 e = s0 e :=
      mem_freeSet.1 (Finset.mem_product.1 hp).1 e (Finset.notMem_erase e F)
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Function.update_idem, ← h0, Function.update_eq_self]
    · exact Function.update_self _ _ _
  · intro s _
    dsimp only
    rw [Function.update_idem, Function.update_eq_self]

/-- **[R.15c.1.h168] A label fixed by a `δ`:** summing a free label `e` against `δ(s e, μ)` sets
it to `μ`. -/
theorem sum_freeSet_delta (s0 : ι → Fin 4) {F : Finset ι} {e : ι} (he : e ∈ F) (μ : Fin 4)
    (K : (ι → Fin 4) → ℂ) :
    ∑ s ∈ freeSet s0 F, (if s e = μ then K s else 0) =
      ∑ s ∈ freeSet s0 (F.erase e), K (Function.update s e μ) := by
  rw [sum_freeSet_erase s0 he]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Function.update_self]

/-- **[R.15c.1.h169] Alternating product of matrix entries** along a path of junction labels:
for matrices `M₁ … M_m` (product order) and junctions `c₁ … c_{m−1}`,
`M₁[a, s c₁] · M₂[s c₁, s c₂] ⋯ M_m[s c_{m−1}, b]` (`0` when the lengths do not match). -/
noncomputable def pathProd (s : ι → Fin 4) :
    List (Matrix (Fin 4) (Fin 4) ℂ) → List ι → Fin 4 → Fin 4 → ℂ
  | [M], [], a, b => M a b
  | M :: Ms, c :: cs, a, b => M a (s c) * pathProd s Ms cs (s c) b
  | _, _, _, _ => 0

omit [Fintype ι] [DecidableEq ι] in
/-- **[R.15c.1.h169]** -/
theorem pathProd_cons_cons (s : ι → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (c : ι) (cs : List ι) (a b : Fin 4) :
    pathProd s (M :: Ms) (c :: cs) a b = M a (s c) * pathProd s Ms cs (s c) b := by
  cases Ms <;> rfl

omit [Fintype ι] in
/-- **[R.15c.1.h169]** The path product reads `s` only at the junctions. -/
theorem pathProd_update (s : ι → Fin 4) (e : ι) (x : Fin 4)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∀ (cs : List ι) (a b : Fin 4), e ∉ cs →
      pathProd (Function.update s e x) Ms cs a b = pathProd s Ms cs a b := by
  induction Ms with
  | nil => intro cs a b _; cases cs <;> rfl
  | cons M Ms ih =>
    intro cs a b he
    cases cs with
    | nil => cases Ms <;> rfl
    | cons c cs =>
      have hce : c ≠ e := fun h => he (h ▸ List.mem_cons_self ..)
      have hc : Function.update s e x c = s c := Function.update_of_ne hce _ _
      rw [pathProd_cons_cons, pathProd_cons_cons, hc, ih cs (s c) b fun h => he (List.mem_cons_of_mem _ h)]

/-- **[R.15c.1.h170] Contraction along a chain:** summing all junction labels (distinct, the free
set) of the alternating product [R.15c.1.h169] gives the entry `[a, b]` of the ordered product
`M₁ ⋯ M_m`. -/
theorem sum_freeSet_pathProd (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∀ (cs : List ι) (s0 : ι → Fin 4) (a b : Fin 4), cs.Nodup → cs.length + 1 = Ms.length →
      ∑ s ∈ freeSet s0 cs.toFinset, pathProd s Ms cs a b = Ms.prod a b := by
  induction Ms with
  | nil => intro cs s0 a b _ hl; simp at hl
  | cons M Ms ih =>
    intro cs s0 a b hnd hl
    cases cs with
    | nil =>
      cases Ms with
      | nil =>
        rw [List.toFinset_nil, freeSet_empty, Finset.sum_singleton, List.prod_singleton]
        rfl
      | cons _ _ => simp at hl
    | cons c cs =>
      rw [List.nodup_cons] at hnd
      rw [sum_freeSet_erase s0 (F := (c :: cs).toFinset) (e := c) (by simp), List.toFinset_cons,
        Finset.erase_insert (by simpa using hnd.1)]
      have hstep : ∀ s, ∑ x : Fin 4, pathProd (Function.update s c x) (M :: Ms) (c :: cs) a b =
          ∑ x : Fin 4, M a x * pathProd s Ms cs x b := by
        intro s
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pathProd_cons_cons, Function.update_self, pathProd_update s c x Ms cs x b hnd.1]
      rw [Finset.sum_congr rfl fun s _ => hstep s, Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [List.prod_cons, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih cs s0 x b hnd.2 (by simpa using hl)]

/-- **[R.15c.1.h171]** Extra free labels that the summand does not read multiply by `4`. Stated
for one label: a free label `e` outside the junctions of a path product. -/
theorem sum_freeSet_insert_unused (s0 : ι → Fin 4) {F : Finset ι} {e : ι} (he : e ∉ F)
    (G : (ι → Fin 4) → ℂ) (hG : ∀ s x, G (Function.update s e x) = G s) :
    ∑ s ∈ freeSet s0 (insert e F), G s = 4 * ∑ s ∈ freeSet s0 F, G s := by
  rw [sum_freeSet_erase s0 (Finset.mem_insert_self e F), Finset.erase_insert he]
  simp [hG, Finset.mul_sum]

/-- **[R.15c.1.h172] Labels fixed by `δ`s, then the chain:** with free labels `gl ++ cs`
(distinct), summing `∏_{g ∈ gl} δ(s g, μ g)` times a path product with junctions `cs` sums the
`δ`-labels away. -/
theorem sum_freeSet_deltas_pathProd (μ : ι → Fin 4) (cs : List ι)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (a b : Fin 4) :
    ∀ (gl : List ι) (s0 : ι → Fin 4), (gl ++ cs).Nodup →
      ∑ s ∈ freeSet s0 (gl ++ cs).toFinset,
          (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b =
        ∑ s ∈ freeSet s0 cs.toFinset, pathProd s Ms cs a b
  | [], s0, _ => by simp
  | g :: gl, s0, hnd => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have hsum : ∀ s : ι → Fin 4,
        ((g :: gl).map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b =
          if s g = μ g then
            (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b
          else 0 := by
      intro s
      rw [List.map_cons, List.prod_cons]
      split_ifs <;> ring
    simp only [List.cons_append, hsum]
    rw [sum_freeSet_delta s0 (F := (g :: (gl ++ cs)).toFinset) (by simp), List.toFinset_cons,
      Finset.erase_insert (by simpa using hnd.1)]
    have hg : ∀ s : ι → Fin 4,
        (gl.map fun g' => if Function.update s g (μ g) g' = μ g' then (1 : ℂ) else 0).prod *
            pathProd (Function.update s g (μ g)) Ms cs a b =
          (gl.map fun g' => if s g' = μ g' then (1 : ℂ) else 0).prod * pathProd s Ms cs a b := by
      intro s
      have hgl : (gl.map fun g' => if Function.update s g (μ g) g' = μ g' then (1 : ℂ) else 0) =
          gl.map fun g' => if s g' = μ g' then (1 : ℂ) else 0 := by
        refine List.map_congr_left fun g' hg' => ?_
        have hne : g' ≠ g := fun h => hnd.1 (List.mem_append_left _ (h ▸ hg'))
        rw [Function.update_of_ne hne]
      rw [hgl, pathProd_update s g (μ g) Ms cs a b
        fun h => hnd.1 (List.mem_append_right _ h)]
    simp only [hg]
    exact sum_freeSet_deltas_pathProd μ cs Ms a b gl s0 hnd.2

/-- **[R.15c.1.h172] Fibre-free form:** free labels `gl ++ cs`, the `δ`-labels `gl` set to `μ`,
the junction labels `cs` contracted: the entry `[a, b]` of the ordered product. -/
theorem sum_freeSet_deltas_pathProd_eq_prod (μ : ι → Fin 4) (cs gl : List ι)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (a b : Fin 4) (s0 : ι → Fin 4)
    (hnd : (gl ++ cs).Nodup) (hl : cs.length + 1 = Ms.length) :
    ∑ s ∈ freeSet s0 (gl ++ cs).toFinset,
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b =
      Ms.prod a b := by
  rw [sum_freeSet_deltas_pathProd μ cs Ms a b gl s0 hnd,
    sum_freeSet_pathProd Ms cs s0 a b (List.nodup_append.1 hnd).2.1 hl]

end Abstract

variable {Γ : CutGraph nf}

/-- **[R.15c.1.h166] Species with a spin label:** quarks, antiquarks and gluons. -/
def isSpinful : FieldKind nf → Bool
  | .quark _ => true
  | .antiquark _ => true
  | .gluon => true
  | _ => false

/-- **[R.15c.1.h166]** Inverse of `spin4` on the species with a spin label. -/
def ofSpin4 : (f : FieldKind nf) → Fin 4 → f.spinIdx
  | .quark _, i => i
  | .antiquark _, i => i
  | .gluon, i => i
  | .ghost, _ => ()
  | .antighost, _ => ()
  | .eikonal, _ => ()

/-- **[R.15c.1.h166]** -/
theorem ofSpin4_spin4 (f : FieldKind nf) (x : f.spinIdx) : ofSpin4 f (spin4 f x) = x := by
  cases f <;> rfl

/-- **[R.15c.1.h166]** -/
theorem spin4_ofSpin4 (f : FieldKind nf) (hf : isSpinful f = true) (i : Fin 4) :
    spin4 f (ofSpin4 f i) = i := by
  cases f <;> first | rfl | simp [isSpinful] at hf

/-- **[R.15c.1.h166]** -/
theorem spin4_of_not_spinful (f : FieldKind nf) (hf : isSpinful f = false) (x : f.spinIdx) :
    spin4 f x = 0 := by
  cases f <;> first | rfl | simp [isSpinful] at hf

/-- **[R.15c.1.h166] Spin function** of an assignment: the `Fin 4` label at every half-edge. -/
def spinOf (σ : Assign Γ) : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1

/-- **[R.15c.1.h166] Free half-edges:** off the target, with a spin label. -/
def freeHE : Finset (Fin Γ.g.nH) :=
  univ.filter fun h => Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ isSpinful (Γ.g.field h) = true

/-- **[R.15c.1.h166]** The assignment with spin function `s` off the target and `σ`'s labels
elsewhere. -/
def liftSpin (σ : Assign Γ) (s : Fin Γ.g.nH → Fin 4) : Assign Γ := fun h =>
  if Γ.g.kind (Γ.g.vtx h) = .target then σ h else (ofSpin4 (Γ.g.field h) (s h), (σ h).2)

/-- **[R.15c.1.h167] The fibre of `tgtProj` as free spin functions:** for a target-spin
assignment `σ`, a sum over the assignments projecting to `σ` of a summand that reads only their
spin function is the sum over the spin functions free on [R.15c.1.h166] `freeHE` and equal to
`σ`'s elsewhere. -/
theorem sum_fibre_eq_sum_freeSet (σ : Assign Γ) (hσ : tgtSpinOnly σ) (F : Assign Γ → ℂ)
    (G : (Fin Γ.g.nH → Fin 4) → ℂ) (hFG : ∀ σ', tgtProj σ' = σ → F σ' = G (spinOf σ')) :
    ∑ σ' ∈ univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), F σ' =
      ∑ s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)), G s := by
  refine Finset.sum_nbij' spinOf (liftSpin σ) ?_ ?_ ?_ ?_ ?_
  · intro σ' hσ'
    have hp : tgtProj σ' = σ := (Finset.mem_filter.1 hσ').2
    refine mem_freeSet.2 fun h hh => ?_
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · simp only [spinOf]
      rw [← hp, tgtProj_of_target σ' ht]
    · have hs : isSpinful (Γ.g.field h) = false := by
        simpa [freeHE, ht] using hh
      simp only [spinOf, spin4_of_not_spinful _ hs]
  · intro s _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    conv_rhs => rw [← tgtProj_eq_self hσ]
    funext h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · simp [tgtProj, liftSpin, ht]
    · simp [tgtProj, liftSpin, ht]
  · intro σ' hσ'
    have hp : tgtProj σ' = σ := (Finset.mem_filter.1 hσ').2
    funext h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · simp only [liftSpin, ht, ↓reduceIte]
      rw [← hp, tgtProj_of_target σ' ht]
    · simp only [liftSpin, ht, ↓reduceIte, spinOf, ofSpin4_spin4]
      rw [← hp, tgtProj_snd]
  · intro s hs
    funext h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · have := mem_freeSet.1 hs h (by simp [freeHE, ht])
      simp only [spinOf, liftSpin, ht, ↓reduceIte] at this ⊢
      exact this.symm
    · cases hsp : isSpinful (Γ.g.field h)
      · have := mem_freeSet.1 hs h (by simp [freeHE, ht, hsp])
        simp only [spinOf, liftSpin, ht, ↓reduceIte, spin4_of_not_spinful _ hsp] at this ⊢
        exact this.symm
      · simp only [spinOf, liftSpin, ht, ↓reduceIte, spin4_ofSpin4 _ hsp]
  · intro σ' hσ'
    exact hFG σ' (Finset.mem_filter.1 hσ').2

end GE

end DISFact
