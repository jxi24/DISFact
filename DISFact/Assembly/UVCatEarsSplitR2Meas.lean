import DISFact.Assembly.UVCatEarsSplitR2Unif

/-!
# [R.15a.3.E.h2y13ap]–[R.15a.3.E.h2y13av] Measurability of the N1 split coefficients (B67)

The coefficients [R.15a.3.E.h2y13am] `mcdCoeff t N H η j` are fixed linear combinations of values of
the evaluator at integer `d ≥ 5`. Here: for a measurable family `x ↦ (H x, η x)` with constant `dir`
and `extra = true`, the chain entries are measurable, and the coefficients are a.e. strongly
measurable as soon as the target factors are.

The flat-line pipeline [N.E2] only branches on the shape of a word (labels, number of `l̸_ε`) and on
`c ≠ 0`. A family of flat lines of constant shape is a list of terms with coefficients in
measurable functions and atoms in measurable vector functions, evaluated at `x`; the pipeline
commutes with this evaluation ([R.15a.3.E.h2y13aq], [R.15a.3.E.h2y13ar]).
-/

open MeasureTheory

namespace DISFact

namespace Chain

variable {V W : Type*}

/-! ### [R.15a.3.E.h2y13ap] The pipeline commutes with maps of the slashed vectors -/

/-- **[R.15a.3.E.h2y13ap]** Map of the slashed vector of an atom. -/
def Atom.mapV (m : V → W) : Atom V → Atom W
  | .vec v => .vec (m v)
  | .idx k => .idx k
  | .lT => .lT

variable (m : V → W)

/-- **[R.15a.3.E.h2y13ap]** -/
theorem Atom.isLT_mapV (a : Atom V) : (a.mapV m).isLT = a.isLT := by cases a <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem Atom.hasLabel_mapV (k : ℕ) (a : Atom V) : (a.mapV m).hasLabel k = a.hasLabel k := by
  cases a <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem Atom.label?_mapV (a : Atom V) : (a.mapV m).label? = a.label? := by cases a <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem filterMap_label?_mapV (w : List (Atom V)) :
    (w.map (Atom.mapV m)).filterMap Atom.label? = w.filterMap Atom.label? := by
  rw [List.filterMap_map]
  exact congrArg (fun f => List.filterMap f w) (funext fun a => a.label?_mapV m)

/-- **[R.15a.3.E.h2y13ap]** -/
theorem ltCount_mapV (w : List (Atom V)) : ltCount (w.map (Atom.mapV m)) = ltCount w := by
  unfold ltCount
  rw [List.countP_map]
  exact congrArg (fun f => List.countP f w) (funext fun a => a.isLT_mapV m)

/-- **[R.15a.3.E.h2y13ap]** -/
theorem labelFree_mapV (w : List (Atom V)) : labelFree (w.map (Atom.mapV m)) = labelFree w := by
  unfold labelFree
  rw [List.all_map]
  exact congrArg (fun f => List.all w f) (funext fun a => by cases a <;> rfl)

/-- **[R.15a.3.E.h2y13ap]** -/
theorem splitAux_mapV (k : ℕ) (w : List (Atom V)) :
    splitAux k (w.map (Atom.mapV m)) =
      (splitAux k w).map fun p => (p.1.map (Atom.mapV m), p.2.map (Atom.mapV m)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splitAux, Atom.hasLabel_mapV, ih]
    split_ifs
    · rfl
    · cases splitAux k w <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem splitLT_mapV (w : List (Atom V)) :
    splitLT (w.map (Atom.mapV m)) =
      (splitLT w).map fun p => (p.1.map (Atom.mapV m), p.2.map (Atom.mapV m)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splitLT, Atom.isLT_mapV, ih]
    split_ifs
    · rfl
    · cases splitLT w <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem splitPair_mapV (k : ℕ) (w : List (Atom V)) :
    splitPair k (w.map (Atom.mapV m)) = (splitPair k w).map fun p =>
      (p.1.map (Atom.mapV m), p.2.1.map (Atom.mapV m), p.2.2.map (Atom.mapV m)) := by
  unfold splitPair
  rw [splitAux_mapV]
  rcases splitAux k w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some, splitAux_mapV]
    cases splitAux k s <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem splitLT2_mapV (w : List (Atom V)) :
    splitLT2 (w.map (Atom.mapV m)) = (splitLT2 w).map fun p =>
      (p.1.map (Atom.mapV m), p.2.1.map (Atom.mapV m), p.2.2.map (Atom.mapV m)) := by
  unfold splitLT2
  rw [splitLT_mapV]
  rcases splitLT w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some, splitLT_mapV]
    cases splitLT s <;> rfl

/-- **[R.15a.3.E.h2y13ap]** -/
theorem cpairRev_mapV (d : ℂ) (w : List (Atom V)) :
    cpairRev d (w.map (Atom.mapV m)) =
      (cpairRev d w).map fun t => (t.1, t.2.map (Atom.mapV m)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, cpairRev, ih, List.map_map, List.map_reverse]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    simp

/-! ### [R.15a.3.E.h2y13aq] Terms with measurable coefficients and vectors -/

/-- **[R.15a.3.E.h2y13aq]** A flat term whose coefficient and slashed vectors are measurable
functions on `X`. -/
abbrev MTerm (X : Type*) [MeasurableSpace X] :=
  {c : X → ℂ // Measurable c} × List (Atom {v : X → Fin 4 → ℂ // Measurable v})

variable {X : Type*} [MeasurableSpace X]

/-- **[R.15a.3.E.h2y13aq]** Value at `x` of the atoms of a measurable term. -/
def atomsAt (x : X) (w : List (Atom {v : X → Fin 4 → ℂ // Measurable v})) :
    List (Atom (Fin 4 → ℂ)) :=
  w.map (Atom.mapV fun v => v.1 x)

/-- **[R.15a.3.E.h2y13aq]** Value at `x` of a measurable term. -/
def MTerm.at (x : X) (s : MTerm X) : FTerm (Fin 4 → ℂ) := (s.1.1 x, atomsAt x s.2)

/-- **[R.15a.3.E.h2y13aq]** A family of flat lines of constant shape with measurable entries. -/
def MShape (F : X → List (FTerm (Fin 4 → ℂ))) : Prop :=
  ∃ L : List (MTerm X), ∀ x, F x = L.map (MTerm.at x)

/-- **[R.15a.3.E.h2y13aq]** [N.U8] `elimN` maps a measurable term to finitely many. -/
theorem elimN_at (d : ℂ) : ∀ (n : ℕ) (s : MTerm X),
    ∃ L : List (MTerm X), ∀ x, elimN d n (s.at x) = L.map (MTerm.at x)
  | 0, s => ⟨[s], fun _ => rfl⟩
  | n + 1, s => by
    have ih₀ : ∀ s : MTerm X, ∃ L : List (MTerm X), ∀ x, elimN d n (s.at x) = L.map (MTerm.at x) :=
      elimN_at d n
    choose ih hih using ih₀
    have hp : ∀ x, pickLabel (s.at x).2 = pickLabel s.2 := fun x => by
      simp only [pickLabel, MTerm.at, atomsAt, filterMap_label?_mapV]
    rcases h : pickLabel s.2 with _ | a
    · exact ⟨[s], fun x => by simp only [elimN, hp, h]; rfl⟩
    rcases hs : splitPair a s.2 with _ | ⟨L, M, R⟩
    · refine ⟨ih s, fun x => ?_⟩
      have : splitPair a (s.at x).2 = none := by
        simp only [MTerm.at, atomsAt, splitPair_mapV, hs, Option.map_none]
      simp only [elimN, hp, h, elimTerm, this, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hih]
    · refine ⟨((cpair d M).map fun t' => ((⟨fun x => s.1.1 x * t'.1,
        s.1.2.mul_const _⟩, L ++ t'.2 ++ R) : MTerm X)).flatMap ih, fun x => ?_⟩
      have : splitPair a (s.at x).2 = some (atomsAt x L, atomsAt x M, atomsAt x R) := by
        simp only [MTerm.at, atomsAt, splitPair_mapV, hs, Option.map_some]
      simp only [elimN, hp, h, elimTerm, this]
      have hc : cpair d (atomsAt x M) = (cpair d M).map fun t => (t.1, atomsAt x t.2) := by
        unfold cpair atomsAt
        rw [← List.map_reverse, cpairRev_mapV]
      rw [hc, List.map_map, List.flatMap_map, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun t _ => ?_
      rw [← hih]
      simp [MTerm.at, atomsAt]

/-- **[R.15a.3.E.h2y13aq]** [N.U8] on a list of measurable terms. -/
theorem flatMap_elimN_at (d : ℂ) (L : List (MTerm X)) : ∃ L' : List (MTerm X), ∀ x,
    ((L.map (MTerm.at x)).flatMap fun t => elimN d t.2.length t) = L'.map (MTerm.at x) := by
  choose f hf using fun s : MTerm X => elimN_at d s.2.length s
  refine ⟨L.flatMap f, fun x => ?_⟩
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  rw [← hf]
  simp [MTerm.at, atomsAt]

/-- **[R.15a.3.E.h2y13aq]** [N.E1] `cdrTermEps` on a measurable term. -/
theorem cdrTermEps_at (n nb e₁ e₂ : Fin 4 → ℂ) (d : ℂ) (s : MTerm X) :
    ∃ O : Option (List (MTerm X) × List (MTerm X)), ∀ x, cdrTermEps n nb e₁ e₂ d (s.at x) =
      O.map fun p => (p.1.map (MTerm.at x), p.2.map (MTerm.at x)) := by
  have hc : ∀ x, ltCount (s.at x).2 = ltCount s.2 := fun x => ltCount_mapV _ _
  by_cases h0 : ltCount s.2 = 0
  · exact ⟨some ([s], []), fun x => by simp only [cdrTermEps, hc, h0, ite_true]; rfl⟩
  by_cases h1 : ltCount s.2 % 2 = 1
  · exact ⟨some ([], []), fun x => by
      simp only [cdrTermEps, hc, ite_eq_right h0, ite_eq_left h1]; rfl⟩
  by_cases h2 : ltCount s.2 = 2
  · rcases hs : splitLT2 s.2 with _ | ⟨L, M, R⟩
    · refine ⟨none, fun x => ?_⟩
      have : splitLT2 (s.at x).2 = none := by
        simp only [MTerm.at, atomsAt, splitLT2_mapV, hs, Option.map_none]
      simp only [cdrTermEps, hc, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, this]; rfl
    · let k (v : Fin 4 → ℂ) : Atom {v : X → Fin 4 → ℂ // Measurable v} :=
        .vec ⟨fun _ => v, measurable_const⟩
      let c : {c : X → ℂ // Measurable c} := ⟨fun x => s.1.1 x / (d - 4), s.1.2.div_const _⟩
      let c' : {c : X → ℂ // Measurable c} := ⟨fun x => -(s.1.1 x / (d - 4)), c.2.neg⟩
      let i : Atom {v : X → Fin 4 → ℂ // Measurable v} := .idx (freshLabel s.2)
      refine ⟨some ([], [(c, L ++ i :: (M ++ i :: R)), (c', L ++ k n :: (M ++ k nb :: R)),
        (c', L ++ k nb :: (M ++ k n :: R)), (c, L ++ k e₁ :: (M ++ k e₁ :: R)),
        (c, L ++ k e₂ :: (M ++ k e₂ :: R))]), fun x => ?_⟩
      have h' : splitLT2 (s.at x).2 = some (atomsAt x L, atomsAt x M, atomsAt x R) := by
        simp only [MTerm.at, atomsAt, splitLT2_mapV, hs, Option.map_some]
      have hf : freshLabel (s.at x).2 = freshLabel s.2 := by
        simp only [freshLabel, MTerm.at, atomsAt, filterMap_label?_mapV]
      simp only [cdrTermEps, hc, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, h', hf]
      simp [MTerm.at, atomsAt, Atom.mapV, k, i, c, c']
  · exact ⟨none, fun x => by
      simp only [cdrTermEps, hc, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; rfl⟩

/-- **[R.15a.3.E.h2y13aq]** [N.E1] on a list of measurable terms. -/
theorem mapM_cdrTermEps_at (n nb e₁ e₂ : Fin 4 → ℂ) (d : ℂ) : ∀ L : List (MTerm X),
    ∃ O : Option (List (List (MTerm X) × List (MTerm X))), ∀ x,
      (L.map (MTerm.at x)).mapM (cdrTermEps n nb e₁ e₂ d) =
        O.map (List.map fun p => (p.1.map (MTerm.at x), p.2.map (MTerm.at x)))
  | [] => ⟨some [], fun _ => rfl⟩
  | s :: L => by
    obtain ⟨O, hO⟩ := cdrTermEps_at n nb e₁ e₂ d s
    obtain ⟨O', hO'⟩ := mapM_cdrTermEps_at n nb e₁ e₂ d L
    refine ⟨O.bind fun p => O'.map fun ps => p :: ps, fun x => ?_⟩
    rw [List.map_cons, List.mapM_cons, hO, hO']
    cases O <;> cases O' <;> rfl

/-- **[R.15a.3.E.h2y13aq]** [N.E2] on a list of measurable terms: the outcome has constant shape. -/
theorem uncrossSplitEps_at (n nb e₁ e₂ : Fin 4 → ℂ) (d : ℂ) (L : List (MTerm X)) :
    ∃ O : Option (List (MTerm X) × List (MTerm X)),
      (∀ p ∈ O, ∀ s ∈ p.1 ++ p.2, labelFree s.2 = true) ∧
      ∀ x, uncrossSplitEps n nb e₁ e₂ d (L.map (MTerm.at x)) =
        O.map fun p => (p.1.map (MTerm.at x), p.2.map (MTerm.at x)) := by
  obtain ⟨O, hO⟩ := mapM_cdrTermEps_at n nb e₁ e₂ d L
  rcases O with _ | ps
  · exact ⟨none, by simp, fun x => by simp only [uncrossSplitEps, hO, Option.map_none]⟩
  obtain ⟨L₀, h0⟩ := flatMap_elimN_at d (ps.map Prod.fst).flatten
  obtain ⟨L₁, h1⟩ := flatMap_elimN_at d (ps.map Prod.snd).flatten
  have hfl : ∀ x, (((L₀.map (MTerm.at x)) ++ L₁.map (MTerm.at x)).all fun t => labelFree t.2) =
      (L₀ ++ L₁).all fun s => labelFree s.2 := fun x => by
    rw [← List.map_append, List.all_map]
    exact congrArg (fun f => List.all (L₀ ++ L₁) f) (funext fun s => labelFree_mapV _ _)
  have e : ∀ x, uncrossSplitEps n nb e₁ e₂ d (L.map (MTerm.at x)) =
      if (L₀ ++ L₁).all (fun s => labelFree s.2) then
        some (L₀.map (MTerm.at x), L₁.map (MTerm.at x)) else none := fun x => by
    simp only [uncrossSplitEps, hO, Option.map_some, ← hfl x, ← h0, ← h1, List.map_flatten,
      List.map_map]
    rfl
  by_cases h : (L₀ ++ L₁).all (fun s => labelFree s.2) = true
  · refine ⟨some (L₀, L₁), ?_, fun x => by rw [e, ite_eq_left h]; rfl⟩
    intro p hp s hs
    obtain rfl : (L₀, L₁) = p := by simpa using hp
    exact List.all_eq_true.1 h s hs
  · exact ⟨none, by simp, fun x => by rw [e, ite_eq_right h]; rfl⟩

/-! ### [R.15a.3.E.h2y13ar] Measurability of the reduced flat line -/

/-- **[R.15a.3.E.h2y13ar]** Entries of `γ(v)` are measurable in `v`. -/
theorem measurable_γ_apply (i j : Fin 4) : Measurable fun v : Fin 4 → ℂ => DiracModel4.γ v i j :=
  ((Matrix.entryLinearMap ℂ ℂ i j).comp DiracModel4.γ).continuous_of_finiteDimensional.measurable

/-- **[R.15a.3.E.h2y13ar]** -/
theorem measurable_prod_γ (w : List (Atom {v : X → Fin 4 → ℂ // Measurable v})) :
    ∀ i j, Measurable fun x =>
      ((atomsAt x w).map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod i j := by
  induction w with
  | nil => intro i j; exact measurable_const
  | cons a w ih =>
    intro i j
    simp only [atomsAt, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ (ih k j)
    rcases a with v | k' | _
    · exact (measurable_γ_apply i k).comp v.2
    · exact measurable_const (a := DiracModel4.γ 0 i k)
    · exact measurable_const (a := DiracModel4.γ 0 i k)

/-- **[R.15a.3.E.h2y13ar]** The value of label-free measurable terms is measurable. -/
theorem measurable_toWord_eval (d : ℂ) (L : List (MTerm X)) (h : ∀ s ∈ L, labelFree s.2 = true)
    (i j : Fin 4) :
    Measurable fun x => (toWord (L.map (MTerm.at x))).eval (DiracModelD.rules d) i j := by
  have e : ∀ x, (toWord (L.map (MTerm.at x))).eval (DiracModelD.rules d) =
      (L.map fun s => s.1.1 x •
        ((atomsAt x s.2).map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum := by
    intro x
    rw [eval_toWord _ (fun _ => 0) 0 _ (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact (labelFree_mapV _ _).trans (h s hs))]
    simp only [fsum, wordEnv, rules_γ, List.map_map]
    rfl
  simp only [e]
  clear h e
  induction L with
  | nil => exact measurable_const
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (s.1.2.mul (measurable_prod_γ s.2 i j)).add ih

/-- **[R.15a.3.E.h2y13ar]** Removing the zero terms keeps measurability: a function of the line that
is measurable on every measurable line is measurable on the filtered lines. -/
theorem measurable_filter_ne_zero : ∀ (L : List (MTerm X)) (g : X → List (FTerm (Fin 4 → ℂ)) → ℂ),
    (∀ L : List (MTerm X), Measurable fun x => g x (L.map (MTerm.at x))) →
    Measurable fun x => g x ((L.map (MTerm.at x)).filter fun t => decide (t.1 ≠ 0))
  | [], _, hg => hg []
  | s :: L, g, hg => by
    classical
    have h1 := measurable_filter_ne_zero L (fun x l => g x (s.at x :: l)) fun L' => hg (s :: L')
    have h2 := measurable_filter_ne_zero L g hg
    have hs : MeasurableSet {x | s.1.1 x ≠ 0} := (s.1.2 (measurableSet_singleton 0)).compl
    have h3 := @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) hs h1 h2
    convert h3 using 1
    funext x
    by_cases h : s.1.1 x = 0
    · simp [MTerm.at, h]
    · simp [MTerm.at, h]

/-- **[R.15a.3.E.h2y13ar] The reduced flat line is measurable:** for a measurable family of flat
lines of constant shape and measurable `l_reg²`, every entry of [GE.E24g] `flatMatD` in the scheme
`r = 2` is measurable, at every `d`. -/
theorem _root_.DISFact.GE.measurable_flatMatD {nf : ℕ} {Γ : CutGraph nf} {H : X → GE.HardSplit Γ}
    (hx : ∀ x, (H x).extra = true) (hl : Measurable fun x => (H x).lsq) (d : ℂ)
    {ts : X → List (FTerm (Fin 4 → ℂ))} (hts : MShape ts) (i j : Fin 4) :
    Measurable fun x => GE.flatMatD (H x) d (ts x) i j := by
  obtain ⟨L, hL⟩ := hts
  let red : X → List (FTerm (Fin 4 → ℂ)) → ℂ := fun x l =>
    (match uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d l with
      | some (w₀, w₁) => (toWord w₀).eval (DiracModelD.rules d) +
          ((H x).lsq : ℂ) • (toWord w₁).eval (DiracModelD.rules d)
      | none => (0 : Matrix (Fin 4) (Fin 4) ℂ)) i j
  have key : ∀ L : List (MTerm X), Measurable fun x => red x (L.map (MTerm.at x)) := by
    intro L
    obtain ⟨O, hf, hO⟩ := uncrossSplitEps_at FourD.nP FourD.nM FourD.e1 FourD.e2 d L
    simp only [red, hO]
    rcases O with _ | ⟨L₀, L₁⟩
    · exact measurable_const
    have hf' := hf _ rfl
    simp only [Option.map_some, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (measurable_toWord_eval d L₀ (fun s hs => hf' s (List.mem_append_left _ hs)) i j).add
      ((Complex.measurable_ofReal.comp hl).mul
        (measurable_toWord_eval d L₁ (fun s hs => hf' s (List.mem_append_right _ hs)) i j))
  convert measurable_filter_ne_zero L red key using 1
  funext x
  simp only [red, GE.flatMatD, hx, hL, ↓reduceIte]
  rfl

/-! ### [R.15a.3.E.h2y13as] Closure of the constant-shape families -/

namespace MShape

/-- **[R.15a.3.E.h2y13as]** -/
theorem const (l : List (FTerm (Fin 4 → ℂ))) : MShape fun _ : X => l := by
  refine ⟨l.map fun t => (⟨fun _ => t.1, measurable_const⟩,
    t.2.map (Atom.mapV fun v => ⟨fun _ => v, measurable_const⟩)), fun x => ?_⟩
  rw [List.map_map]
  conv_lhs => rw [← List.map_id l]
  refine List.map_congr_left fun t _ => Prod.ext rfl ?_
  simp only [Function.comp, MTerm.at, atomsAt, List.map_map, id]
  conv_lhs => rw [← List.map_id t.2]
  exact List.map_congr_left fun a _ => by cases a <;> rfl

/-- **[R.15a.3.E.h2y13as]** -/
theorem append {F G : X → List (FTerm (Fin 4 → ℂ))} (hF : MShape F) (hG : MShape G) :
    MShape fun x => F x ++ G x := by
  obtain ⟨L, hL⟩ := hF
  obtain ⟨M, hM⟩ := hG
  exact ⟨L ++ M, fun x => by beta_reduce; rw [hL, hM, List.map_append]⟩

/-- **[R.15a.3.E.h2y13as]** -/
theorem fsmul {c : X → ℂ} (hc : Measurable c) {F : X → List (FTerm (Fin 4 → ℂ))}
    (hF : MShape F) : MShape fun x => GE.fsmul (c x) (F x) := by
  obtain ⟨L, hL⟩ := hF
  refine ⟨L.map fun s : MTerm X => ((⟨fun x => c x * s.1.1 x, hc.mul s.1.2⟩, s.2) : MTerm X),
    fun x => ?_⟩
  beta_reduce
  rw [hL, GE.fsmul, List.map_map, List.map_map]
  rfl

/-- **[R.15a.3.E.h2y13as]** -/
theorem fmul {F G : X → List (FTerm (Fin 4 → ℂ))} (hF : MShape F) (hG : MShape G) :
    MShape fun x => GE.fmul (F x) (G x) := by
  obtain ⟨L, hL⟩ := hF
  obtain ⟨M, hM⟩ := hG
  refine ⟨L.flatMap fun s : MTerm X => M.map fun u : MTerm X =>
    ((⟨fun x => s.1.1 x * u.1.1 x, s.1.2.mul u.1.2⟩, s.2 ++ u.2) : MTerm X), fun x => ?_⟩
  beta_reduce
  rw [hL, hM, GE.fmul, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp [MTerm.at, atomsAt]

/-- **[R.15a.3.E.h2y13as]** -/
theorem flatMap {ι : Type*} (l : List ι) {F : ι → X → List (FTerm (Fin 4 → ℂ))}
    (hF : ∀ i, MShape (F i)) : MShape fun x => l.flatMap fun i => F i x := by
  choose L hL using hF
  exact ⟨l.flatMap L, fun x => by
    rw [List.map_flatMap]; exact List.flatMap_congr fun i _ => hL i x⟩

/-- **[R.15a.3.E.h2y13as]** -/
theorem foldr_fmul : ∀ Ls : List {F : X → List (FTerm (Fin 4 → ℂ)) // MShape F},
    MShape fun x => (Ls.map fun F => F.1 x).foldr GE.fmul GE.fone
  | [] => const _
  | F :: Ls => fmul F.2 (foldr_fmul Ls)

/-- **[R.15a.3.E.h2y13as]** -/
theorem ite {c : Prop} [Decidable c] {F G : X → List (FTerm (Fin 4 → ℂ))} (hF : MShape F)
    (hG : MShape G) : MShape fun x => if c then F x else G x := by
  by_cases h : c
  · simpa only [h, ite_true] using hF
  · simpa only [h, ite_false] using hG

/-- **[R.15a.3.E.h2y13as]** -/
theorem photonSubst (n : ℕ) (ρ : Fin 4) {F : X → List (FTerm (Fin 4 → ℂ))} (hF : MShape F) :
    MShape fun x => GE.photonSubst n ρ (F x) := by
  obtain ⟨L, hL⟩ := hF
  refine ⟨L.map fun s => (s.1, s.2.map fun a => match a with
    | .idx k => if k = n then .vec ⟨fun _ => basisSlot ρ, measurable_const⟩ else .idx k
    | a => a), fun x => ?_⟩
  beta_reduce
  rw [hL, GE.photonSubst, List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => Prod.ext rfl ?_
  simp only [Function.comp, MTerm.at, atomsAt, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  rcases a with v | k | _
  · rfl
  · simp only [Function.comp, Atom.mapV]
    split_ifs <;> rfl
  · rfl

end MShape

end Chain

namespace GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {X : Type*} [MeasurableSpace X]

/-- **[R.15a.3.E.h2y13as]** A family of light-cone vectors with measurable components. -/
structure MLC (k : X → LC) : Prop where
  /-- plus component -/
  plus : Measurable fun x => (k x).plus
  /-- minus component -/
  minus : Measurable fun x => (k x).minus
  /-- transverse components -/
  perp : Measurable fun x => (k x).perp

/-- **[R.15a.3.E.h2y13as]** -/
theorem MLC.const (k : LC) : MLC fun _ : X => k :=
  ⟨measurable_const, measurable_const, measurable_const⟩

/-- **[R.15a.3.E.h2y13as]** -/
theorem MLC.dot {k l : X → LC} (hk : MLC k) (hl : MLC l) :
    Measurable fun x => (LC.dot (k x) (l x) : ℂ) :=
  Complex.measurable_ofReal.comp
    (((hk.plus.mul hl.minus).add (hk.minus.mul hl.plus)).sub (hk.perp.inner hl.perp))

/-- **[R.15a.3.E.h2y13as]** -/
theorem MLC.neg {k : X → LC} (hk : MLC k) : MLC fun x => lcNeg (k x) :=
  ⟨hk.plus.neg, hk.minus.neg, hk.perp.neg⟩

/-- **[R.15a.3.E.h2y13as]** Eikonal denominators. -/
theorem MLC.one_div_dot {k : X → LC} (hk : MLC k) (n : LC) :
    Measurable fun x => (1 / (LC.dot n (k x) : ℂ)) := by
  have h : Measurable fun x => (LC.dot n (k x) : ℂ) := (MLC.const n).dot hk
  exact h.const_div 1

/-- **[R.15a.3.E.h2y13as]** -/
theorem MLC.add_const {k : X → LC} (hk : MLC k) (q : LC) : MLC fun x => lcAdd (k x) q :=
  ⟨hk.plus.add_const q.plus, hk.minus.add_const q.minus, hk.perp.add_const q.perp⟩

/-- **[R.15a.3.E.h2y13as]** -/
theorem MLC.zlin {n : ℕ} (c : Fin n → ℤ) {v : X → Fin n → LC} (hv : ∀ u, MLC fun x => v x u) :
    MLC fun x => GE.zlin c (v x) where
  plus := Finset.measurable_sum Finset.univ fun u _ => (hv u).plus.const_mul (c u : ℝ)
  minus := Finset.measurable_sum Finset.univ fun u _ => (hv u).minus.const_mul (c u : ℝ)
  perp := Finset.measurable_sum Finset.univ fun u _ => (hv u).perp.const_smul (c u : ℝ)

/-- **[R.15a.3.E.h2y13as]** -/
theorem MLC.cvec {k : X → LC} (hk : MLC k) : Measurable fun x => GE.cvec (k x) := by
  have hp : ∀ i, Measurable fun x => (k x).perp i := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable).comp hk.perp
  refine measurable_pi_iff.2 fun μ => (Complex.measurable_ofReal.comp ?_).const_mul _
  fin_cases μ
  · exact (hk.plus.add hk.minus).div_const _
  · exact hp 0
  · exact hp 1
  · exact (hk.plus.sub hk.minus).div_const _

/-- **[R.15a.3.E.h2y13as] Measurable family of hard splits** for the term `t`: scheme `r = 2`,
constant regulated direction, measurable `l_reg²` and `i0`, measurable line and vertex momenta. -/
structure MSplit (t : Term Γ) (H : X → HardSplit Γ) (η : X → ℝ) (c : Fin Γ.g.loops → ℤ) :
    Prop where
  /-- scheme `r = 2` -/
  extra : ∀ x, (H x).extra = true
  /-- constant regulated direction -/
  dir : ∀ x, (H x).dir = c
  /-- measurable `l_reg²` -/
  lsq : Measurable fun x => (H x).lsq
  /-- measurable `i0` -/
  eta : Measurable η
  /-- measurable propagator momenta -/
  prop : ∀ h, MLC fun x => t.propMom h (H x).loops
  /-- measurable vertex momenta -/
  vert : ∀ h, MLC fun x => t.vertexMom h (H x).loops

namespace MSplit

variable {t : Term Γ} {H : X → HardSplit Γ} {η : X → ℝ} {c : Fin Γ.g.loops → ℤ}

/-- **[R.15a.3.E.h2y13at]** -/
theorem momLine (S : MSplit t H η c) (h : Fin Γ.g.nH) {v : X → LC} (hv : MLC v) :
    MShape fun x => GE.momLine t (H x) h (v x) := by
  refine ⟨[(⟨fun _ => 1, measurable_const⟩, [.vec ⟨fun x => GE.cvec (v x), hv.cvec⟩]),
    (⟨fun _ => ltCoeff t c h, measurable_const⟩, [.lT])], fun x => ?_⟩
  simp only [GE.momLine, S.dir]
  rfl

/-- **[R.15a.3.E.h2y13at]** The slashed vertex momentum [GE.E21f] of a K-marked hard end. -/
theorem vtxLine (S : MSplit t H η c) (h : Fin Γ.g.nH) : MShape fun x => GE.vtxLine t (H x) h := by
  refine ⟨[(⟨fun _ => 1, measurable_const⟩, [.vec ⟨fun x => GE.cvec (t.vertexMom h (H x).loops),
    (S.vert h).cvec⟩]), (⟨fun _ => vtxLtCoeff t c h, measurable_const⟩, [.lT])], fun x => ?_⟩
  simp only [GE.vtxLine, S.dir]
  rfl

/-- **[R.15a.3.E.h2y13at]** The reversed form [GE.E21f] of the slashed vertex momentum. -/
theorem vtxLineRev (S : MSplit t H η c) (h : Fin Γ.g.nH) :
    MShape fun x => GE.vtxLineRev t (H x) h := by
  refine MShape.fsmul (measurable_const (a := (-1 : ℂ))) ?_
  refine ⟨[(⟨fun _ => 1, measurable_const⟩, [.vec
    ⟨fun x => GE.cvec (lcNeg (t.vertexMom h (H x).loops)), (S.vert h).neg.cvec⟩]),
    (⟨fun _ => -vtxLtCoeff t c h, measurable_const⟩, [.lT])], fun x => ?_⟩
  simp only [S.dir]
  rfl

/-- **[R.15a.3.E.h2y13at]** -/
theorem denom (S : MSplit t H η c) (left : Bool) (h : Fin Γ.g.nH) :
    Measurable fun x => Model.SM.feynmanDenom left (sqD t (H x) h) (η x) := by
  simp only [Model.SM.feynmanDenom, sqD, S.dir]
  exact (((S.prop h).dot (S.prop h)).add
    ((Complex.measurable_ofReal.comp S.lsq).const_mul _)).add
    ((Complex.measurable_ofReal.comp (S.eta.const_mul _)).mul_const _)

/-- **[R.15a.3.E.h2y13at]** Quark lines [GE.E22]. -/
theorem quarkLineD (S : MSplit t H η c) (ho : Fin Γ.g.nH) :
    MShape fun x => GE.quarkLineD t (H x) (η x) ho := by
  unfold GE.quarkLineD
  refine (MShape.const _).fmul (MShape.fmul ?_ (MShape.const _))
  refine MShape.ite (MShape.const _) (MShape.ite ?_ ?_)
  · rcases t.res ho with _ | _ | _ | g
    all_goals first
      | exact MShape.const _
      | exact S.momLine _ (S.prop _)
  · rcases t.res ho with _ | _ | _ | g
    all_goals first
      | exact MShape.const _
      | exact MShape.fsmul (measurable_const.div (S.denom _ _)) (S.momLine _ (S.prop _))

/-- **[R.15a.3.E.h2y13at]** A gluon end of constant kind with measurable entries. -/
def MEnd (e : X → GEnd) : Prop :=
  (∀ x, e x = .label) ∨ ∃ ts : X → List (FTerm (Fin 4 → ℂ)), MShape ts ∧ ∀ x, e x = .lin (ts x)

variable (X) in
/-- **[R.15a.3.E.h2y13at]** Measurable gluon numerator terms [GE.E23a]. -/
abbrev MGl := {e : X → ℂ × GEnd × GEnd // Measurable (fun x => (e x).1) ∧
  MEnd (fun x => (e x).2.1) ∧ MEnd fun x => (e x).2.2}

/-- **[R.15a.3.E.h2y13at]** The case split of [GE.E23a] over abstract measurable entries. -/
theorem gluonTerms_aux (cut : Prop) [Decidable cut] (g₁ g₂ : GluonNum) {s d n n' : X → ℂ} (a : ℂ)
    {kl kl' ln lnb : X → GEnd} (hs : Measurable s) (hd : Measurable d) (hn : Measurable n)
    (hn' : Measurable n') (h1 : MEnd kl) (h2 : MEnd kl') (hln : MEnd ln) (hlnb : MEnd lnb) :
    ∃ G : List (MGl X), ∀ x, (if cut then
        match g₁, g₂ with
        | .kGluon, _ => [(-(n x), kl x, ln x)]
        | _, .kGluon => [(-(n' x), ln x, kl' x)]
        | _, _ => [(-1, GEnd.label, GEnd.label)]
      else match g₁, g₂ with
        | .kGluon, _ => [(s x * n x, kl x, ln x)]
        | _, .kGluon => [(s x * n' x, ln x, kl' x)]
        | .transverse, _ | _, .transverse =>
          [(s x, GEnd.label, GEnd.label), (-(s x), ln x, lnb x), (-(s x), lnb x, ln x)]
        | _, _ => [(s x, GEnd.label, GEnd.label), (s x * a / d x, kl x, kl x)]) =
      G.map fun e => e.1 x := by
  have lab : MEnd fun _ : X => GEnd.label := Or.inl fun _ => rfl
  by_cases hc : cut
  · simp only [hc, ite_true]
    rcases g₁ <;> rcases g₂
    · exact ⟨[⟨_, measurable_const, lab, lab⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hn'.neg, hln, h2⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, measurable_const, lab, lab⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hn.neg, h1, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hn.neg, h1, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hn.neg, h1, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, measurable_const, lab, lab⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hn'.neg, hln, h2⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, measurable_const, lab, lab⟩], fun _ => rfl⟩
  · simp only [hc, ite_false]
    rcases g₁ <;> rcases g₂
    · exact ⟨[⟨_, hs, lab, lab⟩, ⟨_, (hs.mul_const _).div hd, h1, h1⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs.mul hn', hln, h2⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs, lab, lab⟩, ⟨_, hs.neg, hln, hlnb⟩, ⟨_, hs.neg, hlnb, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs.mul hn, h1, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs.mul hn, h1, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs.mul hn, h1, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs, lab, lab⟩, ⟨_, hs.neg, hln, hlnb⟩, ⟨_, hs.neg, hlnb, hln⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs.mul hn', hln, h2⟩], fun _ => rfl⟩
    · exact ⟨[⟨_, hs, lab, lab⟩, ⟨_, hs.neg, hln, hlnb⟩, ⟨_, hs.neg, hlnb, hln⟩], fun _ => rfl⟩

/-- **[R.15a.3.E.h2y13at]** -/
theorem MEnd.lin {ts : X → List (FTerm (Fin 4 → ℂ))} (h : MShape ts) :
    MEnd fun x => GEnd.lin (ts x) := Or.inr ⟨ts, h, fun _ => rfl⟩

/-- **[R.15a.3.E.h2y13at]** -/
theorem MEnd.vec (v : Fin 4 → ℂ) : MEnd fun _ : X => GEnd.lin [(1, [Chain.Atom.vec v])] :=
  MEnd.lin (MShape.const _)

/-- **[R.15a.3.E.h2y13at]** Gluon terms [GE.E23a]: finitely many measurable ones. -/
theorem gluonTermsD (S : MSplit t H η c) (h : Fin Γ.g.nH) :
    ∃ G : List (MGl X), ∀ x, GE.gluonTermsD t (H x) (η x) h = G.map fun e => e.1 x := by
  have hk := S.prop h
  have kl : MEnd fun x => match t.gnum h with
      | .kGluon => GEnd.lin (GE.vtxLine t (H x) h)
      | _ => GEnd.lin (GE.momLine t (H x) h (t.propMom h (H x).loops)) := by
    rcases t.gnum h with _ | _ | _
    · exact MEnd.lin (S.momLine h hk)
    · exact MEnd.lin (S.vtxLine h)
    · exact MEnd.lin (S.momLine h hk)
  have kl' := MEnd.lin (S.vtxLineRev (Γ.g.pair h))
  have hn := (S.vert h).one_div_dot wilsonDir
  have hn' := (S.vert (Γ.g.pair h)).one_div_dot wilsonDir
  have hd := S.denom (Γ.side (Γ.g.vtx h)) h
  have hs := hd.const_div (Chain.sideConj (Γ.side (Γ.g.vtx h)) (-Complex.I))
  have G := gluonTerms_aux (Canon.isCut Γ h = true) (t.gnum h) (t.gnum (Γ.g.pair h))
    (-(1 - (t.kin.gaugeParam : ℂ))) hs hd hn hn' kl kl' (MEnd.vec (GE.cvec wilsonDir))
    (MEnd.vec (GE.cvec ⟨1, 0, 0⟩))
  obtain ⟨G, hG⟩ := G
  refine ⟨G, fun x => ?_⟩
  rw [← hG x]
  unfold GE.gluonTermsD
  dsimp only
  generalize Canon.isCut Γ h = cut
  generalize t.gnum h = g₁
  generalize t.gnum (Γ.g.pair h) = g₂
  cases cut <;> cases g₁ <;> cases g₂ <;> rfl

/-- **[R.15a.3.E.h2y13at]** A gluon choice with measurable terms, at `x`. -/
def chAt (x : X) (ch : List (Fin Γ.g.nH × MGl X)) : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) :=
  ch.map fun e => (e.1, e.2.1 x)

/-- **[R.15a.3.E.h2y13at]** The atoms at a gluon end. -/
theorem endAtoms {e : X → GEnd} (he : MEnd e) (l₀ : List (FTerm (Fin 4 → ℂ))) :
    MShape fun x => match e x with
      | .label => l₀
      | .lin ts => ts := by
  rcases he with h | ⟨ts, hts, h⟩
  · simpa only [h] using MShape.const l₀
  · simpa only [h] using hts

/-- **[R.15a.3.E.h2y13at]** Vertices [GE.E24c]. -/
theorem vertexLineD (t : Term Γ) (pm : PhotonMode) (ch : List (Fin Γ.g.nH × MGl X))
    (v : Fin Γ.g.nV) : MShape fun x => GE.vertexLineD t pm (chAt x ch) v := by
  have other : MShape fun x => match findField Γ v .gluon 0 with
      | none => []
      | some hg =>
        match (chAt x ch).find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
        | none => []
        | some (r, (_, e1, e2)) =>
          match (if r == hg then e1 else e2) with
          | .label =>
            if Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .eikonalG then
              [((1 : ℂ), [Chain.Atom.vec (GE.cvec wilsonDir)])]
            else [(1, [Chain.Atom.idx (r : ℕ)])]
          | .lin ts => ts := by
    rcases findField Γ v .gluon 0 with _ | hg
    · exact MShape.const _
    have hf : ∀ x, (chAt x ch).find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) =
        (ch.find? fun e => e.1 == hg || Γ.g.pair e.1 == hg).map fun e => (e.1, e.2.1 x) :=
      fun x => by
        unfold chAt; rw [List.find?_map]; rfl
    simp only [hf]
    generalize List.find? _ ch = o
    rcases o with _ | ⟨r, e, -, h1, h2⟩
    · exact MShape.const (X := X) []
    simp only [Option.map_some]
    by_cases hr : (r == hg) = true
    · simp only [hr, ite_true]; exact endAtoms h1 _
    · simp only [hr, Bool.false_eq_true, ite_false]; exact endAtoms h2 _
  unfold GE.vertexLineD
  refine MShape.fsmul measurable_const ?_
  rcases Γ.g.kind v
  all_goals first
    | exact other
    | (rcases pm with _ | _ <;> exact MShape.const _)

variable {t : Term Γ} {H : X → HardSplit Γ} {η : X → ℝ} {c : Fin Γ.g.loops → ℤ}

/-- **[R.15a.3.E.h2y13at]** Counterterm vertices [GE.E24i]. -/
theorem ctVertexLineD (S : MSplit t H η c) (pm : PhotonMode) (ho : Fin Γ.g.nH) :
    MShape fun x => GE.ctVertexLineD t (H x) pm ho := by
  unfold GE.ctVertexLineD
  rcases Γ.g.kind (Γ.g.vtx ho)
  all_goals first
    | exact MShape.const _
    | exact MShape.fsmul measurable_const (S.momLine ho (S.vert ho))

/-- **[R.15a.3.E.h2y13at]** The flat line [GE.E24d] of a chain. -/
theorem chainLineD (S : MSplit t H η c) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × MGl X)) :
    MShape fun x => GE.chainLineD t (H x) (η x) pm hs (chAt x ch) := by
  have hp : Measurable fun x => ((chAt x ch).map fun e => e.2.1).prod := by
    induction ch with
    | nil => exact measurable_const
    | cons e ch ih =>
      simp only [chAt, List.map_cons, List.prod_cons] at ih ⊢
      exact e.2.2.1.mul ih
  unfold GE.chainLineD
  refine MShape.fsmul hp ?_
  rcases hs with _ | ⟨h0, rest⟩
  · exact MShape.const _
  let q : Fin Γ.g.nH → {F : X → List (FTerm (Fin 4 → ℂ)) // MShape F} := fun h =>
    ⟨_, S.quarkLineD h⟩
  let v : Fin Γ.g.nH → {F : X → List (FTerm (Fin 4 → ℂ)) // MShape F} := fun h =>
    ⟨_, (vertexLineD t pm ch (Γ.g.vtx h)).append (S.ctVertexLineD pm h)⟩
  have e : ∀ x, GE.chainElemsD t (H x) (η x) pm (h0 :: rest) (chAt x ch) =
      ((rest.reverse.flatMap fun ho => [q ho, v ho]) ++ [q h0]).map fun F => F.1 x := fun x => by
    rw [List.map_append, List.map_flatMap]
    rfl
  simp only [e]
  exact MShape.foldr_fmul _

/-- **[R.15a.3.E.h2y13at]** Sections commute with maps. -/
theorem sections_map {α β : Type*} (f : α → β) : ∀ L : List (List α),
    (L.map (List.map f)).sections = L.sections.map (List.map f)
  | [] => rfl
  | l :: L => by
    simp only [List.map_cons, List.sections, sections_map f L, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

/-- **[R.15a.3.E.h2y13at] The chain matrix [GE.E24q] is measurable**, entry by entry, at every
`d`. -/
theorem measurable_chainMatMD (S : MSplit t H η c) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) (i j : Fin 4) :
    Measurable fun x => chainMatMD t (H x) (η x) d pm hs μT ρ i j := by
  choose G hG using S.gluonTermsD
  have cst : ∀ v : Fin 4 → ℂ, MEnd fun _ : X => GEnd.lin [(1, [Chain.Atom.vec v])] :=
    fun v => Or.inr ⟨_, MShape.const _, fun _ => rfl⟩
  let tg : Fin Γ.g.nH → Fin Γ.g.nH × MGl X := fun h =>
    (h, ⟨fun _ => (tgtGluonEntry μT h).2, measurable_const, cst _, cst _⟩)
  let T := (tgtGluonReps (Γ := Γ)).map tg
  have hT : ∀ x, (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) = chAt x T := fun x => by
    simp only [T, chAt, List.map_map]
    rfl
  let Q : List (List (Fin Γ.g.nH × MGl X)) :=
    ((chainGluonReps (Γ := Γ) hs).map fun h => (G h).map fun e => (h, e)).sections
  have hQ : ∀ x, ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (GE.gluonTermsD t (H x) (η x) h).map fun y => (h, y)).sections = Q.map (chAt x) := fun x => by
    have e : ((chainGluonReps (Γ := Γ) hs).map fun h =>
        (GE.gluonTermsD t (H x) (η x) h).map fun y => (h, y)) =
        ((chainGluonReps (Γ := Γ) hs).map fun h => (G h).map fun e => (h, e)).map
          (List.map fun e => (e.1, e.2.1 x)) := by
      rw [List.map_map]
      refine List.map_congr_left fun h _ => ?_
      simp only [hG, List.map_map, Function.comp_def]
    rw [e, sections_map]
    rfl
  have hline : MShape fun x => ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (GE.gluonTermsD t (H x) (η x) h).map fun y => (h, y)).sections.flatMap
        (mdLine t (H x) (η x) pm hs μT ρ) := by
    simp only [hQ, List.flatMap_map]
    refine MShape.flatMap Q fun ch => ?_
    have h0 : MShape fun x => GE.chainLineD t (H x) (η x) pm hs
        (chAt x ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)) := by
      have e : ∀ x, chAt x ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) =
          chAt x (ch ++ T) := fun x => by rw [hT, chAt, chAt, chAt, List.map_append]
      simp only [e]
      exact S.chainLineD pm hs (ch ++ T)
    unfold mdLine
    rcases ρ with _ | r
    · exact h0
    · exact h0.photonSubst _ r
  have := measurable_flatMatD S.extra S.lsq d hline i j
  unfold mdLine at this
  unfold chainMatMD
  rcases ρ with _ | r <;> exact this

/-- **[R.15a.3.E.h2y13at]** The chain entries [GE.E24r] are measurable. -/
theorem measurable_chainEntryD (S : MSplit t H η c) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) (σ : Assign Γ) :
    Measurable fun x => chainEntryD (chainMatMD t (H x) (η x) d pm hs μT ρ) σ hs := by
  unfold chainEntryD
  rcases hs.head? with _ | h0
  · exact measurable_const
  rcases hs.getLast? with _ | hk
  · exact measurable_const
  exact S.measurable_chainMatMD d pm hs μT ρ _ _

/-- **[R.15a.3.E.h2y13at]** Products over the chains are measurable. -/
theorem measurable_prod_chainEntryD (S : MSplit t H η c) (d : ℂ) (pm : PhotonMode)
    (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) (σ : Assign Γ) :
    ∀ hss : List (List (Fin Γ.g.nH)), Measurable fun x =>
      (hss.map fun hs => chainEntryD (chainMatMD t (H x) (η x) d pm hs μT ρ) σ hs).prod
  | [] => measurable_const
  | hs :: hss => by
    simp only [List.map_cons, List.prod_cons]
    exact (S.measurable_chainEntryD d pm hs μT ρ σ).mul
      (S.measurable_prod_chainEntryD d pm μT ρ σ hss)

end MSplit

/-! ### [R.15a.3.E.h2y13au] The coefficients -/

/-- **[R.15a.3.E.h2y13au]** The two parts [R.15a.3.E.h2y13am] are a.e. strongly measurable at every
`d` if the target factors are. -/
theorem aestronglyMeasurable_mcdPart {t : Term Γ} {H : X → HardSplit Γ} {η : X → ℝ}
    {c : Fin Γ.g.loops → ℤ} (S : MSplit t.factorTerm H η c) (μ : Measure X)
    (hT : ∀ (σ : Assign Γ) vT, Γ.g.kind vT = .target →
      AEStronglyMeasurable (fun x => targetFactor t σ (H x).loops vT) μ)
    (b : Bool) (d : ℂ) : AEStronglyMeasurable (fun x => mcdPart t (H x) (η x) b d) μ := by
  unfold mcdPart
  rcases openChains t with _ | hss
  · exact aestronglyMeasurable_const
  rcases hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · exact aestronglyMeasurable_const
  have hk : Γ.g.kind vT = .target := by simpa using List.find?_some hv
  refine (Finset.aestronglyMeasurable_fun_sum _ fun σ _ =>
    ((hT σ vT hk).const_mul _).mul ?_).const_mul _
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact (Finset.measurable_sum _ fun ρ _ =>
      (S.measurable_prod_chainEntryD d _ _ _ σ hss).const_mul _).aestronglyMeasurable
  · exact (S.measurable_prod_chainEntryD d _ _ _ σ hss).aestronglyMeasurable

/-- **[R.15a.3.E.h2y13au] The split coefficients [R.15a.3.E.h2y13am] are a.e. strongly measurable**
along a measurable family of hard splits, if the target factors are. -/
theorem aestronglyMeasurable_mcdCoeff {t : Term Γ} {H : X → HardSplit Γ} {η : X → ℝ}
    {c : Fin Γ.g.loops → ℤ} (S : MSplit t.factorTerm H η c) (μ : Measure X)
    (hT : ∀ (σ : Assign Γ) vT, Γ.g.kind vT = .target →
      AEStronglyMeasurable (fun x => targetFactor t σ (H x).loops vT) μ)
    (N : ℕ) (j : Bool × ℕ) : AEStronglyMeasurable (fun x => mcdCoeff t N (H x) (η x) j) μ := by
  unfold mcdCoeff nodeCoeff
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (aestronglyMeasurable_mcdPart S μ hT j.1 _).mul_const _

/-- **[R.15a.3.E.h2y13au]** The momenta of a base term are measurable when the loop momenta are. -/
theorem mSplit_base (k : Kin nf) (R : MomentumRouting Γ) {H : X → HardSplit Γ} {η : X → ℝ}
    {c : Fin Γ.g.loops → ℤ} (hx : ∀ x, (H x).extra = true) (hc : ∀ x, (H x).dir = c)
    (hl : Measurable fun x => (H x).lsq) (hη : Measurable η)
    (hL : ∀ u, MLC fun x => (H x).loops u) : MSplit (Term.base k R).factorTerm H η c := by
  rw [Term.factorTerm_base]
  have h : ∀ h, MLC fun x => lineMomentum R k.q h (H x).loops := fun h =>
    (MLC.zlin (R.loopCoeff h) hL).add_const _
  have hp : ∀ h ℓ, (Term.base k R).propMom h ℓ = lineMomentum R k.q h ℓ := fun h ℓ => by
    change lineMomentum R k.q h ((MomSub.id Γ).apply ℓ) = _
    rw [MomSub.id_apply]
  have hv : ∀ h ℓ, (Term.base k R).vertexMom h ℓ = lineMomentum R k.q h ℓ := fun h ℓ => by
    change lineMomentum R k.q h ((MomSub.id Γ).apply ℓ) = _
    rw [MomSub.id_apply]
  exact ⟨hx, hc, hl, hη, fun h' => by simpa only [hp] using h h',
    fun h' => by simpa only [hv] using h h'⟩

/-! ### [R.15a.3.E.h2y13av] How `σ` enters -/

/-- **[R.15a.3.E.h2y13av] The denominators see `σ` only through the cross term:** for a line with
transverse momentum `κ + a v`, `|v|² = (1 − σ) tt` and `l_reg² = −σ tt`, the squared momentum
[GE.E21c] is `2p⁺p⁻ − |κ|² − 2a κ·v − a² tt`. -/
theorem dot_add_lsq_eq (p : LC) (κ v : EuclideanSpace ℝ (Fin 2)) (a tt σ : ℝ)
    (hp : p.perp = κ + a • v) (hv : ‖v‖ ^ 2 = tt * (1 - σ)) :
    LC.dot p p + a ^ 2 * -(tt * σ) =
      2 * p.plus * p.minus - ‖κ‖ ^ 2 - 2 * a * inner ℝ κ v - a ^ 2 * tt := by
  rw [LC.dot, hp, real_inner_self_eq_norm_sq, norm_add_sq_real, inner_smul_right, norm_smul,
    mul_pow, hv, Real.norm_eq_abs, sq_abs]
  ring

/-- **[R.15a.3.E.h2y13av] The numerators see `l_reg²` linearly:** at fixed words, [GE.E24g]
`flatMatD` is affine in `l_reg²`. -/
theorem flatMatD_affine_lsq (H : HardSplit Γ) (d : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    ∃ M₀ M₁ : Matrix (Fin 4) (Fin 4) ℂ, ∀ l : ℝ,
      flatMatD { H with lsq := l } d ts = M₀ + (l : ℂ) • M₁ := by
  have aux : ∀ red : Option (List (FTerm (Fin 4 → ℂ)) × List (FTerm (Fin 4 → ℂ))),
      ∃ M₀ M₁ : Matrix (Fin 4) (Fin 4) ℂ, ∀ l : ℝ, (match red with
        | some (w₀, w₁) => (toWord w₀).eval (DiracModelD.rules d) +
            (l : ℂ) • (toWord w₁).eval (DiracModelD.rules d)
        | none => 0) = M₀ + (l : ℂ) • M₁ := by
    rintro (_ | ⟨w₀, w₁⟩)
    · exact ⟨0, 0, fun _ => by simp⟩
    · exact ⟨_, _, fun _ => rfl⟩
  unfold flatMatD
  exact aux (if H.extra then
      uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d (ts.filter fun t => decide (t.1 ≠ 0))
    else uncrossSplit FourD.nP FourD.nM d (ts.filter fun t => decide (t.1 ≠ 0)))

end GE

end DISFact
