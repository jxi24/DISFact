import DISFact.Assembly.UVCatEarsCtChainD
import DISFact.Assembly.UVCatEarsCtFGScale

/-!
# [R.15a.3.E.h2w45]–[R.15a.3.E.h2w52] Clifford step for the `hint` of the `ctQuark` FG skeletons

Step (i) of the `hint` plan (B67, "E.h2 hex0 (ctQuark FG) `hint`"). The naive four-dimensional
value `fval` of a flat line (`Σ c · γ(v₁) ⋯ γ(vₖ)`, Lorentz labels and `l̸_T` sent to `0`) is
multiplicative for `fmul`, linear for `fsmul` and `++`, and agrees with the pipeline `flatMatD` on
flat lines whose nonzero terms are label-free (every chain line at `dir = 0`, [R.15a.3.E.h2u14]).
At `η = 0`, `lsq = 0` an uncut quark line `i p̸/p²` followed by the `ctQuark` vertex `i p̸` of the
same momentum has value `i · i · 1` off `p² = 0` (`p̸ p̸ = p²`): the propagator cancels.
-/

namespace DISFact.CtGraphs

open DISFact.GE DISFact.Chain

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w45] Naive four-dimensional value of a flat line:** `Σ c · γ(v₁) ⋯ γ(vₖ)` with
Lorentz labels and `l̸_T` evaluated at the zero vector. -/
noncomputable def fval (ts : List (FTerm (Fin 4 → ℂ))) : Matrix (Fin 4) (Fin 4) ℂ :=
  (ts.map fun t => t.1 • (t.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum

/-- **[R.15a.3.E.h2w45]** `fval` of a sum of flat lines. -/
theorem fval_append (ts us : List (FTerm (Fin 4 → ℂ))) : fval (ts ++ us) = fval ts + fval us := by
  simp [fval]

/-- **[R.15a.3.E.h2w45]** `fval` of a scalar multiple. -/
theorem fval_fsmul (c : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) : fval (fsmul c ts) = c • fval ts := by
  induction ts with
  | nil => simp [fval, fsmul]
  | cons t ts ih =>
    simp only [fsmul, fval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

/-- **[R.15a.3.E.h2w45]** `fval` of the unit flat line. -/
theorem fval_fone : fval (fone : List (FTerm (Fin 4 → ℂ))) = 1 := by
  simp [fval, fone]

/-- **[R.15a.3.E.h2w46]** `fval` is multiplicative. -/
theorem fval_fmul (ts us : List (FTerm (Fin 4 → ℂ))) : fval (fmul ts us) = fval ts * fval us := by
  have hrow : ∀ (t : FTerm (Fin 4 → ℂ)) (us : List (FTerm (Fin 4 → ℂ))),
      fval (us.map fun u => (t.1 * u.1, t.2 ++ u.2)) =
        (t.1 • (t.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod) * fval us := by
    intro t us
    induction us with
    | nil => simp [fval]
    | cons u us ih =>
      simp only [fval, List.map_cons, List.sum_cons, List.map_append, List.prod_append] at ih ⊢
      rw [ih, mul_add, smul_mul_smul_comm]
  induction ts with
  | nil => simp [fmul, fval]
  | cons t ts ih =>
    rw [fmul, List.flatMap_cons, fval_append, hrow, ← fmul, ih]
    simp only [fval, List.map_cons, List.sum_cons, add_mul]

/-- **[R.15a.3.E.h2w47]** Zero-coefficient terms do not contribute to `fval`. -/
theorem fval_filter_ne_zero (ts : List (FTerm (Fin 4 → ℂ))) :
    fval (ts.filter fun t => decide (t.1 ≠ 0)) = fval ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : t.1 = 0
    · simp only [List.filter_cons, ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [ih]; simp [fval, ht]
    · simp only [List.filter_cons, ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      simp only [fval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- **[R.15a.3.E.h2w47]** The Dirac word of a flat line evaluates to `fval`. -/
theorem toWord_eval_eq_fval (d : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    (toWord ts).eval (DiracModelD.rules d) = fval ts := by
  induction ts with
  | nil => simp [toWord, wsum, LPoly.zeroW, fval]
  | cons t ts ih =>
    simp only [toWord, List.map_cons, wsum, DiracWord.eval_add, DiracWord.eval_smul,
      DiracWord.eval_prod, List.map_map, Function.comp_def, DiracWord.eval_slash] at ih ⊢
    rw [ih]
    simp only [fval, List.map_cons, List.sum_cons]
    rfl

/-- **[R.15a.3.E.h2w48] The pipeline on label-free flat lines is `fval`** (either scheme, any
`d`, any `lsq`). -/
theorem flatMatD_eq_fval {Γ : CutGraph nf} (H : HardSplit Γ) (d : ℂ)
    (ts : List (FTerm (Fin 4 → ℂ))) (h : ∀ t ∈ ts, t.1 ≠ 0 → labelFree t.2 = true) :
    flatMatD H d ts = fval ts := by
  have h' : ∀ t ∈ ts.filter (fun t => decide (t.1 ≠ 0)), labelFree t.2 = true := by
    intro t ht
    rw [List.mem_filter] at ht
    exact h t ht.1 (of_decide_eq_true ht.2)
  unfold flatMatD
  cases H.extra <;>
    simp only [Bool.false_eq_true, if_true, if_false, uncrossSplit_of_labelFree _ _ _ _ h',
      uncrossSplitEps_of_labelFree _ _ _ _ _ _ h'] <;>
    rw [toWord_eval_eq_fval, toWord_eval_eq_fval, fval_filter_ne_zero] <;>
    simp [fval]

/-- **[R.15a.3.E.h2w49]** `fval` of a slashed momentum (the `l̸_T` term evaluates at `0`). -/
theorem fval_momLine {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (v : LC) :
    fval (momLine t H h v) = DiracModel4.γ (cvec v) := by
  simp [fval, momLine, Atom.vecOf]

/-- **[R.15a.3.E.h2w50]** `fval` of an uncut, non-target quark line that is not a residue or numerator line
(`hres`, true for base terms). -/
theorem fval_quarkLineD_uncut {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (ho : Fin Γ.g.nH)
    (h1 : Γ.g.kind (Γ.g.vtx ho) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hres : t.res ho = none) :
    fval (quarkLineD t H η ho) = fval (matLine (t.ins (Γ.g.pair ho))) *
      ((Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I /
        Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD t H ho) η) •
          DiracModel4.γ (cvec (t.propMom ho H.loops))) * fval (matLine (t.ins ho)) := by
  have htgt : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target)
      = false := by simp [h1, h2]
  simp only [quarkLineD, htgt, hcut, hres, Bool.false_eq_true, ↓reduceIte]
  rw [fval_fmul, fval_fmul, fval_fsmul, fval_momLine, mul_assoc]

/-- **[R.15a.3.E.h2w51]** `fval` of the vertex line of a `ctQuark` vertex. -/
theorem fval_ctVertexLineD_ctQuark {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ)
    (pm : PhotonMode) (ho : Fin Γ.g.nH) {a : Fin nf} {b : ℕ}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .ctQuark a b) :
    fval (ctVertexLineD t H pm ho) = Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I •
      DiracModel4.γ (cvec (t.vertexMom ho H.loops)) := by
  simp only [ctVertexLineD, hk]
  rw [fval_fsmul, fval_momLine]

/-- **[R.15a.3.E.h2w52] The propagator cancels against the `ctQuark` vertex** (`p̸ p̸ = p²`): at
`η = 0`, `lsq = 0`, an uncut, non-target quark line with trivial insertions, followed by a
`ctQuark` vertex carrying the same momentum, has value `i_s · i_s · 1` where `p² ≠ 0`
(`i_s = sideConj(i)`). -/
theorem fval_quarkLineD_mul_ctQuark {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ)
    (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (ho : Fin Γ.g.nH)
    {a : Fin nf} {b : ℕ}
    (h1 : Γ.g.kind (Γ.g.vtx ho) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hk : Γ.g.kind (Γ.g.vtx ho) = .ctQuark a b)
    (hV : vertexLineD t pm ch (Γ.g.vtx ho) = [])
    (hi1 : t.ins (Γ.g.pair ho) = 1) (hi2 : t.ins ho = 1) (hlsq : H.lsq = 0)
    (hmom : t.vertexMom ho H.loops = t.propMom ho H.loops) (hs : sqD t H ho ≠ 0)
    (hres : t.res ho = none) :
    fval (quarkLineD t H 0 ho) * fval (vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho) =
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I *
        Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hD0 : Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD t H ho) 0 = sqD t H ho := by
    simp [Model.SM.feynmanDenom]
  have hsq : sqD t H ho = (LC.dot (t.propMom ho H.loops) (t.propMom ho H.loops) : ℂ) := by
    simp [sqD, hlsq]
  have hm1 : fval (matLine (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1 := by
    simp [matLine, fval_fone]
  rw [fval_quarkLineD_uncut t H 0 ho h1 h2 hcut hres, hV, List.nil_append,
    fval_ctVertexLineD_ctQuark t H pm ho hk, hi1, hi2, hm1, hmom, hD0, one_mul, mul_one,
    smul_mul_smul_comm, DiracModel4.slash_mul_self, g_cvec, ← hsq, smul_smul]
  refine congrArg (· • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ?_
  field_simp

/-- **[R.15a.3.E.h2w53]** [R.15a.3.E.h2w52] for a base term: identity insertions and
substitutions (the empty vertex line `hV` is a per-skeleton computation). -/
theorem fval_quarkLineD_mul_ctQuark_base {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (H : HardSplit Γ) (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (ho : Fin Γ.g.nH) {a : Fin nf} {b : ℕ}
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hk : Γ.g.kind (Γ.g.vtx ho) = .ctQuark a b)
    (hV : vertexLineD (Term.base k R) pm ch (Γ.g.vtx ho) = [])
    (hlsq : H.lsq = 0) (hs : sqD (Term.base k R) H ho ≠ 0) :
    fval (quarkLineD (Term.base k R) H 0 ho) *
        fval (vertexLineD (Term.base k R) pm ch (Γ.g.vtx ho) ++ ctVertexLineD (Term.base k R) H pm ho) =
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I *
        Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  fval_quarkLineD_mul_ctQuark _ H pm ch ho (by rw [hk]; simp) h2 hcut hk
    hV rfl rfl hlsq rfl hs rfl

end DISFact.CtGraphs
