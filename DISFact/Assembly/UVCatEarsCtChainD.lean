import DISFact.Assembly.UVCatEarsCtTreeForm
import DISFact.Assembly.LowOrderChain
import DISFact.Assembly.UVCatEarsRelabelPre

/-!
# [R.15a.3.E.h2u] `d`-independence of label-free chain matrices (B67, h2n step S8 (a))

A flat line all of whose nonzero terms are label-free (only slashed vectors: no Lorentz pair, no
`l̸_T`) passes both pipelines of [GE.E24g] unchanged (`cdrTerm`/`cdrTermEps` keep it, `elimN`
picks no label), and its Dirac word evaluates with the `d`-free `γ` of `DiracModelD.rules d`:
`flatMatD H d ts = flatMatD H 4 ts` ([R.15a.3.E.h2u6]).
-/

namespace DISFact

open Chain GE

namespace CtGraphs

/-- **[R.15a.3.E.h2u1]** A label-free word has no `l̸_T`. -/
theorem ltCount_of_labelFree {V : Type*} {w : List (Atom V)} (h : labelFree w = true) :
    ltCount w = 0 := by
  unfold ltCount
  rw [List.countP_eq_zero]
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a <;> simp_all [Atom.isLT]

/-- **[R.15a.3.E.h2u2]** Lorentz-pair elimination leaves a label-free term unchanged. -/
theorem elimN_of_labelFree {V : Type*} (d : ℂ) (n : ℕ) (t : FTerm V) (h : labelFree t.2 = true) :
    elimN d n t = [t] := by
  have hk : t.2.filterMap Atom.label? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    have := List.all_eq_true.1 h a ha
    cases a <;> simp_all [Atom.label?]
  have hp : pickLabel t.2 = none := by simp [pickLabel, hk, innermost]
  cases n with
  | zero => rfl
  | succ n => simp [elimN, hp]

/-- **[R.15a.3.E.h2u3]** `mapM` of a function that is `some ∘ g` on the list. -/
theorem mapM_eq_some_map {α β : Type*} (f : α → Option β) (g : α → β) (ts : List α)
    (h : ∀ t ∈ ts, f t = some (g t)) : ts.mapM f = some (ts.map g) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [List.mapM_cons, h t (by simp), ih fun t' ht' => h t' (by simp [ht'])]

/-- **[R.15a.3.E.h2u4]** Elimination of every pair fixes a label-free list. -/
theorem flatMap_elimN_of_labelFree {V : Type*} (d : ℂ) (ts : List (FTerm V))
    (h : ∀ t ∈ ts, labelFree t.2 = true) :
    ts.flatMap (fun t => elimN d t.2.length t) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, elimN_of_labelFree d _ t (h t (by simp)),
      ih fun t' ht' => h t' (by simp [ht'])]
    rfl

/-- **[R.15a.3.E.h2u5]** Both pipelines [N.U12], [N.E2] return a label-free list unchanged. -/
theorem uncrossSplit_of_labelFree {V : Type*} (n nb : V) (d : ℂ) (ts : List (FTerm V))
    (h : ∀ t ∈ ts, labelFree t.2 = true) : uncrossSplit n nb d ts = some (ts, []) := by
  have hm := mapM_eq_some_map (cdrTerm n nb d) (fun t => ([t], [])) ts fun t ht => by
    simp [cdrTerm, ltCount_of_labelFree (h t ht)]
  have hf : List.flatten ((List.map (fun t => ([t], ([] : List (FTerm V)))) ts).map Prod.fst) = ts := by
    clear h hm
    induction ts with
    | nil => rfl
    | cons t ts ih => exact congrArg (t :: ·) ih
  simp only [uncrossSplit, hm, hf, flatMap_elimN_of_labelFree d ts h]
  simpa [List.all_eq_true] using fun a b hab => h (a, b) hab

/-- **[R.15a.3.E.h2u5a]** The extra-dimension pipeline [N.E2] returns a label-free list
unchanged. -/
theorem uncrossSplitEps_of_labelFree {V : Type*} (n nb e₁ e₂ : V) (d : ℂ) (ts : List (FTerm V))
    (h : ∀ t ∈ ts, labelFree t.2 = true) : uncrossSplitEps n nb e₁ e₂ d ts = some (ts, []) := by
  have hm := mapM_eq_some_map (cdrTermEps n nb e₁ e₂ d) (fun t => ([t], [])) ts fun t ht => by
    simp [cdrTermEps, ltCount_of_labelFree (h t ht)]
  have hf : List.flatten ((List.map (fun t => ([t], ([] : List (FTerm V)))) ts).map Prod.fst) = ts := by
    clear h hm
    induction ts with
    | nil => rfl
    | cons t ts ih => exact congrArg (t :: ·) ih
  simp only [uncrossSplitEps, hm, hf, flatMap_elimN_of_labelFree d ts h]
  simpa [List.all_eq_true] using fun a b hab => h (a, b) hab

/-- **[R.15a.3.E.h2u5b]** The Dirac word of a flat line evaluates the same in every dimension
(`DiracModelD.rules d` has the `d`-free `γ`). -/
theorem toWord_eval_rules (ts : List (FTerm (Fin 4 → ℂ))) (d d' : ℂ) :
    (toWord ts).eval (DiracModelD.rules d) = (toWord ts).eval (DiracModelD.rules d') := by
  induction ts with
  | nil => simp [toWord, wsum, LPoly.zeroW]
  | cons t ts ih =>
    simp only [toWord, List.map_cons, wsum, DiracWord.eval_add, DiracWord.eval_smul,
      DiracWord.eval_prod, List.map_map, Function.comp_def, DiracWord.eval_slash] at ih ⊢
    rw [ih]
    rfl

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2u6] Label-free flat lines have `d`-independent matrices:** if every nonzero
term of `ts` is label-free, `flatMatD H d ts = flatMatD H 4 ts` (either scheme). -/
theorem flatMatD_eq_four_of_labelFree (H : HardSplit Γ) (d : ℂ)
    (ts : List (FTerm (Fin 4 → ℂ))) (h : ∀ t ∈ ts, t.1 ≠ 0 → labelFree t.2 = true) :
    flatMatD H d ts = flatMatD H 4 ts := by
  have h' : ∀ t ∈ ts.filter (fun t => decide (t.1 ≠ 0)), labelFree t.2 = true := by
    intro t ht
    rw [List.mem_filter] at ht
    exact h t ht.1 (of_decide_eq_true ht.2)
  unfold flatMatD
  cases H.extra <;>
    simp only [Bool.false_eq_true, if_true, if_false, uncrossSplit_of_labelFree _ _ _ _ h',
      uncrossSplitEps_of_labelFree _ _ _ _ _ _ h'] <;>
    rw [toWord_eval_rules _ d 4, toWord_eval_rules [] d 4]

/-! ### Label-freeness of the cat's-ears chain lines at `dir = 0` (S8 (b)) -/

/-- **[R.15a.3.E.h2u7]** Atoms allowed in the metric photon mode: slashed vectors and the photon
label `n`. -/
def photonAtomOK (n : ℕ) : Atom (Fin 4 → ℂ) → Bool
  | .vec _ => true
  | .idx k => k == n
  | .lT => false

/-- **[R.15a.3.E.h2u8]** Every nonzero term of a flat line has only atoms satisfying `p`. -/
def AtomsOK (p : Atom (Fin 4 → ℂ) → Bool) (ts : List (FTerm (Fin 4 → ℂ))) : Prop :=
  ∀ s ∈ ts, s.1 ≠ 0 → s.2.all p = true

/-- **[R.15a.3.E.h2u9]** `AtomsOK` is stable under `fmul`. -/
theorem atomsOK_fmul {p : Atom (Fin 4 → ℂ) → Bool} {xs ys : List (FTerm (Fin 4 → ℂ))}
    (ha : AtomsOK p xs) (hb : AtomsOK p ys) : AtomsOK p (fmul xs ys) := by
  intro s hs hn
  simp only [fmul, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨a, ha', b, hb', rfl⟩ := hs
  have hl := ha a ha' (fun hz => hn (by simp [hz]))
  have hr := hb b hb' (fun hz => hn (by simp [hz]))
  simp only [List.all_append, hl, hr, Bool.and_self]

/-- **[R.15a.3.E.h2u10]** `AtomsOK` is stable under `fsmul`. -/
theorem atomsOK_fsmul {p : Atom (Fin 4 → ℂ) → Bool} (c : ℂ) {xs : List (FTerm (Fin 4 → ℂ))}
    (ha : AtomsOK p xs) : AtomsOK p (fsmul c xs) := by
  intro s hs hn
  simp only [fsmul, List.mem_map] at hs
  obtain ⟨a, ha', rfl⟩ := hs
  exact ha a ha' (fun hz => hn (by simp [hz]))

/-- **[R.15a.3.E.h2u11]** `AtomsOK` of a product of flat lines. -/
theorem atomsOK_foldr {p : Atom (Fin 4 → ℂ) → Bool} (L : List (List (FTerm (Fin 4 → ℂ))))
    (h : ∀ xs ∈ L, AtomsOK p xs) : AtomsOK p (L.foldr fmul fone) := by
  induction L with
  | nil =>
    intro s hs _
    simp only [List.foldr_nil, fone, List.mem_singleton] at hs
    subst hs
    rfl
  | cons xs L ih =>
    exact atomsOK_fmul (h xs (by simp)) (ih fun ys hy => h ys (by simp [hy]))

/-- **[R.15a.3.E.h2u12]** `AtomsOK` is monotone in the atom predicate. -/
theorem atomsOK_mono {p q : Atom (Fin 4 → ℂ) → Bool} (hpq : ∀ a, p a = true → q a = true)
    {xs : List (FTerm (Fin 4 → ℂ))} (h : AtomsOK p xs) : AtomsOK q xs := by
  intro s hs hn
  have h' := h s hs hn
  rw [List.all_eq_true] at h' ⊢
  exact fun a ha => hpq a (h' a ha)

/-- **[R.15a.3.E.h2u13]** Fixing the photon label `n` to a basis slot makes a metric-mode line
label-free. -/
theorem labelFree_photonSubst {n : ℕ} (r : Fin 4) {xs : List (FTerm (Fin 4 → ℂ))}
    (h : AtomsOK (photonAtomOK n) xs) :
    ∀ s ∈ photonSubst n r xs, s.1 ≠ 0 → labelFree s.2 = true := by
  intro s hs hn
  simp only [photonSubst, List.mem_map] at hs
  obtain ⟨a, ha', rfl⟩ := hs
  have h1 := List.all_eq_true.1 (h a ha' hn)
  simp only [labelFree, List.all_map, List.all_eq_true, Function.comp_apply]
  intro x hx
  have := h1 x hx
  cases x with
  | vec v => rfl
  | idx k =>
    simp only [photonAtomOK, beq_iff_eq] at this
    simp [this]
  | lT => simp [photonAtomOK] at this

/-- **[R.15a.3.E.h2u13a]** Label-freeness atom by atom. -/
theorem all_labelFree_single {V : Type*} (w : List (Atom V)) :
    w.all (fun a => labelFree [a]) = labelFree w := by
  simp only [labelFree, List.all_cons, List.all_nil, Bool.and_true]

/-- **[R.15a.3.E.h2u13b]** `AtomsOK` for atom-wise label-freeness is label-freeness of the nonzero
terms. -/
theorem atomsOK_labelFree_iff (xs : List (FTerm (Fin 4 → ℂ))) :
    AtomsOK (fun a => labelFree [a]) xs ↔ ∀ s ∈ xs, s.1 ≠ 0 → labelFree s.2 = true := by
  unfold AtomsOK
  simp only [all_labelFree_single]

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2u14]** At `dir = 0` and with no gluon choice, every factor of a chain line has
only atoms satisfying `p`, for any `p` accepting slashed vectors and (in the metric mode) the photon
label `nH`. -/
theorem atomsOK_chainLineD (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (p : Atom (Fin 4 → ℂ) → Bool)
    (hlf : ∀ a, labelFree [a] = true → p a = true)
    (hidx : pm = .metric → p (.idx Γ.g.nH) = true) :
    AtomsOK p (chainLineD t H η pm hs []) := by
  have hLF : ∀ xs : List (FTerm (Fin 4 → ℂ)),
      (∀ s ∈ xs, s.1 ≠ 0 → labelFree s.2 = true) → AtomsOK p xs := fun xs h =>
    atomsOK_mono hlf ((atomsOK_labelFree_iff xs).2 h)
  have hvec : ∀ v, p (.vec v) = true := fun v => hlf _ rfl
  have hq : ∀ ho, AtomsOK p (quarkLineD t H η ho) := fun ho =>
    hLF _ (quarkLineD_labelFree_of_dir_zero t hd η ho)
  have hv : ∀ v, AtomsOK p (vertexLineD t pm [] v) := by
    intro v
    unfold vertexLineD
    refine atomsOK_fsmul _ ?_
    split
    · cases pm <;> intro s hs _ <;> simp only [List.mem_singleton] at hs <;> subst hs <;>
        simp [hvec, hidx]
    · split
      · intro s hs; simp at hs
      · intro s hs; simp at hs
  have hct : ∀ ho, AtomsOK p (ctVertexLineD t H pm ho) := by
    intro ho
    unfold ctVertexLineD
    split
    · refine atomsOK_fsmul _ (hLF _ ?_)
      intro s hs hn
      simp only [momLine, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · exact (hn (by simp [hd, ltCoeff_dir_zero])).elim
    · refine atomsOK_fsmul _ ?_
      cases pm <;> intro s hs _ <;> simp only [List.mem_singleton] at hs <;> subst hs <;>
        simp [hvec, hidx]
    · intro s hs; simp at hs
  refine atomsOK_fsmul _ (atomsOK_foldr _ ?_)
  intro xs hxs
  unfold chainElemsD at hxs
  split at hxs
  · simp at hxs
  · simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hxs
    rcases hxs with ⟨ho, -, rfl | rfl⟩ | rfl
    · exact hq ho
    · intro s hs hn
      rw [List.mem_append] at hs
      rcases hs with hs | hs
      exacts [hv _ s hs hn, hct ho s hs hn]
    · exact hq _

/-- **[R.15a.3.E.h2u15] Chain matrices of a gluon-free term at `dir = 0` are `d`-independent in
the photon modes used by [GE.E24t] when no chain carries both photon vertices**: the momenta mode,
and the metric mode with the photon index fixed to a basis slot (the hypothesis of
[R.15a.3.E.h2t1], [R.15a.3.E.h2t2]). -/
theorem chainMatMD_eq_four_of_dir_zero (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0)
    (η : ℝ) (d : ℂ) (hg : ∀ h, Γ.g.field h ≠ .gluon) (hss : List (List (Fin Γ.g.nH)))
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false) :
    ∀ pm hs μT ρ, (pm = .momenta ∨ ρ ≠ none ∨
        hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = true) →
      chainMatMD t H η d pm hs μT ρ = chainMatMD t H η 4 pm hs μT ρ := by
  intro pm hs μT ρ hcase
  rw [chainMatMD_eq_of_noGluon t H η d pm hs μT ρ hg, chainMatMD_eq_of_noGluon t H η 4 pm hs μT ρ hg]
  have hph : ∀ a, labelFree [a] = true → photonAtomOK Γ.g.nH a = true := fun a ha => by
    cases a <;> simp_all [labelFree, photonAtomOK]
  have hM : AtomsOK (photonAtomOK Γ.g.nH) (chainLineD t H η pm hs []) :=
    atomsOK_chainLineD t hd η pm hs _ hph fun _ => by simp [photonAtomOK]
  rcases hcase with rfl | hρ | h
  · have hL : AtomsOK (fun a => labelFree [a]) (chainLineD t H η .momenta hs []) :=
      atomsOK_chainLineD t hd η _ hs _ (fun _ h => h) (fun h => by cases h)
    refine flatMatD_eq_four_of_labelFree H d _ ?_
    cases ρ with
    | none => exact (atomsOK_labelFree_iff _).1 hL
    | some r => exact labelFree_photonSubst r hM
  · obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hρ
    exact flatMatD_eq_four_of_labelFree H d _ (labelFree_photonSubst r hM)
  · rw [hp] at h; exact absurd h (by simp)

/-- **[R.15a.3.E.h2u16] `F1` scaling of a gluon-free several-chain term at `dir = 0`** (B67, S8):
with no PDF, no single open chain, open chains `hss` none of which carries both photon vertices,
the target at `vT`, the `d`-dimensional `F1` pre-integrand is `2/(d − 2)` times its `d = 4` value
([R.15a.3.E.h2t4] with the chain hypothesis discharged by [R.15a.3.E.h2u15]). -/
theorem preIntegrandD_F1_eq_smul_of_dir_zero (t : Term Γ) {H : HardSplit Γ} (hdir : H.dir = 0)
    (η : ℝ) (d : ℂ) (hg : ∀ h, Γ.g.field h ≠ .gluon) (hss : List (List (Fin Γ.g.nH)))
    (vT : Fin Γ.g.nV) (hpdf : t.kin.pdf = none) (hoc : openChain t = none)
    (hch : openChains t = some hss)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hi : t.factorTerm.kin.i = .F1)
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false) :
    preIntegrandD t H η d = 2 / (d - 2) * preIntegrandD t H η 4 :=
  preIntegrandD_F1_eq_smul t H η d hss vT hpdf hoc hch hT hi
    (chainMatMD_eq_four_of_dir_zero t.factorTerm hdir η d hg hss hp)

end CtGraphs

end DISFact
