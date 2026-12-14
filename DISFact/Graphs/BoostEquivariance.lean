import DISFact.Graphs.GraphExpr

/-!
# Boost equivariance of the flat-line pipeline (B59)

The light-cone boost `(+, −) ↦ (+/ρ, ρ −)` acts on the covariant components `Fin 4 → ℂ`
of [GE] as `boostV ρ`, and on Dirac space by `spinB ρ = (ρ + 1) + (ρ − 1) γ⁰γ³`. This file
proves the reusable core of the PDF scaling laws [G.38.E27]/[G.38.E28]:
* the Uncross pipeline ([N.U12]) is natural in the vector type (it never inspects a vector);
* the boost moves `n̸ = FourD.nP` and `n̸̄ = FourD.nM` by `ρ` and `ρ⁻¹`, and the CDR terms carry
  them in pairs, so the pipeline's output is unchanged when its own `n, n̄` are boosted;
* hence `flatMatD` of boosted vectors is `spinB ρ` conjugation of `flatMatD` ([G.38.E40]).
-/

namespace DISFact

namespace Chain

open DiracModel4

section Natural

variable {V W : Type*} (f : V → W)

/-- **[G.38.E33]** Push the vectors of an atom forward along `f`. -/
def Atom.map : Atom V → Atom W
  | .vec v => .vec (f v)
  | .idx k => .idx k
  | .lT => .lT

/-- **[G.38.E33]** Push the vectors of a flat term forward along `f`. -/
def ftMap (t : FTerm V) : FTerm W := (t.1, t.2.map (Atom.map f))

/-- **[G.38.E33]** Helper for the boost equivariance (`ftMap_fst`). -/
@[simp] theorem ftMap_fst (t : FTerm V) : (ftMap f t).1 = t.1 := rfl
/-- **[G.38.E33]** Helper for the boost equivariance (`ftMap_snd`). -/
@[simp] theorem ftMap_snd (t : FTerm V) : (ftMap f t).2 = t.2.map (Atom.map f) := rfl

/-- **[G.38.E40]** Changing atom vectors preserves the nonzero-coefficient filter. -/
theorem filter_ftMap (ts : List (FTerm V)) :
    ((ts.map (ftMap f)).filter fun t => decide (t.1 ≠ 0)) =
      (ts.filter fun t => decide (t.1 ≠ 0)).map (ftMap f) := by
  rw [List.filter_map]
  refine congrArg (fun p : FTerm V → Bool => (ts.filter p).map (ftMap f)) (funext fun t => ?_)
  by_cases ht : t.1 = 0 <;> simp [Function.comp_def, ftMap_fst, ht]

/-- **[G.38.E33]** `label?` does not see vectors. -/
@[simp] theorem Atom.label?_map (a : Atom V) : (a.map f).label? = a.label? := by
  cases a <;> rfl

/-- **[G.38.E33]** Helper for the boost equivariance (`Atom.isLT_map`). -/
@[simp] theorem Atom.isLT_map (a : Atom V) : (a.map f).isLT = a.isLT := by
  cases a <;> rfl

/-- **[G.38.E33]** Helper for the boost equivariance (`Atom.hasLabel_map`). -/
@[simp] theorem Atom.hasLabel_map (k : ℕ) (a : Atom V) : (a.map f).hasLabel k = a.hasLabel k := by
  cases a <;> rfl

/-- **[G.38.E33]** The labels of a mapped word. -/
theorem filterMap_label?_map (w : List (Atom V)) :
    (w.map (Atom.map f)).filterMap Atom.label? = w.filterMap Atom.label? := by
  rw [List.filterMap_map]
  congr 1
  funext a
  simp

/-- **[G.38.E33]** Helper for the boost equivariance (`pickLabel_map`). -/
theorem pickLabel_map (w : List (Atom V)) : pickLabel (w.map (Atom.map f)) = pickLabel w := by
  simp only [pickLabel, filterMap_label?_map]

/-- **[G.38.E33]** Helper for the boost equivariance (`freshLabel_map`). -/
theorem freshLabel_map (w : List (Atom V)) : freshLabel (w.map (Atom.map f)) = freshLabel w := by
  simp only [freshLabel, filterMap_label?_map]

/-- **[G.38.E33]** Helper for the boost equivariance (`ltCount_map`). -/
theorem ltCount_map (w : List (Atom V)) : ltCount (w.map (Atom.map f)) = ltCount w := by
  simp only [ltCount, List.countP_map]
  congr 1
  funext a
  simp

/-- **[G.38.E33]** Helper for the boost equivariance (`labelFree_map`). -/
theorem labelFree_map (w : List (Atom V)) : labelFree (w.map (Atom.map f)) = labelFree w := by
  simp only [labelFree, List.all_map]
  congr 1
  funext a
  cases a <;> rfl

/-- **[G.38.E33]** Helper for the boost equivariance (`splitLT_map`). -/
theorem splitLT_map (w : List (Atom V)) :
    splitLT (w.map (Atom.map f)) =
      (splitLT w).map fun ps => (ps.1.map (Atom.map f), ps.2.map (Atom.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splitLT, Atom.isLT_map, ih]
    split <;> simp [Option.map_map, Function.comp_def]

/-- **[G.38.E33]** Helper for the boost equivariance (`splitLT2_map`). -/
theorem splitLT2_map (w : List (Atom V)) :
    splitLT2 (w.map (Atom.map f)) =
      (splitLT2 w).map fun x =>
        (x.1.map (Atom.map f), x.2.1.map (Atom.map f), x.2.2.map (Atom.map f)) := by
  unfold splitLT2
  rw [splitLT_map]
  rcases splitLT w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some]
    rw [splitLT_map]
    rcases splitLT s with _ | ⟨M, R⟩ <;> rfl

/-- **[G.38.E33]** Helper for the boost equivariance (`splitAux_map`). -/
theorem splitAux_map (k : ℕ) (w : List (Atom V)) :
    splitAux k (w.map (Atom.map f)) =
      (splitAux k w).map fun ps => (ps.1.map (Atom.map f), ps.2.map (Atom.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, splitAux, Atom.hasLabel_map, ih]
    split <;> simp [Option.map_map, Function.comp_def]

/-- **[G.38.E33]** Helper for the boost equivariance (`splitPair_map`). -/
theorem splitPair_map (k : ℕ) (w : List (Atom V)) :
    splitPair k (w.map (Atom.map f)) =
      (splitPair k w).map fun x =>
        (x.1.map (Atom.map f), x.2.1.map (Atom.map f), x.2.2.map (Atom.map f)) := by
  unfold splitPair
  rw [splitAux_map]
  rcases splitAux k w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some]
    rw [splitAux_map]
    rcases splitAux k s with _ | ⟨M, R⟩ <;> rfl

/-- **[G.38.E33]** Helper for the boost equivariance (`cpairRev_map`). -/
theorem cpairRev_map (d : ℂ) (R : List (Atom V)) :
    cpairRev d (R.map (Atom.map f)) = (cpairRev d R).map (ftMap f) := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    simp only [List.map_cons, cpairRev, ih, List.map_map, ftMap, List.map_reverse,
      Function.comp_def, List.map_append, List.map_nil]

/-- **[G.38.E33]** Helper for the boost equivariance (`cpair_map`). -/
theorem cpair_map (d : ℂ) (M : List (Atom V)) :
    cpair d (M.map (Atom.map f)) = (cpair d M).map (ftMap f) := by
  rw [cpair, ← List.map_reverse, cpairRev_map, cpair]

/-- **[G.38.E33]** Helper for the boost equivariance (`elimTerm_map`). -/
theorem elimTerm_map (d : ℂ) (k : ℕ) (t : FTerm V) :
    elimTerm d k (ftMap f t) = (elimTerm d k t).map (ftMap f) := by
  unfold elimTerm
  rw [ftMap_snd, splitPair_map]
  rcases splitPair k t.2 with _ | ⟨L, M, R⟩
  · rfl
  · simp only [Option.map_some, cpair_map, List.map_map, Function.comp_def, ftMap,
      List.map_append]

/-- **[G.38.E34]** Elimination of Lorentz pairs is natural in the vector type. -/
theorem elimN_map (d : ℂ) : ∀ (n : ℕ) (t : FTerm V),
    elimN d n (ftMap f t) = (elimN d n t).map (ftMap f)
  | 0, t => rfl
  | n + 1, t => by
    simp only [elimN, ftMap_snd, pickLabel_map]
    rcases pickLabel t.2 with _ | k
    · rfl
    · simp only [elimTerm_map, List.flatMap_map, List.map_flatMap, elimN_map d n]

/-- **[G.38.E33]** Helper for the boost equivariance (`cdrTerm_map`). -/
theorem cdrTerm_map (n nb : V) (d : ℂ) (t : FTerm V) :
    cdrTerm (f n) (f nb) d (ftMap f t) =
      (cdrTerm n nb d t).map fun p => (p.1.map (ftMap f), p.2.map (ftMap f)) := by
  unfold cdrTerm
  simp only [ftMap_snd, ltCount_map, ftMap_fst]
  split_ifs <;> try rfl
  rw [splitLT2_map, freshLabel_map]
  rcases splitLT2 t.2 with _ | ⟨L, M, R⟩
  · rfl
  · simp [ftMap, Atom.map]

/-- **[G.38.E35]** The pipeline [N.U12] is natural in the vector type: it never inspects a
vector. -/
theorem uncrossSplit_map (n nb : V) (d : ℂ) (ts : List (FTerm V)) :
    uncrossSplit (f n) (f nb) d (ts.map (ftMap f)) =
      (uncrossSplit n nb d ts).map fun p => (p.1.map (ftMap f), p.2.map (ftMap f)) := by
  have hm : ∀ ts : List (FTerm V), (ts.map (ftMap f)).mapM (cdrTerm (f n) (f nb) d) =
      (ts.mapM (cdrTerm n nb d)).map
        (List.map fun p => (p.1.map (ftMap f), p.2.map (ftMap f))) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.mapM_cons, cdrTerm_map, ih]
      rcases cdrTerm n nb d t with _ | p <;> rcases ts.mapM (cdrTerm n nb d) with _ | ps <;> rfl
  unfold uncrossSplit
  rw [hm]
  rcases ts.mapM (cdrTerm n nb d) with _ | parts
  · rfl
  · have hl : ∀ l : List (FTerm V), (l.map (ftMap f)).flatMap (fun t => elimN d t.2.length t) =
        (l.flatMap fun t => elimN d t.2.length t).map (ftMap f) := by
      intro l
      simp only [List.flatMap_map, List.map_flatMap, ftMap_snd, List.length_map, elimN_map]
    have hf : ∀ g : List (FTerm V) × List (FTerm V) → List (FTerm V),
        (parts.map fun x => (g x).map (ftMap f)).flatten = (parts.map g).flatten.map (ftMap f) := by
      intro g
      rw [List.map_flatten, List.map_map]
      rfl
    simp only [Option.map_some, List.map_map, Function.comp_def]
    rw [hf (fun x => x.1), hf (fun x => x.2), hl, hl, ← List.map_append, List.all_map]
    simp only [Function.comp_def, ftMap_snd, labelFree_map]
    split <;> rfl

end Natural

section Boost

open Matrix

/-- **[G.38.E36]** The light-cone boost `(+, −) ↦ (+/ρ, ρ −)` on covariant components
(`cvec`, `v^± = (v₀ ∓ v₃)/√2` there). -/
noncomputable def boostV (ρ : ℂ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![(ρ⁻¹ * (v 0 - v 3) + ρ * (v 0 + v 3)) / 2, v 1, v 2,
    (ρ * (v 0 + v 3) - ρ⁻¹ * (v 0 - v 3)) / 2]

/-- **[G.38.E36]** `γ⁰γ³` in the Dirac representation of `DiracModel4`. -/
def kγ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- **[G.38.E36]** The spinor boost, up to normalization: `(ρ + 1) + (ρ − 1) γ⁰γ³`. -/
noncomputable def spinB (ρ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (ρ + 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (ρ - 1) • kγ

/-- **[G.38.E36]** Inverse of [G.38.E36]'s `spinB` (`(γ⁰γ³)² = 1`). -/
noncomputable def spinBinv (ρ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (4 * ρ)⁻¹ • ((ρ + 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (ρ - 1) • kγ)

/-- **[G.38.E36]** Helper for the boost equivariance (`kγ_mul_self`). -/
theorem kγ_mul_self : kγ * kγ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kγ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- **[G.38.E36]** Helper for the boost equivariance (`spinB_mul_inv`). -/
theorem spinB_mul_inv {ρ : ℂ} (hρ : ρ ≠ 0) : spinB ρ * spinBinv ρ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinB, spinBinv, kγ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    field_simp <;> ring

/-- **[G.38.E36]** Helper for the boost equivariance (`spinBinv_mul`). -/
theorem spinBinv_mul {ρ : ℂ} (hρ : ρ ≠ 0) : spinBinv ρ * spinB ρ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinB, spinBinv, kγ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    field_simp <;> ring

/-- **[G.38.E36]** The spinor boost intertwines the vector boost: `γ(Bv) S = S γ(v)`. -/
theorem slash_boost_mul (ρ : ℂ) (hρ : ρ ≠ 0) (v : Fin 4 → ℂ) :
    DiracModel4.γ (boostV ρ v) * spinB ρ = spinB ρ * DiracModel4.γ v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DiracModel4.γ, DiracModel4.slashM, spinB, kγ, boostV, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.one_apply] <;> field_simp <;> ring


/-- **[G.38.E36]** `γ(Bv) = S γ(v) S⁻¹`. -/
theorem slash_boost {ρ : ℂ} (hρ : ρ ≠ 0) (v : Fin 4 → ℂ) :
    DiracModel4.γ (boostV ρ v) = spinB ρ * DiracModel4.γ v * spinBinv ρ := by
  rw [← slash_boost_mul ρ hρ, mul_assoc, spinB_mul_inv hρ, mul_one]

/-- **[G.38.E36]** The boost scales `n = FourD.nP` by `ρ`. -/
theorem boostV_nP (ρ : ℂ) : boostV ρ FourD.nP = ρ • FourD.nP := by
  ext i; fin_cases i <;> simp [boostV, FourD.nP] <;> ring

/-- **[G.38.E36]** The boost scales `n̄ = FourD.nM` by `ρ⁻¹`. -/
theorem boostV_nM (ρ : ℂ) : boostV ρ FourD.nM = ρ⁻¹ • FourD.nM := by
  ext i; fin_cases i <;> simp [boostV, FourD.nM] <;> ring

end Boost

section Balance

variable {V : Type*}

/-- **[G.38.E37]** Weight of an atom over `V ⊕ Bool` for a vector weight `ω`: `ω v` for
`inl v`; the pipeline's symbolic `n` (`inr true`) has `−1` and `n̄` (`inr false`) has `+1`
(so `B(n) = ρ n`, `B(n̄) = ρ⁻¹ n̄` reads `n = ρ⁻¹ B(n)`, `n̄ = ρ B(n̄)`). -/
def Atom.bal (ω : V → ℤ) : Atom (V ⊕ Bool) → ℤ
  | .vec (.inl v) => ω v
  | .vec (.inr true) => -1
  | .vec (.inr false) => 1
  | .idx _ => 0
  | .lT => 0

/-- **[G.38.E37]** Weight of an atom over `V`. -/
def Atom.wt (ω : V → ℤ) : Atom V → ℤ
  | .vec v => ω v
  | _ => 0

/-- **[G.38.E37]** Weight of a word. -/
def wbal (ω : V → ℤ) (w : List (Atom (V ⊕ Bool))) : ℤ := (w.map (Atom.bal ω)).sum

variable (ω : V → ℤ)

/-- **[G.38.E37]** Helper for the boost equivariance (`wbal_nil`). -/
@[simp] theorem wbal_nil : wbal ω ([] : List (Atom (V ⊕ Bool))) = 0 := rfl
/-- **[G.38.E37]** Helper for the boost equivariance (`wbal_cons`). -/
@[simp] theorem wbal_cons (a : Atom (V ⊕ Bool)) (w : List (Atom (V ⊕ Bool))) :
    wbal ω (a :: w) = a.bal ω + wbal ω w := by simp [wbal]
/-- **[G.38.E37]** Helper for the boost equivariance (`wbal_append`). -/
@[simp] theorem wbal_append (w w' : List (Atom (V ⊕ Bool))) :
    wbal ω (w ++ w') = wbal ω w + wbal ω w' := by simp [wbal]
/-- **[G.38.E37]** Helper for the boost equivariance (`wbal_perm`). -/
theorem wbal_perm {w w' : List (Atom (V ⊕ Bool))} (h : w.Perm w') : wbal ω w = wbal ω w' :=
  (h.map _).sum_eq

/-- **[G.38.E37]** Helper for the boost equivariance (`wbal_map_inl`). -/
theorem wbal_map_inl (w : List (Atom V)) :
    wbal ω (w.map (Atom.map Sum.inl)) = (w.map (Atom.wt ω)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [Atom.map, Atom.bal, Atom.wt, ih]

/-- **[G.38.E37]** Helper for the boost equivariance (`splitLT_spec`). -/
theorem splitLT_spec {U : Type*} : ∀ {w p s : List (Atom U)}, splitLT w = some (p, s) →
    w = p ++ Atom.lT :: s
  | [], _, _, h => by simp [splitLT] at h
  | t :: w, p, s, h => by
    simp only [splitLT] at h
    split_ifs at h with ht
    · cases t <;> simp_all [Atom.isLT]
    · obtain ⟨⟨p', s'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp [splitLT_spec h1]

/-- **[G.38.E37]** Helper for the boost equivariance (`splitLT2_spec`). -/
theorem splitLT2_spec {U : Type*} {w L M R : List (Atom U)} (h : splitLT2 w = some (L, M, R)) :
    w = L ++ Atom.lT :: (M ++ Atom.lT :: R) := by
  unfold splitLT2 at h
  rcases h1 : splitLT w with _ | ⟨L', s⟩ <;> rw [h1] at h
  · simp at h
  · obtain ⟨⟨M', R'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    rw [splitLT_spec h1, splitLT_spec h2]

/-- **[G.38.E37]** Helper for the boost equivariance (`splitPair_spec'`). -/
theorem splitPair_spec' {U : Type*} (a : ℕ) {w L M R : List (Atom U)}
    (h : splitPair a w = some (L, M, R)) : w = L ++ Atom.idx a :: (M ++ Atom.idx a :: R) := by
  unfold splitPair at h
  rcases h1 : splitAux a w with _ | ⟨L', s⟩ <;> rw [h1] at h
  · simp at h
  · obtain ⟨⟨M', R'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    rw [(splitAux_spec a h1).1, (splitAux_spec a h2).1]

/-- **[G.38.E37]** The CDR step keeps the weight of every term: `n` and `n̄` enter in pairs. -/
theorem cdrTerm_bal (d : ℂ) (k : ℤ) (t : FTerm (V ⊕ Bool)) (ht : wbal ω t.2 = k)
    {p : List (FTerm (V ⊕ Bool)) × List (FTerm (V ⊕ Bool))}
    (h : cdrTerm (Sum.inr true) (Sum.inr false) d t = some p) :
    ∀ u ∈ p.1 ++ p.2, wbal ω u.2 = k := by
  unfold cdrTerm at h
  split_ifs at h
  · cases h; simpa using ht
  · cases h; simp
  · rcases h2 : splitLT2 t.2 with _ | ⟨L, M, R⟩ <;> rw [h2] at h
    · simp at h
    · cases h
      rw [splitLT2_spec h2] at ht
      simp only [wbal_append, wbal_cons, Atom.bal] at ht
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false]
      rintro u (rfl | rfl | rfl) <;> simp only [wbal_append, wbal_cons, Atom.bal] <;> omega

/-- **[G.38.E37]** Eliminating a pair keeps the weight of a term. -/
theorem elimTerm_bal (d : ℂ) (k : ℤ) (a : ℕ) (t : FTerm (V ⊕ Bool)) (ht : wbal ω t.2 = k) :
    ∀ u ∈ elimTerm d a t, wbal ω u.2 = k := by
  unfold elimTerm
  rcases h : splitPair a t.2 with _ | ⟨L, M, R⟩
  · simpa using ht
  · intro u hu
    simp only [List.mem_map] at hu
    obtain ⟨t', ht', rfl⟩ := hu
    rw [splitPair_spec' a h] at ht
    simp only [wbal_append, wbal_cons, Atom.bal] at ht ⊢
    rw [wbal_perm ω (cpair_perm d M t' ht')]
    omega

/-- **[G.38.E37]** Helper for the boost equivariance (`elimN_bal`). -/
theorem elimN_bal (d : ℂ) (k : ℤ) : ∀ (n : ℕ) (t : FTerm (V ⊕ Bool)), wbal ω t.2 = k →
    ∀ u ∈ elimN d n t, wbal ω u.2 = k
  | 0, t, ht => by simpa [elimN] using ht
  | n + 1, t, ht => by
    unfold elimN
    rcases pickLabel t.2 with _ | a
    · simpa using ht
    · intro u hu
      obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
      exact elimN_bal d k n v (elimTerm_bal ω d k a t ht v hv) u hu

/-- **[G.38.E37]** Helper for the boost equivariance (`mapM_cdr_bal`). -/
theorem mapM_cdr_bal (d : ℂ) (k : ℤ) : ∀ (ts : List (FTerm (V ⊕ Bool)))
    (parts : List (List (FTerm (V ⊕ Bool)) × List (FTerm (V ⊕ Bool)))),
    (∀ t ∈ ts, wbal ω t.2 = k) → ts.mapM (cdrTerm (Sum.inr true) (Sum.inr false) d) = some parts →
    ∀ p ∈ parts, ∀ u ∈ p.1 ++ p.2, wbal ω u.2 = k
  | [], parts, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | t :: ts, parts, hts, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨p, hp, ps, hps, rfl⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact cdrTerm_bal ω d k t (hts t (List.mem_cons_self ..)) hp
    · exact mapM_cdr_bal d k ts ps (fun t' h' => hts t' (List.mem_cons_of_mem _ h')) hps q hq

/-- **[G.38.E37]** The pipeline run with symbolic `n, n̄` on input terms of weight `k` returns
label-free terms of weight `k`. -/
theorem uncrossSplit_bal (d : ℂ) (k : ℤ) (ts : List (FTerm (V ⊕ Bool)))
    (hts : ∀ t ∈ ts, wbal ω t.2 = k) {w₀ w₁ : List (FTerm (V ⊕ Bool))}
    (h : uncrossSplit (Sum.inr true) (Sum.inr false) d ts = some (w₀, w₁)) :
    ∀ u ∈ w₀ ++ w₁, wbal ω u.2 = k ∧ labelFree u.2 = true := by
  unfold uncrossSplit at h
  rcases hm : ts.mapM (cdrTerm (Sum.inr true) (Sum.inr false) d) with _ | parts <;> rw [hm] at h
  · simp at h
  · dsimp only at h
    split_ifs at h with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro u hu
    refine ⟨?_, List.all_eq_true.mp hl u hu⟩
    have hb := mapM_cdr_bal ω d k ts parts hts hm
    simp only [List.mem_append, List.mem_flatMap, List.mem_flatten, List.mem_map] at hu
    rcases hu with ⟨v, ⟨l, ⟨p, hp, rfl⟩, hv⟩, hu⟩ | ⟨v, ⟨l, ⟨p, hp, rfl⟩, hv⟩, hu⟩
    · exact elimN_bal ω d k _ v (hb p hp v (List.mem_append_left _ hv)) u hu
    · exact elimN_bal ω d k _ v (hb p hp v (List.mem_append_right _ hv)) u hu

end Balance

section Assemble

variable {V : Type*}

/-- **[G.38.E38]** Realize the symbolic `n, n̄` of [G.38.E37] as `FourD.nP`, `FourD.nM`, and
the other vectors through `g`. -/
noncomputable def realV (g : V → Fin 4 → ℂ) : V ⊕ Bool → Fin 4 → ℂ
  | .inl v => g v
  | .inr true => FourD.nP
  | .inr false => FourD.nM

/-- **[G.38.E38]** Helper for the boost equivariance (`Atom.map_map`). -/
theorem Atom.map_map {U V W : Type*} (f : V → W) (g : U → V) (a : Atom U) :
    (a.map g).map f = a.map (f ∘ g) := by
  cases a <;> rfl

/-- **[G.38.E38]** Helper for the boost equivariance (`ftMap_ftMap`). -/
theorem ftMap_ftMap {U V W : Type*} (f : V → W) (g : U → V) (t : FTerm U) :
    ftMap f (ftMap g t) = ftMap (f ∘ g) t := by
  simp [ftMap, List.map_map, Function.comp_def, Atom.map_map]

/-- **[G.38.E38]** Helper for the boost equivariance (`Atom.map_id`). -/
theorem Atom.map_id {V : Type*} (a : Atom V) : a.map id = a := by
  cases a <;> rfl

/-- **[G.38.E38]** Helper for the boost equivariance (`ftMap_id`). -/
theorem ftMap_id {V : Type*} (t : FTerm V) : ftMap id t = t := by
  simp [ftMap, show Atom.map (id : V → V) = id from funext Atom.map_id]

/-- **[G.38.E38]** Helper for the boost equivariance (`map_ftMap_inl`). -/
theorem map_ftMap_inl (g : V → Fin 4 → ℂ) (ts : List (FTerm V)) :
    (ts.map (ftMap Sum.inl)).map (ftMap (realV g)) = ts.map (ftMap g) := by
  rw [List.map_map]
  congr 1
  funext t
  exact ftMap_ftMap _ _ t

/-- **[G.38.E38]** A label-free word whose atoms are `c^weight` times boosted vectors is
`c^weight` times the `spinB` conjugate. -/
theorem wordEnv_weighted {d ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (R₁ Rρ : V ⊕ Bool → Fin 4 → ℂ)
    (hR : ∀ x, Rρ x = ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (R₁ x))
    (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) (u : List (Atom (V ⊕ Bool))) (hu : labelFree u = true) :
    wordEnv (DiracModelD.rules d) x l (u.map (Atom.map Rρ)) =
      ρ ^ wbal ω u • (spinB ρ * wordEnv (DiracModelD.rules d) x l (u.map (Atom.map R₁)) *
        spinBinv ρ) := by
  induction u with
  | nil => simp [wordEnv, spinB_mul_inv hρ]
  | cons a u ih =>
    simp only [labelFree, List.all_cons, Bool.and_eq_true] at hu
    rw [List.map_cons, List.map_cons, wordEnv_cons, wordEnv_cons, ih hu.2, wbal_cons]
    rcases a with y | k | _
    · simp only [Atom.map, Atom.vecOf, rules_γ, hR y, map_smul, slash_boost hρ]
      rw [smul_mul_smul_comm, zpow_add₀ hρ]
      generalize wordEnv (DiracModelD.rules d) x l (u.map (Atom.map R₁)) = W
      have hc : spinB ρ * DiracModel4.γ (R₁ y) * spinBinv ρ * (spinB ρ * W * spinBinv ρ) =
          spinB ρ * (DiracModel4.γ (R₁ y) * W) * spinBinv ρ := by
        calc _ = spinB ρ * DiracModel4.γ (R₁ y) * (spinBinv ρ * spinB ρ) * W * spinBinv ρ := by
                noncomm_ring
          _ = _ := by rw [spinBinv_mul hρ]; noncomm_ring
      rw [hc]
    · simp at hu
    · simp at hu

/-- **[G.38.E38]** Helper for the boost equivariance (`fsum_weighted`). -/
theorem fsum_weighted {d ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (k : ℤ) (R₁ Rρ : V ⊕ Bool → Fin 4 → ℂ)
    (hR : ∀ x, Rρ x = ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (R₁ x)) :
    ∀ (w : List (FTerm (V ⊕ Bool))), (∀ u ∈ w, wbal ω u.2 = k ∧ labelFree u.2 = true) →
    fsum (DiracModelD.rules d) 0 0 (w.map (ftMap Rρ)) =
      ρ ^ k • (spinB ρ * fsum (DiracModelD.rules d) 0 0 (w.map (ftMap R₁)) * spinBinv ρ)
  | [], _ => by simp [fsum]
  | u :: w, hw => by
    simp only [List.map_cons, fsum_cons, ftMap_fst, ftMap_snd]
    rw [wordEnv_weighted hρ ω R₁ Rρ hR 0 0 u.2 (hw u (List.mem_cons_self ..)).2,
      (hw u (List.mem_cons_self ..)).1,
      fsum_weighted hρ ω k R₁ Rρ hR w (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    rw [smul_comm u.1]

/-- **[G.38.E38]** Helper for the boost equivariance (`eval_weighted`). -/
theorem eval_weighted {d ρ : ℂ} (hρ : ρ ≠ 0) (ω : V → ℤ) (k : ℤ) (R₁ Rρ : V ⊕ Bool → Fin 4 → ℂ)
    (hR : ∀ x, Rρ x = ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (R₁ x))
    (w : List (FTerm (V ⊕ Bool))) (hw : ∀ u ∈ w, wbal ω u.2 = k ∧ labelFree u.2 = true) :
    (toWord (w.map (ftMap Rρ))).eval (DiracModelD.rules d) =
      ρ ^ k • (spinB ρ * (toWord (w.map (ftMap R₁))).eval (DiracModelD.rules d) * spinBinv ρ) := by
  have hlf : ∀ g : V ⊕ Bool → Fin 4 → ℂ, ∀ u ∈ w.map (ftMap g), labelFree u.2 = true := by
    intro g u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [ftMap_snd, labelFree_map]
    exact (hw v hv).2
  rw [eval_toWord _ 0 0 _ (hlf _), eval_toWord _ 0 0 _ (hlf _),
    fsum_weighted hρ ω k R₁ Rρ hR w hw]

/-- **[G.38.E39]** Both values of the pipeline as matrices in `DiracModelD.rules d`. -/
noncomputable def evalPair (d : ℂ) (p : List (FTerm (Fin 4 → ℂ)) × List (FTerm (Fin 4 → ℂ))) :
    Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  ((toWord p.1).eval (DiracModelD.rules d), (toWord p.2).eval (DiracModelD.rules d))

/-- **[G.38.E39]** Weighted boost equivariance of the pipeline [N.U12] (`n = FourD.nP`,
`n̄ = FourD.nM`, values in `DiracModelD.rules d`). The input atoms are vectors `g x` of weight
`ω x`; replacing each by `ρ^{ω x} B_ρ(g x)` multiplies both outputs by `ρ^k` (`k` the weight of
every input term) and conjugates them by `spinB ρ`. -/
theorem uncrossSplit_weighted {ρ : ℂ} (hρ : ρ ≠ 0) (d : ℂ) (ω : V → ℤ) (k : ℤ)
    (g : V → Fin 4 → ℂ) (ts : List (FTerm V)) (hk : ∀ t ∈ ts, (t.2.map (Atom.wt ω)).sum = k) :
    (uncrossSplit FourD.nP FourD.nM d
        (ts.map (ftMap fun x => ρ ^ ω x • boostV ρ (g x)))).map (evalPair d) =
      (uncrossSplit FourD.nP FourD.nM d (ts.map (ftMap g))).map fun p =>
        (ρ ^ k • (spinB ρ * (evalPair d p).1 * spinBinv ρ),
          ρ ^ k • (spinB ρ * (evalPair d p).2 * spinBinv ρ)) := by
  have hts : ∀ t ∈ ts.map (ftMap Sum.inl), wbal ω t.2 = k := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    rw [ftMap_snd, wbal_map_inl]
    exact hk v hv
  have hU1 := uncrossSplit_map (realV g) (Sum.inr true) (Sum.inr false) d
    (ts.map (ftMap Sum.inl))
  have hU2 := uncrossSplit_map (realV fun x => ρ ^ ω x • boostV ρ (g x)) (Sum.inr true)
    (Sum.inr false) d (ts.map (ftMap Sum.inl))
  simp only [realV] at hU1 hU2
  rw [map_ftMap_inl] at hU1 hU2
  rw [hU1, hU2]
  have hR : ∀ x, realV (fun x => ρ ^ ω x • boostV ρ (g x)) x =
      ρ ^ (Atom.bal ω (.vec x)) • boostV ρ (realV g x) := by
    rintro (v | _ | _)
    · rfl
    · simp [realV, Atom.bal, boostV_nM, smul_smul, hρ]
    · simp [realV, Atom.bal, boostV_nP, smul_smul, hρ]
  rcases hU : uncrossSplit (Sum.inr true) (Sum.inr false) d (ts.map (ftMap Sum.inl)) with
    _ | ⟨w₀, w₁⟩
  · rfl
  · have hb := uncrossSplit_bal ω d k _ hts hU
    simp only [Option.map_some, evalPair, Option.some.injEq, Prod.mk.injEq]
    exact ⟨eval_weighted hρ ω k _ _ hR w₀ (fun u hu => hb u (List.mem_append_left _ hu)),
      eval_weighted hρ ω k _ _ hR w₁ (fun u hu => hb u (List.mem_append_right _ hu))⟩

end Assemble

end Chain

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38.E40]** Weighted boost equivariance of `flatMatD` ([GE.E24g]) in the scheme `r = 0`
(`H.extra = false`, the scheme of `hardPoint`). Atoms are vectors `g x` of weight `ω x`, and
every term has total weight `k`. Replacing each vector by `ρ^{ω x} B_ρ(g x)` multiplies the
reduced matrix by `ρ^k` and conjugates it by the spinor boost. -/
theorem flatMatD_weighted {V : Type*} (H : HardSplit Γ) (hx : H.extra = false) {ρ : ℂ}
    (hρ : ρ ≠ 0) (d : ℂ) (ω : V → ℤ) (k : ℤ) (g : V → Fin 4 → ℂ) (ts : List (Chain.FTerm V))
    (hk : ∀ t ∈ ts, (t.2.map (Chain.Atom.wt ω)).sum = k) :
    flatMatD H d (ts.map (Chain.ftMap fun x => ρ ^ ω x • Chain.boostV ρ (g x))) =
      ρ ^ k • (Chain.spinB ρ * flatMatD H d (ts.map (Chain.ftMap g)) * Chain.spinBinv ρ) := by
  let ps := ts.filter fun t => decide (t.1 ≠ 0)
  have h := Chain.uncrossSplit_weighted hρ d ω k g ps
    (fun t ht => hk t (List.mem_of_mem_filter ht))
  simp only [flatMatD, hx, Bool.false_eq_true, ite_false, Chain.filter_ftMap]
  refold_let ps
  rcases hA : Chain.uncrossSplit Chain.FourD.nP Chain.FourD.nM d
      (ps.map (Chain.ftMap fun x => ρ ^ ω x • Chain.boostV ρ (g x))) with _ | ⟨a₀, a₁⟩ <;>
    rcases hB : Chain.uncrossSplit Chain.FourD.nP Chain.FourD.nM d (ps.map (Chain.ftMap g)) with
      _ | ⟨b₀, b₁⟩ <;>
    rw [hA, hB] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq, Chain.evalPair] at h
  · simp
  · dsimp only
    rw [h.1, h.2, mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- **[G.38.E41]** The light-cone boost `(+, −, ⊥) ↦ (+/ρ, ρ −, ⊥)` on `LC`. -/
noncomputable def boostLC (ρ : ℝ) (k : LC) : LC := ⟨k.plus / ρ, ρ * k.minus, k.perp⟩

/-- **[G.38.E41]** `cvec` intertwines the two boosts. -/
theorem cvec_boostLC {ρ : ℝ} (hρ : ρ ≠ 0) (k : LC) :
    cvec (boostLC ρ k) = Chain.boostV (ρ : ℂ) (cvec k) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  ext μ
  fin_cases μ <;> simp [cvec, LC.toMink, Chain.boostV, boostLC, DiracModel4.η] <;>
    field_simp <;> ring

/-- **[G.38.E41]** On the PDF ray, a light-cone vector `(p, ρ² m, ρ σ)` is `ρ` times the boost
of its unit-radius value `(p, m, σ)`: covariant components. -/
theorem cvec_ray_scale {ρ : ℝ} (hρ : ρ ≠ 0) (p m σ : ℝ) :
    cvec ⟨p, σ * (ρ ^ 2 * m), EuclideanSpace.single 0 (σ * ρ)⟩ =
      (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec ⟨p, σ * m, EuclideanSpace.single 0 (σ * 1)⟩) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  ext μ
  fin_cases μ <;> simp [cvec, LC.toMink, Chain.boostV, DiracModel4.η] <;>
    field_simp <;> ring

/-- **[G.38.E41]** The Wilson direction `n = (0, 1, 0)` has weight `−1`: `n = ρ⁻¹ B(n)`. -/
theorem cvec_wilsonDir_scale {ρ : ℝ} (hρ : ρ ≠ 0) :
    cvec wilsonDir = (ρ : ℂ)⁻¹ • Chain.boostV (ρ : ℂ) (cvec wilsonDir) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  ext μ
  fin_cases μ <;> simp [cvec, LC.toMink, Chain.boostV, DiracModel4.η, wilsonDir] <;>
    field_simp <;> ring

/-- **[G.38.E41]** A plus-only vector (the target momentum) has weight `+1`: `p = ρ B(p)`. -/
theorem cvec_plus_scale {ρ : ℝ} (hρ : ρ ≠ 0) (P : ℝ) :
    cvec ⟨P, 0, 0⟩ = (ρ : ℂ) • Chain.boostV (ρ : ℂ) (cvec ⟨P, 0, 0⟩) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  ext μ
  fin_cases μ <;> simp [cvec, LC.toMink, Chain.boostV, DiracModel4.η] <;>
    field_simp <;> ring

end GE

end DISFact
