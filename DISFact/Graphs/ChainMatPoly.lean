import DISFact.Graphs.FlatMatPoly

/-!
# [R.15c.1] helpers: the pre-integrand of a single-chain term is a finite `ε`-split

Continuation of `Graphs/FlatMatPoly.lean`. In the scheme `r = 2` with no hard direction and
`l_reg² = 0` (the tree terms of [R.15c.1], [GE.E29] with `dir = 0`, `lsq = 0`), the flat lines of
the chain [GE.E24l] have words of length at most `18 · |hs|` for every loop momentum and every `η`
([R.15c.1.h99]–h106), so [R.15c.1.h98] makes the chain matrix a polynomial in `d` of bounded
degree with matrix coefficients ([R.15c.1.h107], h108). The pre-integrand [GE.E26] of a
single-chain DIS term is then `∑ⱼ cⱼ(d) pⱼ(L, η)` with `cⱼ(d) = d^k · (∓ photonSplit d)`
([R.15c.1.h109], h111–h113), and the coefficients at `d = 4 − 2ε` are continuous at `ε = 0`
([R.15c.1.h110]).
-/

namespace DISFact

namespace GE

open Polynomial Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Word lengths of flat lines -/

/-- **[R.15c.1.h99] Word lengths under [GE.E20]:** lengths add in a product of flat lines. -/
theorem len_fmul {V : Type*} {ts us : List (Chain.FTerm V)} {a b : ℕ}
    (hts : ∀ s ∈ ts, s.2.length ≤ a) (hus : ∀ s ∈ us, s.2.length ≤ b) :
    ∀ s ∈ fmul ts us, s.2.length ≤ a + b := by
  intro s hs
  simp only [fmul, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨t, ht, u, hu, rfl⟩ := hs
  simpa using Nat.add_le_add (hts t ht) (hus u hu)

/-- **[R.15c.1.h99]** A scalar multiple [GE.E20b] keeps the word lengths. -/
theorem len_fsmul {V : Type*} {c : ℂ} {ts : List (Chain.FTerm V)} {a : ℕ}
    (hts : ∀ s ∈ ts, s.2.length ≤ a) : ∀ s ∈ fsmul c ts, s.2.length ≤ a := by
  intro s hs
  simp only [fsmul, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact hts t ht

/-- **[R.15c.1.h99]** A product of flat lines with words of length `≤ K` each. -/
theorem len_foldr_fmul {V : Type*} (K : ℕ) : ∀ (Ls : List (List (Chain.FTerm V))),
    (∀ l ∈ Ls, ∀ s ∈ l, s.2.length ≤ K) →
      ∀ s ∈ Ls.foldr fmul fone, s.2.length ≤ K * Ls.length
  | [], _ => by simp [fone]
  | l :: Ls, h => by
    have hl := len_fmul (h l (by simp)) (len_foldr_fmul K Ls fun l' hl' => h l' (by simp [hl']))
    intro s hs
    have := hl s hs
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- **[R.15c.1.h100]** The Clifford-basis line [GE.E20c] has words of length `≤ 4`. -/
theorem len_matLine (M : Matrix (Fin 4) (Fin 4) ℂ) : ∀ s ∈ matLine M, s.2.length ≤ 4 := by
  classical
  intro s hs
  unfold matLine at hs
  split_ifs at hs
  · simp [fone] at hs
    simp [hs]
  · rw [List.mem_ofFn'] at hs
    obtain ⟨I, rfl⟩ := hs
    simp only [List.length_map]
    fin_cases I <;> simp [Chain.Clifford.idx]

/-- **[R.15c.1.h100]** A momentum line [GE.E21b] has words of length `1`. -/
theorem len_momLine (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (v : LC) :
    ∀ s ∈ momLine t H h v, s.2.length ≤ 1 := by
  intro s hs
  simp only [momLine, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp

/-- **[R.15c.1.h101]** A quark line [GE.E22] has words of length `≤ 9`. -/
theorem len_quarkLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    ∀ s ∈ quarkLineD t H η ho, s.2.length ≤ 9 := by
  have hone : ∀ s ∈ (fone : List (Chain.FTerm (Fin 4 → ℂ))), s.2.length ≤ 1 := by simp [fone]
  unfold quarkLineD
  intro s hs
  refine (len_fmul (len_matLine _) (len_fmul (a := 1) ?_ (len_matLine _)) s hs).trans
    (by norm_num)
  rcases t.res ho with _ | _ | _ | g <;> dsimp only <;> split_ifs <;>
    first
    | exact hone
    | exact len_momLine _ _ _ _
    | exact len_fsmul hone
    | exact len_fsmul (len_momLine _ _ _ _)

/-- **[R.15c.1.h102] Gluon ends with short lines:** a label, or a flat line with words of length
`≤ 1`. -/
def GEnd.short : GEnd → Prop
  | .label => True
  | .lin ts => ∀ s ∈ ts, s.2.length ≤ 1

/-- **[R.15c.1.h102]** The gluon terms [GE.E23a] have short ends. -/
theorem gluonTermsD_short (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    ∀ x ∈ gluonTermsD t H η h, x.2.1.short ∧ x.2.2.short := by
  have hk := len_momLine t H h (t.propMom h H.loops)
  have hk' := len_fsmul (c := -1) hk
  have hk2 : ∀ a b, (a, b) ∈ momLine t H h (t.propMom h H.loops) → b.length ≤ 1 :=
    fun a b hab => hk _ hab
  have hk2' : ∀ a b, (a, b) ∈ fsmul (-1) (momLine t H h (t.propMom h H.loops)) →
      b.length ≤ 1 := fun a b hab => hk' _ hab
  have hk3 : ∀ a b, (a, b) ∈ vtxLine t H h → b.length ≤ 1 := by
    intro a b hab
    simp only [vtxLine, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hk3' : ∀ a b, (a, b) ∈ vtxLineRev t H (Γ.g.pair h) → b.length ≤ 1 := by
    intro a b hab
    simp only [vtxLineRev, fsmul, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hk4 : ∀ s ∈ vtxLine t H h, s.2.length ≤ 1 := fun s hs => hk3 s.1 s.2 hs
  have hk4' : ∀ s ∈ vtxLineRev t H (Γ.g.pair h), s.2.length ≤ 1 := fun s hs => hk3' s.1 s.2 hs
  intro x hx
  unfold gluonTermsD at hx
  simp only at hx
  split_ifs at hx <;> (split at hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl <;> simp only [GEnd.short, and_true] <;>
    trivial)

/-- **[R.15c.1.h103]** The vertex line [GE.E24c] has words of length `≤ 1` when the chosen gluon
terms have short ends. -/
theorem len_vertexLineD (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, e.2.2.1.short ∧ e.2.2.2.short) (v : Fin Γ.g.nV) :
    ∀ s ∈ vertexLineD t pm ch v, s.2.length ≤ 1 := by
  unfold vertexLineD
  refine len_fsmul ?_
  split
  · split <;> simp
  · split
    · simp
    · split
      · simp
      · rename_i hfind
        have hm := hch _ (List.mem_of_find?_eq_some hfind)
        split
        · split <;> simp
        · rename_i ts hts
          split_ifs at hts
          · rw [hts] at hm
            exact hm.1
          · rw [hts] at hm
            exact hm.2

/-- **[R.15c.1.h103]** The counterterm vertex line [GE.E24i] has words of length `≤ 1`. -/
theorem len_ctVertexLineD (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) (ho : Fin Γ.g.nH) :
    ∀ s ∈ ctVertexLineD t H pm ho, s.2.length ≤ 1 := by
  unfold ctVertexLineD
  split
  · exact len_fsmul (len_momLine _ _ _ _)
  · refine len_fsmul ?_
    split <;> simp
  · simp

/-- **[R.15c.1.h104]** The factors [GE.E24f] of a chain: at most `2 |hs|` lines, each with words
of length `≤ 9`. -/
theorem chainElemsD_bound (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, e.2.2.1.short ∧ e.2.2.2.short) :
    (chainElemsD t H η pm hs ch).length ≤ 2 * hs.length ∧
      ∀ l ∈ chainElemsD t H η pm hs ch, ∀ s ∈ l, s.2.length ≤ 9 := by
  cases hs with
  | nil => simp [chainElemsD]
  | cons h0 rest =>
    refine ⟨?_, ?_⟩
    · simp only [chainElemsD, List.length_append, List.length_flatMap, List.length_cons,
        List.length_nil, List.length_reverse]
      simp only [List.map_const', List.sum_replicate, List.length_reverse, smul_eq_mul]
      omega
    · intro l hl
      simp only [chainElemsD, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      rcases hl with ⟨ho, -, rfl | rfl⟩ | rfl
      · exact len_quarkLineD _ _ _ _
      · intro s hs
        simp only [List.mem_append] at hs
        rcases hs with hs | hs
        · exact (len_vertexLineD t pm ch hch _ s hs).trans (by norm_num)
        · exact (len_ctVertexLineD t H pm ho s hs).trans (by norm_num)
      · exact len_quarkLineD _ _ _ _

/-- **[R.15c.1.h105]** The flat line [GE.E24d] of a chain has words of length `≤ 18 |hs|`. -/
theorem len_chainLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, e.2.2.1.short ∧ e.2.2.2.short) :
    ∀ s ∈ chainLineD t H η pm hs ch, s.2.length ≤ 18 * hs.length := by
  obtain ⟨hlen, hel⟩ := chainElemsD_bound t H η pm hs ch hch
  intro s hs'
  have := len_fsmul (len_foldr_fmul 9 _ hel) s hs'
  calc s.2.length ≤ 9 * (chainElemsD t H η pm hs ch).length := this
    _ ≤ 9 * (2 * hs.length) := Nat.mul_le_mul_left _ hlen
    _ = 18 * hs.length := by ring

/-- **[R.15c.1.h106]** The flat line reduced in [GE.E24l] has words of length `≤ 18 |hs|`, for
every hard split, `η`, photon mode and target labels. -/
theorem len_chainMatTD_line (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    ∀ s ∈ (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))),
      s.2.length ≤ 18 * hs.length := by
  intro s hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨ch, hch, hs'⟩ := hs'
  refine len_chainLineD t H η pm hs _ ?_ s hs'
  intro e he
  rw [List.mem_append] at he
  rcases he with he | he
  · rw [List.mem_sections] at hch
    -- every entry of a section lies in one of the lists
    have key : ∀ (f : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (L : List (List _)),
        List.Forall₂ (· ∈ ·) f L → e ∈ f → ∃ l ∈ L, e ∈ l := by
      intro f L hf
      induction hf with
      | nil => simp
      | cons hab _ ih =>
        intro he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨_, List.mem_cons_self .., hab⟩
        · obtain ⟨l, hl, hel⟩ := ih he'
          exact ⟨l, List.mem_cons_of_mem _ hl, hel⟩
    obtain ⟨l, hl, hel⟩ := key ch _ hch he
    simp only [List.mem_map] at hl
    obtain ⟨h, -, rfl⟩ := hl
    simp only [List.mem_map] at hel
    obtain ⟨x, hx, rfl⟩ := hel
    exact gluonTermsD_short t H η h x hx
  · simp only [List.mem_map] at he
    obtain ⟨h, -, rfl⟩ := he
    simp [tgtGluonEntry, GEnd.short]

/-! ### The chain matrix and the pre-integrand as polynomials in `d` -/

open Chain in
/-- **[R.15c.1.h107]** A polynomial-coefficient sum `∑ₛ Pₛ(d) Mₛ` with `deg Pₛ ≤ N` is
`∑_{k ≤ N} d^k Aₖ` with `Aₖ = ∑ₛ coeff_k(Pₛ) Mₛ`. -/
theorem list_sum_eval_smul {α : Type*} (M : α → Matrix (Fin 4) (Fin 4) ℂ) (P : α → ℂ[X])
    (N : ℕ) (d : ℂ) : ∀ W : List α, (∀ s ∈ W, (P s).natDegree ≤ N) →
      (W.map fun s => (P s).eval d • M s).sum =
        ∑ k ∈ Finset.range (N + 1), d ^ k • (W.map fun s => (P s).coeff k • M s).sum
  | [], _ => by simp
  | s :: W, h => by
    have ih := list_sum_eval_smul M P N d W fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have hs : (P s).eval d = ∑ k ∈ Finset.range (N + 1), (P s).coeff k * d ^ k :=
      eval_eq_sum_range' (Nat.lt_succ_of_le (h s (List.mem_cons_self ..))) d
    simp only [List.map_cons, List.sum_cons, ih, hs, smul_add, Finset.sum_add_distrib,
      Finset.sum_smul, smul_smul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- **[R.15c.1.h108]** Unfolding of [GE.E24l]. -/
theorem chainMatTD_eq_flat (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    chainMatTD t H η d pm hs μT = flatMatD H d (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))) := rfl

/-- **[R.15c.1.h108] The chain matrix [GE.E24l] is a polynomial in `d`** at `dir = 0`,
`l_reg² = 0`, scheme `r = 2`, of degree `≤ 18 |hs|` for every loop momentum and `η`:
`chainMatTD = ∑_{k ≤ 18|hs|} d^k Aₖ` with `Aₖ` free of `d`. -/
theorem chainMatTD_eq_sum_pow (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    ∃ A : ℕ → Matrix (Fin 4) (Fin 4) ℂ, ∀ d : ℂ,
      chainMatTD t ⟨0, L, 0, true⟩ η d pm hs μT =
        ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • A k := by
  have hlen := len_chainMatTD_line t ⟨0, L, 0, true⟩ η pm hs μT
  obtain ⟨W, hW, hd⟩ := flatMatD_eq_poly (Γ := Γ) (⟨0, L, 0, true⟩ : HardSplit Γ) rfl rfl
    (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t ⟨0, L, 0, true⟩ η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t ⟨0, L, 0, true⟩ η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map
          (tgtGluonEntry μT)))
  refine ⟨fun k => (W.map fun s => s.1.coeff k •
      (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod).sum, fun d => ?_⟩
  rw [chainMatTD_eq_flat, hd d]
  have hdeg : ∀ s ∈ W, (s.1 : ℂ[X]).natDegree ≤ 18 * hs.length := fun s hs' => by
    obtain ⟨u, hu, hdeg⟩ := hW s hs'
    exact hdeg.trans (hlen u hu)
  exact list_sum_eval_smul (fun s : PTerm (Fin 4 → ℂ) =>
    (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod) (fun s => s.1)
    (18 * hs.length) d W hdeg

/-- **[R.15c.1.h109] Coefficients of the `ε`-split** of [GE.E26]: `d^k` times `−a_i(d)` (`b = false`,
the `−g` part) or `b_i(d)` (`b = true`, the `P P` part) of the projector split [GE.E23b], at
`d = 4 − 2ε`, for the index `j = (b, k)`. -/
noncomputable def splitCoeff (t : Term Γ) (j : Bool × ℕ) (ε : ℂ) : ℂ :=
  let t := t.factorTerm
  (if j.1 then (photonSplit (4 - 2 * ε) t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2
    else -(photonSplit (4 - 2 * ε) t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) * (4 - 2 * ε) ^ j.2

/-- **[R.15c.1.h110] The coefficients [R.15c.1.h109] are continuous at `ε = 0`** (the poles of
[GE.E23b] are at `d = 2`). -/
theorem continuousAt_splitCoeff (t : Term Γ) (j : Bool × ℕ) :
    ContinuousAt (splitCoeff t j) 0 := by
  rcases j with ⟨b, k⟩
  unfold splitCoeff
  dsimp only
  generalize t.factorTerm.kin.i = i
  cases b <;> cases i <;>
    simp only [photonSplit, div_eq_mul_inv, mul_inv, one_mul,
      Bool.false_eq_true, ↓reduceIte] <;>
    fun_prop (disch := norm_num)

/-- **[R.15c.1.h111] Coefficient matrices of the chain matrix** [R.15c.1.h108] (a choice):
`chainMatTD = ∑_{k ≤ 18|hs|} d^k · chainCoeff k` at `dir = 0`, `l_reg² = 0`, scheme `r = 2`. -/
noncomputable def chainCoeff (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) : ℕ → Matrix (Fin 4) (Fin 4) ℂ :=
  Classical.choose (chainMatTD_eq_sum_pow t L η pm hs μT)

/-- **[R.15c.1.h111]** The defining property of [R.15c.1.h111] `chainCoeff`. -/
theorem chainMatTD_eq_sum_chainCoeff (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (d : ℂ) :
    chainMatTD t ⟨0, L, 0, true⟩ η d pm hs μT =
      ∑ k ∈ Finset.range (18 * hs.length + 1), d ^ k • chainCoeff t L η pm hs μT k :=
  Classical.choose_spec (chainMatTD_eq_sum_pow t L η pm hs μT) d

/-- **[R.15c.1.h112] Pieces of the `ε`-split** of the pre-integrand [GE.E26] of a single-chain
DIS term with open chain `hs`: [GE.E26] with the chain matrix of photon mode `−g` (`b = false`)
or `P P` (`b = true`) replaced by its `d^k` coefficient [R.15c.1.h111]; `0` if the chain has no
ends or there is no target. -/
noncomputable def splitPiece (t : Term Γ) (hs : List (Fin Γ.g.nH)) (j : Bool × ℕ)
    (L : FullLoop Γ) (η : ℝ) : ℂ :=
  let tE := t
  let t := t.factorTerm
  match (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target), hs.head?, hs.getLast? with
  | some vT, some h0, some hk =>
    (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t σ * targetFactor tE σ L vT *
            chainCoeff t L η (if j.1 then .momenta else .metric) hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) j.2
              (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1)
              (spin4 (Γ.g.field h0) (σ h0).1)
  | _, _, _ => 0

/-- **[R.15c.1.h113] The pre-integrand of a single-chain term is a finite `ε`-split:** for a
DIS term (no PDF operator) whose open chain [GE.E24] is `hs`, the pre-integrand [GE.E26] at
`dir = 0`, `l_reg² = 0`, scheme `r = 2`, `d = 4 − 2ε` is `∑ⱼ cⱼ(ε) pⱼ(L, η)` over
`j ∈ Bool × {0, …, 18 |hs|}`, with the coefficients [R.15c.1.h109] and the pieces
[R.15c.1.h112], which do not depend on `ε`. -/
theorem preIntegrandD_eq_split (t : Term Γ) (hpdf : t.kin.pdf = none) {hs : List (Fin Γ.g.nH)}
    (hoc : openChain t = some hs) (ε : ℂ) (L : FullLoop Γ) (η : ℝ) :
    preIntegrandD t ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (18 * hs.length + 1),
        splitCoeff t j ε * splitPiece t hs j L η := by
  classical
  rcases hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · exfalso
    unfold openChain at hoc
    simp [hv] at hoc
  rcases hh0 : hs.head? with _ | h0
  · simp [preIntegrandD, splitPiece, hpdf, hoc, hv, hh0]
  rcases hhk : hs.getLast? with _ | hk
  · simp [preIntegrandD, splitPiece, hpdf, hoc, hv, hh0, hhk]
  simp only [preIntegrandD, splitPiece, hpdf, hoc, hv, hh0, hhk, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, chainMatTD_eq_sum_chainCoeff, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_product, Fintype.sum_bool,
    splitCoeff]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end GE

end DISFact
