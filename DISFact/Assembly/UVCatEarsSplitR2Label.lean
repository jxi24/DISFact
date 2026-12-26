import DISFact.Assembly.UVCatEarsSplitR2Poly
import DISFact.Assembly.UVCatEarsOrdinary

/-!
# [R.15a.3.E.h2y13o–u] Label pairing for the N1 chains (B67, N1c-poly step (ii), graph part)

The N1 terms (labellings of `catEarsVertexLeftFG`, [R.15a.3.E.h2j1a]) have a four-quark target, so
[GE.E26] evaluates them through the multi-chain form [GE.E24t]: each chain enters through
[GE.E24q] `chainMatMD`, with the photon index fixed to a basis slot ([GE.E24p] `photonSubst`) in
the metric part, since the two photon vertices lie on different chains. [R.15a.3.E.h2y13m] is
about [GE.E24l] `chainMatTD`, where the single photon vertex of an N1 chain leaves the photon
label `nH` once in every metric word: its pairing hypothesis fails there, and is not needed.

This file:
* [R.15a.3.E.h2y13o] the multi-chain analogue of [R.15a.3.E.h2y13m]/[R.15a.3.E.h2y13n]: `chainMatMD`
  is polynomial in `d` off `d = 4` given the label pairing of its flat line;
* [R.15a.3.E.h2y13p] general-`H` label facts: quark lines (any `dir`), momentum lines and the
  `.lin` ends of [GE.E23a] carry no Lorentz label, and both ends of every gluon term are of the
  same kind;
* [R.15a.3.E.h2y13q–s] on `catEarsVertexLeftFG f g`, chains `[0, 8, 4, 11]` and `[2, 6]`: every
  nonzero word of the chain line has label counts `2·[a = 10, label ends] + [a = nH, metric]`;
  after `photonSubst` (and in the momenta mode) every label occurs `0` or `2` times, so
  [R.15a.3.E.h2y13o] applies to both chains, every term `t`, every `H` with `extra = true`;
* [R.15a.3.E.h2y13t] the same on `catEarsVertexRightFG f g`, chains `[2, 8, 6, 11]` and `[0, 4]`;
* [R.15a.3.E.h2y13u] these are the open chains of the base terms.
-/

namespace DISFact

namespace GE

open Chain Polynomial

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### [R.15a.3.E.h2y13o] `chainMatMD` is polynomial in `d` off `d = 4` -/

/-- **[R.15a.3.E.h2y13o]** [R.15a.3.E.h2y13l] with the pairing alone (the length condition by
[R.15a.3.E.h2y13n] `length_of_paired_lt_two`). -/
theorem flatMatD_eq_poly_r2_of_paired (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ)))
    (hlab : ∀ s ∈ ts, s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) :
    ∃ (N : ℕ) (A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, d ≠ 4 →
      flatMatD H d ts =
        ∑ k ∈ Finset.range (N + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ∑ k ∈ Finset.range (N + 1), d ^ k • A true k := by
  obtain ⟨W₀, W₂, -, hd⟩ := flatMatD_eq_poly_r2 H hx ts fun s hs h0 h2 => by
    obtain ⟨ℓs, hnd, hc⟩ := hlab s hs h0 h2
    exact ⟨ℓs, hnd, hc, length_of_paired_lt_two s.2 ℓs hnd hc h2⟩
  set M : PTerm (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun s =>
    (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod with hM
  set N : ℕ := ((W₀ ++ W₂).map fun s => s.1.natDegree).sum with hN
  have hdeg : ∀ s ∈ W₀ ++ W₂, (s.1 : ℂ[X]).natDegree ≤ N := fun s hs =>
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  refine ⟨N, fun p k => ((if p then W₂ else W₀).map fun s => s.1.coeff k • M s).sum,
    fun d hd4 => ?_⟩
  rw [hd d hd4,
    list_sum_eval_smul M (fun s => s.1) _ d W₀ fun s hs => hdeg s (List.mem_append_left _ hs),
    list_sum_eval_smul M (fun s => s.1) _ d W₂ fun s hs => hdeg s (List.mem_append_right _ hs)]
  rfl

/-- **[R.15a.3.E.h2y13o]** The flat line of [GE.E24q] for one gluon choice `ch`: the chain line
[GE.E24d], with the photon index replaced by `e_r` [GE.E24p] when `ρ = some r`. -/
noncomputable def mdLine (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) : List (FTerm (Fin 4 → ℂ)) :=
  match ρ with
  | none => chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))
  | some r => photonSubst Γ.g.nH r
      (chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))

/-- **[R.15a.3.E.h2y13o] The `r = 2` chain matrix of one of several chains [GE.E24q] is
polynomial in `d` off `d = 4`:** if every nonzero word of its flat line with two `l̸_ε` has labels
occurring exactly twice, then for `d ≠ 4`,
`chainMatMD = ∑_{k ≤ N} d^k A₀ₖ + l_reg² ∑_{k ≤ N} d^k A₁ₖ` with `Aₚₖ` free of `d`. -/
theorem chainMatMD_eq_poly_r2 (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (hlab : ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
        (mdLine t H η pm hs μT ρ),
      s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) :
    ∃ (N : ℕ) (A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, d ≠ 4 →
      chainMatMD t H η d pm hs μT ρ =
        ∑ k ∈ Finset.range (N + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ∑ k ∈ Finset.range (N + 1), d ^ k • A true k := by
  obtain ⟨N, A, hA⟩ := flatMatD_eq_poly_r2_of_paired H hx _ hlab
  refine ⟨N, A, fun d hd => ?_⟩
  rw [← hA d hd]
  unfold chainMatMD mdLine
  rcases ρ with _ | r <;> rfl

/-! ### [R.15a.3.E.h2y13p] Label facts at general `H` -/

/-- **[R.15a.3.E.h2y13p]** A flat line all of whose words carry no Lorentz label. -/
def NoLab (ts : List (FTerm (Fin 4 → ℂ))) : Prop := ∀ s ∈ ts, ∀ a, labelCount a s.2 = 0

/-- **[R.15a.3.E.h2y13p]** `fone`, `fsmul`, `fmul` preserve [R.15a.3.E.h2y13p] `NoLab`. -/
theorem noLab_fone : NoLab (fone : List (FTerm (Fin 4 → ℂ))) := by
  simp [NoLab, fone, labelCount]

/-- **[R.15a.3.E.h2y13p]** -/
theorem noLab_fsmul (c : ℂ) {xs : List (FTerm (Fin 4 → ℂ))} (hx : NoLab xs) :
    NoLab (fsmul c xs) := by
  intro s hs a
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  exact hx u hu a

/-- **[R.15a.3.E.h2y13p]** -/
theorem noLab_fmul {xs ys : List (FTerm (Fin 4 → ℂ))} (hx : NoLab xs) (hy : NoLab ys) :
    NoLab (fmul xs ys) := by
  intro s hs a
  simp only [fmul, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨u, hu, v, hv, rfl⟩ := hs
  have h1 := hx u hu a
  have h2 := hy v hv a
  simp only [labelCount] at h1 h2 ⊢
  simp [List.countP_append, h1, h2]

/-- **[R.15a.3.E.h2y13p]** Matrix lines [GE.E20c] and momentum lines carry no label (any `dir`). -/
theorem noLab_matLine (M : Matrix (Fin 4) (Fin 4) ℂ) : NoLab (matLine M) := by
  intro s hs a
  unfold matLine at hs
  split_ifs at hs
  · obtain rfl : s = (1, []) := by simpa [fone] using hs
    rfl
  · rw [List.mem_ofFn'] at hs
    obtain ⟨I, rfl⟩ := hs
    simp [labelCount, Atom.hasLabel]

/-- **[R.15a.3.E.h2y13p]** -/
theorem noLab_momLine (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (v : LC) :
    NoLab (momLine t H h v) := by
  intro s hs a
  simp only [momLine, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp [labelCount, Atom.hasLabel]

/-- **[R.15a.3.E.h2y13p] Quark lines carry no Lorentz label at any hard split** (generalizes the
label part of [R.15c.1.h214] to `dir ≠ 0`; transverse atoms may occur). -/
theorem noLab_quarkLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    NoLab (quarkLineD t H η ho) := by
  unfold quarkLineD
  refine noLab_fmul (noLab_matLine _) (noLab_fmul ?_ (noLab_matLine _))
  rcases t.res ho with _ | _ | _ | g <;> dsimp only <;> split_ifs <;>
    first
    | exact noLab_fone
    | exact noLab_momLine _ _ _ _
    | exact noLab_fsmul _ noLab_fone
    | exact noLab_fsmul _ (noLab_momLine _ _ _ _)

/-- **[R.15a.3.E.h2y13p]** Label count of a gluon end at a non-eikonal partner: `1` for `.label`,
`0` for `.lin`. -/
def GEnd.labCount : GEnd → ℕ
  | .label => 1
  | .lin _ => 0

/-- **[R.15a.3.E.h2y13p] Both ends of a gluon term [GE.E23a] are of the same kind** (any `H`): both
`.label`, or both `.lin` with label-free words. -/
theorem gluonTermsD_ends (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    ∀ x ∈ gluonTermsD t H η h, (x.2.1 = .label ∧ x.2.2 = .label) ∨
      ∃ ts us, x.2.1 = .lin ts ∧ x.2.2 = .lin us ∧ NoLab ts ∧ NoLab us := by
  have hn : NoLab [((1 : ℂ), [Atom.vec (cvec wilsonDir)])] := by
    simp [NoLab, labelCount, Atom.hasLabel]
  have hnb : NoLab [((1 : ℂ), [Atom.vec (cvec (⟨1, 0, 0⟩ : LC))])] := by
    simp [NoLab, labelCount, Atom.hasLabel]
  have hk := noLab_momLine t H h (t.propMom h H.loops)
  have hw : NoLab (vtxLine t H h) := by
    intro s hs a
    simp only [vtxLine, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [labelCount, Atom.hasLabel]
  have hw' : NoLab (vtxLineRev t H (Γ.g.pair h)) := by
    refine noLab_fsmul (-1) ?_
    intro s hs a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [labelCount, Atom.hasLabel]
  intro x hx
  unfold gluonTermsD at hx
  dsimp only at hx
  split_ifs at hx <;> split at hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨_, _, rfl, rfl, hw, hn⟩
    | exact Or.inr ⟨_, _, rfl, rfl, hn, hw'⟩
    | exact Or.inr ⟨_, _, rfl, rfl, hn, hnb⟩
    | exact Or.inr ⟨_, _, rfl, rfl, hnb, hn⟩
    | exact Or.inr ⟨_, _, rfl, rfl, hk, hk⟩

/-- **[R.15a.3.E.h2y13p] Label counts add along `fmul`** on words with nonzero coefficient. -/
theorem labelCount_fmul {xs ys : List (FTerm (Fin 4 → ℂ))} (m n : ℕ → ℕ)
    (hx : ∀ s ∈ xs, s.1 ≠ 0 → ∀ a, labelCount a s.2 = m a)
    (hy : ∀ s ∈ ys, s.1 ≠ 0 → ∀ a, labelCount a s.2 = n a) :
    ∀ s ∈ fmul xs ys, s.1 ≠ 0 → ∀ a, labelCount a s.2 = m a + n a := by
  intro s hs hs0 a
  simp only [fmul, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨u, hu, v, hv, rfl⟩ := hs
  have h1 := hx u hu (fun h => hs0 (by simp [h])) a
  have h2 := hy v hv (fun h => hs0 (by simp [h])) a
  simp only [labelCount] at h1 h2 ⊢
  simp [List.countP_append, h1, h2]

/-- **[R.15a.3.E.h2y13p]** [R.15a.3.E.h2y13p] `NoLab` as a count statement. -/
theorem labelCount_of_noLab {xs : List (FTerm (Fin 4 → ℂ))} (hx : NoLab xs) :
    ∀ s ∈ xs, s.1 ≠ 0 → ∀ a, labelCount a s.2 = 0 :=
  fun s hs _ a => hx s hs a

/-- **[R.15a.3.E.h2y13p]** `photonSubst n ρ` removes the label `n` and keeps the others. -/
theorem labelCount_photonSubst (n : ℕ) (ρ : Fin 4) (ts : List (FTerm (Fin 4 → ℂ))) :
    ∀ s ∈ photonSubst n ρ ts, ∃ u ∈ ts, s.1 = u.1 ∧ ∀ a,
      labelCount a s.2 = if a = n then 0 else labelCount a u.2 := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  refine ⟨u, hu, rfl, fun a => ?_⟩
  simp only [labelCount, List.countP_map]
  split_ifs with ha
  · subst ha
    refine List.countP_eq_zero.mpr fun x _ => ?_
    cases x with
    | idx k => by_cases hk : k = a <;> simp [Atom.hasLabel, hk]
    | _ => simp [Atom.hasLabel]
  · refine List.countP_congr fun x _ => ?_
    cases x with
    | idx k => by_cases hk : k = n <;> simp [Atom.hasLabel, hk] <;> omega
    | _ => simp [Atom.hasLabel]

/-- **[R.15a.3.E.h2y13p]** The atoms of a gluon end at a vertex line with representative label
`r` (non-eikonal partner, [GE.E24c]). -/
def GEnd.atoms : GEnd → ℕ → List (FTerm (Fin 4 → ℂ))
  | .label, r => [((1 : ℂ), [Atom.idx r])]
  | .lin ts, _ => ts

/-- **[R.15a.3.E.h2y13p]** The atoms of a photon vertex line [GE.E24c] with label `n`. -/
def photonAtoms : PhotonMode → ℕ → (Fin 4 → ℂ) → List (FTerm (Fin 4 → ℂ))
  | .metric, n, _ => [((1 : ℂ), [Atom.idx n])]
  | .momenta, _, P => [((1 : ℂ), [Atom.vec P])]

/-- **[R.15a.3.E.h2y13p]** Label counts of a gluon end at a vertex line: `.label` gives the
representative's label once, `.lin` (label-free) none. -/
theorem labelCount_endAtoms (c : ℂ) (e : GEnd) (he : e = .label ∨ ∃ ts, e = .lin ts ∧ NoLab ts)
    (r : ℕ) :
    ∀ s ∈ fsmul c (e.atoms r),
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = if a = r then e.labCount else 0 := by
  intro s hs _ a
  rcases he with rfl | ⟨ts, rfl, hts⟩
  · simp only [GEnd.atoms, fsmul, List.map_cons, List.map_nil, List.mem_singleton] at hs
    subst hs
    by_cases h : a = r
    · subst h
      simp [labelCount, Atom.hasLabel, GEnd.labCount]
    · simp [labelCount, Atom.hasLabel, h, Ne.symm h]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    simp [GEnd.labCount, hts u hu a]

/-- **[R.15a.3.E.h2y13p]** Label counts of a photon vertex line: the label `n` once in the metric
mode, nothing in the momenta mode. -/
theorem labelCount_photonAtoms (c : ℂ) (pm : PhotonMode) (n : ℕ) (P : Fin 4 → ℂ) :
    ∀ s ∈ fsmul c (photonAtoms pm n P),
      s.1 ≠ 0 → ∀ a, labelCount a s.2 =
        match pm with
        | .metric => if a = n then 1 else 0
        | .momenta => 0 := by
  intro s hs _ a
  cases pm <;>
    simp only [photonAtoms, fsmul, List.map_cons, List.map_nil, List.mem_singleton] at hs <;>
    subst hs
  · by_cases h : a = n
    · subst h
      simp [labelCount, Atom.hasLabel]
    · simp [labelCount, Atom.hasLabel, h, Ne.symm h]
  · simp [labelCount, Atom.hasLabel]

/-! ### [R.15a.3.E.h2y13q–s] The N1 chains on `catEarsVertexLeftFG` -/

section N1

open CtGraphs

variable (f g : Fin nf)

/-- **[R.15a.3.E.h2y13q]** `catEarsVertexLeftFG` has no target gluon line, its chain
`[0, 8, 4, 11]` owns the inner gluon line `10` (`3`–`4`), the chain `[2, 6]` none. -/
theorem n1L_gluonReps :
    tgtGluonReps (Γ := catEarsVertexLeftFG f g) = [] ∧
      chainGluonReps (Γ := catEarsVertexLeftFG f g) [0, 8, 4, 11] = [10] ∧
      chainGluonReps (Γ := catEarsVertexLeftFG f g) [2, 6] = [] := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f', (VertexKind.qqg f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [tgtGluonReps, chainGluonReps, innerGluonReps, gluonReps,
      List.finRange_succ, List.filter, e1, e2, e3, e4]

/-- **[R.15a.3.E.h2y13q]** The vertex lines of the chain `[0, 8, 4, 11]` for the gluon choice
`(10, (c₀, e₁, e₂))`: the left current `1` gives the photon atom, `qqg` vertex `3` the end `e₁`,
`qqg` vertex `4` the end `e₂`; no counterterm lines. -/
theorem n1L_vertexLines (t : Term (catEarsVertexLeftFG f g)) (H : HardSplit _) (pm : PhotonMode)
    (c₀ : ℂ) (e₁ e₂ : GEnd) :
    (∃ c, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (1 : Fin 5) ++
        ctVertexLineD t H pm 4 = fsmul c (photonAtoms pm 14 (cvec t.kin.projectorP))) ∧
      (∃ c, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (3 : Fin 5) ++
        ctVertexLineD t H pm 8 = fsmul c (e₁.atoms 10)) ∧
      (∃ c, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (4 : Fin 5) ++
        ctVertexLineD t H pm 11 = fsmul c (e₂.atoms 10)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases pm <;> exact ⟨_, List.append_nil _⟩
  · cases e₁ <;> exact ⟨_, List.append_nil _⟩
  · cases e₂ <;> exact ⟨_, List.append_nil _⟩

/-- **[R.15a.3.E.h2y13q]** The vertex line of the chain `[2, 6]` (right current `2`). -/
theorem n1L_vertexLine2 (t : Term (catEarsVertexLeftFG f g)) (H : HardSplit _) (pm : PhotonMode)
    (ch : List (Fin 14 × (ℂ × GEnd × GEnd))) :
    ∃ c, vertexLineD t pm ch (2 : Fin 5) ++ ctVertexLineD t H pm 6 =
      fsmul c (photonAtoms pm 14 (cvec t.kin.projectorP)) := by
  cases pm <;> exact ⟨_, List.append_nil _⟩

/-- **[R.15a.3.E.h2y13r] Label counts on the N1 chain `[0, 8, 4, 11]`** (any term, any hard split):
every nonzero word of the chain line for the gluon term `x` of line `10` has the label `10`
`2·[ends .label]` times and the photon label `14` once in the metric mode. -/
theorem n1L_chainLine_labelCount (t : Term (catEarsVertexLeftFG f g)) (H : HardSplit _) (η : ℝ)
    (pm : PhotonMode) (μT : Fin 14 → Fin 4) (x : ℂ × GEnd × GEnd)
    (hx : x ∈ gluonTermsD t H η 10) :
    ∀ s ∈ chainLineD t H η pm [0, 8, 4, 11]
        ([((10 : Fin 14), x)] ++ (tgtGluonReps (Γ := catEarsVertexLeftFG f g)).map
          (tgtGluonEntry μT)),
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = (if a = 10 then 2 * x.2.1.labCount else 0) +
        match pm with
        | .metric => if a = 14 then 1 else 0
        | .momenta => 0 := by
  have hends := gluonTermsD_ends t H η 10 x hx
  rw [(n1L_gluonReps f g).1]
  obtain ⟨c₀, e₁, e₂⟩ := x
  obtain ⟨⟨c1, h1⟩, ⟨c3, h3⟩, ⟨c4, h4⟩⟩ := n1L_vertexLines f g t H pm c₀ e₁ e₂
  have he₁ : e₁ = .label ∨ ∃ ts, e₁ = .lin ts ∧ NoLab ts := by
    rcases hends with ⟨h, -⟩ | ⟨ts, -, h, -, hts, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨ts, h, hts⟩
  have he₂ : e₂ = .label ∨ ∃ ts, e₂ = .lin ts ∧ NoLab ts := by
    rcases hends with ⟨-, h⟩ | ⟨-, us, -, h, -, hus⟩
    · exact Or.inl h
    · exact Or.inr ⟨us, h, hus⟩
  have hlc : e₂.labCount = e₁.labCount := by
    rcases hends with ⟨ha, hb⟩ | ⟨ts, us, ha, hb, -, -⟩ <;> dsimp only at ha hb <;>
      rw [ha, hb] <;> rfl
  have hq := fun ho => labelCount_of_noLab (noLab_quarkLineD t H η ho)
  have he : chainElemsD t H η pm [0, 8, 4, 11] ([((10 : Fin 14), (c₀, e₁, e₂))] ++ []) =
      [quarkLineD t H η 11, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (4 : Fin 5) ++
        ctVertexLineD t H pm 11, quarkLineD t H η 4,
        vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (1 : Fin 5) ++ ctVertexLineD t H pm 4,
        quarkLineD t H η 8,
        vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (3 : Fin 5) ++ ctVertexLineD t H pm 8,
        quarkLineD t H η 0] := rfl
  intro s hs hs0
  simp only [List.map_nil] at hs
  simp only [chainLineD, fsmul, List.mem_map] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  rw [he, h1, h3, h4] at hu
  simp only [List.foldr_cons, List.foldr_nil] at hu
  have key := labelCount_fmul _ _ (hq 11) (labelCount_fmul _ _
    (labelCount_endAtoms c4 e₂ he₂ 10) (labelCount_fmul _ _ (hq 4) (labelCount_fmul _ _
      (labelCount_photonAtoms c1 pm 14 _) (labelCount_fmul _ _ (hq 8) (labelCount_fmul _ _
        (labelCount_endAtoms c3 e₁ he₁ 10) (labelCount_fmul _ _ (hq 0)
          (labelCount_of_noLab noLab_fone))))))) u hu (fun h => hs0 (by simp [h]))
  intro a
  rw [key a, hlc]
  dsimp only
  split_ifs <;> omega

/-- **[R.15a.3.E.h2y13r] Label counts on the N1 chain `[2, 6]`**: the photon label `14` once in
the metric mode, nothing else. -/
theorem n1L_chainLine2_labelCount (t : Term (catEarsVertexLeftFG f g)) (H : HardSplit _) (η : ℝ)
    (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    ∀ s ∈ chainLineD t H η pm [2, 6]
        ([] ++ (tgtGluonReps (Γ := catEarsVertexLeftFG f g)).map (tgtGluonEntry μT)),
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = (if a = 10 then 2 * 0 else 0) +
        match pm with
        | .metric => if a = 14 then 1 else 0
        | .momenta => 0 := by
  rw [(n1L_gluonReps f g).1]
  obtain ⟨c2, h2⟩ := n1L_vertexLine2 f g t H pm []
  have hq := fun ho => labelCount_of_noLab (noLab_quarkLineD t H η ho)
  have he : chainElemsD t H η pm [2, 6] ([] ++ []) =
      [quarkLineD t H η 6, vertexLineD t pm [] (2 : Fin 5) ++ ctVertexLineD t H pm 6,
        quarkLineD t H η 2] := rfl
  intro s hs hs0
  simp only [List.map_nil] at hs
  simp only [chainLineD, fsmul, List.mem_map] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  rw [he, h2] at hu
  simp only [List.foldr_cons, List.foldr_nil] at hu
  have key := labelCount_fmul _ _ (hq 6) (labelCount_fmul _ _
    (labelCount_photonAtoms c2 pm 14 _) (labelCount_fmul _ _ (hq 2)
      (labelCount_of_noLab noLab_fone))) u hu (fun h => hs0 (by simp [h]))
  intro a
  rw [key a]
  split_ifs <;> simp

/-- **[R.15a.3.E.h2y13s]** The sections of a single list of gluon terms of one line. -/
theorem mem_sections_singleton_map {α β : Type*} (h : α) (L : List β)
    (ch : List (α × β)) (hch : ch ∈ ([L.map fun x => (h, x)] : List (List (α × β))).sections) :
    ∃ x ∈ L, ch = [(h, x)] := by
  rw [List.mem_sections] at hch
  rcases hch with _ | ⟨hy, hr⟩
  cases hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact ⟨x, hx, rfl⟩

/-- **[R.15a.3.E.h2y13s]** A word whose only label `r` occurs `2l` times, `l ≤ 1`, is paired. -/
theorem paired_of_count {w : List (Atom (Fin 4 → ℂ))} (r l : ℕ) (hl : l ≤ 1)
    (h : ∀ a, labelCount a w = if a = r then 2 * l else 0) :
    ∃ ℓs : List ℕ, ℓs.Nodup ∧ ∀ k, labelCount k w = if k ∈ ℓs then 2 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
  · exact ⟨[], List.nodup_nil, fun k => by rw [h k]; simp⟩
  · exact ⟨[r], List.nodup_singleton r, fun k => by rw [h k]; simp⟩

/-- **[R.15a.3.E.h2y13s]** -/
theorem GEnd.labCount_le_one (e : GEnd) : e.labCount ≤ 1 := by
  cases e <;> simp [GEnd.labCount]

/-- **[R.15a.3.E.h2y13s] Label pairing on the N1 chains** (the hypothesis of
[R.15a.3.E.h2y13o]): on `catEarsVertexLeftFG f g`, for both chains `[0, 8, 4, 11]` and `[2, 6]`,
any term, any hard split, and the photon index fixed (`ρ = some r`, the metric part of [GE.E24t]
when the photon joins two chains) or the momenta mode, every nonzero word of the flat line of
[GE.E24q] has labels occurring exactly `0` or `2` times. -/
theorem n1L_mdLine_paired (t : Term (catEarsVertexLeftFG f g)) (H : HardSplit _) (η : ℝ)
    (pm : PhotonMode) (μT : Fin 14 → Fin 4) (ρ : Option (Fin 4))
    (hρ : pm = .momenta ∨ ρ.isSome = true) (hs : List (Fin 14))
    (hhs : hs = [0, 8, 4, 11] ∨ hs = [2, 6]) :
    ∀ s ∈ ((chainGluonReps (Γ := catEarsVertexLeftFG f g) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
        (mdLine t H η pm hs μT ρ),
      s.1 ≠ 0 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0 := by
  have hn : (catEarsVertexLeftFG f g).g.nH = 14 := rfl
  intro s hs' hs0
  rw [List.mem_flatMap] at hs'
  obtain ⟨ch, hch, hs'⟩ := hs'
  -- the chain line's counts: `10` twice or never, `14` once in the metric mode
  have hc : ∃ l ≤ 1, ∀ u ∈ chainLineD t H η pm hs
      (ch ++ (tgtGluonReps (Γ := catEarsVertexLeftFG f g)).map (tgtGluonEntry μT)),
      u.1 ≠ 0 → ∀ a, labelCount a u.2 = (if a = 10 then 2 * l else 0) +
        match pm with
        | .metric => if a = 14 then 1 else 0
        | .momenta => 0 := by
    rcases hhs with rfl | rfl
    · rw [(n1L_gluonReps f g).2.1] at hch
      simp only [List.map_cons, List.map_nil] at hch
      obtain ⟨x, hx, rfl⟩ := mem_sections_singleton_map _ _ _ hch
      exact ⟨_, GEnd.labCount_le_one _, n1L_chainLine_labelCount f g t H η pm μT x hx⟩
    · rw [(n1L_gluonReps f g).2.2] at hch
      obtain rfl : ch = [] := by simpa using hch
      exact ⟨0, zero_le_one, n1L_chainLine2_labelCount f g t H η pm μT⟩
  obtain ⟨l, hl, hc⟩ := hc
  rcases ρ with _ | r
  · have hpm : pm = .momenta := by simpa using hρ
    subst hpm
    exact paired_of_count 10 l hl fun a => by simpa using hc s hs' hs0 a
  · obtain ⟨u, hu, hsu, hsc⟩ := labelCount_photonSubst _ r _ s hs'
    refine paired_of_count 10 l hl fun a => ?_
    rw [hsc a, hc u hu (hsu ▸ hs0) a, hn]
    cases pm <;> dsimp only <;> split_ifs <;> omega

/-- **[R.15a.3.E.h2y13s] The N1 chain matrices are polynomial in `d` off `d = 4`**
([R.15a.3.E.h2y13o] with [R.15a.3.E.h2y13s] `n1L_mdLine_paired`): on `catEarsVertexLeftFG f g`,
both chains, every term, every hard split in the scheme `r = 2` (any `dir`), the momenta part and
the photon-joins-two-chains metric part of [GE.E24t]. -/
theorem n1L_chainMatMD_eq_poly_r2 (t : Term (catEarsVertexLeftFG f g)) (H : HardSplit _)
    (hx : H.extra = true) (η : ℝ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) (ρ : Option (Fin 4))
    (hρ : pm = .momenta ∨ ρ.isSome = true) (hs : List (Fin 14))
    (hhs : hs = [0, 8, 4, 11] ∨ hs = [2, 6]) :
    ∃ (N : ℕ) (A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, d ≠ 4 →
      chainMatMD t H η d pm hs μT ρ =
        ∑ k ∈ Finset.range (N + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ∑ k ∈ Finset.range (N + 1), d ^ k • A true k :=
  chainMatMD_eq_poly_r2 t H hx η pm hs μT ρ fun s hs' h0 _ =>
    n1L_mdLine_paired f g t H η pm μT ρ hρ hs hhs s hs' h0

/-! ### [R.15a.3.E.h2y13t] The N1 chains on `catEarsVertexRightFG` (as h2y13q–s; chains
`[2, 8, 6, 11]` (gluon `10`, photon vertex `2`) and `[0, 4]` (photon vertex `1`)) -/

/-- **[R.15a.3.E.h2y13t]** `catEarsVertexRightFG` has no target gluon line, its chain
`[2, 8, 6, 11]` owns the inner gluon line `10` (`3`–`4`), the chain `[0, 4]` none. -/
theorem n1R_gluonReps :
    tgtGluonReps (Γ := catEarsVertexRightFG f g) = [] ∧
      chainGluonReps (Γ := catEarsVertexRightFG f g) [2, 8, 6, 11] = [10] ∧
      chainGluonReps (Γ := catEarsVertexRightFG f g) [0, 4] = [] := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f', (VertexKind.qqg f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [tgtGluonReps, chainGluonReps, innerGluonReps, gluonReps,
      List.finRange_succ, List.filter, e1, e2, e3, e4]

/-- **[R.15a.3.E.h2y13t]** The vertex lines of the chain `[2, 8, 6, 11]` for the gluon choice
`(10, (c₀, e₁, e₂))`: the right current `2` gives the photon atom, `qqg` vertex `3` the end `e₁`,
`qqg` vertex `4` the end `e₂`; no counterterm lines. -/
theorem n1R_vertexLines (t : Term (catEarsVertexRightFG f g)) (H : HardSplit _) (pm : PhotonMode)
    (c₀ : ℂ) (e₁ e₂ : GEnd) :
    (∃ c, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (2 : Fin 5) ++
        ctVertexLineD t H pm 6 = fsmul c (photonAtoms pm 14 (cvec t.kin.projectorP))) ∧
      (∃ c, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (3 : Fin 5) ++
        ctVertexLineD t H pm 8 = fsmul c (e₁.atoms 10)) ∧
      (∃ c, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (4 : Fin 5) ++
        ctVertexLineD t H pm 11 = fsmul c (e₂.atoms 10)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases pm <;> exact ⟨_, List.append_nil _⟩
  · cases e₁ <;> exact ⟨_, List.append_nil _⟩
  · cases e₂ <;> exact ⟨_, List.append_nil _⟩

/-- **[R.15a.3.E.h2y13t]** The vertex line of the chain `[0, 4]` (left current `1`). -/
theorem n1R_vertexLine2 (t : Term (catEarsVertexRightFG f g)) (H : HardSplit _) (pm : PhotonMode)
    (ch : List (Fin 14 × (ℂ × GEnd × GEnd))) :
    ∃ c, vertexLineD t pm ch (1 : Fin 5) ++ ctVertexLineD t H pm 4 =
      fsmul c (photonAtoms pm 14 (cvec t.kin.projectorP)) := by
  cases pm <;> exact ⟨_, List.append_nil _⟩

/-- **[R.15a.3.E.h2y13t] Label counts on the N1 chain `[2, 8, 6, 11]`** (any term, any hard split):
every nonzero word of the chain line for the gluon term `x` of line `10` has the label `10`
`2·[ends .label]` times and the photon label `14` once in the metric mode. -/
theorem n1R_chainLine_labelCount (t : Term (catEarsVertexRightFG f g)) (H : HardSplit _) (η : ℝ)
    (pm : PhotonMode) (μT : Fin 14 → Fin 4) (x : ℂ × GEnd × GEnd)
    (hx : x ∈ gluonTermsD t H η 10) :
    ∀ s ∈ chainLineD t H η pm [2, 8, 6, 11]
        ([((10 : Fin 14), x)] ++ (tgtGluonReps (Γ := catEarsVertexRightFG f g)).map
          (tgtGluonEntry μT)),
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = (if a = 10 then 2 * x.2.1.labCount else 0) +
        match pm with
        | .metric => if a = 14 then 1 else 0
        | .momenta => 0 := by
  have hends := gluonTermsD_ends t H η 10 x hx
  rw [(n1R_gluonReps f g).1]
  obtain ⟨c₀, e₁, e₂⟩ := x
  obtain ⟨⟨c1, h1⟩, ⟨c3, h3⟩, ⟨c4, h4⟩⟩ := n1R_vertexLines f g t H pm c₀ e₁ e₂
  have he₁ : e₁ = .label ∨ ∃ ts, e₁ = .lin ts ∧ NoLab ts := by
    rcases hends with ⟨h, -⟩ | ⟨ts, -, h, -, hts, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨ts, h, hts⟩
  have he₂ : e₂ = .label ∨ ∃ ts, e₂ = .lin ts ∧ NoLab ts := by
    rcases hends with ⟨-, h⟩ | ⟨-, us, -, h, -, hus⟩
    · exact Or.inl h
    · exact Or.inr ⟨us, h, hus⟩
  have hlc : e₂.labCount = e₁.labCount := by
    rcases hends with ⟨ha, hb⟩ | ⟨ts, us, ha, hb, -, -⟩ <;> dsimp only at ha hb <;>
      rw [ha, hb] <;> rfl
  have hq := fun ho => labelCount_of_noLab (noLab_quarkLineD t H η ho)
  have he : chainElemsD t H η pm [2, 8, 6, 11] ([((10 : Fin 14), (c₀, e₁, e₂))] ++ []) =
      [quarkLineD t H η 11, vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (4 : Fin 5) ++
        ctVertexLineD t H pm 11, quarkLineD t H η 6,
        vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (2 : Fin 5) ++ ctVertexLineD t H pm 6,
        quarkLineD t H η 8,
        vertexLineD t pm [((10 : Fin 14), (c₀, e₁, e₂))] (3 : Fin 5) ++ ctVertexLineD t H pm 8,
        quarkLineD t H η 2] := rfl
  intro s hs hs0
  simp only [List.map_nil] at hs
  simp only [chainLineD, fsmul, List.mem_map] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  rw [he, h1, h3, h4] at hu
  simp only [List.foldr_cons, List.foldr_nil] at hu
  have key := labelCount_fmul _ _ (hq 11) (labelCount_fmul _ _
    (labelCount_endAtoms c4 e₂ he₂ 10) (labelCount_fmul _ _ (hq 6) (labelCount_fmul _ _
      (labelCount_photonAtoms c1 pm 14 _) (labelCount_fmul _ _ (hq 8) (labelCount_fmul _ _
        (labelCount_endAtoms c3 e₁ he₁ 10) (labelCount_fmul _ _ (hq 2)
          (labelCount_of_noLab noLab_fone))))))) u hu (fun h => hs0 (by simp [h]))
  intro a
  rw [key a, hlc]
  dsimp only
  split_ifs <;> omega

/-- **[R.15a.3.E.h2y13t] Label counts on the N1 chain `[0, 4]`**: the photon label `14` once in
the metric mode, nothing else. -/
theorem n1R_chainLine2_labelCount (t : Term (catEarsVertexRightFG f g)) (H : HardSplit _) (η : ℝ)
    (pm : PhotonMode) (μT : Fin 14 → Fin 4) :
    ∀ s ∈ chainLineD t H η pm [0, 4]
        ([] ++ (tgtGluonReps (Γ := catEarsVertexRightFG f g)).map (tgtGluonEntry μT)),
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = (if a = 10 then 2 * 0 else 0) +
        match pm with
        | .metric => if a = 14 then 1 else 0
        | .momenta => 0 := by
  rw [(n1R_gluonReps f g).1]
  obtain ⟨c2, h2⟩ := n1R_vertexLine2 f g t H pm []
  have hq := fun ho => labelCount_of_noLab (noLab_quarkLineD t H η ho)
  have he : chainElemsD t H η pm [0, 4] ([] ++ []) =
      [quarkLineD t H η 4, vertexLineD t pm [] (1 : Fin 5) ++ ctVertexLineD t H pm 4,
        quarkLineD t H η 0] := rfl
  intro s hs hs0
  simp only [List.map_nil] at hs
  simp only [chainLineD, fsmul, List.mem_map] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  rw [he, h2] at hu
  simp only [List.foldr_cons, List.foldr_nil] at hu
  have key := labelCount_fmul _ _ (hq 4) (labelCount_fmul _ _
    (labelCount_photonAtoms c2 pm 14 _) (labelCount_fmul _ _ (hq 0)
      (labelCount_of_noLab noLab_fone))) u hu (fun h => hs0 (by simp [h]))
  intro a
  rw [key a]
  split_ifs <;> simp

/-- **[R.15a.3.E.h2y13t] Label pairing on the N1 chains** (the hypothesis of
[R.15a.3.E.h2y13o]): on `catEarsVertexRightFG f g`, for both chains `[2, 8, 6, 11]` and `[0, 4]`,
any term, any hard split, and the photon index fixed (`ρ = some r`, the metric part of [GE.E24t]
when the photon joins two chains) or the momenta mode, every nonzero word of the flat line of
[GE.E24q] has labels occurring exactly `0` or `2` times. -/
theorem n1R_mdLine_paired (t : Term (catEarsVertexRightFG f g)) (H : HardSplit _) (η : ℝ)
    (pm : PhotonMode) (μT : Fin 14 → Fin 4) (ρ : Option (Fin 4))
    (hρ : pm = .momenta ∨ ρ.isSome = true) (hs : List (Fin 14))
    (hhs : hs = [2, 8, 6, 11] ∨ hs = [0, 4]) :
    ∀ s ∈ ((chainGluonReps (Γ := catEarsVertexRightFG f g) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
        (mdLine t H η pm hs μT ρ),
      s.1 ≠ 0 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0 := by
  have hn : (catEarsVertexRightFG f g).g.nH = 14 := rfl
  intro s hs' hs0
  rw [List.mem_flatMap] at hs'
  obtain ⟨ch, hch, hs'⟩ := hs'
  -- the chain line's counts: `10` twice or never, `14` once in the metric mode
  have hc : ∃ l ≤ 1, ∀ u ∈ chainLineD t H η pm hs
      (ch ++ (tgtGluonReps (Γ := catEarsVertexRightFG f g)).map (tgtGluonEntry μT)),
      u.1 ≠ 0 → ∀ a, labelCount a u.2 = (if a = 10 then 2 * l else 0) +
        match pm with
        | .metric => if a = 14 then 1 else 0
        | .momenta => 0 := by
    rcases hhs with rfl | rfl
    · rw [(n1R_gluonReps f g).2.1] at hch
      simp only [List.map_cons, List.map_nil] at hch
      obtain ⟨x, hx, rfl⟩ := mem_sections_singleton_map _ _ _ hch
      exact ⟨_, GEnd.labCount_le_one _, n1R_chainLine_labelCount f g t H η pm μT x hx⟩
    · rw [(n1R_gluonReps f g).2.2] at hch
      obtain rfl : ch = [] := by simpa using hch
      exact ⟨0, zero_le_one, n1R_chainLine2_labelCount f g t H η pm μT⟩
  obtain ⟨l, hl, hc⟩ := hc
  rcases ρ with _ | r
  · have hpm : pm = .momenta := by simpa using hρ
    subst hpm
    exact paired_of_count 10 l hl fun a => by simpa using hc s hs' hs0 a
  · obtain ⟨u, hu, hsu, hsc⟩ := labelCount_photonSubst _ r _ s hs'
    refine paired_of_count 10 l hl fun a => ?_
    rw [hsc a, hc u hu (hsu ▸ hs0) a, hn]
    cases pm <;> dsimp only <;> split_ifs <;> omega

/-- **[R.15a.3.E.h2y13t] The N1 chain matrices are polynomial in `d` off `d = 4`**
([R.15a.3.E.h2y13o] with [R.15a.3.E.h2y13s] `n1R_mdLine_paired`): on `catEarsVertexRightFG f g`,
both chains, every term, every hard split in the scheme `r = 2` (any `dir`), the momenta part and
the photon-joins-two-chains metric part of [GE.E24t]. -/
theorem n1R_chainMatMD_eq_poly_r2 (t : Term (catEarsVertexRightFG f g)) (H : HardSplit _)
    (hx : H.extra = true) (η : ℝ) (pm : PhotonMode) (μT : Fin 14 → Fin 4) (ρ : Option (Fin 4))
    (hρ : pm = .momenta ∨ ρ.isSome = true) (hs : List (Fin 14))
    (hhs : hs = [2, 8, 6, 11] ∨ hs = [0, 4]) :
    ∃ (N : ℕ) (A : Bool → ℕ → Matrix (Fin 4) (Fin 4) ℂ), ∀ d : ℂ, d ≠ 4 →
      chainMatMD t H η d pm hs μT ρ =
        ∑ k ∈ Finset.range (N + 1), d ^ k • A false k +
          (H.lsq : ℂ) • ∑ k ∈ Finset.range (N + 1), d ^ k • A true k :=
  chainMatMD_eq_poly_r2 t H hx η pm hs μT ρ fun s hs' h0 _ =>
    n1R_mdLine_paired f g t H η pm μT ρ hρ hs hhs s hs' h0

/-! ### [R.15a.3.E.h2y13u] The open chains of the N1 base terms -/

/-- **[R.15a.3.E.h2y13u]** The open chains [GE.E24n] of a base term on `catEarsVertexLeftFG` are
`[0, 8, 4, 11]`, `[2, 6]`: the chains of [R.15a.3.E.h2y13s]/[R.15a.3.E.h2y13t]. -/
theorem n1L_openChains (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsVertexLeftFG f g)) :
    openChains (Term.base k R) = some [[0, 8, 4, 11], [2, 6]] := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f', (VertexKind.qqg f' == (VertexKind.target : VertexKind nf)) = false := fun _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]

/-- **[R.15a.3.E.h2y13u]** The open chains [GE.E24n] of a base term on `catEarsVertexRightFG` are
`[0, 4]`, `[2, 8, 6, 11]`: the chains of [R.15a.3.E.h2y13s]/[R.15a.3.E.h2y13t]. -/
theorem n1R_openChains (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEarsVertexRightFG f g)) :
    openChains (Term.base k R) = some [[0, 4], [2, 8, 6, 11]] := by
  have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
    fun _ => rfl
  have e3 : ∀ f', (VertexKind.qqg f' == (VertexKind.target : VertexKind nf)) = false := fun _ => rfl
  have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
    fun _ => rfl
  simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]

end N1

end GE

end DISFact
