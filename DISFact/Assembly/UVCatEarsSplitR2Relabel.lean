import DISFact.Assembly.UVCatEarsSplitR2MC
import DISFact.Assembly.UVCatEarsRelabelPre
import DISFact.Assembly.UVCatEarsSigmaCont
import DISFact.Assembly.UVCatEarsCtTreeForm

/-!
# [R.15a.3.E.h2y13ab]–[R.15a.3.E.h2y13ai] The N1 `r = 2` split on every labelling (B67, N1c-poly (b))

The label pairing of [R.15a.3.E.h2y13s] was read off the skeletons `catEarsVertexLeftFG`,
`catEarsVertexRightFG`. Exact transport of the chain matrices along `Γ.relabel σV σH` would need
the invariance of `flatMatD` under renaming of the gluon label and under reversal of the gluon
line, since the representative of the line [GE.E23] (the smaller half-edge) can change. Instead the
pairing is proved on any graph from relabelling-invariant facts: one gluon line, not at the target
(`OneGluon`), and chains whose vertices are currents or the two ends of that line (`ChainOK`).
So the `ε`-split [R.15a.3.E.h2y13y] holds on every labelling ([R.15a.3.E.h2y13ag]), for both N1
skeletons also as a split of `preIntegrandD` [GE.E26] ([R.15a.3.E.h2y13ah]).
[R.15a.3.E.h2y13ai] is [R.15a.3.E.h2y8c] with the coefficients of this split.
-/

namespace DISFact.GE

open Polynomial Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y13ab]** Label counts add along a chain [GE.E24f]: if every nonzero word of the
vertex line at `ho` has `m ho a` labels `a`, every nonzero word of the chain line has their sum. -/
theorem chainLineD_labelCount (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (m : Fin Γ.g.nH → ℕ → ℕ)
    (hm : ∀ ho ∈ rest, ∀ s ∈ vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho,
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = m ho a) :
    ∀ s ∈ chainLineD t H η pm (h0 :: rest) ch, s.1 ≠ 0 → ∀ a,
      labelCount a s.2 = (rest.map fun ho => m ho a).sum := by
  have aux : ∀ l : List (Fin Γ.g.nH), (∀ ho ∈ l, ho ∈ rest) →
      ∀ s ∈ ((l.flatMap fun ho => [quarkLineD t H η ho,
        vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho]) ++
          [quarkLineD t H η h0]).foldr fmul fone,
        s.1 ≠ 0 → ∀ a, labelCount a s.2 = (l.map fun ho => m ho a).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      exact labelCount_of_noLab (noLab_fmul (noLab_quarkLineD t H η h0) noLab_fone)
    | cons b l ih =>
      intro hl s hs hs0 a
      have h := labelCount_fmul _ _ (labelCount_of_noLab (noLab_quarkLineD t H η b))
        (labelCount_fmul _ _ (hm b (hl b (by simp))) (ih fun ho hh => hl ho (by simp [hh])))
        s hs hs0 a
      rw [h, zero_add, List.map_cons, List.sum_cons]
  intro s hs hs0 a
  simp only [chainLineD, fsmul, List.mem_map] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  have h := aux rest.reverse (fun ho hh => List.mem_reverse.mp hh) u hu
    (fun h => hs0 (by simp [h])) a
  rw [List.map_reverse, List.sum_reverse] at h
  exact h

/-- **[R.15a.3.E.h2y13ac]** The half-edge sits at a current vertex. -/
def isCur (Γ : CutGraph nf) (h : Fin Γ.g.nH) : Bool :=
  match Γ.g.kind (Γ.g.vtx h) with | .current _ => true | _ => false

/-- **[R.15a.3.E.h2y13ac]** `g` is one end of the only gluon line of `Γ`, whose two ends sit at
two different vertices which are not the target. -/
structure OneGluon (Γ : CutGraph nf) (g : Fin Γ.g.nH) : Prop where
  gl : ∀ h, Γ.g.field h = .gluon ↔ h = g ∨ h = Γ.g.pair g
  ne : Γ.g.pair g ≠ g
  k1 : Γ.g.kind (Γ.g.vtx g) ≠ .target
  k2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .target
  e1 : Γ.g.kind (Γ.g.vtx g) ≠ .eikonalG
  e2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG

/-- **[R.15a.3.E.h2y13ac]** The vertices of the chain are currents or `qqg` vertices at an end of
the gluon line of `g`; the chain passes both ends (two `qqg` vertices) or none. -/
structure ChainOK (Γ : CutGraph nf) (g : Fin Γ.g.nH) (hs : List (Fin Γ.g.nH)) : Prop where
  ne : hs ≠ []
  vert : ∀ ho ∈ hs.tail, (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f) ∨
    (∃ f, Γ.g.kind (Γ.g.vtx ho) = .qqg f) ∧
      (findField Γ (Γ.g.vtx ho) .gluon 0 = some g ∨
        findField Γ (Γ.g.vtx ho) .gluon 0 = some (Γ.g.pair g))
  two : (hs.tail.countP (fun h => !isCur Γ h) = 2 ∧ (∃ ho ∈ hs.tail, Γ.g.vtx ho = Γ.g.vtx g) ∧
      ∃ ho ∈ hs.tail, Γ.g.vtx ho = Γ.g.vtx (Γ.g.pair g)) ∨
    (hs.tail.countP (fun h => !isCur Γ h) = 0 ∧ ∀ ho ∈ hs.tail, Γ.g.vtx ho ≠ Γ.g.vtx g ∧
      Γ.g.vtx ho ≠ Γ.g.vtx (Γ.g.pair g))

/-- **[R.15a.3.E.h2y13ac]** `OneGluon` does not depend on the chosen end. -/
theorem OneGluon.symm {g : Fin Γ.g.nH} (h : OneGluon Γ g) : OneGluon Γ (Γ.g.pair g) where
  gl a := by rw [h.gl, Γ.g.pair_invol]; exact or_comm
  ne := by rw [Γ.g.pair_invol]; exact h.ne.symm
  k1 := h.k2
  k2 := by rw [Γ.g.pair_invol]; exact h.k1
  e1 := h.e2
  e2 := by rw [Γ.g.pair_invol]; exact h.e1

/-- **[R.15a.3.E.h2y13ac]** `ChainOK` does not depend on the chosen end. -/
theorem ChainOK.symm {g : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (h : ChainOK Γ g hs) :
    ChainOK Γ (Γ.g.pair g) hs where
  ne := h.ne
  vert ho hh := by
    rw [Γ.g.pair_invol]
    exact (h.vert ho hh).imp id fun ⟨a, b⟩ => ⟨a, b.symm⟩
  two := by
    rw [Γ.g.pair_invol]
    exact h.two.imp (fun ⟨a, b, c⟩ => ⟨a, c, b⟩) fun ⟨a, b⟩ => ⟨a, fun ho hh => (b ho hh).symm⟩

/-- **[R.15a.3.E.h2y13ad]** The gluon representatives [GE.E24o] when `g` is the smaller end. -/
theorem OneGluon.reps {g : Fin Γ.g.nH} (h : OneGluon Γ g) (hlt : g < Γ.g.pair g)
    (hs : List (Fin Γ.g.nH)) :
    tgtGluonReps (Γ := Γ) = [] ∧
      ((∃ ho ∈ hs.tail, Γ.g.vtx ho = Γ.g.vtx g) → chainGluonReps (Γ := Γ) hs = [g]) ∧
      ((∀ ho ∈ hs.tail, Γ.g.vtx ho ≠ Γ.g.vtx g) → chainGluonReps (Γ := Γ) hs = []) := by
  have hm : ∀ a, a ∈ gluonReps (Γ := Γ) ↔ a = g := by
    intro a
    simp only [gluonReps, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, h.gl]
    refine ⟨fun ⟨h1, h2⟩ => h2.resolve_right fun e => ?_, fun e => by subst e; exact ⟨hlt, .inl rfl⟩⟩
    subst e
    rw [Γ.g.pair_invol] at h1
    exact lt_asymm h1 hlt
  have hr : gluonReps (Γ := Γ) = [g] :=
    List.perm_singleton.mp ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.nodup_singleton _)).2 fun a => (hm a).trans List.mem_singleton.symm)
  have k1 : (Γ.g.kind (Γ.g.vtx g) == .target) = false := beq_eq_false_iff_ne.mpr h.k1
  have k2 : (Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) == .target) = false := beq_eq_false_iff_ne.mpr h.k2
  have hi : innerGluonReps (Γ := Γ) = [g] := by
    simp [innerGluonReps, hr, List.filter, k1, k2]
  refine ⟨by simp [tgtGluonReps, hr, List.filter, k1, k2], fun ⟨ho, h1, h2⟩ => ?_, fun h1 => ?_⟩
  · have : (hs.tail.any fun h' => Γ.g.vtx h' == Γ.g.vtx g) = true :=
      List.any_eq_true.mpr ⟨ho, h1, by simp [h2]⟩
    simp only [chainGluonReps, hi, List.filter, this]
  · have : (hs.tail.any fun h' => Γ.g.vtx h' == Γ.g.vtx g) = false := by
      rw [List.any_eq_false]
      intro ho hh
      simpa using h1 ho hh
    simp only [chainGluonReps, hi, List.filter, this]

/-- **[R.15a.3.E.h2y13ae]** The vertex lines at a current vertex: the photon atom. -/
theorem vertexLines_current (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (ho : Fin Γ.g.nH) {f : Fin nf}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .current f) :
    ∃ c, vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho =
      fsmul c (photonAtoms pm Γ.g.nH (cvec t.kin.projectorP)) := by
  unfold vertexLineD ctVertexLineD
  simp only [hk]
  cases pm <;> exact ⟨_, List.append_nil _⟩

/-- **[R.15a.3.E.h2y13ae]** The vertex lines at a `qqg` vertex with gluon half-edge `a` on the
line of the representative `g`: the atoms of one of the two gluon ends. -/
theorem vertexLines_qqg (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) (g a : Fin Γ.g.nH)
    (x : ℂ × GEnd × GEnd) (ho : Fin Γ.g.nH) {f : Fin nf}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .qqg f) (hf : findField Γ (Γ.g.vtx ho) .gluon 0 = some a)
    (ha : a = g ∨ a = Γ.g.pair g) (he : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .eikonalG) :
    ∃ c, ∃ e, (e = x.2.1 ∨ e = x.2.2) ∧ vertexLineD t pm [(g, x)] (Γ.g.vtx ho) ++
      ctVertexLineD t H pm ho = fsmul c (e.atoms g) := by
  obtain ⟨c₀, e₁, e₂⟩ := x
  have h1 : (g == a || Γ.g.pair g == a) = true := by
    rcases ha with rfl | rfl <;> simp
  unfold vertexLineD ctVertexLineD
  cases hga : (g == a) <;> rw [hga] at h1
  · cases e₂
    · simp only [hk, hf, List.find?, h1, List.append_nil, hga, Bool.false_eq_true, ↓reduceIte, he]
      exact ⟨_, .label, Or.inr rfl, rfl⟩
    · simp only [hk, hf, List.find?, h1, List.append_nil, hga, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .lin _, Or.inr rfl, rfl⟩
  · cases e₁
    · simp only [hk, hf, List.find?, h1, List.append_nil, hga, ↓reduceIte, he]
      exact ⟨_, .label, Or.inl rfl, rfl⟩
    · simp only [hk, hf, List.find?, h1, List.append_nil, hga, ↓reduceIte]
      exact ⟨_, .lin _, Or.inl rfl, rfl⟩

/-- **[R.15a.3.E.h2y13af]** Sum of a two-valued function along a list. -/
theorem sum_map_ite_countP {α : Type*} (p : α → Bool) (x y : ℕ) (l : List α) :
    (l.map fun h => if p h = true then x else y).sum =
      l.countP p * x + l.countP (fun h => !p h) * y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
    cases p a <;> simp <;> ring

/-- **[R.15a.3.E.h2y13af]** Label counts at the vertices of a chain [R.15a.3.E.h2y13ac] for the
gluon term `x` of the line `g`: the photon label once at a current in the metric mode, the label
`g` at a `qqg` vertex iff the ends of `x` are `.label`. -/
theorem ChainOK.vertex_labelCount {g : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hC : ChainOK Γ g hs) (hG : OneGluon Γ g) (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (pm : PhotonMode) (x : ℂ × GEnd × GEnd) (hx : x ∈ gluonTermsD t H η g) :
    ∀ ho ∈ hs.tail, ∀ s ∈ vertexLineD t pm [(g, x)] (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho,
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = if isCur Γ ho = true then
        (match pm with | .metric => if a = Γ.g.nH then 1 else 0 | .momenta => 0)
        else if a = (g : ℕ) then x.2.1.labCount else 0 := by
  intro ho hh s hs' hs0 a
  rcases hC.vert ho hh with ⟨f, hk⟩ | ⟨⟨f, hk⟩, hf⟩
  · obtain ⟨c, hc⟩ := vertexLines_current t H pm [(g, x)] ho hk
    rw [hc] at hs'
    rw [labelCount_photonAtoms c pm _ _ s hs' hs0 a]
    cases pm <;> simp [isCur, hk]
  · have hb : ∃ b, findField Γ (Γ.g.vtx ho) .gluon 0 = some b ∧ (b = g ∨ b = Γ.g.pair g) :=
      hf.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
    obtain ⟨b, hb, hb'⟩ := hb
    have he : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .eikonalG := by
      rcases hb' with rfl | rfl
      · exact hG.e2
      · rw [Γ.g.pair_invol]; exact hG.e1
    obtain ⟨c, e, hex, hc⟩ := vertexLines_qqg t H pm g b x ho hk hb hb' he
    rw [hc] at hs'
    have hends : (e = .label ∨ ∃ ts, e = .lin ts ∧ NoLab ts) ∧
        e.labCount = x.2.1.labCount := by
      rcases gluonTermsD_ends t H η g x hx with ⟨h1, h2⟩ | ⟨ts, us, h1, h2, h3, h4⟩
      · rcases hex with rfl | rfl
        · exact ⟨.inl h1, rfl⟩
        · exact ⟨.inl h2, by rw [h1, h2]⟩
      · rcases hex with rfl | rfl
        · exact ⟨.inr ⟨ts, h1, h3⟩, rfl⟩
        · exact ⟨.inr ⟨us, h2, h4⟩, by rw [h1, h2]; rfl⟩
    rw [labelCount_endAtoms c e hends.1 _ s hs' hs0 a, hends.2]
    simp only [isCur, hk, Bool.false_eq_true, ↓reduceIte]

/-- **[R.15a.3.E.h2y13af]** Label counts at the vertices of a chain with currents only. -/
theorem ChainOK.vertex_labelCount_cur {g : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hC : ChainOK Γ g hs) (h0 : hs.tail.countP (fun h => !isCur Γ h) = 0)
    (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) :
    ∀ ho ∈ hs.tail, ∀ s ∈ vertexLineD t pm [] (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho,
      s.1 ≠ 0 → ∀ a, labelCount a s.2 = if isCur Γ ho = true then
        (match pm with | .metric => if a = Γ.g.nH then 1 else 0 | .momenta => 0) else 0 := by
  intro ho hh s hs' hs0 a
  rcases hC.vert ho hh with ⟨f, hk⟩ | ⟨⟨f, hk⟩, -⟩
  · obtain ⟨c, hc⟩ := vertexLines_current t H pm [] ho hk
    rw [hc] at hs'
    rw [labelCount_photonAtoms c pm _ _ s hs' hs0 a]
    cases pm <;> simp [isCur, hk]
  · exact absurd (by simp [isCur, hk]) (List.countP_eq_zero.mp h0 ho hh)

/-- **[R.15a.3.E.h2y13af] Label counts of the chain line** of a chain [R.15a.3.E.h2y13ac], `g` the
smaller end of the gluon line, for every gluon choice of [GE.E24q]: the photon label once per
current in the metric mode, the label `g` twice or never. -/
theorem ChainOK.line_labelCount {g : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hC : ChainOK Γ g hs) (hG : OneGluon Γ g) (hlt : g < Γ.g.pair g) (t : Term Γ)
    (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ch ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections) :
    ∃ l ≤ 1, ∀ u ∈ chainLineD t H η pm hs
        (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)), u.1 ≠ 0 → ∀ a,
      labelCount a u.2 = hs.tail.countP (isCur Γ) *
          (match pm with | .metric => if a = Γ.g.nH then 1 else 0 | .momenta => 0) +
        if a = (g : ℕ) then 2 * l else 0 := by
  obtain ⟨h0, rest, rfl⟩ := List.exists_cons_of_ne_nil hC.ne
  obtain ⟨ht, hr1, hr0⟩ := hG.reps hlt (h0 :: rest)
  rw [ht, List.map_nil, List.append_nil]
  rcases hC.two with ⟨h2, hv, -⟩ | ⟨h2, hv⟩
  · rw [hr1 hv] at hch
    obtain ⟨x, hx, rfl⟩ := mem_sections_singleton_map _ _ _ hch
    refine ⟨_, GEnd.labCount_le_one x.2.1, fun u hu hu0 a => ?_⟩
    rw [chainLineD_labelCount t H η pm h0 rest _ _
      (hC.vertex_labelCount hG t H η pm x hx) u hu hu0 a, sum_map_ite_countP]
    simp only [List.tail_cons] at h2 ⊢
    rw [h2]
    split_ifs <;> simp
  · rw [hr0 fun ho hh => (hv ho hh).1] at hch
    obtain rfl : ch = [] := by simpa using hch
    refine ⟨0, zero_le_one, fun u hu hu0 a => ?_⟩
    rw [chainLineD_labelCount t H η pm h0 rest _ _
      (hC.vertex_labelCount_cur h2 t H pm) u hu hu0 a, sum_map_ite_countP]
    simp

/-- **[R.15a.3.E.h2y13af] Label pairing on any graph** (graph-free form of [R.15a.3.E.h2y13s]):
for a chain [R.15a.3.E.h2y13ac], in the momenta mode or with the photon index fixed, every nonzero
word of the flat line of [GE.E24q] has labels occurring exactly `0` or `2` times. -/
theorem ChainOK.mdLine_paired {g : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hC : ChainOK Γ g hs) (hG : OneGluon Γ g) (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (hρ : pm = .momenta ∨ ρ.isSome = true) :
    ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap (mdLine t H η pm hs μT ρ),
      s.1 ≠ 0 → ∃ ℓs : List ℕ, ℓs.Nodup ∧ ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0 := by
  wlog hlt : g < Γ.g.pair g generalizing g
  · exact this hC.symm hG.symm
      (by rw [Γ.g.pair_invol]; exact lt_of_le_of_ne (not_lt.mp hlt) hG.ne)
  intro s hs' hs0
  obtain ⟨ch, hch, hs'⟩ := List.mem_flatMap.mp hs'
  obtain ⟨l, hl, hc⟩ := hC.line_labelCount hG hlt t H η pm μT ch hch
  rcases ρ with _ | r
  · have hpm : pm = .momenta := by simpa using hρ
    subst hpm
    exact paired_of_count g l hl fun a => by simpa using hc s hs' hs0 a
  · obtain ⟨u, hu, hsu, hsc⟩ := labelCount_photonSubst _ r _ s hs'
    refine paired_of_count g l hl fun a => ?_
    rw [hsc a, hc u hu (hsu ▸ hs0) a]
    have hg := g.isLt
    by_cases ha : a = Γ.g.nH
    · rw [ite_eq_left ha, ite_eq_right (by omega)]
    · rw [ite_eq_right ha]
      cases pm <;> simp [ha]

/-! ### [R.15a.3.E.h2y13ag] Transport to the labellings -/

section Relabel

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.E.h2y13ag]** `OneGluon` transports along a relabelling. -/
theorem OneGluon.relabel {g : Fin Γ.g.nH} (h : OneGluon Γ g) :
    OneGluon (Γ.relabel σV σH) (σH g) where
  gl a := by
    obtain ⟨b, rfl⟩ := σH.surjective a
    erw [relabel_field, relabel_pair, σH.injective.eq_iff, σH.injective.eq_iff]
    exact h.gl b
  ne := by erw [relabel_pair]; exact fun e => h.ne (σH.injective e)
  k1 := by erw [relabel_vtx, relabel_kind]; exact h.k1
  k2 := by erw [relabel_pair, relabel_vtx, relabel_kind]; exact h.k2
  e1 := by erw [relabel_vtx, relabel_kind]; exact h.e1
  e2 := by erw [relabel_pair, relabel_vtx, relabel_kind]; exact h.e2

/-- **[R.15a.3.E.h2y13ag]** `ChainOK` transports along a relabelling, if the species slots off the
target are unique. -/
theorem ChainOK.relabel {g : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (h : ChainOK Γ g hs)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1) :
    ChainOK (Γ.relabel σV σH) (σH g) (hs.map σH) := by
  have ht : (hs.map σH).tail = hs.tail.map σH := List.map_tail.symm
  have hv : ∀ b, (Γ.relabel σV σH).g.vtx (σH b) = σV (Γ.g.vtx b) := relabel_vtx Γ σV σH
  have hk : ∀ b, (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH b)) =
      Γ.g.kind (Γ.g.vtx b) := fun b => by rw [hv]; exact relabel_kind Γ σV σH _
  have hp : (Γ.relabel σV σH).g.pair (σH g) = σH (Γ.g.pair g) := relabel_pair Γ σV σH g
  have hc : (hs.map σH).tail.countP (fun b => !isCur (Γ.relabel σV σH) b) =
      hs.tail.countP (fun b => !isCur Γ b) := by
    have hcur : ∀ b, isCur (Γ.relabel σV σH) (σH b) = isCur Γ b := fun b => by
      simp only [isCur, hk]
    rw [ht]
    refine List.countP_map.trans (List.countP_congr fun b _ => ?_)
    change (!isCur (Γ.relabel σV σH) (σH b)) = true ↔ _
    rw [hcur b]
  have hvv : ∀ a b, (Γ.relabel σV σH).g.vtx (σH a) = (Γ.relabel σV σH).g.vtx (σH b) ↔
      Γ.g.vtx a = Γ.g.vtx b := fun a b => by rw [hv, hv]; exact σV.injective.eq_iff
  refine ⟨fun e => h.ne (List.map_eq_nil_iff.mp e), fun ho hh => ?_, ?_⟩
  · erw [ht] at hh
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
    refine (h.vert b hb).imp (fun ⟨f, hf⟩ => ⟨f, (hk b).trans hf⟩)
      fun ⟨⟨f, hf⟩, hff⟩ => ⟨⟨f, (hk b).trans hf⟩, ?_⟩
    have e := findField_unrelabel_of_le (σV := σV) (σH := σH) (Γ.g.vtx b) .gluon
      (hu _ (by rw [hf]; simp) _)
    rw [← hv] at e
    refine hff.imp (fun h' => ?_) fun h' => ?_
    · rw [h'] at e; exact e
    · rw [h'] at e; exact e.trans (congrArg some hp.symm)
  · refine h.two.imp (fun ⟨h2, ⟨a, ha, hav⟩, b, hb, hbv⟩ => ⟨hc.trans h2, ⟨σH a, ?_, ?_⟩,
      σH b, ?_, ?_⟩) fun ⟨h2, h3⟩ => ⟨hc.trans h2, fun ho hh => ?_⟩
    · erw [ht]; exact List.mem_map_of_mem ha
    · exact (hvv _ _).2 hav
    · erw [ht]; exact List.mem_map_of_mem hb
    · rw [hp]; exact (hvv _ _).2 hbv
    · erw [ht] at hh
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
      rw [hp]
      exact ⟨fun e => (h3 b hb).1 ((hvv _ _).1 e), fun e => (h3 b hb).2 ((hvv _ _).1 e)⟩

/-- **[R.15a.3.E.h2y13ag] The several-chain `r = 2` `ε`-split on a labelling**: [R.15a.3.E.h2y13y]
for the base terms of `Γ.relabel σV σH`, from facts on `Γ`: unique target, unique species slots off
the target, one gluon line, open chains [GE.E24n] as in [R.15a.3.E.h2y13ac] with fewer than two
photon vertices each. -/
theorem preIntegrandMCD_relabel_eq_split_r2 (k : Kin nf)
    (R : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH))
    (hx : H.extra = true) (η : ℝ) {vT : Fin Γ.g.nV} {hss : List (List (Fin Γ.g.nH))}
    {g : Fin Γ.g.nH} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (hG : OneGluon Γ g) (ho : openChains (Term.base k R.unrelabel) = some hss)
    (hpc : ∀ hs ∈ hss, photonCount (Γ := Γ) hs < 2) (hC : ∀ hs ∈ hss, ChainOK Γ g hs) :
    ∃ (N : ℕ) (c : Bool × ℕ → ℂ), ∀ ε : ℂ, (ε ≠ 0 ∨ H.lsq = 0) →
      preIntegrandMCD (Term.base k R) H η (4 - 2 * ε) =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
          splitCoeff (Term.base k R) j ε * c j := by
  obtain ⟨hss₁, h1, hp⟩ := openChains_unrelabel_of_gluonPair (σV := σV) k R ht
    (fun v hv _ => hu v hv _) (fun h h' => (hG.gl _).2 (((hG.gl h).1 h').elim
      (fun e => .inr (by rw [e])) fun e => .inl (by rw [e, Γ.g.pair_invol]))) ho
  refine preIntegrandMCD_eq_split_r2 _ H η h1 (findTarget_relabel ht)
    (fun hs hh => ?_) fun hs hh pm μT ρ hρ => ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hh)
    exact (photonCount_unrelabel a).trans_lt (hpc a ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hh)
    exact chainMatMD_eq_poly_r2_lsq _ H hx η pm _ μT ρ fun s hs' h0 _ =>
      ((hC a ha).relabel hu).mdLine_paired hG.relabel _ H η pm μT ρ
        (hρ.imp (fun h => h.1) fun h => h.2) s hs' h0

end Relabel

/-! ### [R.15a.3.E.h2y13ah] The N1 labellings -/

section N1

open CtGraphs

variable (f g : Fin nf)

/-- **[R.15a.3.E.h2y13ah]** The graph facts of [R.15a.3.E.h2y13ag] for `catEarsVertexLeftFG`. -/
theorem n1L_facts :
    (∀ v, (catEarsVertexLeftFG f g).g.kind v = .target ↔ v = 0) ∧
      (∀ v, (catEarsVertexLeftFG f g).g.kind v ≠ .target → ∀ f',
        ((hList (catEarsVertexLeftFG f g) v).filter fun h =>
          (catEarsVertexLeftFG f g).g.field h = f').length ≤ 1) ∧
      OneGluon (catEarsVertexLeftFG f g) (10 : Fin 14) := by
  refine ⟨fun v => by fin_cases v <;> simp, fun v hv f' => ?_, ?_⟩
  · fin_cases v <;> simp at hv <;> cases f' <;>
      simp [hList, List.finRange_succ, List.filter] <;> split <;> simp
  · exact ⟨fun h => by fin_cases h <;> simp, (by decide : (13 : Fin 14) ≠ 10), by simp, by simp, by simp, by simp⟩

/-- **[R.15a.3.E.h2y13ah]** The chains of `catEarsVertexLeftFG` are as in [R.15a.3.E.h2y13ac]. -/
theorem n1L_chainOK : ∀ hs ∈ ([[0, 8, 4, 11], [2, 6]] : List (List (Fin 14))),
    photonCount (Γ := catEarsVertexLeftFG f g) hs < 2 ∧
      ChainOK (catEarsVertexLeftFG f g) (10 : Fin 14) hs := by
  intro hs hh
  have hh' : hs = [0, 8, 4, 11] ∨ hs = [2, 6] := by simpa using hh
  rcases hh' with rfl | rfl
  · refine ⟨Nat.lt_succ_self 1, by simp, fun ho h => ?_, Or.inl ⟨rfl, ⟨8, by simp, rfl⟩,
      11, by simp, rfl⟩⟩
    have h' : ho = 8 ∨ ho = 4 ∨ ho = 11 := by simpa using h
    rcases h' with rfl | rfl | rfl
    · exact Or.inr ⟨⟨f, rfl⟩, Or.inl rfl⟩
    · exact Or.inl ⟨f, rfl⟩
    · exact Or.inr ⟨⟨f, rfl⟩, Or.inr rfl⟩
  · refine ⟨Nat.lt_succ_self 1, by simp, fun ho h => ?_, Or.inr ⟨rfl, fun ho h => ?_⟩⟩
    · obtain rfl : ho = 6 := by simpa using h
      exact Or.inl ⟨g, rfl⟩
    · obtain rfl : ho = 6 := by simpa using h
      exact ⟨(by decide : (2 : Fin 5) ≠ 3), (by decide : (2 : Fin 5) ≠ 4)⟩

/-- **[R.15a.3.E.h2y13ah]** The graph facts of [R.15a.3.E.h2y13ag] for `catEarsVertexRightFG`. -/
theorem n1R_facts :
    (∀ v, (catEarsVertexRightFG f g).g.kind v = .target ↔ v = 0) ∧
      (∀ v, (catEarsVertexRightFG f g).g.kind v ≠ .target → ∀ f',
        ((hList (catEarsVertexRightFG f g) v).filter fun h =>
          (catEarsVertexRightFG f g).g.field h = f').length ≤ 1) ∧
      OneGluon (catEarsVertexRightFG f g) (10 : Fin 14) := by
  refine ⟨fun v => by fin_cases v <;> simp, fun v hv f' => ?_, ?_⟩
  · fin_cases v <;> simp at hv <;> cases f' <;>
      simp [hList, List.finRange_succ, List.filter] <;> split <;> simp
  · exact ⟨fun h => by fin_cases h <;> simp, (by decide : (13 : Fin 14) ≠ 10), by simp, by simp, by simp, by simp⟩

/-- **[R.15a.3.E.h2y13ah]** The chains of `catEarsVertexRightFG` are as in
[R.15a.3.E.h2y13ac]. -/
theorem n1R_chainOK : ∀ hs ∈ ([[0, 4], [2, 8, 6, 11]] : List (List (Fin 14))),
    photonCount (Γ := catEarsVertexRightFG f g) hs < 2 ∧
      ChainOK (catEarsVertexRightFG f g) (10 : Fin 14) hs := by
  intro hs hh
  have hh' : hs = [0, 4] ∨ hs = [2, 8, 6, 11] := by simpa using hh
  rcases hh' with rfl | rfl
  · refine ⟨Nat.lt_succ_self 1, by simp, fun ho h => ?_, Or.inr ⟨rfl, fun ho h => ?_⟩⟩
    · obtain rfl : ho = 4 := by simpa using h
      exact Or.inl ⟨g, rfl⟩
    · obtain rfl : ho = 4 := by simpa using h
      exact ⟨(by decide : (1 : Fin 5) ≠ 3), (by decide : (1 : Fin 5) ≠ 4)⟩
  · refine ⟨Nat.lt_succ_self 1, by simp, fun ho h => ?_, Or.inl ⟨rfl, ⟨8, by simp, rfl⟩,
      11, by simp, rfl⟩⟩
    have h' : ho = 8 ∨ ho = 6 ∨ ho = 11 := by simpa using h
    rcases h' with rfl | rfl | rfl
    · exact Or.inr ⟨⟨f, rfl⟩, Or.inl rfl⟩
    · exact Or.inl ⟨f, rfl⟩
    · exact Or.inr ⟨⟨f, rfl⟩, Or.inr rfl⟩

/-- **[R.15a.3.E.h2y13ah] N1 on every labelling of `catEarsVertexLeftFG`:** the pre-integrand
[GE.E26] of every base term (no PDF operator), every hard split in the scheme `r = 2` and any `η`,
is at `d = 4 − 2ε` the finite split `∑ⱼ splitCoeff t j ε · cⱼ` with `cⱼ` free of `ε`, for `ε ≠ 0`
or `l_reg² = 0`. -/
theorem n1L_preIntegrandD_relabel_eq_split_r2
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)) (H : HardSplit _)
    (hx : H.extra = true) (η : ℝ) :
    ∃ (N : ℕ) (c : Bool × ℕ → ℂ), ∀ ε : ℂ, (ε ≠ 0 ∨ H.lsq = 0) →
      preIntegrandD (Term.base k R) H η (4 - 2 * ε) =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
          splitCoeff (Term.base k R) j ε * c j := by
  obtain ⟨ht, hu, hG⟩ := n1L_facts f g
  obtain ⟨N, c, h⟩ := preIntegrandMCD_relabel_eq_split_r2 k R H hx η ht hu hG
    (n1L_openChains f g k hk _) (fun hs hh => (n1L_chainOK f g hs hh).1)
    fun hs hh => (n1L_chainOK f g hs hh).2
  refine ⟨N, c, fun ε hε => (preIntegrandD_eq_MCD _ H η _ hk
    (openChain_relabel_eq_none_of_legs _ ht ?_)).trans (h ε hε)⟩
  simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]

/-- **[R.15a.3.E.h2y13ah] N1 on every labelling of `catEarsVertexRightFG`** (as
`n1L_preIntegrandD_relabel_eq_split_r2`). -/
theorem n1R_preIntegrandD_relabel_eq_split_r2
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)) (H : HardSplit _)
    (hx : H.extra = true) (η : ℝ) :
    ∃ (N : ℕ) (c : Bool × ℕ → ℂ), ∀ ε : ℂ, (ε ≠ 0 ∨ H.lsq = 0) →
      preIntegrandD (Term.base k R) H η (4 - 2 * ε) =
        ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
          splitCoeff (Term.base k R) j ε * c j := by
  obtain ⟨ht, hu, hG⟩ := n1R_facts f g
  obtain ⟨N, c, h⟩ := preIntegrandMCD_relabel_eq_split_r2 k R H hx η ht hu hG
    (n1R_openChains f g k hk _) (fun hs hh => (n1R_chainOK f g hs hh).1)
    fun hs hh => (n1R_chainOK f g hs hh).2
  refine ⟨N, c, fun ε hε => (preIntegrandD_eq_MCD _ H η _ hk
    (openChain_relabel_eq_none_of_legs _ ht ?_)).trans (h ε hε)⟩
  simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]

end N1

end DISFact.GE

namespace DISFact.CatEarsSigmaCont

open Filter Topology

/-- **[R.15a.3.E.h2y13ai] S5 interface at N1 with the split coefficients:** [R.15a.3.E.h2y8c] with
`g_k = splitCoeff t (J k)`, the coefficients of [R.15a.3.E.h2y13ah] (differentiable at `ε = 0`,
[R.15a.3.E.h2y13h]). At `ε = 0` the hypothesis `hA` only involves the `σ = 0` value, since
`𝒞₀[G] = G(0)`; there `l_reg² = 0`, which is the case `ε = 0` covered by [R.15a.3.E.h2y13ah]. -/
theorem uvSubValueD_coupling_sub_poleFactor_of_split {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n m : ℕ}
    (J : Fin (m + 1) → Bool × ℕ)
    (a : Fin (n + 1) → Fin (m + 1) → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ)
    (ha : ∀ j k, MeasureTheory.Integrable (a j k)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < 1 →
        uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) =
          sigmaCont (fun σ => ∑ j, (∑ k, GE.splitCoeff t (J k) ε * a j k z) *
            (σ : ℂ) ^ (j : ℕ)) ε) :
    Tendsto (fun ε => FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε -
        CatEarsResidue.poleFactor ε / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
      (𝓝[≠] 0) (𝓝 0) := by
  refine uvSubValueD_coupling_sub_poleFactor_of_poly_sep t u hμ (fun k => GE.splitCoeff t (J k))
    (fun k => ?_) a ha hA
  have h : GE.splitCoeffR2 t ((J k).1, false, (J k).2) = GE.splitCoeff t (J k) := by
    funext ε; simp [GE.splitCoeffR2]
  exact h ▸ GE.differentiableAt_splitCoeffR2_false t (J k).1 (J k).2

end DISFact.CatEarsSigmaCont
