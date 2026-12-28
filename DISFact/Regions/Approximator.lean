import DISFact.Graphs.GraphValues
import DISFact.Regions.Region
import DISFact.Graphs.FeynmanRules
import DISFact.Subtraction.Identity
import DISFact.Subtraction.Linear

/-!
# Chapter 5 — Regions: the approximator `T_R` and region scales

`T_R` is the collinear approximation for region `R`. It acts on the **structured** graph
expressions of `DISFact/Graphs/GraphExpr.lean` (decision of the project lead, 2026-12-03,
`NOTES/blockers.md` B18, option S1), term by term:
* the momenta entering `H(R)` from `A(R)` are replaced by their collinear projections
  `k ↦ (k⁺, 0, 0_T)` ([F1.14]) in the factors of `H(R)`, while `A(R)` keeps the exact momenta
  ([RG.11.d3]–[RG.11.d5]);
* the parton entering `H` gets its pair projection: Collins's trace form for a quark (Q-I4), the
  transverse projection for the physically polarized gluon (Q-I5), summed over the choice of that
  gluon when no quark enters (Q-I8); every other gluon entering `H` gets the K-gluon numerator
  `k^μ n^ν/(n·k)` (Grammer–Yennie, Q13) ([RG.11.d6], [RG.11.d8]). The pair projection is
  added to the term's list of projections ([RG.11.d7]).

The region terms [RG.13]–[RG.15] are the subtraction terms (P2) of the graph expression
`disExpr` [GE.19], evaluated with `eval` [GE.16]; so they are integrands of the same type as
before and H4, H5 and P3 keep their statements.

**Scales** (multi-scale H4/H5, decision Q-RG17/D4 option 1, 2026-12-02): each region `R` has its
own radial variable `λ_R` ([RG.12]); the collinear scale of the graph is
`λ* = min_{R not maximal} λ_R`, or `Q` if every region is maximal or there is none ([RG.12a]).
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

/-- **[RG.11.d1] Composition of momentum substitutions** `(σ ∘ τ)ⱼₖ = ∑ₘ σⱼₘ ∘ τₘₖ`,
componentwise ([GE.10]). -/
def MomSub.comp {Γ : CutGraph nf} (σ τ : MomSub Γ) : MomSub Γ :=
  fun j k => ⟨∑ m, (σ j m).plus * (τ m k).plus, ∑ m, (σ j m).minus * (τ m k).minus,
    ∑ m, (σ j m).perp * (τ m k).perp⟩

/-- **[RG.11.1]** Composition of substitutions acts as composition. -/
theorem MomSub.apply_comp {Γ : CutGraph nf} (σ τ : MomSub Γ) (ℓ : FullLoop Γ) :
    (σ.comp τ).apply ℓ = σ.apply (τ.apply ℓ) := by
  funext j
  simp only [MomSub.apply, MomSub.comp, CompScale.apply, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_smul, Finset.smul_sum, mul_assoc, smul_smul]
  rw [Finset.sum_comm (γ := Fin Γ.g.loops) (f := fun x y => (σ j y).plus * ((τ y x).plus * _)),
    Finset.sum_comm (γ := Fin Γ.g.loops) (f := fun x y => (σ j y).minus * ((τ y x).minus * _)),
    Finset.sum_comm (γ := Fin Γ.g.loops) (f := fun x y => ((σ j y).perp * (τ y x).perp) • _)]

end GE

/-- **[RG.11.d2] Hard-end attachment half-edges** of the vertex set `A`: the half-edges at a vertex
outside `A` whose line ends in `A` (the `H` ends of the `A`–`H` lines, both sides of the cut). -/
def hardAttach (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h => Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∈ A

/-- **[RG.11.d3] Inflow loops** of `A` for a routing: the loop variables that occur in the
momentum of some `A`–`H` line. Projecting exactly these loop variables in the factors of `H`
projects every momentum entering `H` from `A` (the projection is linear), provided the routing
carries no `q` on the `A`–`H` lines (`NOTES/questions.md` Q-I6). -/
def inflowLoops {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (A : Finset (Fin Γ.g.nV)) :
    Finset (Fin Γ.g.loops) :=
  Finset.univ.filter fun j => ∃ h ∈ hardAttach Γ A, ρ.loopCoeff h j ≠ 0

/-- **[RG.11.d4] Hard-part substitution:** the collinear projection [GE.9b] on the inflow loops
[RG.11.d3], the identity on the other loop variables. -/
def hardSub {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (A : Finset (Fin Γ.g.nV)) :
    GE.MomSub Γ :=
  fun j k => if j = k then (if j ∈ inflowLoops ρ A then GE.CompScale.collinear else ⟨1, 1, 1⟩)
    else ⟨0, 0, 0⟩

/-- **[RG.11.d5] Momentum projection of one term:** every vertex factor outside `A` and every
propagator with both ends outside `A` sees the hard-part substitution [RG.11.d4] after its own
substitution; `A` and the `A`–`H` lines keep their momenta. -/
def momProj {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) : GE.Term Γ :=
  { t with
    vsub := fun v => if v ∈ A then t.vsub v else (hardSub t.route A).comp (t.vsub v)
    lsub := fun h => if Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A then
      (hardSub t.route A).comp (t.lsub h) else t.lsub h }

/-- **[RG.11.d6] K-gluons of one term** (Q13): every gluon entering `H` from `A`, except those
whose `H`-end half-edge is in `S` (the physically polarized gluon, Q-I8), gets the K-gluon
numerator, marked at its `H` end ([GE.11]). -/
noncomputable def kGluonsExcept {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (S : Finset (Fin Γ.g.nH)) (t : GE.Term Γ) : GE.Term Γ :=
  open Classical in
  { t with
    gnum := fun h => if h ∈ hardAttach Γ A ∧ Γ.g.field h = .gluon ∧ h ∉ S then .kGluon
      else t.gnum h }

/-- **[RG.11.d7c]** The two half-edges named by a pair projection [GE.11d] (the `A` ends of its lines). -/
def pairEnds {Γ : CutGraph nf} : GE.PairProj Γ → Fin Γ.g.nH × Fin Γ.g.nH
  | .quark hL hR => (hL, hR)
  | .gluon hL hR => (hL, hR)

/-- **[RG.11.d7d]** Two pair projections share a half-edge [RG.11.d7c] (B137 (A)). -/
def sharesEnd {Γ : CutGraph nf} (p q : GE.PairProj Γ) : Bool :=
  decide ((pairEnds p).1 = (pairEnds q).1 ∨ (pairEnds p).1 = (pairEnds q).2 ∨
    (pairEnds p).2 = (pairEnds q).1 ∨ (pairEnds p).2 = (pairEnds q).2)

/-- **[RG.11.d7e]** The test [RG.11.d7d] for two quark projections. -/
@[simp] theorem sharesEnd_quark {Γ : CutGraph nf} (a b c d : Fin Γ.g.nH) :
    sharesEnd (Γ := Γ) (.quark a b) (.quark c d) = decide (a = c ∨ a = d ∨ b = c ∨ b = d) := rfl

/-- **[RG.11.d7e]** The test [RG.11.d7d] is symmetric. -/
theorem sharesEnd_comm {Γ : CutGraph nf} (p q : GE.PairProj Γ) : sharesEnd p q = sharesEnd q p := by
  unfold sharesEnd
  exact decide_eq_decide.mpr ⟨by rintro (h | h | h | h) <;> simp [h],
    by rintro (h | h | h | h) <;> simp [h]⟩

/-- **[RG.11.d7] Add a collinear pair projection to a term** ([GE.11d]; decisions of the project
lead, 2026-12-03, Q-I4: Collins's trace form `(γ⁻/2) tr(γ⁺ A/2)` for the quark; Q-I5: the
transverse projection over `d − 2` dimensions for the physical gluon). A nested approximation (the
recursion applies `T_H` to `C_c Γ`, whose terms already carry the projection at the `A_c`
attachments) adds the projection `p` of the outer region if `p` shares no half-edge [RG.11.d7d] with
the projections already present. If it shares one, it keeps the earlier projections and adds none, and
only re-projects the momenta ([RG.11.d8]).

Old → new (B65 (n), lead 2026-12-14): old body `{ t with pairProj := p :: t.pairProj }` (the term
kept its earlier projections and gained `p`, so a nested term carried the product of two pair
factors [GE.E13]); new body: `p` is added only to a term without a projection.

Old → new (B137 (A), project lead 2026-12-27): old body
`{ t with pairProj := if t.pairProj.isEmpty then [p] else t.pairProj }`; new body: `p` is added also to
a term whose projections share no half-edge with `p`. At order two (quark regions) this changes only the ladder, whose
terms `T_{T} ⋯ T_{T,x,y} Γ` now carry the projections of both `{T}` and `{T,x,y}`. For the
vertex, interference and struck-line graphs one leg of the target pair is in the inner
projection, and nothing changes. -/
def addPair {Γ : CutGraph nf} (p : GE.PairProj Γ) (t : GE.Term Γ) : GE.Term Γ :=
  { t with pairProj := if t.pairProj.any (sharesEnd p) then t.pairProj else p :: t.pairProj }

/-- **[RG.11.d7a]** A pair projection of `addPair p t` is `p` or a projection of `t` (B65 (n)). -/
theorem mem_addPair_pairProj {Γ : CutGraph nf} {p q : GE.PairProj Γ} {t : GE.Term Γ}
    (h : q ∈ (addPair p t).pairProj) : q = p ∨ q ∈ t.pairProj := by
  simp only [addPair] at h
  split_ifs at h
  · exact Or.inr h
  · exact List.mem_cons.mp h

/-- **[RG.11.d7b]** `addPair p t` carries a pair projection (B65 (n)). -/
theorem addPair_pairProj_ne_nil {Γ : CutGraph nf} (p : GE.PairProj Γ) (t : GE.Term Γ) :
    (addPair p t).pairProj ≠ [] := by
  simp only [addPair]
  split_ifs with he
  · intro e
    rw [e] at he
    exact absurd he (by simp)
  · exact List.cons_ne_nil _ _

/-- **[RG.11.d7f]** A term without a projection gains `p`. -/
theorem addPair_pairProj_of_nil {Γ : CutGraph nf} (p : GE.PairProj Γ) {t : GE.Term Γ}
    (h : t.pairProj = []) : (addPair p t).pairProj = [p] := by
  simp [addPair, h]

/-- **[RG.11.d7g] Vertex-type nesting:** if `p` shares a half-edge with a projection of `t`, `addPair`
keeps the projections of `t` (B65 (n)). -/
theorem addPair_pairProj_of_shared {Γ : CutGraph nf} {p q : GE.PairProj Γ} {t : GE.Term Γ}
    (hq : q ∈ t.pairProj) (h : sharesEnd p q = true) : (addPair p t).pairProj = t.pairProj :=
  if_pos (List.any_eq_true.2 ⟨q, hq, h⟩)

/-- **[RG.11.d7h] Ladder-type nesting:** if `p` shares no half-edge with the projections of `t`,
`addPair` adds `p` (B137 (A)). -/
theorem addPair_pairProj_of_disjoint {Γ : CutGraph nf} {p : GE.PairProj Γ} {t : GE.Term Γ}
    (h : ∀ q ∈ t.pairProj, sharesEnd p q = false) : (addPair p t).pairProj = p :: t.pairProj := by
  refine if_neg fun h' => ?_
  obtain ⟨q, hq, hs⟩ := List.any_eq_true.1 h'
  rw [h q hq] at hs
  exact Bool.false_ne_true hs

/-- **[RG.11.d9] Quark or antiquark attachments** of `A` on side `s` of the cut (`A` ends). -/
noncomputable def quarkAttach (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    Finset (Fin Γ.g.nH) :=
  open Classical in
  (Γ.attachments A s).filter fun h => CutGraph.isQuarkLike (Γ.g.field h)

/-- **[RG.11.d9a]** For `A ⊆ B`, a quark attachment of `A` on side `s` is one of `B`, if `B` adds no
vertex on side `s`. -/
theorem mem_quarkAttach_of_side {Γ : CutGraph nf} {A B : Finset (Fin Γ.g.nV)} (hAB : A ⊆ B) {s : Bool}
    (hB : ∀ v ∈ B, v ∉ A → Γ.side v ≠ s) {h : Fin Γ.g.nH} (hh : h ∈ quarkAttach Γ A s) :
    h ∈ quarkAttach Γ B s := by
  simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  exact ⟨⟨hAB hh.1.1, fun hu => hB _ hu hh.1.2.1 hh.1.2.2, hh.1.2.2⟩, hh.2⟩

/-- **[RG.11.d9b]** For `A ⊆ B`, the quark pairs of `A` and `B` share a half-edge [RG.11.d7d], if the
vertices that `B` adds are all on one side of the cut (vertex, interference; not the ladder). -/
theorem sharesEnd_of_side {Γ : CutGraph nf} {A B : Finset (Fin Γ.g.nV)} (hAB : A ⊆ B) {s₀ : Bool}
    (hB : ∀ v ∈ B, v ∉ A → Γ.side v = s₀) {a b c d : Fin Γ.g.nH}
    (ha : quarkAttach Γ A true = {a}) (hb : quarkAttach Γ A false = {b})
    (hc : quarkAttach Γ B true = {c}) (hd : quarkAttach Γ B false = {d}) :
    sharesEnd (Γ := Γ) (.quark a b) (.quark c d) = true := by
  rw [sharesEnd_quark, decide_eq_true_eq]
  cases s₀ with
  | false =>
    have h := mem_quarkAttach_of_side hAB (s := true) (fun v h1 h2 => by rw [hB v h1 h2]; decide)
      (h := a) (by rw [ha]; exact Finset.mem_singleton_self a)
    rw [hc] at h
    exact Or.inl (Finset.mem_singleton.mp h)
  | true =>
    have h := mem_quarkAttach_of_side hAB (s := false) (fun v h1 h2 => by rw [hB v h1 h2]; decide)
      (h := b) (by rw [hb]; exact Finset.mem_singleton_self b)
    rw [hd] at h
    exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))

/-- **[RG.11.d10] Gluon attachments** of `A` on side `s` of the cut (`A` ends). -/
noncomputable def gluonAttach (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    Finset (Fin Γ.g.nH) :=
  open Classical in
  (Γ.attachments A s).filter fun h => Γ.g.field h = .gluon

/-- **[RG.11.d14] Candidates for the physically polarized gluon** of `A` on side `s` (Q-I8): the
uncut gluon attachments [RG.11.d10]. A cut gluon attachment (allowed by [RG.5] since B29 (a),
decision of the project lead, 2026-12-06) is a K-gluon across the cut. -/
noncomputable def physGluonAttach (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    Finset (Fin Γ.g.nH) :=
  open Classical in
  (gluonAttach Γ A s).filter fun h => ¬ Γ.IsCut h

/-- **[RG.11.d12] Hard-cut coordinate of a term.** For a single ordinary cut, use its
solve loop [GE.E14g] (B80 (A)). For other cut counts, use the first loop on which a
half-edge at the target depends, as in [GE.E8a]. Both choices depend only on the route. -/
def targetLoop {Γ : CutGraph nf} (t : GE.Term Γ) : Option (Fin Γ.g.loops) :=
  if (GE.cutReps (Γ := Γ)).length = 1 then (GE.solveLoops t).head?
  else (List.finRange Γ.g.loops).find? fun j => GE.tgtLoop t j

/-- **[RG.11.d12a]** For a single ordinary cut and a single coordinate that
enters it, the approximator chooses that coordinate for the hard cut. -/
theorem targetLoop_of_oneCut_oneLoop {Γ : CutGraph nf} (t : GE.Term Γ)
    {c : Fin Γ.g.nH} {j : Fin Γ.g.loops} (hc : GE.cutReps (Γ := Γ) = [c])
    (hj : List.finRange Γ.g.loops = [j]) (ha : t.route.loopCoeff c j ≠ 0)
    (he : GE.eikCoord t.route j = false) : targetLoop t = some j := by
  rw [targetLoop, if_pos (by rw [hc]; rfl), GE.solveLoops_of_oneCut t hc]
  simp only [GE.solveStep]
  cases hcoord : GE.coordLoop t c with
  | none => simp [hcoord, hj, ha, he]
  | some k =>
    have hk := List.mem_of_find?_eq_some (by simpa only [GE.coordLoop] using hcoord)
    rw [hj] at hk
    obtain rfl := List.mem_singleton.mp hk
    simp

/-- **[RG.11.d13] On-shell hard kinematics of an approximated term** (B24 (a), decision of the
project lead, 2026-12-04; mapping (d) accepted on #11, comment 7430891784): `hardPlus` [GE.12] is
set to the coordinate [RG.11.d12] and the hard factors use leading-power kinematics (B68 (A)).
The evaluator [GE.E14m] then fixes `k̂⁺` by putting the
hard part's cut final state on shell (`−q⁺` for the virtual cut, `−q⁺ + l⁺ + l_T²/(2(q⁻ − l⁻))`
for the real cut), evaluates the blob at `(k̂⁺, k⁻_exact, k_T)` with the Jacobian, and leaves
`blobMap` unset. The route is unchanged, so nested approximations set the same loop. -/
def onShellHard {Γ : CutGraph nf} (t : GE.Term Γ) : GE.Term Γ :=
  { t with hardPlus := targetLoop t, leadingPower := true }

/-- **[RG.11.d8] Approximation of one term** for the collinear vertex set `A` (Q13; decisions
Q-I4, Q-I5, Q-I8 of the project lead, 2026-12-03), after the momentum projection [RG.11.d5] and
with the on-shell hard kinematics [RG.11.d13] (B24 (a); body changed from `momProj A t` by the
accepted mapping (d), #11 comment 7430891784):
* if each side of the cut has a quark or antiquark attachment (unique by [RG.5]
  `attach_one_quark`): the quark pair projection on their `A` ends, and every gluon attachment a
  K-gluon;
* if neither side has one: the sum over the choice of the physically polarized gluon, one uncut
  attachment on each side [RG.11.d14], with the gluon pair projection on their `A` ends and every
  other gluon attachment a K-gluon (Collins's K/G decomposition, decision Q-I8). The pair
  projection names the `A` ends of the attachment lines, as [GE.E10c] `pairFactor` reads them
  (Q-B61-ends (a), decision of the project lead, 2026-12-09; old body: the `H` ends
  `.quark (pair hl) (pair hr)`, `.gluon (pair gl) (pair gr)`). The K-gluon exclusion set
  `{pair gl, pair gr}` stays at the `H` ends, where [RG.11.d6] `kGluonsExcept` marks K-gluons;
* otherwise (a quark on one side only, which fermion-number conservation through `A` excludes
  for graphs with a nonzero value): every gluon attachment a K-gluon, no pair projection.

A cut gluon attachment ([RG.5] allows it since B29 (a), decision of the project lead, 2026-12-06)
is always a K-gluon, marked at its `H` end across the cut; it is never the physically polarized
gluon (old body: the gluon choice ran over all of `gluonAttach`).

Nested approximation (B65 (n), lead 2026-12-14): if `t` already carries a pair projection (a term
of `C_c Γ`), `approxTerm A t` re-projects `k` (momentum projection and on-shell hard map of `A`).
In the quark case [RG.11.d7] `addPair` adds the pair of `A` only if it shares no half-edge with the
projections of `t` (B137 (A), project lead 2026-12-27; old: it added none). In the gluon case every
gluon attachment is a K-gluon, with no sum over the polarized gluon. Old → new (B65 (n)): old, the nested
term gained a second pair projection (the product of two pair factors in [GE.E13], read by
[GE.E24y3] as strictly nested cut positions), and the gluon case summed over the polarized gluon
also for a projected `t`. -/
noncomputable def approxTerm {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    GE.GraphExpr Γ :=
  let t₁ := onShellHard (momProj A t)
  match (quarkAttach Γ A true).toList, (quarkAttach Γ A false).toList with
  | [hl], [hr] => Finsupp.single
      (addPair (.quark hl hr) (kGluonsExcept A ∅ t₁)) 1
  | [], [] => if t.pairProj.isEmpty then
      ∑ gl ∈ physGluonAttach Γ A true, ∑ gr ∈ physGluonAttach Γ A false, Finsupp.single
        (addPair (.gluon gl gr) (kGluonsExcept A {Γ.g.pair gl, Γ.g.pair gr} t₁)) 1
    else Finsupp.single (kGluonsExcept A ∅ t₁) 1
  | _, _ => Finsupp.single (kGluonsExcept A ∅ t₁) 1

/-- **[RG.11.d8a] A cut `A`–`H` gluon is a K-gluon at its `H` end** (B29 (a), decision of the
project lead, 2026-12-06): in every term of [RG.11.d8] `approxTerm A t`, the `H` end `h` of a cut
gluon line from `A` carries `gnum h = .kGluon`, exactly as an uncut K-gluon. The evaluator reads
it on cut lines ([GE.E10b] `gluonLineNum`, [GE.E23a] `gluonTermsD`, #40). -/
theorem approxTerm_gnum_cut {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    {h : Fin Γ.g.nH} (hh : h ∈ hardAttach Γ A) (hg : Γ.g.field h = .gluon) (hc : Γ.IsCut h) :
    ∀ u ∈ (approxTerm A t).support, u.gnum h = .kGluon := by
  have key : ∀ (S : Finset (Fin Γ.g.nH)) (t' : GE.Term Γ), h ∉ S →
      (kGluonsExcept A S t').gnum h = .kGluon := by
    intro S t' hS
    simp [kGluonsExcept, hh, hg, hS]
  have hpair : ∀ s, ∀ g ∈ physGluonAttach Γ A s, h ≠ Γ.g.pair g := by
    intro s g hgm hEq
    simp only [physGluonAttach, Finset.mem_filter] at hgm
    apply hgm.2
    have : Γ.g.pair h = g := by rw [hEq, Γ.g.pair_invol]
    rw [← this]
    simp only [CutGraph.IsCut, Γ.g.pair_invol]
    exact ⟨hc.2.1, hc.1, fun e => hc.2.2 e.symm⟩
  classical
  intro u hu
  unfold approxTerm at hu
  split at hu
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    exact key _ _ (Finset.notMem_empty _)
  · split_ifs at hu
    · obtain ⟨gl, hgl, hu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
      obtain ⟨gr, hgr, hu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      refine key _ _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpair _ gl hgl, hpair _ gr hgr⟩
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      exact key _ _ (Finset.notMem_empty _)
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    exact key _ _ (Finset.notMem_empty _)

/-- **[RG.11] Approximator** `T_R` for region `R` of `Γ`, linear on graph expressions: the linear
extension of [RG.11.d8] for `A(R)`. Type changed from `Integrand Γ →ₗ[ℂ] Integrand Γ` by the
decision of the project lead, 2026-12-03 (`NOTES/blockers.md` B18, option S1): the approximator
acts on factorized terms, before contraction. The target and `(x, Q)` enter through the terms'
kinematic data [GE.11a]; the arguments are kept for the statement's shape.

**All-orders:** one-gluon K-gluon form and massless on-shell target partons, provisional at one loop
(Q13, #52). -/
noncomputable def approx (_T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (_x _Q : ℝ) :
    GE.GraphExpr Γ →ₗ[ℂ] GE.GraphExpr Γ :=
  Finsupp.linearCombination ℂ (approxTerm R.A)

/-- **[RG.11.2]** The approximator on a single term. -/
theorem approx_single (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) (x Q : ℝ)
    (t : GE.Term Γ) (c : ℂ) :
    approx T Γ R x Q (Finsupp.single t c) = c • approxTerm R.A t := by
  simp [approx]

/-- **[RG.11.d11] Set the B19 blob mapping of a term** ([GE.12] `blobMap`). -/
def withBlob {Γ : CutGraph nf} (b : Option (Fin Γ.g.nH)) (t : GE.Term Γ) : GE.Term Γ :=
  { t with blobMap := b }

/-- **[RG.11.3] The approximator commutes with the B19 blob mapping, term by term** (lead's review
of PR #11; Agent M's answer on PR #14: the mapping moves only the argument of `T.amp`). The
approximation of a term never reads or changes `blobMap`. -/
theorem approxTerm_withBlob {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (b : Option (Fin Γ.g.nH)) (t : GE.Term Γ) :
    approxTerm A (withBlob b t) = Finsupp.mapDomain (withBlob b) (approxTerm A t) := by
  unfold approxTerm
  split <;> by_cases hp : t.pairProj.isEmpty <;>
  simp [hp, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum, withBlob, momProj,
    kGluonsExcept, addPair, onShellHard] <;> rfl

/-- **[RG.11.4] The approximator commutes with the B19 blob mapping** on graph expressions. -/
theorem approx_mapDomain_withBlob (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ)
    (x Q : ℝ) (b : Option (Fin Γ.g.nH)) (e : GE.GraphExpr Γ) :
    approx T Γ R x Q (Finsupp.mapDomain (withBlob b) e) =
      Finsupp.mapDomain (withBlob b) (approx T Γ R x Q e) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, map_add, Finsupp.mapDomain_add]
  | single t c =>
    rw [Finsupp.mapDomain_single, approx_single, approx_single, approxTerm_withBlob,
      Finsupp.mapDomain_smul]

/-- **[RG.11.8] Approximated terms carry the on-shell hard kinematics** (B24 (a), mapping (d)):
every term of `approxTerm A t` has `hardPlus` equal to the coordinate [RG.11.d12] of `t`. -/
theorem approxTerm_hardPlus {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    ∀ t' ∈ (approxTerm A t).support, t'.hardPlus = targetLoop t := by
  classical
  intro t' ht'
  unfold approxTerm at ht'
  split at ht'
  · have := Finsupp.support_single_subset ht'
    simp only [Finset.mem_singleton] at this
    subst this; rfl
  · split_ifs at ht'
    · obtain ⟨gl, -, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht')
      obtain ⟨gr, -, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
      have := Finsupp.support_single_subset h2
      simp only [Finset.mem_singleton] at this
      subst this; rfl
    · have := Finsupp.support_single_subset ht'
      simp only [Finset.mem_singleton] at this
      subst this; rfl
  · have := Finsupp.support_single_subset ht'
    simp only [Finset.mem_singleton] at this
    subst this; rfl

/-- **[RG.11.5]** The momentum projection leaves the substitutions of the vertices of `A`
(in particular of the target blob) unchanged. -/
theorem momProj_vsub_of_mem {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    {v : Fin Γ.g.nV} (hv : v ∈ A) : (momProj A t).vsub v = t.vsub v := by
  simp [momProj, hv]

/-- **[RG.11.6]** The hard-part substitution projects the inflow loops and fixes the others. -/
theorem hardSub_apply {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (A : Finset (Fin Γ.g.nV))
    (ℓ : GE.FullLoop Γ) (j : Fin Γ.g.loops) :
    (hardSub ρ A).apply ℓ j = if j ∈ inflowLoops ρ A then LC.collinearProj (ℓ j) else ℓ j := by
  by_cases hj : j ∈ inflowLoops ρ A <;>
  simp [GE.MomSub.apply, hardSub, hj, GE.CompScale.apply, GE.CompScale.collinear,
    LC.collinearProj, apply_ite GE.CompScale.plus, apply_ite GE.CompScale.minus,
    apply_ite GE.CompScale.perp, ite_mul, ite_smul, Finset.sum_ite_eq]

/-- **[RG.11.7'] The approximator projects every inflow exactly, given `QAvoids A`** (Q-I6): if
the routing carries no `q` on the half-edges at vertices of `A` (`QAvoids A`, [GE.6]), then for an `A`–`H` attachment `h`
whose `H` vertex has the identity substitution, the momentum seen by that vertex factor after the
momentum projection is the collinear projection `(k⁺, 0, 0_T)` [F1.14] of the exact one. -/
theorem vertexMom_momProj_attach_of_qAvoids {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (t : GE.Term Γ) (hq : t.route.QAvoids A) {h : Fin Γ.g.nH} (hh : h ∈ hardAttach Γ A)
    (hid : t.vsub (Γ.g.vtx h) = GE.MomSub.id Γ) (ℓ : GE.FullLoop Γ) :
    (momProj A t).vertexMom h ℓ = LC.collinearProj (t.vertexMom h ℓ) := by
  have hmem := (Finset.mem_filter.mp hh).2
  have hq0 : t.route.qCoeff h = 0 := by
    have h1 := hq (Γ.g.pair h) hmem.2
    rw [t.route.pair_q] at h1
    exact neg_eq_zero.mp h1
  have hin : ∀ j, t.route.loopCoeff h j ≠ 0 → j ∈ inflowLoops t.route A := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hj⟩
  have hidapp : (GE.MomSub.id Γ).apply ℓ = ℓ := by
    funext j
    simp [GE.MomSub.apply, GE.MomSub.id, GE.CompScale.apply, apply_ite GE.CompScale.plus,
      apply_ite GE.CompScale.minus, apply_ite GE.CompScale.perp, ite_mul, ite_smul,
      Finset.sum_ite_eq]
  have hzero : ∀ (f : Fin Γ.g.loops → ℝ),
      ∑ j, (t.route.loopCoeff h j : ℝ) * (if j ∈ inflowLoops t.route A then 0 else f j) = 0 := by
    intro f
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hc : t.route.loopCoeff h j = 0
    · simp [hc]
    · simp [hin j hc]
  have hzeroT : ∑ j, ((t.route.loopCoeff h j : ℝ) •
      (if j ∈ inflowLoops t.route A then (0 : EuclideanSpace ℝ (Fin 2)) else (ℓ j).perp)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hc : t.route.loopCoeff h j = 0
    · simp [hc]
    · simp [hin j hc]
  simp only [GE.Term.vertexMom, momProj, if_neg hmem.1, GE.MomSub.apply_comp, hid, hidapp]
  simp only [GE.lineMomentum, GE.lcAdd, GE.zlin, GE.lcZsmul, hq0, hardSub_apply,
    LC.collinearProj, apply_ite LC.plus, apply_ite LC.minus, apply_ite LC.perp, ite_self,
    Int.cast_zero, zero_mul, zero_smul, add_zero]
  rw [hzero, hzeroT]


/-- **[RG.11.7] The approximator projects every inflow exactly** (Q-I6): for a DIS cut graph with
`gPower = k ≤ 2`, a region `R` and a term on the routing [GE.7], for an `A(R)`–`H` attachment `h`
whose `H` vertex has the identity substitution, the momentum seen by that vertex factor after the
momentum projection is the collinear projection `(k⁺, 0, 0_T)` [F1.14] of the exact one.
The hypothesis `QAvoids (A R)` is discharged by [GE.7v] `routing_qAvoids` (#34, restored by #69).
The general form is [RG.11.7']. -/
theorem vertexMom_momProj_attach {k : ℕ} (hk : k ≤ 2) {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf k)
    (R : Region Γ) (t : GE.Term Γ) (hroute : t.route ∈ GE.routing Γ) {h : Fin Γ.g.nH}
    (hh : h ∈ hardAttach Γ R.A)
    (hid : t.vsub (Γ.g.vtx h) = GE.MomSub.id Γ) (ℓ : GE.FullLoop Γ) :
    (momProj R.A t).vertexMom h ℓ = LC.collinearProj (t.vertexMom h ℓ) :=
  vertexMom_momProj_attach_of_qAvoids R.A t (GE.routing_qAvoids hk hΓ t.route hroute R) hh hid ℓ

/-- **[RG.12.d1] Light-front momentum of a line** of a cut graph with routing `ρ`, at the loop
variables `(ℓ⁻, ℓ_T)` of the 4-d DIS integrands [GE.E15]: `(k⁻, k_T)` of the line ([GE.8]; these do
not depend on the plus components), with `k⁺` the on-shell value `k_T²/(2k⁻)`. `q` is set to `0`: the
lines used in [RG.12] lie in `A(R)`, which carries no `q` under the routing convention Q-I6. Old → new
(B99 (A), project lead 2026-12-22): `k⁻ = k_T²/(2k⁺)` on shell from `(ℓ⁺, ℓ_T)` → `k⁻` read off the
coordinates. -/
noncomputable def lineLF {Γ : CutGraph nf} (ρ : GE.MomentumRouting Γ) (h : Fin Γ.g.nH)
    (ℓ : LoopMomenta Γ) : LC :=
  let p := GE.lineMomentum ρ ⟨0, 0, 0⟩ h fun j => ⟨0, (ℓ j).1, (ℓ j).2⟩
  ⟨LF.onShellMinus p.minus p.perp, p.minus, p.perp⟩

/-- **[RG.12.d2] Lines measured by the region scale:** the half-edges at a vertex of `A(R)` whose
line does not end at the target blob (target legs are controlled by H3). -/
def scaleLines {Γ : CutGraph nf} (R : Region Γ) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h => Γ.g.vtx h ∈ R.A ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target

/-- **[RG.12] Region scale** `λ_R(ℓ)`, one per region (decision Q-RG17/D4 option 1,
2026-12-02; `NOTES/design-qd.md` appendix): the maximum of `√(|k⁻| P⁺ + k_T²)` over the
propagators of `Γ` with an end in `A(R)`, target legs excluded (H3 controls them), and `0` if
there are no such propagators. Since `A(R) ⊇ A(R')` for `R ≤ R'`, `λ_R ≥ λ_{R'}`; a maximal
region whose `A` is only the target has `λ = 0` (Collins's all-hard region).

**Body** (Agent I, 2026-12-03; `NOTES/design-lightfront.md` §5): line momenta from the routing
[GE.7] ([RG.12.d1]), with `k⁻` the line's minus component at the coordinates `(ℓ⁻, ℓ_T)` (old → new,
B99 (A), project lead 2026-12-22; old: the on-shell value `k_T²/(2k⁺)`, Q-I7); `0` if the graph has no routing.

**All-orders:** one radial scale per region; nested and overlapping regions need several (Q13/Q14,
#52). -/
noncomputable def regionScale (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ) :
    LoopMomenta Γ → ℝ :=
  fun ℓ => match GE.routing Γ with
  | some ρ => ((scaleLines R).sup fun h =>
      Real.toNNReal (Real.sqrt (|(lineLF ρ h ℓ).minus| * T.Pplus + ‖(lineLF ρ h ℓ).perp‖ ^ 2)) :
        NNReal)
  | none => 0

/-- **[RG.12.1]** Region scales are nonnegative. -/
theorem regionScale_nonneg (T : TargetSubgraph nf) (Γ : CutGraph nf) (R : Region Γ)
    (ℓ : LoopMomenta Γ) : 0 ≤ regionScale T Γ R ℓ := by
  unfold regionScale
  split <;> simp

/-- **[RG.12.2]** Monotonicity in the region: if `A(R') ⊆ A(R)` (i.e. `R ≤ R'`), then
`λ_{R'} ≤ λ_R`. -/
theorem regionScale_anti (T : TargetSubgraph nf) (Γ : CutGraph nf) {R R' : Region Γ}
    (h : R ≤ R') (ℓ : LoopMomenta Γ) : regionScale T Γ R' ℓ ≤ regionScale T Γ R ℓ := by
  unfold regionScale
  split
  · exact_mod_cast Finset.sup_mono (fun e he => by
      simp only [scaleLines, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨(Region.le_iff R R').mp h he.1, he.2⟩)
  · exact le_rfl

/-- **[RG.12a] Collinear scale** `λ*(ℓ)` of a graph (decision Q-RG17/D4 option 1, 2026-12-02):
the minimum of `λ_R(ℓ)` over the regions `R` that are not maximal, or `Q` if every region is
maximal or there is no region. -/
noncomputable def collinearScale (T : TargetSubgraph nf) (Γ : CutGraph nf) (Q : ℝ)
    (ℓ : LoopMomenta Γ) : ℝ :=
  open Classical in
  if h : (Finset.univ.filter fun R : Region Γ => ¬ IsMax R).Nonempty then
    (Finset.univ.filter fun R : Region Γ => ¬ IsMax R).inf' h fun R => regionScale T Γ R ℓ
  else Q

/-! ### Forward graphs and their cuts (decision of the project lead, 2026-12-04, B25)

H4 and H5 are stated per forward graph, i.e. per uncut graph `G`, on the sum over its cuts
(B21 (A), B25 option (i)). A cut graph is `⟨G, s⟩` with `s` the side assignment, so all cuts of
`G` have the same loop variables `Fin G.loops → LF.Momentum`; the graph-values code routes them
with one routing that does not depend on the cut (B25 (1)). -/

/-- **[RG.12b] Forward graphs** with `gPower = k`: the uncut graphs of the DIS cut graphs. -/
noncomputable def forwardGraphs (nf k : ℕ) : Finset (FGraph nf) :=
  open Classical in (disGraphs nf k).image CutGraph.g

/-- **[RG.12c] Cuts of a forward graph** `G`: the side assignments `s` with `⟨G, s⟩` a DIS cut
graph with `gPower = k`. -/
noncomputable def cutsOf (nf k : ℕ) (G : FGraph nf) : Finset (Fin G.nV → Bool) :=
  open Classical in Finset.univ.filter fun s => (⟨G, s⟩ : CutGraph nf) ∈ disGraphs nf k

/-- **[RG.12d] Loop variables of a forward graph**, shared by all its cuts
(`LoopMomenta ⟨G, s⟩` unfolds to this type). For the 4-d DIS integrands `(ℓ j).1` is `ℓⱼ⁻` (old:
`ℓⱼ⁺`; B99 (A), project lead 2026-12-22). -/
abbrev FwdLoop {nf : ℕ} (G : FGraph nf) : Type := Fin G.loops → LF.Momentum

/-- **[RG.12e] Measure on the loop variables of a forward graph:** the cut measure
`cutMeasure ⟨G, s⟩ = volume` ([G.31a]) of each of its cuts. -/
noncomputable def fwdMeasure {nf : ℕ} (G : FGraph nf) : MeasureTheory.Measure (FwdLoop G) :=
  MeasureTheory.volume

/-- **[RG.12f]** The cut measure of a cut of `G` is the measure of the forward graph. -/
theorem cutMeasure_mk {nf : ℕ} (G : FGraph nf) (s : Fin G.nV → Bool) :
    cutMeasure (⟨G, s⟩ : CutGraph nf) = fwdMeasure G := rfl

/-- **[RG.12g] Sum over the cuts** of a forward graph `G` of a function of the cut graph, at the
shared loop variables. -/
noncomputable def sumCuts {nf : ℕ} (k : ℕ) (G : FGraph nf)
    (f : (Γ : CutGraph nf) → LoopMomenta Γ → ℂ) : FwdLoop G → ℂ :=
  fun ℓ => ∑ s ∈ cutsOf nf k G, f ⟨G, s⟩ ℓ

/-- **[RG.12i] Regrouping by forward graph:** a sum over the DIS cut graphs with `gPower = k` is
the sum over the forward graphs of the sum over their cuts. -/
theorem sum_disGraphs_eq_sum_forwardGraphs {M : Type*} [AddCommMonoid M] (nf k : ℕ)
    (f : CutGraph nf → M) :
    ∑ Γ ∈ disGraphs nf k, f Γ = ∑ G ∈ forwardGraphs nf k, ∑ s ∈ cutsOf nf k G, f ⟨G, s⟩ := by
  classical
  rw [forwardGraphs, ← Finset.sum_fiberwise_of_maps_to (g := CutGraph.g)
    (t := (disGraphs nf k).image CutGraph.g) (fun Γ hΓ => Finset.mem_image_of_mem _ hΓ)]
  refine Finset.sum_congr (by congr!) fun G _ => ?_
  symm
  refine Finset.sum_bij (fun s _ => (⟨G, s⟩ : CutGraph nf)) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp [hs]
  · intro s _ t _ h
    cases h
    rfl
  · rintro ⟨g, side⟩ hΓ
    simp only [Finset.mem_filter] at hΓ
    obtain ⟨h1, rfl⟩ := hΓ
    exact ⟨side, by simpa [cutsOf] using h1, rfl⟩
  · intro s _
    rfl

/-- **[RG.12h] Collinear scale of a forward graph** `λ*_G(ℓ)` (B25 option (i)): the minimum of
`λ_R(ℓ)` over the regions `R` that are not maximal, over all cuts of `G`, or `Q` if there is
none. For a forward graph with one cut it is the collinear scale [RG.12a] of that cut. -/
noncomputable def fwdCollinearScale (T : TargetSubgraph nf) (k : ℕ) (G : FGraph nf) (Q : ℝ)
    (ℓ : FwdLoop G) : ℝ :=
  open Classical in
  let S : Finset ((s : Fin G.nV → Bool) × Region (⟨G, s⟩ : CutGraph nf)) :=
    (cutsOf nf k G).sigma fun s => Finset.univ.filter fun R => ¬ IsMax R
  if h : S.Nonempty then S.inf' h fun p => regionScale T ⟨G, p.1⟩ p.2 ℓ else Q

/-- **[RG.13.d1] Subtraction terms of a DIS cut graph as graph expressions:**
`C_R Γ = T_R(Γ − ∑_{R'<R} C_{R'} Γ)` applied to the expression [GE.19] of `Γ` ([P2.d1]
specialized to the region poset of `Γ`). -/
noncomputable def regionTermExpr (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    GE.GraphExpr Γ :=
  Subtraction.subtractionTerm (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr) R

/-- **[RG.15.d1] Remainder of a DIS cut graph as a graph expression:** `Γ − ∑_R C_R Γ`. -/
noncomputable def regionRemainderExpr (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    GE.GraphExpr Γ :=
  Subtraction.remainder (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr)

/-- **[RG.13] Subtraction terms of a DIS cut graph:** `C_R Γ = T_R(Γ − ∑_{R'<R} C_{R'} Γ)` applied
to the integrand of `Γ` ([P2.d1] specialized to the region poset of `Γ`). Body changed by the
decision of the project lead, 2026-12-03 (B18, S1): the subtraction is done on the graph
expression and the result evaluated with [GE.16]. -/
noncomputable def regionTerm (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    Integrand Γ :=
  GE.eval (regionTermExpr th ct T Γ i x Q μr R)

/-- **[RG.14]** What remains of `Γ` before `R` is subtracted: `Γ − ∑_{R'<R} C_{R'} Γ`. Body
changed by the decision of the project lead, 2026-12-03 (B18, S1): evaluated with [GE.16]. -/
noncomputable def regionBefore (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) (R : Region Γ) :
    Integrand Γ :=
  GE.eval (Subtraction.beforeRegion (fun R' => (approx T Γ R' x Q).toAddMonoidHom)
    (GE.disExpr th ct T Γ i x Q μr) R)

/-- **[RG.15] Remainder of a DIS cut graph:** `Γ − ∑_R C_R Γ`. Body changed by the decision of
the project lead, 2026-12-03 (B18, S1): evaluated with [GE.16]. -/
noncomputable def regionRemainder (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  GE.eval (regionRemainderExpr th ct T Γ i x Q μr)

/-- **[RG.15.1]** The remainder is the integrand minus the region terms:
`Γ − ∑_R C_R Γ` after evaluation ([I.3]). -/
theorem regionRemainder_eq (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainder th ct T Γ i x Q μr =
      disIntegrand th ct T Γ i x Q μr - ∑ R, regionTerm th ct T Γ i x Q μr R :=
  Subtraction.map_remainder_eq _ _ GE.eval.toAddMonoidHom

/-- **[RG.15a] Collinear-subtracted integrand** `Γ − ∑_{R not maximal} C_R Γ` (multi-scale H5,
decision Q-RG17/D4 option 1, 2026-12-02). -/
noncomputable def collinearSubtracted (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  open Classical in
  disIntegrand th ct T Γ i x Q μr -
    ∑ R ∈ Finset.univ.filter (fun R : Region Γ => ¬ IsMax R), regionTerm th ct T Γ i x Q μr R

/-- **[RG.15b] Maximal-region terms** `∑_{R maximal} C_R Γ` (multi-scale H5, decision
Q-RG17/D4 option 1, 2026-12-02). -/
noncomputable def maximalTerms (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    Integrand Γ :=
  open Classical in
  ∑ R ∈ Finset.univ.filter (fun R : Region Γ => IsMax R), regionTerm th ct T Γ i x Q μr R

/-- **[RG.15c]** The remainder is the collinear-subtracted integrand minus the maximal-region
terms. -/
theorem regionRemainder_eq_sub (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    regionRemainder th ct T Γ i x Q μr =
      collinearSubtracted th ct T Γ i x Q μr - maximalTerms th ct T Γ i x Q μr := by
  classical
  rw [regionRemainder_eq, collinearSubtracted, maximalTerms,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun R : Region Γ => IsMax R)]
  abel

end DISFact
