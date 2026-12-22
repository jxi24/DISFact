import DISFact.Assembly.UVCatEarsFurry
import DISFact.Graphs.LowOrderBubble
import DISFact.Graphs.RelabelValue

/-!
# [R.15a.3.E.h2m13] Closed quark loops are outside stage A: the N2 pre-integrands vanish

The N2 families `catEarsTriangleLeftFG f g`, `catEarsTriangleRightFG f g` carry a closed quark
triangle (vertices `{1, 3, 4}` resp. `{2, 3, 4}`) that no quark line joins to the target. The open
chains [GE.E24], [GE.E24n] start at the target and walk along quark lines, so they never reach the
triangle; hence both are `none`, and the `d`-dimensional pre-integrand [GE.E26] of a base term
(no pair projection, no PDF) is `0` (the scope statement of [GE.E20]: closed fermion loops give
`0`). This holds on every labelling (relabelling invariance of the quark-line closure).

* [h2m13a] `QuarkClosed Γ L`: quark lines ending in `L` start in `L`;
* [h2m13b–d] a fermion walk that starts outside such an `L` stays outside;
* [h2m13e–g] hence `openChain`, `openChains` are `none` if some non-target vertex is in `L` and no
  target vertex is, and `preIntegrandD` of a base term is `0`;
* [h2m13h–k] the closure is relabelling invariant; the N2 skeletons satisfy it;
* [h2m13l] `uvSubValueD` vanishes when its UV input does (abstract in `uvBarInput`).
-/

namespace DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2m13a] Quark-closed vertex set**: every quark line whose head (the vertex of the
partner of the outgoing quark half-edge) is in `L` has its tail in `L`. -/
def QuarkClosed (Γ : CutGraph nf) (L : Fin Γ.g.nV → Prop) : Prop :=
  ∀ (h : Fin Γ.g.nH) (f : Fin nf), Γ.g.field h = .quark f →
    L (Γ.g.vtx (Γ.g.pair h)) → L (Γ.g.vtx h)

/-- **[R.15a.3.E.h2m13b]** A step of the fermion walk [GE.E12] leaves from an outgoing quark
half-edge and lands at the head of its line. -/
theorem nextQuark_vtx_spec {Γ : CutGraph nf} {h h' : Fin Γ.g.nH}
    (hn : nextQuark (Γ := Γ) h = some h') :
    ∃ f, Γ.g.field h = .quark f ∧ Γ.g.vtx h' = Γ.g.vtx (Γ.g.pair h) := by
  unfold nextQuark at hn
  dsimp only at hn
  split_ifs at hn
  split at hn
  next f hf => exact ⟨f, hf, (findField_spec' _ _ _ hn).1⟩
  next => cases hn

/-- **[R.15a.3.E.h2m13c]** A fermion walk [GE.E12a] that starts outside a quark-closed set stays
outside it. -/
theorem not_mem_of_mem_walkQuark {Γ : CutGraph nf} {L : Fin Γ.g.nV → Prop}
    (hC : QuarkClosed Γ L) :
    ∀ (n : ℕ) (h : Fin Γ.g.nH), ¬ L (Γ.g.vtx h) →
      ∀ h' ∈ walkQuark (Γ := Γ) n h, ¬ L (Γ.g.vtx h')
  | 0, _, _, _, hm => by simp [walkQuark] at hm
  | n + 1, h, hh, h', hm => by
    cases hq : nextQuark (Γ := Γ) h with
    | none => simp [walkQuark, hq] at hm
    | some h'' =>
      simp only [walkQuark, hq] at hm
      obtain ⟨f, hf, hv⟩ := nextQuark_vtx_spec hq
      have h1 : ¬ L (Γ.g.vtx h'') := by
        rw [hv]; exact fun hL => hh (hC h f hf hL)
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h1
      · exact not_mem_of_mem_walkQuark hC n h'' h1 h' hm

/-- **[R.15a.3.E.h2m13d]** A half-edge listed at a vertex [GE.E6] sits at that vertex. -/
theorem vtx_of_mem_hList {Γ : CutGraph nf} {v : Fin Γ.g.nV} {h : Fin Γ.g.nH}
    (hm : h ∈ hList Γ v) : Γ.g.vtx h = v := by
  simpa [hList] using hm

/-- **[R.15a.3.E.h2m13e] No open chain past a closed quark loop**: if a quark-closed set `L`
contains a non-target vertex and no target vertex, the open chain [GE.E24] is `none`. -/
theorem openChain_eq_none_of_quarkClosed {Γ : CutGraph nf} (t : Term Γ)
    {L : Fin Γ.g.nV → Prop} (hC : QuarkClosed Γ L)
    (htgt : ∀ w, Γ.g.kind w = .target → ¬ L w) {v : Fin Γ.g.nV} (hv : L v)
    (hk : Γ.g.kind v ≠ .target) : openChain t = none := by
  unfold openChain
  split
  · rfl
  next vT hvT =>
    split
    · rfl
    next h0 hh0 =>
      have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
      have h0v : Γ.g.vtx h0 = vT := vtx_of_mem_hList (List.mem_of_find?_eq_some hh0)
      have hoff : ∀ h ∈ walkQuark (Γ := Γ) Γ.g.nH h0, Γ.g.vtx h ≠ v := fun h hm he =>
        not_mem_of_mem_walkQuark hC _ h0 (h0v ▸ htgt _ hvT') h hm (he ▸ hv)
      dsimp only
      rw [ite_eq_right_iff]
      intro hcond
      exfalso
      simp only [Bool.and_eq_true] at hcond
      have := List.all_eq_true.1 hcond.2 v (List.mem_finRange v)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.tail_cons,
        List.any_eq_true] at this
      rcases this with h | ⟨⟨h, hm, he⟩, -⟩
      · exact hk h
      · exact hoff h hm (by simpa using he)

/-- **[R.15a.3.E.h2m13f] No open chains past a closed quark loop**: under the hypotheses of
[R.15a.3.E.h2m13e] the open chains [GE.E24n] are `none`. -/
theorem openChains_eq_none_of_quarkClosed {Γ : CutGraph nf} (t : Term Γ)
    {L : Fin Γ.g.nV → Prop} (hC : QuarkClosed Γ L)
    (htgt : ∀ w, Γ.g.kind w = .target → ¬ L w) {v : Fin Γ.g.nV} (hv : L v)
    (hk : Γ.g.kind v ≠ .target) : openChains t = none := by
  unfold openChains
  split
  · rfl
  next vT hvT =>
    have hvT' : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
    dsimp only
    rw [ite_eq_right_iff]
    intro hcond
    exfalso
    simp only [Bool.and_eq_true] at hcond
    have := List.all_eq_true.1 hcond.2 v (List.mem_finRange v)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.any_eq_true,
      List.mem_map, List.mem_filter] at this
    rcases this with h | ⟨⟨hs, ⟨h0, ⟨hm0, -⟩, rfl⟩, hrest⟩, -⟩
    · exact hk h
    · obtain ⟨h, hm, he⟩ := hrest
      simp only [List.tail_cons] at hm
      have h0v : Γ.g.vtx h0 = vT := vtx_of_mem_hList hm0
      exact not_mem_of_mem_walkQuark hC _ h0 (h0v ▸ htgt _ hvT') h hm
        ((by simpa using he : Γ.g.vtx h = v) ▸ hv)

/-- **[R.15a.3.E.h2m13g] The pre-integrand of a base term vanishes past a closed quark loop**:
under the hypotheses of [R.15a.3.E.h2m13e], for a non-PDF base term the pre-integrand [GE.E26]
is `0` at every hard split, `η` and `d`. -/
theorem preIntegrandD_base_eq_zero_of_quarkClosed {Γ : CutGraph nf} (k : Kin nf)
    (R : MomentumRouting Γ) (hpdf : k.pdf = none)
    {L : Fin Γ.g.nV → Prop} (hC : QuarkClosed Γ L)
    (htgt : ∀ w, Γ.g.kind w = .target → ¬ L w) {v : Fin Γ.g.nV} (hv : L v)
    (hk : Γ.g.kind v ≠ .target) (hg : Γ.g.kind v ≠ .ggg) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d = 0 := by
  have h1 := openChain_eq_none_of_quarkClosed (Term.base k R) hC htgt hv hk
  have h2 := openChains_eq_none_of_quarkClosed (Term.base k R) hC htgt hv hk
  have hpc : pairChain (Term.base k R) = none := by simp [pairChain, Term.base]
  have hp : (Term.base k R).kin.pdf.isSome = false := by simp [Term.base, hpdf]
  unfold preIntegrandD
  rw [ite_eq_right_of_eq_false _ _ (by simp [hp]), h1]
  unfold preIntegrandMCD
  rw [h2]
  unfold preIntegrandPPD
  rw [hpc]
  simp only [preIntegrandGD, openChainG_eq_none_of_avoid (Term.base k R) L hC htgt v hv hk hg]

/-- **[R.15a.3.E.h2m13h] Quark closure is relabelling invariant** ([GE.E33y]). -/
theorem QuarkClosed.relabel {Γ : CutGraph nf} {L : Fin Γ.g.nV → Prop} (hC : QuarkClosed Γ L)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    QuarkClosed (Γ.relabel σV σH) (fun v => L (σV.symm v)) := by
  intro h f hf hL
  obtain ⟨h, rfl⟩ := σH.surjective h
  rw [relabel_field] at hf
  rw [relabel_pair, relabel_vtx, Equiv.symm_apply_apply] at hL
  rw [relabel_vtx, Equiv.symm_apply_apply]
  exact hC h f hf hL

open Classical in
/-- **[R.15a.3.E.h2m13i] The pre-integrand vanishes on every labelling** of a graph `Γ₀` with a
quark-closed set containing a non-target vertex and no target vertex. -/
theorem preIntegrandD_base_eq_zero_of_mem_labellings {Γ₀ Γ : CutGraph nf}
    (hΓ : Γ ∈ CtGraphs.labellings Γ₀) {L : Fin Γ₀.g.nV → Prop} (hC : QuarkClosed Γ₀ L)
    (htgt : ∀ w, Γ₀.g.kind w = .target → ¬ L w) {v : Fin Γ₀.g.nV} (hv : L v)
    (hk : Γ₀.g.kind v ≠ .target) (hg : Γ₀.g.kind v ≠ .ggg) (k : Kin nf) (R : MomentumRouting Γ) (hpdf : k.pdf = none)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d = 0 := by
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.1 hΓ
  refine preIntegrandD_base_eq_zero_of_quarkClosed k R hpdf (hC.relabel σV σH) ?_
    (v := σV v) (by simpa using hv) (by rw [relabel_kind]; exact hk)
    (by rw [relabel_kind]; exact hg) H η d
  intro w hw
  obtain ⟨w, rfl⟩ := σV.surjective w
  rw [relabel_kind] at hw
  simpa using htgt w hw

end DISFact.GE

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2m13j]** The quark triangle `{1, 3, 4}` of `catEarsTriangleLeftFG f g` is
quark-closed. -/
theorem quarkClosed_catEarsTriangleLeftFG (f g : Fin nf) :
    GE.QuarkClosed (catEarsTriangleLeftFG f g) (fun v => v.val = 1 ∨ v.val = 3 ∨ v.val = 4) := by
  intro h f' hf hL
  fin_cases h <;> simp_all

/-- **[R.15a.3.E.h2m13o]** No target vertex of `catEarsTriangleLeftFG f g` is on its quark
triangle, and vertex `1` is on it and is not the target. -/
theorem triangleLeft_target (f g : Fin nf) :
    (∀ w : Fin (catEarsTriangleLeftFG f g).g.nV,
      (catEarsTriangleLeftFG f g).g.kind w = .target → ¬ (w.val = 1 ∨ w.val = 3 ∨ w.val = 4)) ∧
    ∃ v : Fin (catEarsTriangleLeftFG f g).g.nV,
      (v.val = 1 ∨ v.val = 3 ∨ v.val = 4) ∧ (catEarsTriangleLeftFG f g).g.kind v ≠ .target ∧
        (catEarsTriangleLeftFG f g).g.kind v ≠ .ggg := by
  refine ⟨fun w hw => ?_, ⟨⟨1, by change 1 < 5; omega⟩, by simp, by simp, by simp⟩⟩
  fin_cases w <;> simp_all

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.E.h2m13m] The N2 pre-integrands vanish** (left triangle): on every
labelling of `catEarsTriangleLeftFG f g`, the pre-integrand [GE.E26] of a non-PDF base term is
`0`. -/
theorem preIntegrandD_base_catEarsTriangleLeftFG {f g : Fin nf} {Γ : CutGraph nf}
    (hΓ : Γ ∈ labellings (catEarsTriangleLeftFG f g)) (k : GE.Kin nf)
    (R : GE.MomentumRouting Γ) (hpdf : k.pdf = none) (H : GE.HardSplit Γ) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD (GE.Term.base k R) H η d = 0 := by
  have hC := quarkClosed_catEarsTriangleLeftFG f g
  obtain ⟨ht, hex⟩ := triangleLeft_target f g
  generalize catEarsTriangleLeftFG f g = S at hΓ hC ht hex
  obtain ⟨v, hv, hk, hg⟩ := hex
  exact GE.preIntegrandD_base_eq_zero_of_mem_labellings hΓ hC ht hv hk hg k R hpdf H η d

/-- **[R.15a.3.E.h2m13k]** The quark triangle `{2, 3, 4}` of `catEarsTriangleRightFG f g` is
quark-closed. -/
theorem quarkClosed_catEarsTriangleRightFG (f g : Fin nf) :
    GE.QuarkClosed (catEarsTriangleRightFG f g) (fun v => v.val = 2 ∨ v.val = 3 ∨ v.val = 4) := by
  intro h f' hf hL
  fin_cases h <;> simp_all

/-- **[R.15a.3.E.h2m13p]** No target vertex of `catEarsTriangleRightFG f g` is on its quark
triangle, and vertex `2` is on it and is not the target. -/
theorem triangleRight_target (f g : Fin nf) :
    (∀ w : Fin (catEarsTriangleRightFG f g).g.nV,
      (catEarsTriangleRightFG f g).g.kind w = .target → ¬ (w.val = 2 ∨ w.val = 3 ∨ w.val = 4)) ∧
    ∃ v : Fin (catEarsTriangleRightFG f g).g.nV,
      (v.val = 2 ∨ v.val = 3 ∨ v.val = 4) ∧ (catEarsTriangleRightFG f g).g.kind v ≠ .target ∧
        (catEarsTriangleRightFG f g).g.kind v ≠ .ggg := by
  refine ⟨fun w hw => ?_, ⟨⟨2, by change 2 < 5; omega⟩, by simp, by simp, by simp⟩⟩
  fin_cases w <;> simp_all

set_option linter.constructorNameAsVariable false in
/-- **[R.15a.3.E.h2m13n] The N2 pre-integrands vanish** (right triangle): on every
labelling of `catEarsTriangleRightFG f g`, the pre-integrand [GE.E26] of a non-PDF base term is
`0`. -/
theorem preIntegrandD_base_catEarsTriangleRightFG {f g : Fin nf} {Γ : CutGraph nf}
    (hΓ : Γ ∈ labellings (catEarsTriangleRightFG f g)) (k : GE.Kin nf)
    (R : GE.MomentumRouting Γ) (hpdf : k.pdf = none) (H : GE.HardSplit Γ) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD (GE.Term.base k R) H η d = 0 := by
  have hC := quarkClosed_catEarsTriangleRightFG f g
  obtain ⟨ht, hex⟩ := triangleRight_target f g
  generalize catEarsTriangleRightFG f g = S at hΓ hC ht hex
  obtain ⟨v, hv, hk, hg⟩ := hex
  exact GE.preIntegrandD_base_eq_zero_of_mem_labellings hΓ hC ht hv hk hg k R hpdf H η d

namespace FurryUV

open Filter Topology

variable {th : QCDTheory}

/-- **[R.15a.3.E.h2m13l] A vanishing UV input has vanishing dim-reg UV value** [R.15a.d1a]
(abstract in `uvBarInput`: it enters only through `h0`). -/
theorem uvSubValueD_eq_zero_of {Γ : CutGraph th.nf} (t : GE.Term Γ) (u : Fin Γ.g.loops) (ε : ℂ)
    (h0 : ∀ ℓ ε' s, GE.uvBarInput t u ℓ ε' s = 0) : uvSubValueD radialDimReg t u ε = 0 := by
  have h0' : ∀ ℓ, GE.uvBarInput t u ℓ = fun _ _ => 0 := fun ℓ => funext₂ (h0 ℓ)
  have hL : uvLead (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  have hlim : UVLimits (fun (_ : ℂ) (_ : ℝ) => (0 : ℂ)) := fun _ =>
    ⟨⟨0, tendsto_const_nhds⟩, 0, by simp only [hL, sub_zero, mul_zero]; exact tendsto_const_nhds⟩
  have hS : ∀ μ ε' s, uvSubtraction (fun (_ : ℂ) (_ : ℝ) => (0 : ℂ)) μ ε' s = 0 := by
    intro μ ε' s
    have := uvSubtraction_neg hlim μ ε' s
    simp only [neg_zero] at this
    linear_combination this / 2
  have hI : ∀ s, radialDimReg.integral s 0
      (fun (_ : EuclideanSpace ℝ (Fin 0)) (_ : ℝ) => (0 : ℂ)) = 0 := by
    intro s
    have := DR.radialDimReg_integral_neg s 0
      (fun (_ : EuclideanSpace ℝ (Fin 0)) (_ : ℝ) => (0 : ℂ))
    have hz : -(fun (_ : EuclideanSpace ℝ (Fin 0)) (_ : ℝ) => (0 : ℂ)) = fun _ _ => 0 := by
      funext x y; simp
    rw [hz] at this
    linear_combination this / 2
  unfold uvSubValueD
  simp only [h0', hS, hI, MeasureTheory.integral_zero, mul_zero]

end FurryUV

end DISFact.CtGraphs
