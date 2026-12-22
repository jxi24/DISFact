import DISFact.Assembly.UVCatEarsCtRegroup
import DISFact.Assembly.UVCatEarsRelabelFG

/-!
# [R.15a.3.E.h2p14g]–[R.15a.3.E.h2p14j] `hpre` for the four `catEarsCtQuark…Cut` skeletons at `f ≠ g`

The slot facts of [R.15a.3.E.h2p13] (`preIntegrandD_unrelabel_of_slots`) decided on the four
counterterm cat's ears skeletons with the quark counterterm on a cut leg, for two different flavours
`f ≠ g`. The only slot fact that needs `f ≠ g` is `hkey` (distinct side/species keys of the target
legs): at `f = g` two target legs tie (B67, "STOP — `htgt`"; identical-fermion sign, lead decision
pending). [R.15a.3.E.h2s12e] reduces the `RelabelPre` inputs of [R.15a.3.E.h2s12d] to the diagonal.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2p14g] `hpre` for `catEarsCtQuarkLeftCut` at `f ≠ g`**: the pre-integrand [GE.E26] of a
relabelled base term equals that of the pulled-back routing ([R.15a.3.E.h2p13] with the slot facts
decided on the skeleton; `f ≠ g` separates the target-leg keys). -/
theorem preIntegrandD_catEarsCtQuarkLeftCut_unrelabel (f g : Fin nf) (hfg : f ≠ g)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftCut f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftCut f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftCut f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeftCut f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  refine preIntegrandD_unrelabel_of_slots (σV := σV) (σH := σH) (vT := 0) k hk R L η d
    ?ht ?hu ?hop ?heik ?hg ?hl ?hm ?hacyc ?hfix ?hsym ?hlen ?hkey
  case ht => intro v; fin_cases v <;> simp
  case hu =>
    intro v hv f'
    fin_cases v <;> simp at hv <;> cases f' <;>
      simp [hList, List.finRange_succ, List.filter] <;> split <;> simp
  case hop => intro v; fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  case heik => intro v; fin_cases v <;> simp
  case hg => intro h; fin_cases h <;> simp
  case hl => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hm =>
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    refine Option.isSome_iff_exists.mp ?_
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  case hacyc =>
    intro h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  case hfix => intro h; fin_cases h <;> simp
  case hsym =>
    intro σ h
    unfold pairColorFactor; fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  case hlen => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hkey =>
    have hf := f.isLt
    have hg := g.isLt
    have hfg' : (f : ℕ) ≠ g := fun h => hfg (Fin.ext h)
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14g] `RelabelPre` for `catEarsCtQuarkLeftCut` at `f ≠ g`** (the `hpre` input of
[R.15a.3.E.h2s12d] off the diagonal). -/
theorem relabelPre_catEarsCtQuarkLeftCut {th : QCDTheory} (f g : Fin th.nf) (hfg : f ≠ g) :
    RelabelPre (catEarsCtQuarkLeftCut f g) :=
  fun σV σH k hk R η ε L =>
    preIntegrandD_catEarsCtQuarkLeftCut_unrelabel f g hfg σV σH k hk R L η (4 - 2 * ε)

/-- **[R.15a.3.E.h2p14h] `hpre` for `catEarsCtQuarkLeft'Cut` at `f ≠ g`**: the pre-integrand [GE.E26] of a
relabelled base term equals that of the pulled-back routing ([R.15a.3.E.h2p13] with the slot facts
decided on the skeleton; `f ≠ g` separates the target-leg keys). -/
theorem preIntegrandD_catEarsCtQuarkLeft'Cut_unrelabel (f g : Fin nf) (hfg : f ≠ g)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'Cut f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'Cut f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'Cut f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeft'Cut f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  refine preIntegrandD_unrelabel_of_slots (σV := σV) (σH := σH) (vT := 0) k hk R L η d
    ?ht ?hu ?hop ?heik ?hg ?hl ?hm ?hacyc ?hfix ?hsym ?hlen ?hkey
  case ht => intro v; fin_cases v <;> simp
  case hu =>
    intro v hv f'
    fin_cases v <;> simp at hv <;> cases f' <;>
      simp [hList, List.finRange_succ, List.filter] <;> split <;> simp
  case hop => intro v; fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  case heik => intro v; fin_cases v <;> simp
  case hg => intro h; fin_cases h <;> simp
  case hl => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hm =>
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    refine Option.isSome_iff_exists.mp ?_
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  case hacyc =>
    intro h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  case hfix => intro h; fin_cases h <;> simp
  case hsym =>
    intro σ h
    unfold pairColorFactor; fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  case hlen => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hkey =>
    have hf := f.isLt
    have hg := g.isLt
    have hfg' : (f : ℕ) ≠ g := fun h => hfg (Fin.ext h)
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14h] `RelabelPre` for `catEarsCtQuarkLeft'Cut` at `f ≠ g`** (the `hpre` input of
[R.15a.3.E.h2s12d] off the diagonal). -/
theorem relabelPre_catEarsCtQuarkLeft'Cut {th : QCDTheory} (f g : Fin th.nf) (hfg : f ≠ g) :
    RelabelPre (catEarsCtQuarkLeft'Cut f g) :=
  fun σV σH k hk R η ε L =>
    preIntegrandD_catEarsCtQuarkLeft'Cut_unrelabel f g hfg σV σH k hk R L η (4 - 2 * ε)

/-- **[R.15a.3.E.h2p14i] `hpre` for `catEarsCtQuarkRightCut` at `f ≠ g`**: the pre-integrand [GE.E26] of a
relabelled base term equals that of the pulled-back routing ([R.15a.3.E.h2p13] with the slot facts
decided on the skeleton; `f ≠ g` separates the target-leg keys). -/
theorem preIntegrandD_catEarsCtQuarkRightCut_unrelabel (f g : Fin nf) (hfg : f ≠ g)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightCut f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightCut f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightCut f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRightCut f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  refine preIntegrandD_unrelabel_of_slots (σV := σV) (σH := σH) (vT := 0) k hk R L η d
    ?ht ?hu ?hop ?heik ?hg ?hl ?hm ?hacyc ?hfix ?hsym ?hlen ?hkey
  case ht => intro v; fin_cases v <;> simp
  case hu =>
    intro v hv f'
    fin_cases v <;> simp at hv <;> cases f' <;>
      simp [hList, List.finRange_succ, List.filter] <;> split <;> simp
  case hop => intro v; fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  case heik => intro v; fin_cases v <;> simp
  case hg => intro h; fin_cases h <;> simp
  case hl => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hm =>
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    refine Option.isSome_iff_exists.mp ?_
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  case hacyc =>
    intro h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  case hfix => intro h; fin_cases h <;> simp
  case hsym =>
    intro σ h
    unfold pairColorFactor; fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  case hlen => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hkey =>
    have hf := f.isLt
    have hg := g.isLt
    have hfg' : (f : ℕ) ≠ g := fun h => hfg (Fin.ext h)
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14i] `RelabelPre` for `catEarsCtQuarkRightCut` at `f ≠ g`** (the `hpre` input of
[R.15a.3.E.h2s12d] off the diagonal). -/
theorem relabelPre_catEarsCtQuarkRightCut {th : QCDTheory} (f g : Fin th.nf) (hfg : f ≠ g) :
    RelabelPre (catEarsCtQuarkRightCut f g) :=
  fun σV σH k hk R η ε L =>
    preIntegrandD_catEarsCtQuarkRightCut_unrelabel f g hfg σV σH k hk R L η (4 - 2 * ε)

/-- **[R.15a.3.E.h2p14j] `hpre` for `catEarsCtQuarkRight'Cut` at `f ≠ g`**: the pre-integrand [GE.E26] of a
relabelled base term equals that of the pulled-back routing ([R.15a.3.E.h2p13] with the slot facts
decided on the skeleton; `f ≠ g` separates the target-leg keys). -/
theorem preIntegrandD_catEarsCtQuarkRight'Cut_unrelabel (f g : Fin nf) (hfg : f ≠ g)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'Cut f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'Cut f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'Cut f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRight'Cut f g)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η d := by
  refine preIntegrandD_unrelabel_of_slots (σV := σV) (σH := σH) (vT := 0) k hk R L η d
    ?ht ?hu ?hop ?heik ?hg ?hl ?hm ?hacyc ?hfix ?hsym ?hlen ?hkey
  case ht => intro v; fin_cases v <;> simp
  case hu =>
    intro v hv f'
    fin_cases v <;> simp at hv <;> cases f' <;>
      simp [hList, List.finRange_succ, List.filter] <;> split <;> simp
  case hop => intro v; fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
  case heik => intro v; fin_cases v <;> simp
  case hg => intro h; fin_cases h <;> simp
  case hl => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hm =>
    have e1 : ∀ f' : Fin nf, (FieldKind.antiquark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e2 : ∀ f' : Fin nf, (FieldKind.quark f' == (FieldKind.gluon : FieldKind nf)) = false :=
      fun _ => rfl
    have e3 : ∀ f' n, (VertexKind.ctQuark f' n == (VertexKind.target : VertexKind nf)) = false :=
      fun _ _ => rfl
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    refine Option.isSome_iff_exists.mp ?_
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e3, e4]
  case hacyc =>
    intro h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  case hfix => intro h; fin_cases h <;> simp
  case hsym =>
    intro σ h
    unfold pairColorFactor; fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
  case hlen => simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]
  case hkey =>
    have hf := f.isLt
    have hg := g.isLt
    have hfg' : (f : ℕ) ≠ g := fun h => hfg (Fin.ext h)
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14j] `RelabelPre` for `catEarsCtQuarkRight'Cut` at `f ≠ g`** (the `hpre` input of
[R.15a.3.E.h2s12d] off the diagonal). -/
theorem relabelPre_catEarsCtQuarkRight'Cut {th : QCDTheory} (f g : Fin th.nf) (hfg : f ≠ g) :
    RelabelPre (catEarsCtQuarkRight'Cut f g) :=
  fun σV σH k hk R η ε L =>
    preIntegrandD_catEarsCtQuarkRight'Cut_unrelabel f g hfg σV σH k hk R L η (4 - 2 * ε)

/-- **[R.15a.3.E.h2s12e] Regrouping of the counterterm cat's ears with diagonal `RelabelPre` only**
([R.15a.3.E.h2s12d] with [R.15a.3.E.h2p14g]–[R.15a.3.E.h2p14j]): the four `catEarsCtQuark…Cut`
families need the pre-integrand transport only at `f = g` (identical-fermion sign, lead). -/
theorem sum_evalD_catEarsCt_eq_sum_labellings_diag {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hLc : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkLeftCut f f))
    (hL'c : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkLeft'Cut f f))
    (hRc : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkRightCut f f))
    (hR'c : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkRight'Cut f f)) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        evalD D (disExpr th ct T Γ i x Q μ) ε =
      ∑ p : Fin th.nf × Fin th.nf × Fin 10, (labellings (catEarsCtRep p.1 p.2.1 p.2.2)).card •
        evalD D (disExpr th ct T (catEarsCtRep p.1 p.2.1 p.2.2) i x Q μ) ε := by
  refine sum_evalD_catEarsCt_eq_sum_labellings D ct T i x Q μ ε ?_ ?_ ?_ ?_ <;> intro f g <;>
    by_cases hfg : f = g
  all_goals first
    | (subst hfg; first | exact hLc f | exact hL'c f | exact hRc f | exact hR'c f)
    | exact relabelPre_catEarsCtQuarkLeftCut f g hfg
    | exact relabelPre_catEarsCtQuarkLeft'Cut f g hfg
    | exact relabelPre_catEarsCtQuarkRightCut f g hfg
    | exact relabelPre_catEarsCtQuarkRight'Cut f g hfg

end DISFact.CtGraphs
