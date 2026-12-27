import DISFact.Assembly.UVCatEarsRelabelPre
import DISFact.Assembly.UVCancelCatEars

/-!
# [R.15a.3.E.h2p14] `hpre` for the six two-flavour counterterm cat's ears skeletons

The slot facts of [R.15a.3.E.h2p13] (`preIntegrandD_unrelabel_of_slots`) decided on each of the six
skeletons `catEarsCt…FG` (B67, "Per-FG inputs"): unique target `0`, no gluon, unique species
slots off the target, no PDF operator or eikonal vertex, acyclic quark walks, four quark-like
target legs with distinct side/species keys, open chains [GE.E24n]. The identical-flavour case
`f = g` is covered: the target keys differ by side, and the slot facts off the target do not
compare `f` with `g`.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2p14a] `hpre` for `catEarsCtCurrentLeftFG`**:
the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p13] with the slot facts decided on the skeleton). -/
theorem preIntegrandD_catEarsCtCurrentLeftFG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtCurrentLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtCurrentLeftFG f g)) (η : ℝ) (d : ℂ) :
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
    have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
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
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14b] `hpre` for `catEarsCtCurrentRightFG`**:
the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p13] with the slot facts decided on the skeleton). -/
theorem preIntegrandD_catEarsCtCurrentRightFG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtCurrentRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtCurrentRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtCurrentRightFG f g)) (η : ℝ) (d : ℂ) :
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
    have e3 : ∀ f' n, (VertexKind.ctCurrent f' n == (VertexKind.target : VertexKind nf)) = false :=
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
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14c] `hpre` for `catEarsCtQuarkLeftFG`**:
the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p13] with the slot facts decided on the skeleton). -/
theorem preIntegrandD_catEarsCtQuarkLeftFG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeftFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeftFG f g)) (η : ℝ) (d : ℂ) :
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
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14d] `hpre` for `catEarsCtQuarkLeft'FG`**:
the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p13] with the slot facts decided on the skeleton). -/
theorem preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkLeft'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkLeft'FG f g)) (η : ℝ) (d : ℂ) :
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
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14e] `hpre` for `catEarsCtQuarkRightFG`**:
the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p13] with the slot facts decided on the skeleton). -/
theorem preIntegrandD_catEarsCtQuarkRightFG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRightFG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRightFG f g)) (η : ℝ) (d : ℂ) :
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
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

/-- **[R.15a.3.E.h2p14f] `hpre` for `catEarsCtQuarkRight'FG`**:
the pre-integrand [GE.E26] of a relabelled base term equals that of the pulled-back routing
([R.15a.3.E.h2p13] with the slot facts decided on the skeleton). -/
theorem preIntegrandD_catEarsCtQuarkRight'FG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsCtQuarkRight'FG f g).relabel σV σH))
    (L : FullLoop (catEarsCtQuarkRight'FG f g)) (η : ℝ) (d : ℂ) :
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
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter,
        targetLegOrderKey] at ha hb hab ⊢ <;>
      first | omega | (ring_nf at hab; omega)

end DISFact.CtGraphs
