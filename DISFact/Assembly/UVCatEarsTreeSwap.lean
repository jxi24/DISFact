import DISFact.Assembly.UVCatEarsTreeBridge
import DISFact.Assembly.UVCatEarsCutRelabel

/-!
# [R.15a.3.E.h2x14] Relabel invariance of the two-flavour tree cuts (S9 T5, B67)

The cut `![t, f, t]` of `(catEarsFG f g).g` is the cut `![t, t, f]` of `(catEarsFG g f).g` relabelled
([R.15a.3.E.h2x1]). With the `d = 4` form of the cut integrand ([R.15a.3.E.h2x7]), the relabel
transport of [GE.E29] without cut lines ([R.15a.3.E.h2o17], `hpre` from [R.15a.3.E.h2p13]) and the
routing independence of the integral of the `η → 0⁺` limit (unimodular change of loop variables,
[R.15a.3.E.h2q7]), the two cut integrals agree.
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2x14a] Routing independence of the integral of the `η → 0⁺` limit of [GE.E29]
without cut lines** (two loops, combination data as in [R.15a.3.E.h2q8b]): the loop map matching
the light-front momenta of the lines `cl` is unimodular, and the limits agree pointwise along it. -/
theorem integral_limUnder_termEvalDAt_eq_noCut_of_comb_two {Γ : CutGraph nf} (k : Kin nf)
    (R R' : MomentumRouting Γ) (hc : cutReps (Γ := Γ) = []) (hL : Γ.g.loops = 2)
    (cl : Fin 2 → Fin Γ.g.nH) (hT : ∀ i, Γ.g.kind (Γ.g.vtx (cl i)) = .target)
    (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i : Fin 2, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i : Fin 2, a h i * ρ.qCoeff (cl i) + b h)
    (hF : ∀ (η : ℝ) (L L' : FullLoop Γ), (∀ h, lineMomentum R k.q h L = lineMomentum R' k.q h L') →
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * 0) =
        preIntegrandD (Term.base k R') ⟨0, L', 0, true⟩ η (4 - 2 * 0)) :
    ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) (fun η => termEvalDAt (Term.base k R) false 0 0 ℓ η 0) =
      ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) (fun η => termEvalDAt (Term.base k R') false 0 0 ℓ η 0) := by
  have e : ∀ f : Fin 2 → ℤ, ∑ i : Fin Γ.g.loops, f (Fin.cast hL i) = ∑ i, f i := fun f =>
    Fintype.sum_equiv (finCongr hL) _ _ fun i => rfl
  let cl' : Fin Γ.g.loops → Fin Γ.g.nH := fun i => cl (Fin.cast hL i)
  let a' : Fin Γ.g.nH → Fin Γ.g.loops → ℤ := fun h i => a h (Fin.cast hL i)
  have hco' : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, a' h i * ρ.loopCoeff (cl' i) j) ∧
      ρ.qCoeff h = ∑ i, a' h i * ρ.qCoeff (cl' i) + b h := fun ρ h =>
    ⟨fun j => ((hco ρ h).1 j).trans (e fun i => a h i * ρ.loopCoeff (cl i) j).symm,
      ((hco ρ h).2).trans (congrArg (· + b h) (e fun i => a h i * ρ.qCoeff (cl i)).symm)⟩
  have hC := abs_det_eq_one_of_comb R cl' a' fun h => (hco' R h).1
  have hC' := abs_det_eq_one_of_comb R' cl' a' fun h => (hco' R' h).1
  have hv := virtFree_base_eq_false_of_tgt k R cl' (fun i => hT _) hC
  have hv' := virtFree_base_eq_false_of_tgt k R' cl' (fun i => hT _) hC'
  refine integral_eq_of_lfMom_eq_unimodular R R' k.q cl' cl' hC hC' _ _ fun ℓ ℓ' h => ?_
  refine congrArg (limUnder _) (funext fun η => ?_)
  rw [termEvalDAt_base_of_noCut k R hc hv ℓ η 0, termEvalDAt_base_of_noCut k R' hc hv' ℓ' η 0,
    integral_preIntegrandD_freeAll_eq_of_comb k R R' cl' a' b hco' η _ (hF η) ℓ ℓ' h]

/-- **[R.15a.3.E.h2x14b]** The two-flavour cat's ears has no cut lines [GE.E14f] (every line ends
on the target). -/
theorem cutReps_catEarsFG (f g : Fin nf) : cutReps (Γ := catEarsFG f g) = [] := by
  simp [GE.cutReps, GE.Canon.isCut, List.filter_eq_nil_iff, Fin.forall_fin_succ]

/-- **[R.15a.3.E.h2x14c] Combination data of `catEarsFG`** (as [R.15a.3.E.h2q9a], lines `0`, `2`,
one per ear): every half-edge is `±` the momentum of line `0` or `2` plus a fixed multiple of `q`,
for every routing. -/
theorem comb_catEarsFG (f g : Fin nf) (ρ : MomentumRouting (catEarsFG f g)) (h : Fin 8) :
    (∀ j, ρ.loopCoeff h j = ∑ i, catEarsCombA8 h i *
      ρ.loopCoeff ((![0, 2] : Fin 2 → Fin 8) i) j) ∧
    ρ.qCoeff h = ∑ i, catEarsCombA8 h i *
      ρ.qCoeff ((![0, 2] : Fin 2 → Fin 8) i) + catEarsCombB8 h := by
  refine ⟨fun j => ?_, ?_⟩
  · have p0 := congrFun (ρ.pair_loop 0) j
    have p1 := congrFun (ρ.pair_loop 1) j
    have p2 := congrFun (ρ.pair_loop 2) j
    have p3 := congrFun (ρ.pair_loop 3) j
    have p4 := congrFun (ρ.pair_loop 4) j
    have p5 := congrFun (ρ.pair_loop 5) j
    have p6 := congrFun (ρ.pair_loop 6) j
    have p7 := congrFun (ρ.pair_loop 7) j
    have c1 := congrFun (ρ.cons_loop 1) j
    have c2 := congrFun (ρ.cons_loop 2) j
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        catEarsCombA8, catEarsCombB8] at p0 p1 p2 p3 p4 p5 p6 p7 c1 c2 ⊢ <;>
      omega
  · have p0 := ρ.pair_q 0
    have p1 := ρ.pair_q 1
    have p2 := ρ.pair_q 2
    have p3 := ρ.pair_q 3
    have p4 := ρ.pair_q 4
    have p5 := ρ.pair_q 5
    have p6 := ρ.pair_q 6
    have p7 := ρ.pair_q 7
    have c1 := ρ.cons_q 1
    have c2 := ρ.cons_q 2
    fin_cases h <;>
      simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ,
        qSource, catEarsCombA8, catEarsCombB8] at p0 p1 p2 p3 p4 p5 p6 p7 c1 c2 ⊢ <;>
      omega

/-- **[R.15a.3.E.h2x14d] `hpre` for `catEarsFG`**: the pre-integrand [GE.E26] of a relabelled base
term equals that of the pulled-back routing ([R.15a.3.E.h2p13] with the slot facts decided on the
graph; `f = g` is allowed, the target keys differ by side). -/
theorem preIntegrandD_catEarsFG_unrelabel (f g : Fin nf)
    (σV : Equiv.Perm (Fin (catEarsFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsFG f g).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting ((catEarsFG f g).relabel σV σH))
    (L : FullLoop (catEarsFG f g)) (η : ℝ) (d : ℂ) :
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
    have e4 : ∀ f', (VertexKind.current f' == (VertexKind.target : VertexKind nf)) = false :=
      fun _ => rfl
    refine Option.isSome_iff_exists.mp ?_
    simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
      findField, innerGluonReps, gluonReps, List.finRange_succ, List.filter, hk, e1, e2, e4]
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

/-- **[R.15a.3.E.h2x14] Relabel invariance of the second tree cut (S9 T5):** the integral of the
cut integrand [G.35] of the cut `![t, f, t]` of `(catEarsFG f g).g` equals that of the cut
`![t, t, f]` of `(catEarsFG g f).g` ([R.15a.3.E.h2x1], [R.15a.3.E.h2x7], [R.15a.3.E.h2o17] with
[R.15a.3.E.h2x14d], [R.15a.3.E.h2x14a]). -/
theorem integral_disIntegrand_catEarsFG_cut_swap (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn) (x Q μr : ℝ) :
    ∫ ℓ, disIntegrand th ct T ⟨(catEarsFG f g).g, ![true, false, true]⟩ i x Q μr ℓ
        ∂fwdMeasure (catEarsFG f g).g =
      ∫ ℓ, disIntegrand th ct T (catEarsFGCut1 g f) i x Q μr ℓ ∂fwdMeasure (catEarsFG g f).g := by
  let k := disKin th ct T i x Q μr
  have hk : k.pdf = none := rfl
  have hD := catEarsFG_mem_disGraphs g f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hq : ∑ v, qSource (catEarsFG g f) v = 0 := by simp [qSource, Fin.sum_univ_succ]
  obtain ⟨R1, hR1⟩ := exists_routing_of_canonical (catEarsFG g f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ _) hq)
  obtain ⟨R, hR⟩ := exists_routing_relabel hD.1.wf (Nat.zero_lt_succ _) hq rfl
    catEarsSwapV catEarsSwapH
  obtain ⟨R2, hR2⟩ : ∃ R2, routing (⟨(catEarsFG f g).g, ![true, false, true]⟩ : CutGraph th.nf) =
      some R2 := by
    rw [catEarsFG_cut_swap]; exact ⟨R, hR⟩
  have hL : (catEarsFG g f).g.loops = 2 := by simp [FGraph.loops]
  have hcl : ∀ i, (catEarsFG g f).g.kind ((catEarsFG g f).g.vtx
      ((![0, 2] : Fin 2 → Fin 8) i)) = .target := fun i => by fin_cases i <;> rfl
  -- the relabelled cut: pointwise transport to the pulled-back routing, then routing independence
  have key : ∀ (Γ : CutGraph th.nf), Γ = (catEarsFG g f).relabel catEarsSwapV catEarsSwapH →
      ∀ R' : MomentumRouting Γ,
      ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) (fun η => termEvalDAt (Term.base k R') false 0 0 ℓ η 0)
          ∂cutMeasure Γ =
        ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) (fun η => termEvalDAt (Term.base k R1) false 0 0 ℓ η 0)
          ∂fwdMeasure (catEarsFG g f).g := by
    rintro Γ rfl R'
    have e : ∀ φ : Fin 2 → ℤ, ∑ i : Fin (catEarsFG g f).g.loops, φ (Fin.cast hL i) = ∑ i, φ i :=
      fun φ => Fintype.sum_equiv (finCongr hL) _ _ fun i => rfl
    have hC : |(Matrix.of fun i j =>
        (R'.unrelabel.loopCoeff ((![0, 2] : Fin 2 → Fin 8) (Fin.cast hL i)) j : ℝ)).det| = 1 :=
      abs_det_eq_one_of_comb R'.unrelabel (fun i => (![0, 2] : Fin 2 → Fin 8) (Fin.cast hL i))
        (fun h i => catEarsCombA8 h (Fin.cast hL i)) fun h j =>
          ((comb_catEarsFG g f R'.unrelabel h).1 j).trans
            (e fun i => catEarsCombA8 h i * R'.unrelabel.loopCoeff
              ((![0, 2] : Fin 2 → Fin 8) i) j).symm
    have hrT : ∀ i, ((catEarsFG g f).relabel catEarsSwapV catEarsSwapH).g.kind
        (((catEarsFG g f).relabel catEarsSwapV catEarsSwapH).g.vtx
          (catEarsSwapH ((![0, 2] : Fin 2 → Fin 8) i))) = .target :=
      fun i => by erw [relabel_vtx, relabel_kind]; exact hcl i
    have hpt : ∀ ℓ η, termEvalDAt (Term.base k R') false 0 0 ℓ η 0 =
        termEvalDAt (Term.base k R'.unrelabel) false 0 0 ℓ η 0 := fun ℓ η =>
      termEvalDAt_unrelabel_noCut k R' (cutReps_catEarsFG g f)
        (virtFree_base_eq_false_of_tgt k R'
          (fun i => catEarsSwapH ((![0, 2] : Fin 2 → Fin 8) (Fin.cast hL i))) (fun i => hrT _) hC)
        (virtFree_base_eq_false_of_tgt k R'.unrelabel
          (fun i => (![0, 2] : Fin 2 → Fin 8) (Fin.cast hL i)) (fun i => hcl _) hC)
        ℓ η 0 (fun L => preIntegrandD_catEarsFG_unrelabel g f _ _ k hk R' L η _)
    simp_rw [hpt]
    exact integral_limUnder_termEvalDAt_eq_noCut_of_comb_two k R'.unrelabel R1
      (cutReps_catEarsFG g f) hL (![0, 2] : Fin 2 → Fin 8) hcl catEarsCombA8 catEarsCombB8
      (comb_catEarsFG g f)
      fun η L L' hL' => preIntegrandD_base_route k _ R1 L L' 0 true η _ hL'
        (fun v => by fin_cases v <;> simp)
  have hl : ∀ ℓ, disIntegrand th ct T ⟨(catEarsFG f g).g, ![true, false, true]⟩ i x Q μr ℓ =
      limUnder (𝓝[>] (0 : ℝ)) (fun η => termEvalDAt (Term.base k R2) false 0 0 ℓ η 0) :=
    disIntegrand_catEarsFG_eq th ct T f g _ (Or.inr rfl) i x Q μr R2 hR2
  have hr : ∀ ℓ, disIntegrand th ct T (catEarsFGCut1 g f) i x Q μr ℓ =
      limUnder (𝓝[>] (0 : ℝ)) (fun η => termEvalDAt (Term.base k R1) false 0 0 ℓ η 0) :=
    disIntegrand_catEarsFG_eq th ct T g f _ (Or.inl rfl) i x Q μr R1 hR1
  simp_rw [hl, hr]
  exact key _ (catEarsFG_cut_swap f g) R2

end DISFact.CtGraphs
