import DISFact.Graphs.QuarkReturns
import DISFact.Assembly.AssemblyBornExplicit
import DISFact.Assembly.CtHandbagRelabelApproxEval

/-!
# Born handbag values under relabelling

Transport of the target-region projection through the permutations of the Born graphs.
-/

namespace DISFact

open GE CtGraphs MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[P4.h7.h64]** The open chain of a labelled Born handbag is the half-edge image of
the chain in the canonical graph with the pulled-back routing. -/
private theorem openChain_born_relabel (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = handbag f ∨ Γ = antiHandbagB f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH)) :
    ∃ hs, openChain (Term.base k R.unrelabel) = some hs ∧
      openChain (Term.base k R) = some (hs.map σH) := by
  have hn : 0 < Γ.g.nV := by rcases hΓ with rfl | rfl <;> simp
  let vT : Fin Γ.g.nV := ⟨0, hn⟩
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = vT := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl <;>
      intro v <;> fin_cases v <;> simp (config := {decide := true})
  have ha : ∃ a, ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ => true | _ => false) = [a] := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hu : ∀ v f', ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1 := by
    rcases hΓ with rfl | rfl <;> intro v f' <;> fin_cases v <;> by_cases hf : f = f' <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, hf]
  have ho : ∃ hs, openChain (Term.base k R.unrelabel) = some hs := by
    rcases hΓ with rfl | rfl <;>
      simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
        findField, List.finRange_succ, List.find?, List.filter, FieldKind.dual, hk]
  obtain ⟨a, ha⟩ := ha
  obtain ⟨hs, ho⟩ := ho
  exact ⟨hs, ho, openChain_unrelabel k R ht ha hu ho⟩

/-- **[P4.h7.h65]** No walk in a Born handbag returns to its initial half-edge,
so the closed-loop count vanishes in every labelling. -/
private theorem closedFermionLoops_born_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = handbag f ∨ Γ = antiHandbagB f)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = 0 ∧ closedFermionLoops (Γ := Γ) = 0 := by
  have hacyclic : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h := by
    rcases hΓ with rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true})
        [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  have hslots : ∀ v f', ((hList Γ v).filter fun h => Γ.g.field h = .quark f').length ≤ 1 := by
    rcases hΓ with rfl | rfl <;> intro v f' <;> fin_cases v <;> by_cases hf : f = f' <;>
      simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, hf]
  have hacyclic' : ∀ h : Fin (Γ.relabel σV σH).g.nH, h ∉ walkQuark (Γ.relabel σV σH).g.nH h := by
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [walkQuark_unrelabel (hslots)]
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hacyclic a (σH.injective he ▸ hb)
  have hz : closedFermionLoops (Γ := Γ) = 0 := by
    rcases hΓ with rfl | rfl
    · exact closedFermionLoops_eq_zero_of_oneWay (a := false) hacyclic rfl
    · exact closedFermionLoops_eq_zero_of_oneWay (a := true) hacyclic rfl
  exact ⟨(closedFermionLoops_relabel_of_acyclic σV σH hacyclic' hacyclic).trans hz, hz⟩

/-- **[P4.h7.h66]** Both Born handbags preserve the colour factor under vertex and
half-edge relabelling, with the assignment transported by the half-edge permutation. -/
private theorem colorFactorD_born_relabel (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = handbag f ∨ Γ = antiHandbagB f)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (hkin : t'.kin = t.kin) (σ : Assign Γ) :
    colorFactorD t' (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t σ := by
  have hfix : ∀ h, Γ.g.pair h ≠ h := by
    rcases hΓ with rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true})
  have hpair : ∀ h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h := by
    rcases hΓ with rfl | rfl <;> intro h <;> unfold pairColorFactor <;> fin_cases h <;>
      simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  have hslot (v : Fin Γ.g.nV) : isPdfOp (Γ := Γ) v = false ∧ Γ.g.kind v ≠ .eikonalG ∧
      ∀ f', ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1 := by
    have hn : ((hList Γ v).map Γ.g.field).Nodup := by
      rcases hΓ with rfl | rfl <;> fin_cases v <;>
        simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
    refine ⟨?_, ?_, fun b => ?_⟩
    · rcases hΓ with rfl | rfl <;> fin_cases v <;> simp [isPdfOp]
    · rcases hΓ with rfl | rfl <;> fin_cases v <;> simp
    · have h := List.nodup_iff_count_le_one.mp hn b
      rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
      exact (congrArg List.length (List.filter_congr fun a _ => by
        by_cases hab : Γ.g.field a = b <;> simp [hab])).le.trans h
  refine (colorFactorD_eq_prod t' _).trans (Eq.trans ?_ (colorFactorD_eq_prod t σ).symm)
  rw [prod_pairColorFactor_unrelabel σ hfix hpair]
  congr 1
  refine (Fintype.prod_equiv σV _ _ fun v => ?_).symm
  obtain ⟨hop, heik, hu⟩ := hslot v
  exact (vertexColorFactor_unrelabel t t' hkin σ v hop heik hu).symm

/-- **[P4.h7.h67] Pre-integrand of a projected Born handbag**: the pre-integrand [GE.E26] of
the approximated base term [R.15a.3.p2i.r1.h23] of a labelling of a Born handbag at the
mapped region equals that of the approximated base term of the handbag with the pulled-back
routing, at the same hard split. -/
theorem preIntegrandD_approx_bornHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = handbag f ∨ Γ = antiHandbagB f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))) H η d =
      preIntegrandD (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R.unrelabel))))) ⟨H.dir, H.loops, H.lsq, H.extra⟩
        η d := by
  have hn : 0 < Γ.g.nV := by
    rcases hΓ with rfl | rfl <;> simp
  let vT : Fin Γ.g.nV := ⟨0, hn⟩
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = vT := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl <;>
      intro v <;> fin_cases v <;> simp (config := {decide := true})
  have hT : ∃ a c, (hList Γ vT).Perm [a, c] ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair c)) = false := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl <;>
      exact ⟨_, _, .refl _, by simp (config := {decide := true}),
        by simp (config := {decide := true})⟩
  obtain ⟨a, c, hpe, ha, hc⟩ := hT
  have hg : ∀ h, Γ.g.field h ≠ .gluon := by
    rcases hΓ with rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual]
  obtain ⟨hs, h2, h1⟩ := openChain_born_relabel f hΓ (σV := σV) k hk R
  obtain ⟨hz1, hz2⟩ := closedFermionLoops_born_relabel f hΓ σV σH
  set t₀ : Term Γ := addPair (.quark hl hr) (kGluonsExcept A ∅
    (onShellHard (momProj A (Term.base k R.unrelabel)))) with ht₀
  set tR : Term (Γ.relabel σV σH) := addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
    (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
      (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
        (Term.base k R)))) with htR
  have hkin : tR.kin = t₀.kin := rfl
  have hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L :=
    fun h L => propMom_approx_relabel k R A hl hr h L
  have hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel k R A h L
  have hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L :=
    fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R A hl hr h L
  have hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel { k with leadingPower := k.leadingPower || true } R A h L
  have hins : ∀ h, tR.ins (σH h) = t₀.ins h := fun _ => rfl
  have hpR : tR.pairProj = [.quark (σH hl) (σH hr)] := rfl
  have hp₀ : t₀.pairProj = [.quark hl hr] := rfl
  have hcol : ∀ σ : Assign Γ,
      colorFactorD tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀ σ :=
    fun σ => colorFactorD_born_relabel f hΓ σV σH t₀ tR hkin σ
  have htf : ∀ (σ : Assign Γ) (L : FullLoop Γ),
      targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV vT) =
        targetFactor t₀ σ L vT :=
    fun σ L => targetFactor_unrelabel_two_of t₀ tR hkin hv rfl rfl σ L vT hpe ha hc
  have hc := pairChain_approx_relabel k R A hl hr hs h1 h2
  rw [preIntegrandD_of_pairProj tR hk (by simp [hpR]),
    preIntegrandD_of_pairProj t₀ hk (by simp [hp₀])]
  cases hc₀ : pairChain t₀ with
  | none =>
    have hcR : pairChain tR = none := by erw [hc, hc₀]; rfl
    unfold preIntegrandPPD
    rw [hcR, hc₀]
    simp only [preIntegrandGD, openChainG_eq_none_of_pairProj tR (by simp [hpR]),
      openChainG_eq_none_of_pairProj t₀ (by simp [hp₀])]
  | some hs' =>
    have hcR : pairChain tR = some (hs'.map σH) := by erw [hc, hc₀]; rfl
    exact preIntegrandPPD_unrelabel_of t₀ tR hkin rfl hpF hvF hp hv hins (fun _ => rfl)
      (fun _ => rfl) hg hpR hp₀ (hz1.trans hz2.symm)
      hcol ht htf hc₀ hcR H η d


/-- **[P4.h7.h68]** At fixed light-front loop variables, a labelled projected Born
handbag has the value of the canonical projection with the pulled-back routing. -/
theorem termEvalDAt_approx_bornHandbag_relabel (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = handbag f ∨ Γ = antiHandbagB f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0)
    (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff (σH c) j0 = 1 ∨ R.loopCoeff (σH c) j0 = -1)
    (heik : eikCoord R j0 = false)
    (hp₀ : (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R.unrelabel))))).hardPlus = some j0)
    (hα : plusCoeff (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R.unrelabel))))) j0 c ≠ 0)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))) false 0 0 ℓ η ε =
      termEvalDAt (addPair (.quark hl hr) (kGluonsExcept A ∅
        (onShellHard (momProj A (Term.base k R.unrelabel))))) false 0 0 ℓ η ε :=
  termEvalDAt_unrelabel_oneCut_hardPlus _ _ R rfl rfl rfl rfl c j0 hj hc ha heik
    ((hardPlus_approx_relabel k R A hl hr).trans hp₀) hp₀ hα
    (fun h L => propMom_approx_relabel k R A hl hr h L) ℓ η ε
    (fun L => preIntegrandD_approx_bornHandbag_relabel f hΓ k hk R A hl hr ⟨0, L, 0, true⟩ η _)

/-- **[P4.h7.h69]** At zero hard direction the projected quark Born pre-integrand depends
on the routing through the target-leg momentum and the projected cut momentum. -/
private theorem preIntegrandD_bornHandbag_routing (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R R' : MomentumRouting (handbag f)) (L L' : FullLoop (handbag f)) (η : ℝ) (d : ℂ)
    (hm : lineMomentum R k.q 0 L = lineMomentum R' k.q 0 L')
    (hv : lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) =
      lineMomentum R' (factorKin k).q 2 (fun j => ⟨(L' j).plus, 0, 0⟩)) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))) ⟨0, L', 0, true⟩ η d := by
  let t (ρ : MomentumRouting (handbag f)) :=
    addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k ρ))))
  have hbase (ρ : MomentumRouting (handbag f)) (h : Fin (handbag f).g.nH)
      (J : FullLoop (handbag f)) :
      (Term.base k ρ).vertexMom h J = lineMomentum ρ k.q h J := by
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  let ab := photonSplit d (factorKin k).projectorP (factorKin k).q k.Q k.i
  let hardTrace (v : LC) := Matrix.trace
    (((-ab.1) • ((k.charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • ((k.charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))
  let label : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))
  have hval (ρ : MomentumRouting (handbag f)) (J : FullLoop (handbag f)) :
      preIntegrandD (t ρ) ⟨0, J, 0, true⟩ η d =
        label * (hardTrace (lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(J j).plus, 0, 0⟩)) *
          k.T.treeQuarkDensity f (lineMomentum ρ k.q 0 J)) := by
    obtain ⟨h0, h1⟩ := vertexMom_target_bornHandbag f k ρ J
    obtain ⟨hloop, hq, -, -⟩ := coeff_bornHandbag f ρ
    have htgt : lcNeg ((t ρ).vertexMom 1 J) = (t ρ).vertexMom 0 J := by
      dsimp only [t]
      rw [h0, h1, hbase, hbase, lineMomentum_of_neg ρ k.q 1 0 hloop hq J]
      simp [lcNeg]
    let ρa : MomentumRouting (antiHandbagB f) := { ρ with }
    let u := addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k ρa))))
    have hpre := (bornHandbag_preIntegrandD f k hk ρ ρa
      ⟨0, J, 0, true⟩ ⟨0, J, 0, true⟩ η d).1
    have hdens := (bornHandbag_preIntegrandPPT_density f (t ρ) u rfl rfl (fun _ => rfl)
      (fun _ => rfl) rfl rfl rfl rfl
      ⟨0, J, 0, true⟩ ⟨0, J, 0, true⟩ rfl rfl η d htgt htgt).1
    refine hpre.trans (hdens.trans ?_)
    have hcut : (t ρ).factorTerm.propMom 2 J =
        lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(J j).plus, 0, 0⟩) :=
      propMom_two_target_bornHandbag f (factorKin k) ρ J
    change label * (hardTrace ((t ρ).factorTerm.propMom 2 J) *
      k.T.treeQuarkDensity f ((t ρ).vertexMom 0 J)) = _
    rw [hcut, show (t ρ).vertexMom 0 J = lineMomentum ρ k.q 0 J from h0.trans (hbase ρ 0 J)]
  change preIntegrandD (t R) _ η d = preIntegrandD (t R') _ η d
  rw [hval, hval, hm, hv]

/-- **[P4.h7.h70]** At zero hard direction the projected antiquark Born pre-integrand depends
on the routing through the target-leg momentum and the projected cut momentum. -/
private theorem preIntegrandD_bornAntiHandbag_routing (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R R' : MomentumRouting (antiHandbagB f)) (L L' : FullLoop (antiHandbagB f)) (η : ℝ) (d : ℂ)
    (hm : lineMomentum R k.q 0 L = lineMomentum R' k.q 0 L')
    (hv : lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) =
      lineMomentum R' (factorKin k).q 2 (fun j => ⟨(L' j).plus, 0, 0⟩)) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) ⟨0, L, 0, true⟩ η d =
      preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))) ⟨0, L', 0, true⟩ η d := by
  let t (ρ : MomentumRouting (antiHandbagB f)) :=
    addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k ρ))))
  have hbase (ρ : MomentumRouting (antiHandbagB f)) (h : Fin (antiHandbagB f).g.nH)
      (J : FullLoop (antiHandbagB f)) :
      (Term.base k ρ).vertexMom h J = lineMomentum ρ k.q h J := by
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  let ab := photonSplit d (factorKin k).projectorP (factorKin k).q k.Q k.i
  let hardTrace (v : LC) := Matrix.trace
    (((-ab.1) • ((k.charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • ((k.charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))
  let label : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))
  have hval (ρ : MomentumRouting (antiHandbagB f)) (J : FullLoop (antiHandbagB f)) :
      preIntegrandD (t ρ) ⟨0, J, 0, true⟩ η d =
        label * (hardTrace (lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(J j).plus, 0, 0⟩)) *
          k.T.treeAntiquarkDensity f (lineMomentum ρ k.q 0 J)) := by
    obtain ⟨h0, h1⟩ := vertexMom_target_bornAntiHandbag f k ρ J
    obtain ⟨hloop, hq, -, -⟩ := coeff_bornAntiHandbag f ρ
    have htgt : lcNeg ((t ρ).vertexMom 1 J) = (t ρ).vertexMom 0 J := by
      dsimp only [t]
      rw [h0, h1, hbase, hbase, lineMomentum_of_neg ρ k.q 1 0 hloop hq J]
      simp [lcNeg]
    let ρq : MomentumRouting (handbag f) := { ρ with }
    let u : Term (handbag f) := addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k ρq))))
    have hpre := (bornHandbag_preIntegrandD f k hk ρq ρ
      ⟨0, J, 0, true⟩ ⟨0, J, 0, true⟩ η d).2
    have hdens := (bornHandbag_preIntegrandPPT_density f u (t ρ) rfl rfl (fun _ => rfl)
      (fun _ => rfl) rfl rfl rfl rfl
      ⟨0, J, 0, true⟩ ⟨0, J, 0, true⟩ rfl rfl η d htgt htgt).2
    refine hpre.trans (hdens.trans ?_)
    have hcut : (t ρ).factorTerm.propMom 2 J =
        lineMomentum ρ (factorKin k).q 2 (fun j => ⟨(J j).plus, 0, 0⟩) :=
      propMom_two_target_bornAntiHandbag f (factorKin k) ρ J
    change label * (hardTrace ((t ρ).factorTerm.propMom 2 J) *
      k.T.treeAntiquarkDensity f ((t ρ).vertexMom 0 J)) = _
    rw [hcut, show (t ρ).vertexMom 0 J = lineMomentum ρ k.q 0 J from h0.trans (hbase ρ 0 J)]
  change preIntegrandD (t R) _ η d = preIntegrandD (t R') _ η d
  rw [hval, hval, hm, hv]

/-- **[P4.h7.h71]** Integrating the projected quark Born value removes the sign choice of
the one-loop routing when the routings carry the same photon coefficient on the cut. -/
theorem integral_termEvalDAt_target_bornHandbag_routing (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R R' : MomentumRouting (handbag f)) (hq : R.qCoeff 2 = R'.qCoeff 2) (η : ℝ) (ε : ℂ) :
    (∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε) =
      ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ η ε := by
  let j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops]) j j0
  have ha (ρ : MomentumRouting (handbag f)) (j : Fin (handbag f).g.loops) :
      ρ.loopCoeff 2 j = 1 ∨ ρ.loopCoeff 2 j = -1 := by
    have h := loopCoeff_eq_pm_one ρ j 0 (loopCoeff_pm_bornHandbag f ρ j)
    rwa [(coeff_bornHandbag f ρ).2.2.1] at h
  refine integral_termEvalDAt_approx_eq k {0} 0 1 2 j0 hj (cutReps_bornHandbag f)
    ha (eikCoord_bornHandbag f) (hardPlus_target_bornHandbag f k)
    (plusCoeff_target_bornHandbag f k) (propMom_two_target_bornHandbag f k)
    {0} (fun _ => 1) (fun _ => -1) ?_ ?_ R R' hq η ε
  · intro ρ h hh
    rw [Finset.mem_singleton] at hh
    subst h
    simpa using And.intro ((coeff_bornHandbag f ρ).2.2.1 j0) ((coeff_bornHandbag f ρ).2.2.2)
  · intro ρ ρ' J J' η' d hleg _ hcut _
    exact preIntegrandD_bornHandbag_routing f k hk ρ ρ' J J' η' d
      (hleg 0 (Finset.mem_singleton_self 0)) hcut

/-- **[P4.h7.h72]** Integrating the projected antiquark Born value removes the sign choice of
the one-loop routing when the routings carry the same photon coefficient on the cut. -/
theorem integral_termEvalDAt_target_bornAntiHandbag_routing (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R R' : MomentumRouting (antiHandbagB f)) (hq : R.qCoeff 2 = R'.qCoeff 2) (η : ℝ) (ε : ℂ) :
    (∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε) =
      ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ η ε := by
  let j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops]) j j0
  have ha (ρ : MomentumRouting (antiHandbagB f)) (j : Fin (antiHandbagB f).g.loops) :
      ρ.loopCoeff 2 j = 1 ∨ ρ.loopCoeff 2 j = -1 := by
    have h := loopCoeff_eq_pm_one ρ j 0 (loopCoeff_pm_bornAntiHandbag f ρ j)
    rwa [(coeff_bornAntiHandbag f ρ).2.2.1] at h
  refine integral_termEvalDAt_approx_eq k {0} 0 1 2 j0 hj (cutReps_bornAntiHandbag f)
    ha (eikCoord_bornAntiHandbag f) (hardPlus_target_bornAntiHandbag f k)
    (plusCoeff_target_bornAntiHandbag f k) (propMom_two_target_bornAntiHandbag f k)
    {0} (fun _ => 1) (fun _ => -1) ?_ ?_ R R' hq η ε
  · intro ρ h hh
    rw [Finset.mem_singleton] at hh
    subst h
    simpa using And.intro ((coeff_bornAntiHandbag f ρ).2.2.1 j0) ((coeff_bornAntiHandbag f ρ).2.2.2)
  · intro ρ ρ' J J' η' d hleg _ hcut _
    exact preIntegrandD_bornAntiHandbag_routing f k hk ρ ρ' J J' η' d
      (hleg 0 (Finset.mem_singleton_self 0)) hcut

/-- **[P4.h7.h74]** The dimensionally regulated target projection has the same value on
every labelling of the Born quark handbag. -/
theorem evalD_target_bornHandbag_relabel (D : DimReg) {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (handbag f).g.nV)) (σH : Equiv.Perm (Fin (handbag f).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
      (approxTerm (Γ := (handbag f).relabel σV σH) (({0} : Finset _).map σV.toEmbedding))
      (disExpr th ct T ((handbag f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (handbag f) i x Q μ)) ε := by
  let Γ := handbag f
  have hD : Γ.IsDIS := handbag_isDIS f
  have hL : Γ.g.loops = 1 := by simp [Γ, FGraph.loops]
  let j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  have ha (R : MomentumRouting Γ) (j : Fin Γ.g.loops) :
      R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := by
    have h := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornHandbag f R j)
    rwa [(coeff_bornHandbag f R).2.2.1] at h
  have hOn (k : Kin th.nf) (R : MomentumRouting Γ) :
      onShellInsertion (Term.base k R) = false := by
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
    obtain ⟨h, H⟩ := H
    fin_cases h <;> simp [Γ, Canon.isCut, FieldKind.dual] at H
  have hAl : quarkAttach Γ {0} true = {0} := by
    ext h
    fin_cases h <;>
      simp only [Γ, quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  have hAr : quarkAttach Γ {0} false = {1} := by
    ext h
    fin_cases h <;>
      simp only [Γ, quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  refine evalD_approx_relabel_of_tree D ct T 0 hL
    (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornHandbag f R j)) rfl
    (by simp [Γ, Fin.lt_def]) hD.wf (by simp [Γ]) (by simp [Γ, qSource, Fin.sum_univ_succ])
    rfl hOn {0} 0 1 hAl hAr hD.toIsDISBase (by simp [Γ, FGraph.gPower, VertexKind.gPower, Fin.sum_univ_three])
    (handbag_isRegion f) ?_ σV σH ?_ i x Q μ ε
  · intro k hk R R' hq hq' η ε'
    have h := (coeff_bornHandbag f R).2.2.2
    have h' := (coeff_bornHandbag f R').2.2.2
    exact integral_termEvalDAt_target_bornHandbag_routing f k hk R R' (by omega) η ε'
  · intro k hk R ℓ η ε'
    have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R.unrelabel))))) j0 2 ≠ 0 := by
      rw [plusCoeff_target_bornHandbag]
      rcases ha R.unrelabel j0 with h | h <;> simp [h]
    exact termEvalDAt_approx_bornHandbag_relabel f (Or.inl rfl) k hk R {0} 0 1 2 j0 hj
      (cutReps_bornHandbag f) (ha R.unrelabel j0)
      ((eikCoord_unrelabel R j0).trans (eikCoord_bornHandbag f R.unrelabel j0))
      (hardPlus_target_bornHandbag f k R.unrelabel j0) hα ℓ η ε'

/-- **[P4.h7.h75]** The dimensionally regulated target projection has the same value on
every labelling of the Born antiquark handbag. -/
theorem evalD_target_bornAntiHandbag_relabel (D : DimReg) {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (antiHandbagB f).g.nV)) (σH : Equiv.Perm (Fin (antiHandbagB f).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
      (approxTerm (Γ := (antiHandbagB f).relabel σV σH) (({0} : Finset _).map σV.toEmbedding))
      (disExpr th ct T ((antiHandbagB f).relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (antiHandbagB f) i x Q μ)) ε := by
  let Γ := antiHandbagB f
  have hD : Γ.IsDIS := by
    have h := BornCheck.antiHandbag_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  have hL : Γ.g.loops = 1 := by simp [Γ, FGraph.loops]
  let j0 : Fin Γ.g.loops := ⟨0, by omega⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one hL j j0
  have ha (R : MomentumRouting Γ) (j : Fin Γ.g.loops) :
      R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := by
    have h := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
    rwa [(coeff_bornAntiHandbag f R).2.2.1] at h
  have hOn (k : Kin th.nf) (R : MomentumRouting Γ) :
      onShellInsertion (Term.base k R) = false := by
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
    obtain ⟨h, H⟩ := H
    fin_cases h <;> simp [Γ, Canon.isCut, FieldKind.dual] at H
  have hAl : quarkAttach Γ {0} true = {0} := by
    ext h
    fin_cases h <;>
      simp only [Γ, quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  have hAr : quarkAttach Γ {0} false = {1} := by
    ext h
    fin_cases h <;>
      simp only [Γ, quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  refine evalD_approx_relabel_of_tree D ct T 0 hL
    (fun R j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornAntiHandbag f R j)) rfl
    (by simp [Γ, Fin.lt_def]) hD.wf (by simp [Γ]) (by simp [Γ, qSource, Fin.sum_univ_succ])
    rfl hOn {0} 0 1 hAl hAr hD.toIsDISBase (by simp [Γ, FGraph.gPower, VertexKind.gPower, Fin.sum_univ_three])
    ((CutGraph.isRegion_dual_fields (handbag f) {0}).2 (handbag_isRegion f)) ?_ σV σH ?_ i x Q μ ε
  · intro k hk R R' hq hq' η ε'
    have h := (coeff_bornAntiHandbag f R).2.2.2
    have h' := (coeff_bornAntiHandbag f R').2.2.2
    exact integral_termEvalDAt_target_bornAntiHandbag_routing f k hk R R' (by omega) η ε'
  · intro k hk R ℓ η ε'
    have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R.unrelabel))))) j0 2 ≠ 0 := by
      rw [plusCoeff_target_bornAntiHandbag]
      rcases ha R.unrelabel j0 with h | h <;> simp [h]
    exact termEvalDAt_approx_bornHandbag_relabel f (Or.inr rfl) k hk R {0} 0 1 2 j0 hj
      (cutReps_bornAntiHandbag f) (ha R.unrelabel j0)
      ((eikCoord_unrelabel R j0).trans (eikCoord_bornAntiHandbag f R.unrelabel j0))
      (hardPlus_target_bornAntiHandbag f k R.unrelabel j0) hα ℓ η ε'

/-- **[P4.h7.h76.h1]** A unique target vertex maps to the unique target of a relabelled graph. -/
private theorem targetFinset_relabel_singleton {Γ : CutGraph nf}
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (v₀ : Fin Γ.g.nV)
    (ht : ∀ v, Γ.g.kind v = .target ↔ v = v₀) :
    (Finset.univ.filter fun v => (Γ.relabel σV σH).g.kind v = .target) =
      ({v₀} : Finset (Fin Γ.g.nV)).map σV.toEmbedding := by
  classical
  ext v
  obtain ⟨v, rfl⟩ := σV.surjective v
  have hkind := relabel_kind (Γ := Γ) (σV := σV) (σH := σH) v
  constructor
  · intro hv
    have htarget := (Finset.mem_filter.mp hv).2
    exact Finset.mem_map.mpr ⟨v, Finset.mem_singleton.mpr ((ht v).mp (hkind.symm.trans htarget)), rfl⟩
  · intro hv
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hv
    have hv₀ : v = v₀ := (σV.injective he).symm.trans (Finset.mem_singleton.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkind.trans ((ht v).mpr hv₀)⟩

/-- **[P4.h7.h76]** Summing the projected Born quark handbag over its labellings cancels
the graph factorial and gives the weighted Born endpoint times the Collins tree PDF. -/
theorem sum_evalD_target_bornHandbag_labellings (D : DimReg) {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ) (ε : ℂ)
    (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    (∑ Γ ∈ labellings (handbag f), evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
        (disExpr th ct T Γ i x Q μ)) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        collinsTreePdf T (T.treeQuarkDensity f) x := by
  classical
  obtain ⟨R, hR, -, -⟩ := routing_bornHandbag f
  let N : ℂ := (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)
  let w : ℂ := (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))
  let pref : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹
  let J : ℂ := ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
    T.treeQuarkDensity f ⟨x * T.Pplus, m, kT⟩
  have hc : FR.couplingFactor μ ε (handbag f).g.gPower = 1 := by
    simp [FR.couplingFactor, FGraph.gPower, VertexKind.gPower, Fin.sum_univ_three]
  have hvalue : ∀ Γ ∈ labellings (handbag f), evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
        (disExpr th ct T Γ i x Q μ)) ε = pref * (1 / N) * w * J := by
    intro Γ hΓ
    simp only [labellings, Finset.mem_image] at hΓ
    rcases hΓ with ⟨⟨σV, σH⟩, -, rfl⟩
    have hA := targetFinset_relabel_singleton (Γ := handbag f) σV σH 0 (by
      intro v
      fin_cases v <;> simp (config := {decide := true}))
    rw [hA]
    calc
      _ = evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
            (disExpr th ct T (handbag f) i x Q μ)) ε :=
        evalD_target_bornHandbag_relabel D ct T f σV σH i x Q μ ε
      _ = _ := (evalD_target_bornHandbag_explicit D ct T hT f i μ ε hx hx1 hQ hε hR).trans (by
        rw [hc, one_mul])
  rw [Finset.sum_congr rfl hvalue, Finset.sum_const, (card_bornHandbagLabellings f).1,
    nsmul_eq_mul, Nat.cast_mul]
  change N * (pref * (1 / N) * w * J) = w * (pref * J)
  have hN : N ≠ 0 := by norm_num [N, Nat.factorial]
  calc
    _ = (N * (1 / N)) * (w * (pref * J)) := by ac_rfl
    _ = _ := by rw [mul_one_div_cancel hN, one_mul]

/-- **[P4.h7.h77]** Summing the projected Born antiquark handbag over its labellings cancels
the graph factorial and gives the weighted Born endpoint times the Collins tree PDF. -/
theorem sum_evalD_target_bornAntiHandbag_labellings (D : DimReg) {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ) (ε : ℂ)
    (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    (∑ Γ ∈ labellings (antiHandbagB f), evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
        (disExpr th ct T Γ i x Q μ)) ε) =
      ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
        collinsTreePdf T (T.treeAntiquarkDensity f) x := by
  classical
  obtain ⟨R, hR, -, -⟩ := routing_bornAntiHandbag f
  let N : ℂ := (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)
  let w : ℂ := (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))
  let pref : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹
  let J : ℂ := ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
    T.treeAntiquarkDensity f ⟨x * T.Pplus, m, kT⟩
  have hc : FR.couplingFactor μ ε (antiHandbagB f).g.gPower = 1 := by
    simp [FR.couplingFactor, FGraph.gPower, antiHandbagB, VertexKind.gPower, Fin.sum_univ_three]
  have hvalue : ∀ Γ ∈ labellings (antiHandbagB f), evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Finset.univ.filter fun v => Γ.g.kind v = .target))
        (disExpr th ct T Γ i x Q μ)) ε = pref * (1 / N) * w * J := by
    intro Γ hΓ
    simp only [labellings, Finset.mem_image] at hΓ
    rcases hΓ with ⟨⟨σV, σH⟩, -, rfl⟩
    have hA := targetFinset_relabel_singleton (Γ := antiHandbagB f) σV σH 0 (by
      intro v
      fin_cases v <;> simp (config := {decide := true}))
    rw [hA]
    calc
      _ = evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
            (disExpr th ct T (antiHandbagB f) i x Q μ)) ε :=
        evalD_target_bornAntiHandbag_relabel D ct T f σV σH i x Q μ ε
      _ = _ := (evalD_target_bornAntiHandbag_explicit D ct T hT f i μ ε hx hx1 hQ hε hR).trans (by
        rw [hc, one_mul])
  rw [Finset.sum_congr rfl hvalue, Finset.sum_const, (card_bornHandbagLabellings f).2,
    nsmul_eq_mul, Nat.cast_mul]
  change N * (pref * (1 / N) * w * J) = w * (pref * J)
  have hN : N ≠ 0 := by norm_num [N, Nat.factorial]
  calc
    _ = (N * (1 / N)) * (w * (pref * J)) := by ac_rfl
    _ = _ := by rw [mul_one_div_cancel hN, one_mul]

end DISFact
