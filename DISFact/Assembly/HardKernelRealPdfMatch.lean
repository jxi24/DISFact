import DISFact.Assembly.HardKernelRealPdfValue
import DISFact.Assembly.HardKernelRealPdfRelabel
import DISFact.Assembly.PartnerIdentity

/-!
# [P4.h13.reg.c.z] `T_{T,x} Γ` of the interference cuts is Born times the one-gluon PDF graph

The pre-integrand of the PDF graphs `wG f b` transports along every labelling, so their value is the common integral
[P4.h13.reg.c.u.d6]; with [P4.h13.reg.c.t.l], [P4.h13.reg.c.t.r] this gives the value identity on all labellings, `F₁` and `F₂`.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderOne CutGraph

variable {nf : ℕ}

section Lines

variable {Γ Γ' : CutGraph nf}

/-- **[P4.h13.reg.c.z.h1]** The quark-gluon vertex at the end of a gluon from a Wilson line does not see which end of the gluon is
the representative. -/
theorem vertexLineD_wilson_congr (t : Term Γ) (t' : Term Γ') (hkin : t'.kin = t.kin) (pm : PhotonMode) {v : Fin Γ.g.nV}
    {v' : Fin Γ'.g.nV} {r hg : Fin Γ.g.nH} {r' hg' : Fin Γ'.g.nH} {g : Fin nf} (hk : Γ.g.kind v = .qqg g)
    (hk' : Γ'.g.kind v' = .qqg g) (hs : Γ'.side v' = Γ.side v) (hf : findField Γ v .gluon 0 = some hg)
    (hf' : findField Γ' v' .gluon 0 = some hg') (hr : r = hg ∨ Γ.g.pair r = hg) (hr' : r' = hg' ∨ Γ'.g.pair r' = hg')
    (he : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .eikonalG) (he' : Γ'.g.kind (Γ'.g.vtx (Γ'.g.pair hg')) = .eikonalG) :
    vertexLineD t' pm [(r', (-1, .label, .label))] v' = vertexLineD t pm [(r, (-1, .label, .label))] v := by
  have k : ((r == hg) || (Γ.g.pair r == hg)) = true := by simpa using hr
  have k' : ((r' == hg') || (Γ'.g.pair r' == hg')) = true := by simpa using hr'
  unfold vertexLineD
  rw [hkin]
  simp only [hk, hk', hs, hf, hf', List.find?_cons, k, k', ite_self, he, he', ite_true]

/-- **[P4.h13.reg.c.z.h2]** The same for the Wilson vertex. -/
theorem eikVertexD_congr {v : Fin Γ.g.nV} {v' : Fin Γ'.g.nV} {r hg : Fin Γ.g.nH} {r' hg' : Fin Γ'.g.nH}
    (hs : Γ'.side v' = Γ.side v) (hf : findField Γ v .gluon 0 = some hg)
    (hf' : findField Γ' v' .gluon 0 = some hg') (hr : r = hg ∨ Γ.g.pair r = hg) (hr' : r' = hg' ∨ Γ'.g.pair r' = hg')
    (he : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG) (he' : Γ'.g.kind (Γ'.g.vtx (Γ'.g.pair hg')) ≠ .eikonalG) :
    eikVertexD [(r', (-1, .label, .label))] v' = eikVertexD [(r, (-1, .label, .label))] v := by
  have k : ((r == hg) || (Γ.g.pair r == hg)) = true := by simpa using hr
  have k' : ((r' == hg') || (Γ'.g.pair r' == hg')) = true := by simpa using hr'
  unfold eikVertexD
  simp only [hs, hf, hf', List.find?_cons, k, k', ite_self, he, he', ite_false]

/-- **[P4.h13.reg.c.z.h3]** A cut Feynman gluon of a base term. -/
theorem gluonTermsD_base_cut (K : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ) {r : Fin Γ.g.nH}
    (hc : Canon.isCut Γ r = true) : gluonTermsD (Term.base K R) H η r = [(-1, .label, .label)] := by
  unfold gluonTermsD
  dsimp only
  rw [ite_eq_left hc]
  rfl

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h13.reg.c.z.h4]** Chain factors [GE.E24f] of one and of two half-edges on a labelling. -/
theorem chainElemsD_base_two (K : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH)) (η : ℝ)
    (pm : PhotonMode) (ch' ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (x y : Fin Γ.g.nH)
    (hV : vertexLineD (Γ := Γ.relabel σV σH) (Term.base K R) pm ch' (σV (Γ.g.vtx y)) =
      vertexLineD (Term.base K R.unrelabel) pm ch (Γ.g.vtx y)) :
    chainElemsD (Γ := Γ.relabel σV σH) (Term.base K R) H η pm [σH x] ch' =
        chainElemsD (Term.base K R.unrelabel) H.unrelabel η pm [x] ch ∧
      chainElemsD (Γ := Γ.relabel σV σH) (Term.base K R) H η pm [σH x, σH y] ch' =
        chainElemsD (Term.base K R.unrelabel) H.unrelabel η pm [x, y] ch := by
  have hq : ∀ h, quarkLineD (Γ := Γ.relabel σV σH) (Term.base K R) H η (σH h) =
      quarkLineD (Term.base K R.unrelabel) H.unrelabel η h := fun h =>
    quarkLineD_unrelabel_of (Term.base K R.unrelabel) (Term.base K R) (fun h L => propMom_base_unrelabel K R h L)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) H η h
  have hct : ctVertexLineD (Γ := Γ.relabel σV σH) (Term.base K R) H pm (σH y) =
      ctVertexLineD (Term.base K R.unrelabel) H.unrelabel pm y := ctVertexLineD_base_unrelabel K R H pm y
  have hv : (Γ.relabel σV σH).g.vtx (σH y) = σV (Γ.g.vtx y) := relabel_vtx ..
  have one : ∀ {G : CutGraph nf} (t : Term G) (H : HardSplit G) (c : List (Fin G.g.nH × (ℂ × GEnd × GEnd))) (x : Fin G.g.nH),
      chainElemsD t H η pm [x] c = [quarkLineD t H η x] := fun _ _ _ _ => rfl
  have two : ∀ {G : CutGraph nf} (t : Term G) (H : HardSplit G) (c : List (Fin G.g.nH × (ℂ × GEnd × GEnd))) (x y : Fin G.g.nH),
      chainElemsD t H η pm [x, y] c = [quarkLineD t H η y, vertexLineD t pm c (G.g.vtx y) ++ ctVertexLineD t H pm y,
        quarkLineD t H η x] := fun _ _ _ _ _ => rfl
  constructor
  · exact (one _ H ch' (σH x)).trans ((congrArg (fun z => [z]) (hq x)).trans (one _ H.unrelabel ch x).symm)
  · refine (two _ H ch' (σH x) (σH y)).trans (Eq.trans ?_ (two _ H.unrelabel ch x y).symm)
    rw [hq x, hq y, hct, hv, hV]

end Lines

variable {f : Fin nf} {b : Bool} {σV : Equiv.Perm (Fin (wG f b).g.nV)} {σH : Equiv.Perm (Fin (wG f b).g.nH)}

/-- **[P4.h13.reg.c.z.h5]** One gluon line. -/
theorem wG_oneGluonLine : OneGluonLine (wG f b) (8 : Fin 12) where
  inner := by
    refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
    refine (mem_innerGluonReps_iff x).trans ?_
    cases b <;> fin_cases x <;> simp (config := {decide := true})
  tgt := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [mem_tgtGluonReps_iff] at hx
    revert hx
    cases b <;> fin_cases x <;> simp (config := {decide := true})
  sym := by cases b <;> intro h <;> fin_cases h <;> simp
  fix := by intro h; cases b <;> fin_cases h <;> simp (config := {decide := true})

/-- **[P4.h13.reg.c.z.h6]** The gluon slots at the two emission vertices. -/
theorem wG_gluon : findField (wG f b) (3 : Fin 5) .gluon 0 = some (8 : Fin 12) ∧
    findField (wG f b) (4 : Fin 5) .gluon 0 = some (11 : Fin 12) := by
  constructor <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.z.m] The PDF matrix [GE.E32f] transports** along every labelling. -/
theorem pdfMatD_wG_relabel (K : Kin nf) (R : MomentumRouting ((wG f b).relabel σV σH))
    (H : HardSplit ((wG f b).relabel σV σH)) (η : ℝ) (d : ℂ) :
    pdfMatD (Term.base K R) H η d (((0 : Fin 12) :: wa b).map σH) (((4 : Fin 12) :: wb b).map σH) 1 =
      pdfMatD (Term.base K R.unrelabel) H.unrelabel η d ((0 : Fin 12) :: wa b) ((4 : Fin 12) :: wb b) 1 := by
  have ho := wG_oneGluonLine (f := f) (b := b)
  obtain ⟨r', hr', hi, ht⟩ := ho.relabel (σV := σV) (σH := σH)
  have p8 : (wG f b).g.pair (8 : Fin 12) = (11 : Fin 12) := by cases b <;> rfl
  have p11 : (wG f b).g.pair (11 : Fin 12) = (8 : Fin 12) := by cases b <;> rfl
  have q8 : ((wG f b).relabel σV σH).g.pair (σH (8 : Fin 12)) = σH (11 : Fin 12) := (relP _).trans (congrArg σH p8)
  have q11 : ((wG f b).relabel σV σH).g.pair (σH (11 : Fin 12)) = σH (8 : Fin 12) := (relP _).trans (congrArg σH p11)
  rw [p8] at hr'
  have hc' : Canon.isCut ((wG f b).relabel σV σH) r' = true := by
    rcases hr' with rfl | rfl <;> exact (isCut_relabel ..).trans (by cases b <;> rfl)
  have hc : Canon.isCut (wG f b) (8 : Fin 12) = true := by cases b <;> rfl
  obtain ⟨f3, f4⟩ := wG_gluon (f := f) (b := b)
  have F : ∀ (v : Fin 5) (x : Fin 12), findField (wG f b) v .gluon 0 = some x →
      findField ((wG f b).relabel σV σH) (σV v) .gluon 0 = some (σH x) := fun v x hx =>
    (findField_relabel (σV := σV) (σH := σH) v .gluon (wG_slots f b v _ (.inr (by simp)))).trans
      (congrArg (Option.map σH) hx)
  have h8' : r' = σH (8 : Fin 12) ∨ ((wG f b).relabel σV σH).g.pair r' = σH (8 : Fin 12) := by
    rcases hr' with rfl | rfl
    · exact .inl rfl
    · exact .inr q11
  have h11' : r' = σH (11 : Fin 12) ∨ ((wG f b).relabel σV σH).g.pair r' = σH (11 : Fin 12) := by
    rcases hr' with rfl | rfl
    · exact .inr q8
    · exact .inl rfl
  have hV : vertexLineD (Γ := (wG f b).relabel σV σH) (Term.base K R) .metric [(r', (-1, .label, .label))] (σV (4 : Fin 5)) =
      vertexLineD (Term.base K R.unrelabel) .metric [((8 : Fin 12), (-1, .label, .label))] (4 : Fin 5) :=
    vertexLineD_wilson_congr (Γ := wG f b) (Γ' := (wG f b).relabel σV σH) (Term.base K R.unrelabel) (Term.base K R) rfl _
      (v := (4 : Fin 5)) (v' := σV (4 : Fin 5)) (g := f) rfl (relK (Γ := wG f b) (4 : Fin 5)) (relabel_side ..) f4 (F 4 11 f4) (.inr p8) h11'
      ((congrArg (fun x => (wG f b).g.kind ((wG f b).g.vtx x)) p11).trans rfl)
      ((congrArg (fun x => ((wG f b).relabel σV σH).g.kind (((wG f b).relabel σV σH).g.vtx x)) q11).trans
        ((congrArg _ (relV (Γ := wG f b) (8 : Fin 12))).trans (relK (Γ := wG f b) (3 : Fin 5))))
  have hW : eikVertexD (Γ := (wG f b).relabel σV σH) [(r', (-1, .label, .label))] (σV (3 : Fin 5)) =
      eikVertexD (Γ := wG f b) [((8 : Fin 12), (-1, .label, .label))] (3 : Fin 5) := by
    refine eikVertexD_congr (Γ := wG f b) (Γ' := (wG f b).relabel σV σH) (relabel_side ..) f3 (F 3 8 f3) (.inl rfl) h8' ?_ ?_
    · rw [p8]; simp
    · rw [q8, relV, relK]; simp
  have hE : (List.finRange (wG f b).g.nV).filter (fun v => (wG f b).g.kind v == .eikonalG) = [(3 : Fin 5)] := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hE' : (List.finRange ((wG f b).relabel σV σH).g.nV).filter
      (fun v => ((wG f b).relabel σV σH).g.kind v == .eikonalG) = [σV (3 : Fin 5)] := by
    refine eq_singleton_of_mem_iff ((List.nodup_finRange _).filter _) fun y => ?_
    obtain ⟨v, rfl⟩ := σV.surjective y
    have h3 : (wG f b).g.kind v = .eikonalG ↔ v = (3 : Fin 5) := by
      change Fin 5 at v
      fin_cases v <;> simp
    refine Iff.trans List.mem_filter (Iff.trans (and_iff_right (List.mem_finRange _)) ?_)
    rw [beq_iff_eq]
    exact ((Iff.of_eq (congrArg (· = VertexKind.eikonalG) (relK (Γ := wG f b) v))).trans h3).trans σV.injective.eq_iff.symm
  refine (pdfMatD_one (Γ := (wG f b).relabel σV σH) _ hi ht H η d _ _ 1).trans
    (Eq.trans ?_ (pdfMatD_one _ ho.inner ho.tgt H.unrelabel η d _ _ 1).symm)
  rw [gluonTermsD_base_cut K R H η hc', gluonTermsD_base_cut K R.unrelabel H.unrelabel η hc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have key : pdfLineD (Term.base K R) H η (((0 : Fin 12) :: wa b).map σH) (((4 : Fin 12) :: wb b).map σH) 1
        [(r', (-1, .label, .label))] =
      pdfLineD (Term.base K R.unrelabel) H.unrelabel η ((0 : Fin 12) :: wa b) ((4 : Fin 12) :: wb b) 1
        [((8 : Fin 12), (-1, .label, .label))] := by
    unfold pdfLineD
    rw [hE, hE']
    have c := fun x : Fin 12 => chainElemsD_base_two (Γ := wG f b) K R H η .metric [(r', (-1, .label, .label))]
      [((8 : Fin 12), (-1, .label, .label))] x (10 : Fin 12) hV
    have comb : ∀ (z z' : ℂ) (A A' B B' : List (List (Chain.FTerm (Fin 4 → ℂ)))), z = z' → A = A' → B = B' →
        fsmul ([(-1 : ℂ)].prod * [z].prod) ((A ++ [pdfJunction 1] ++ B).foldr fmul fone) =
          fsmul ([(-1 : ℂ)].prod * [z'].prod) ((A' ++ [pdfJunction 1] ++ B').foldr fmul fone) := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    cases b
    · exact comb _ _ _ _ _ _ hW (c 4).2 (c 0).1
    · exact comb _ _ _ _ _ _ hW (c 4).1 (c 0).2
  rw [key]
  rfl

/-- **[P4.h13.reg.c.z.d1]** Last half-edge of the second piece of the chain. -/
def lb (b : Bool) : Fin 12 := bif b then 4 else 10

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.z.p1]** The pre-integrand [GE.E26a] of a labelling, term by term. -/
theorem wG_pre_eq (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting ((wG f b).relabel σV σH))
    (H : HardSplit ((wG f b).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp (!b) ((Term.base k R).propMom (σH (gl b)) H.loops).plus η *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((wG f b).relabel σV σH) => tgtSpinOnly σ),
          colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ H.loops (σV (0 : Fin 5)) *
            pdfMatD (Term.base k R) H η d (((0 : Fin 12) :: wa b).map σH) (((4 : Fin 12) :: wb b).map σH) 1
              (spin4 (((wG f b).relabel σV σH).g.field (((wG f b).relabel σV σH).g.pair (σH (lb b))))
                (σ (((wG f b).relabel σV σH).g.pair (σH (lb b)))).1)
              (spin4 (((wG f b).relabel σV σH).g.field (σH (0 : Fin 12))) (σ (σH (0 : Fin 12))).1) := by
  have ht : ((List.finRange ((wG f b).relabel σV σH).g.nV).find?
      fun v => ((wG f b).relabel σV σH).g.kind v == .target) = some (σV (0 : Fin 5)) :=
    findTarget_relabel (Γ := wG f b) (vT := (0 : Fin 5)) fun v => (wG_kinds f b v).1
  have h3 : pdfGluonLegTarget (Γ := (wG f b).relabel σV σH) (σV (0 : Fin 5)) = false :=
    (pdfGluonLegTarget_relabel (Γ := wG f b) (0 : Fin 5)).trans (by cases b <;> rfl)
  have hE := eikLinesD_wG_relabel f b (Term.base k R) H η
  have hF : closedFermionLoops (Γ := (wG f b).relabel σV σH) = 0 :=
    closedFermionLoops_relabel_zero (fun v g => wG_slots f b v _ (.inr (by simp))) (wG_acyclic f b)
      (a := false) (by cases b <;> rfl)
  have gen : ∀ L₁ L₂ : List (Fin ((wG f b).relabel σV σH).g.nH), pdfChain (Term.base k R) = some (L₁, L₂, 1) →
      L₁.head? = some (σH (0 : Fin 12)) → L₂.getLast? = some (σH (lb b)) →
      preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp (!b) ((Term.base k R).propMom (σH (gl b)) H.loops).plus η *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((wG f b).relabel σV σH) => tgtSpinOnly σ),
          colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ H.loops (σV (0 : Fin 5)) *
            pdfMatD (Term.base k R) H η d L₁ L₂ 1
              (spin4 (((wG f b).relabel σV σH).g.field (((wG f b).relabel σV σH).g.pair (σH (lb b))))
                (σ (((wG f b).relabel σV σH).g.pair (σH (lb b)))).1)
              (spin4 (((wG f b).relabel σV σH).g.field (σH (0 : Fin 12))) (σ (σH (0 : Fin 12))).1) := by
    intro L₁ L₂ hc hh hl
    unfold preIntegrandD
    rw [ite_eq_left (by rw [show (Term.base k R).kin = k from rfl, hk]; rfl)]
    unfold pdfPreIntegrandD
    rw [hc, ht]
    dsimp only
    rw [hh, hl]
    simp only [Term.factorTerm_base, h3, hE, hF, Bool.false_eq_true, ite_false, pow_zero, mul_one]
    rfl
  exact gen _ _ (pdfChain_wG_relabel f b (Term.base k R) hk rfl) rfl (by cases b <;> rfl)

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c.z.p2] The pre-integrand of the PDF graphs transports** along every labelling. -/
theorem wG_pre_unrelabel (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (.quark f, ξ)) (R : MomentumRouting ((wG f b).relabel σV σH))
    (H : HardSplit ((wG f b).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d = preIntegrandD (Term.base k R.unrelabel) H.unrelabel η d := by
  have h0 := wG_pre_eq (f := f) (b := b) (σV := Equiv.refl _) (σH := Equiv.refl _) k hk R.unrelabel H.unrelabel η d
  refine (wG_pre_eq k hk R H η d).trans (Eq.trans ?_ h0.symm)
  rw [sum_assign_unrelabel]
  have key : ∀ (σ : Assign (wG f b)) (h x : Fin 12), x = h →
      spin4 ((wG f b).g.field x) (σ x).1 = spin4 ((wG f b).g.field h) (σ h).1 := by
    rintro σ h _ rfl
    rfl
  have hM := pdfMatD_wG_relabel (f := f) (b := b) k R H η d
  have hM0 := pdfMatD_wG_relabel (f := f) (b := b) (σV := Equiv.refl _) (σH := Equiv.refl _) k R.unrelabel H.unrelabel η d
  have hpr : ((wG f b).relabel σV σH).g.pair (σH (lb b)) = σH ((wG f b).g.pair (lb b)) := relabel_pair ..
  have hg : ((Term.base k R).propMom (σH (gl b)) H.loops).plus = ((Term.base k R.unrelabel).propMom (gl b) H.loops).plus :=
    congrArg LC.plus (propMom_base_unrelabel k R (gl b) H.loops)
  refine congrArg₂ (· * ·) (congrArg (fun x => _ * Model.SM.eikonalProp (!b) x η) hg) (Finset.sum_congr rfl fun σ _ => ?_)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact colorFactorD_wG_relabel f b (Term.base k R.unrelabel) (Term.base k R) rfl σ
  · exact targetFactor_unrelabel_two (Γ := wG f b) k R σ H.loops (0 : Fin 5) (a := (0 : Fin 12))
      (c := (1 : Fin 12)) (.refl _) (by cases b <;> rfl) (by cases b <;> rfl)
  · rw [hpr]
    have key2 : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (i i' j j' : Fin 4), A = B → i = i' → j = j' → A i j = B i' j' := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    exact key2 _ _ _ _ _ _ (hM.trans hM0.symm) (key σ _ _ (σH.symm_apply_apply _)) (key σ _ _ (σH.symm_apply_apply _))

/-! ### The value identity -/

section Main

variable {th : QCDTheory}

/-- **[P4.h13.reg.c.z.a] The value of the one-gluon PDF graphs** on every labelling: the continued limit of one explicit
integral. -/
theorem pdfGraphValue_wG (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (b : Bool)
    (τV : Equiv.Perm (Fin (wG f b).g.nV)) (τH : Equiv.Perm (Fin (wG f b).g.nH)) {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ) {ε : ℂ}
    (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (.quark f) ((wG f b).relabel τV τH) ξ μ ε =
      FR.couplingFactor μ ε 2 * limCont (wilU b (ξ * T.Pplus) (densW T f) (wilConst b)) ε :=
  pdfGraphValue_wil_of_transport ct T hT τV τH hξ μ (fun K hK R' H _ η d => wG_pre_unrelabel K hK R' H η d) hε

/-- **[P4.h13.reg.c.z.l] `T_{T,x} Γ` is Born times the PDF graph:** the interference with the gluon from the left target leg, for
every labelling of `Γ` and of the PDF graph, `F₁` and `F₂`. -/
theorem evalD_topLeft_eq_pdf (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV))
    (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) (τV : Equiv.Perm (Fin (chainWilsonGraph f true).g.nV))
    (τH : Equiv.Perm (Fin (chainWilsonGraph f true).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerLeftG f).relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerLeftG f).g.nV) σV.toEmbedding))
        (disExpr th ct T ((outerLeftG f).relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        pdfGraphValue th radialDimReg ct T (.quark f) ((chainWilsonGraph f true).relabel τV τH) x μ ε :=
  (evalD_topLeft_relabel i ct T hT μ hx hQ f σV σH hε).trans
    (congrArg _ (pdfGraphValue_wG ct T hT f true τV τH hx μ hε).symm)

/-- **[P4.h13.reg.c.z.r]** The same for the gluon from the right target leg, with the mirror graph. -/
theorem evalD_topRight_eq_pdf (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (σV : Equiv.Perm (Fin (outerRightG f).g.nV))
    (σH : Equiv.Perm (Fin (outerRightG f).g.nH)) (τV : Equiv.Perm (Fin (chainWilsonMirror f).g.nV))
    (τH : Equiv.Perm (Fin (chainWilsonMirror f).g.nH)) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerRightG f).relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerRightG f).g.nV) σV.toEmbedding))
        (disExpr th ct T ((outerRightG f).relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        pdfGraphValue th radialDimReg ct T (.quark f) ((chainWilsonMirror f).relabel τV τH) x μ ε :=
  (evalD_topRight_relabel i ct T hT μ hx hQ f σV σH hε).trans
    (congrArg _ (pdfGraphValue_wG ct T hT f false τV τH hx μ hε).symm)

/-! ### Class sums -/

/-- **[P4.h13.reg.c.z.h8]** The classes have `5! 12!` labellings. -/
theorem card_labellings_wG (f : Fin nf) (b : Bool) : (labellings (wG f b)).card = Nat.factorial 5 * Nat.factorial 12 := by
  refine card_labellings_of_rigid_incidence (wG f b) ?_ ?_
  · intro v w
    change Fin 5 at v w
    cases b <;> fin_cases v <;> fin_cases w <;> simp
  · intro v w
    change Fin 12 at v w
    cases b <;> fin_cases v <;> fin_cases w <;> simp (config := {decide := true})

/-- **[P4.h13.reg.c.z.h9]** The same for the two interference cuts. -/
theorem card_labellings_outer (f : Fin nf) :
    (labellings (outerLeftG f)).card = Nat.factorial 5 * Nat.factorial 12 ∧
      (labellings (outerRightG f)).card = Nat.factorial 5 * Nat.factorial 12 := by
  constructor <;> refine card_labellings_of_rigid_incidence _ ?_ ?_
  all_goals intro v w
  · change Fin 5 at v w
    fin_cases v <;> fin_cases w <;> simp
  · change Fin 12 at v w
    fin_cases v <;> fin_cases w <;> simp (config := {decide := true})
  · change Fin 5 at v w
    fin_cases v <;> fin_cases w <;> simp
  · change Fin 12 at v w
    fin_cases v <;> fin_cases w <;> simp (config := {decide := true})

/-- **[P4.h13.reg.c.z.h10]** Two classes of the same size with one value each. -/
theorem sum_labellings_eq_mul {Γ₁ Γ₂ : CutGraph nf} (hc : (labellings Γ₁).card = (labellings Γ₂).card)
    {F G : CutGraph nf → ℂ} {w : ℂ} (h : ∀ σV σH τV τH, F (Γ₁.relabel σV σH) = w * G (Γ₂.relabel τV τH)) :
    ∑ Γ ∈ labellings Γ₁, F Γ = w * ∑ Γ ∈ labellings Γ₂, G Γ := by
  have h1 : ∀ Γ ∈ labellings Γ₁, F Γ = w * G (Γ₂.relabel (Equiv.refl _) (Equiv.refl _)) := fun Γ hΓ => by
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact h ..
  have h2 : ∀ Γ ∈ labellings Γ₂, w * G Γ = w * G (Γ₂.relabel (Equiv.refl _) (Equiv.refl _)) := fun Γ hΓ => by
    obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    exact (h (Equiv.refl _) (Equiv.refl _) σV σH).symm.trans (h ..)
  rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, hc]

/-- **[P4.h13.reg.c.z.s] Class sums:** `T_{T,x}` of the interference cuts summed over all labellings is Born times the PDF graphs
summed over all labellings, `F₁` and `F₂`. `A Γ` is the region `{T, x}` of the labelling. -/
theorem sum_evalD_top_eq_pdf (i : StructFn) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (A : ∀ Γ : CutGraph th.nf, Finset (Fin Γ.g.nV)) {ε : ℂ}
    (hε : ‖ε‖ < 1) :
    ((∀ (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)),
        A ((outerLeftG f).relabel σV σH) =
          ({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerLeftG f).g.nV) σV.toEmbedding) →
      ∑ Γ ∈ labellings (outerLeftG f), evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (A Γ))
          (disExpr th ct T Γ i x Q μ)) ε =
        (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
          ∑ Γ ∈ labellings (chainWilsonGraph f true), pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε) ∧
    ((∀ (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)),
        A ((outerRightG f).relabel σV σH) =
          ({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerRightG f).g.nV) σV.toEmbedding) →
      ∑ Γ ∈ labellings (outerRightG f), evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (A Γ))
          (disExpr th ct T Γ i x Q μ)) ε =
        (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
          ∑ Γ ∈ labellings (chainWilsonMirror f), pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε) := by
  obtain ⟨c1, c2⟩ := card_labellings_outer f
  constructor <;> intro hA
  · refine sum_labellings_eq_mul (c1.trans (card_labellings_wG f true).symm) (F := fun Γ => evalD radialDimReg
      (Finsupp.linearCombination ℂ (approxTerm (A Γ)) (disExpr th ct T Γ i x Q μ)) ε)
      (G := fun Γ => pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε) fun σV σH τV τH => ?_
    rw [hA σV σH]
    exact evalD_topLeft_eq_pdf i ct T hT μ hx hQ f σV σH τV τH hε
  · refine sum_labellings_eq_mul (c2.trans (card_labellings_wG f false).symm) (F := fun Γ => evalD radialDimReg
      (Finsupp.linearCombination ℂ (approxTerm (A Γ)) (disExpr th ct T Γ i x Q μ)) ε)
      (G := fun Γ => pdfGraphValue th radialDimReg ct T (.quark f) Γ x μ ε) fun σV σH τV τH => ?_
    rw [hA σV σH]
    exact evalD_topRight_eq_pdf i ct T hT μ hx hQ f σV σH τV τH hε

end Main

end DISFact.RegionReal
