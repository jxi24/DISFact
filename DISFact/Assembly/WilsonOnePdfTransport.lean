import DISFact.Assembly.WilsonOnePdfRelabel
import DISFact.Assembly.WilsonOnePdfPre
import DISFact.Assembly.HardKernelRealPdfMatch

/-!
# [P4.h12.a.u] The pre-integrand of the graphs `mixG` transports along every labelling

As [P4.h13.reg.c.z.p2], for both flows, and also if the gluon is uncut. The uncut gluon has the coefficient of its propagator, which is the same
at both ends of the line; in Feynman gauge the second gluon term has the coefficient `0`.
-/

namespace DISFact.WilsonOne

open Complex _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.OrderOne
  _root_.DISFact.RegionReal CutGraph

variable {nf : ℕ}

section Lines

variable {Γ Γ' : CutGraph nf}

/-- **[P4.h12.a.u.h1]** [P4.h13.reg.c.z.h1] with any coefficients of the gluon terms. -/
theorem vertexLineD_wilson_congr_coeff (t : Term Γ) (t' : Term Γ') (hkin : t'.kin = t.kin) (pm : PhotonMode) {v : Fin Γ.g.nV}
    {v' : Fin Γ'.g.nV} {r hg : Fin Γ.g.nH} {r' hg' : Fin Γ'.g.nH} {g : Fin nf} (hk : Γ.g.kind v = .qqg g)
    (hk' : Γ'.g.kind v' = .qqg g) (hs : Γ'.side v' = Γ.side v) (hf : findField Γ v .gluon 0 = some hg)
    (hf' : findField Γ' v' .gluon 0 = some hg') (hr : r = hg ∨ Γ.g.pair r = hg) (hr' : r' = hg' ∨ Γ'.g.pair r' = hg')
    (he : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .eikonalG) (he' : Γ'.g.kind (Γ'.g.vtx (Γ'.g.pair hg')) = .eikonalG) (c c' : ℂ) :
    vertexLineD t' pm [(r', (c', .label, .label))] v' = vertexLineD t pm [(r, (c, .label, .label))] v := by
  have k : ((r == hg) || (Γ.g.pair r == hg)) = true := by simpa using hr
  have k' : ((r' == hg') || (Γ'.g.pair r' == hg')) = true := by simpa using hr'
  unfold vertexLineD
  rw [hkin]
  simp only [hk, hk', hs, hf, hf', List.find?_cons, k, k', ite_self, he, he', ite_true]

/-- **[P4.h12.a.u.h2]** The same for the Wilson vertex. -/
theorem eikVertexD_congr_coeff {v : Fin Γ.g.nV} {v' : Fin Γ'.g.nV} {r hg : Fin Γ.g.nH} {r' hg' : Fin Γ'.g.nH}
    (hs : Γ'.side v' = Γ.side v) (hf : findField Γ v .gluon 0 = some hg)
    (hf' : findField Γ' v' .gluon 0 = some hg') (hr : r = hg ∨ Γ.g.pair r = hg) (hr' : r' = hg' ∨ Γ'.g.pair r' = hg')
    (he : Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) ≠ .eikonalG) (he' : Γ'.g.kind (Γ'.g.vtx (Γ'.g.pair hg')) ≠ .eikonalG) (c c' : ℂ) :
    eikVertexD [(r', (c', .label, .label))] v' = eikVertexD [(r, (c, .label, .label))] v := by
  have k : ((r == hg) || (Γ.g.pair r == hg)) = true := by simpa using hr
  have k' : ((r' == hg') || (Γ'.g.pair r' == hg')) = true := by simpa using hr'
  unfold eikVertexD
  simp only [hs, hf, hf', List.find?_cons, k, k', ite_self, he, he', ite_false]

/-- **[P4.h12.a.u.d1]** The coefficient of the gluon line: `−1` if it is cut, else the propagator. -/
noncomputable def glCoeff (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) : ℂ :=
  if Canon.isCut Γ h = true then -1 else
    Chain.sideConj (Γ.side (Γ.g.vtx h)) (-I) / Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD t H h) η

/-- **[P4.h12.a.u.h3]** The gluon terms of a base term in Feynman gauge, up to terms with coefficient `0`. -/
theorem gluonTermsD_base (K : Kin nf) (hg : K.gaugeParam = 1) (R : MomentumRouting Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    ∃ l : List GEnd, gluonTermsD (Term.base K R) H η h =
      (glCoeff (Term.base K R) H η h, .label, .label) :: l.map fun e => (0, e, e) := by
  by_cases hc : Canon.isCut Γ h = true
  · exact ⟨[], by rw [gluonTermsD_base_cut K R H η hc, glCoeff, if_pos hc]; rfl⟩
  · refine ⟨[.lin (momLine (Term.base K R) H h ((Term.base K R).propMom h H.loops))], ?_⟩
    have g : ∀ x, (Term.base K R).gnum x = .feynman := fun _ => rfl
    have hg' : (Term.base K R).kin.gaugeParam = 1 := hg
    rw [glCoeff, if_neg hc]
    simp only [gluonTermsD, hc, g, hg']
    try simp

/-- **[P4.h12.a.u.h4]** The PDF matrix [GE.E32f] of a base term with one gluon line: one label term. -/
theorem pdfMatD_base_one (K : Kin nf) (hg : K.gaugeParam = 1) (R : MomentumRouting Γ) {r : Fin Γ.g.nH}
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs₁ hs₂ : List (Fin Γ.g.nH)) :
    pdfMatD (Term.base K R) H η d hs₁ hs₂ 1 = flatMatD H d
      (pdfLineD (Term.base K R) H η hs₁ hs₂ 1 [(r, (glCoeff (Term.base K R) H η r, .label, .label))]) := by
  obtain ⟨l, hl⟩ := gluonTermsD_base K hg R H η r
  rw [pdfMatD_one _ hi ht, hl, List.flatMap_cons]
  refine flatMatD_append_zero H d _ _ fun y hy => ?_
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact pdfLineD_zero_coeff _ H η _ _ _ _ _ y hy

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h12.a.u.h5]** The coefficient of the gluon line transports, whichever end is the representative. -/
theorem glCoeff_relabel (K : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH)) (η : ℝ)
    {h : Fin Γ.g.nH} {r' : Fin (Γ.relabel σV σH).g.nH} (hr : r' = σH h ∨ r' = σH (Γ.g.pair h))
    (hs : Canon.isCut Γ h = false → Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx h))
    (hc : Canon.isCut Γ (Γ.g.pair h) = Canon.isCut Γ h) :
    glCoeff (Term.base K R) H η r' = glCoeff (Term.base K R.unrelabel) H.unrelabel η h := by
  have q : ∀ x, sqD (Term.base K R) H (σH x) = sqD (Term.base K R.unrelabel) H.unrelabel x := fun x => by
    have h1 := propMom_base_unrelabel K R x H.loops
    have h2 := ltCoeff_base_unrelabel K R H.dir x
    simp only [sqD]
    rw [h1, h2]
  have key : ∀ x, glCoeff (Term.base K R) H η (σH x) = glCoeff (Term.base K R.unrelabel) H.unrelabel η x := fun x => by
    unfold glCoeff
    rw [q x]
    have e1 : Canon.isCut (Γ.relabel σV σH) (σH x) = Canon.isCut Γ x := isCut_relabel ..
    have e2 : (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx (σH x)) = Γ.side (Γ.g.vtx x) := side_vtx_relabel ..
    rw [e1, e2]
  rcases hr with rfl | rfl
  · exact key h
  · refine (key _).trans ?_
    unfold glCoeff
    rw [hc]
    by_cases h0 : Canon.isCut Γ h = true
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, hs (by simpa using h0), sqD_pair_term _ _ _ rfl]

end Lines

variable {a : Bool} {f : Fin nf} {m s : Bool} {σV : Equiv.Perm (Fin (xG a f m s).g.nV)} {σH : Equiv.Perm (Fin (xG a f m s).g.nH)}

/-- **[P4.h12.a.u.h6]** One gluon line. -/
theorem xG_oneGluonLine : OneGluonLine (xG a f m s) (8 : Fin 12) where
  inner := by
    refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
    refine (mem_innerGluonReps_iff x).trans ?_
    cases a <;> cases m <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  tgt := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [mem_tgtGluonReps_iff] at hx
    revert hx
    cases a <;> cases m <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
  sym := by cases a <;> cases m <;> intro h <;> fin_cases h <;> simp [FieldKind.dual]
  fix := by intro h; cases m <;> fin_cases h <;> simp (config := {decide := true})

/-- **[P4.h12.a.u.h7]** The gluon slots at the two emission vertices. -/
theorem xG_gluon : findField (xG a f m s) (3 : Fin 5) .gluon 0 = some (8 : Fin 12) ∧
    findField (xG a f m s) (4 : Fin 5) .gluon 0 = some (11 : Fin 12) := by
  constructor <;> cases a <;> simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.u.m] The PDF matrix [GE.E32f] transports** along every labelling. -/
theorem pdfMatD_xG_relabel (K : Kin nf) (hgp : K.gaugeParam = 1) (R : MomentumRouting ((xG a f m s).relabel σV σH))
    (H : HardSplit ((xG a f m s).relabel σV σH)) (η : ℝ) (d : ℂ) :
    pdfMatD (Term.base K R) H η d ((ha a :: xa a m).map σH) ((hb a :: xb a m).map σH) 1 =
      pdfMatD (Term.base K R.unrelabel) H.unrelabel η d (ha a :: xa a m) (hb a :: xb a m) 1 := by
  have ho := xG_oneGluonLine (a := a) (f := f) (m := m) (s := s)
  obtain ⟨r', hr', hi, ht⟩ := ho.relabel (σV := σV) (σH := σH)
  have p8 : (xG a f m s).g.pair (8 : Fin 12) = (11 : Fin 12) := by cases m <;> rfl
  have p11 : (xG a f m s).g.pair (11 : Fin 12) = (8 : Fin 12) := by cases m <;> rfl
  have q8 : ((xG a f m s).relabel σV σH).g.pair (σH (8 : Fin 12)) = σH (11 : Fin 12) := (relP _).trans (congrArg σH p8)
  have q11 : ((xG a f m s).relabel σV σH).g.pair (σH (11 : Fin 12)) = σH (8 : Fin 12) := (relP _).trans (congrArg σH p11)
  have hco : glCoeff (Term.base K R) H η r' = glCoeff (Term.base K R.unrelabel) H.unrelabel η (8 : Fin 12) :=
    glCoeff_relabel K R H η hr' (by
      intro h0
      cases a <;> cases m <;> cases s <;> first | rfl | exact Bool.noConfusion (show true = false from h0))
      (by cases a <;> cases m <;> cases s <;> rfl)
  rw [p8] at hr'
  obtain ⟨f3, f4⟩ := xG_gluon (a := a) (f := f) (m := m) (s := s)
  have F : ∀ (v : Fin 5) (x : Fin 12), findField (xG a f m s) v .gluon 0 = some x →
      findField ((xG a f m s).relabel σV σH) (σV v) .gluon 0 = some (σH x) := fun v x hx =>
    (findField_relabel (σV := σV) (σH := σH) v .gluon (xG_slots a f m s v _ (.inr (by simp)))).trans
      (congrArg (Option.map σH) hx)
  have h8' : r' = σH (8 : Fin 12) ∨ ((xG a f m s).relabel σV σH).g.pair r' = σH (8 : Fin 12) := by
    rcases hr' with rfl | rfl
    · exact .inl rfl
    · exact .inr q11
  have h11' : r' = σH (11 : Fin 12) ∨ ((xG a f m s).relabel σV σH).g.pair r' = σH (11 : Fin 12) := by
    rcases hr' with rfl | rfl
    · exact .inr q8
    · exact .inl rfl
  set c := glCoeff (Term.base K R.unrelabel) H.unrelabel η (8 : Fin 12) with hc
  have hV : vertexLineD (Γ := (xG a f m s).relabel σV σH) (Term.base K R) .metric [(r', (c, .label, .label))] (σV (4 : Fin 5)) =
      vertexLineD (Term.base K R.unrelabel) .metric [((8 : Fin 12), (c, .label, .label))] (4 : Fin 5) :=
    vertexLineD_wilson_congr_coeff (Γ := xG a f m s) (Γ' := (xG a f m s).relabel σV σH) (Term.base K R.unrelabel) (Term.base K R) rfl _
      (v := (4 : Fin 5)) (v' := σV (4 : Fin 5)) (g := f) rfl (relK (Γ := xG a f m s) (4 : Fin 5)) (relabel_side ..) f4 (F 4 11 f4) (.inr p8) h11'
      ((congrArg (fun x => (xG a f m s).g.kind ((xG a f m s).g.vtx x)) p11).trans rfl)
      ((congrArg (fun x => ((xG a f m s).relabel σV σH).g.kind (((xG a f m s).relabel σV σH).g.vtx x)) q11).trans
        ((congrArg _ (relV (Γ := xG a f m s) (8 : Fin 12))).trans (relK (Γ := xG a f m s) (3 : Fin 5)))) c c
  have hW : eikVertexD (Γ := (xG a f m s).relabel σV σH) [(r', (c, .label, .label))] (σV (3 : Fin 5)) =
      eikVertexD (Γ := xG a f m s) [((8 : Fin 12), (c, .label, .label))] (3 : Fin 5) := by
    refine eikVertexD_congr_coeff (Γ := xG a f m s) (Γ' := (xG a f m s).relabel σV σH) (relabel_side ..) f3 (F 3 8 f3) (.inl rfl) h8' ?_ ?_ c c
    · rw [p8]; simp
    · rw [q8, relV, relK]; simp
  have hE : (List.finRange (xG a f m s).g.nV).filter (fun v => (xG a f m s).g.kind v == .eikonalG) = [(3 : Fin 5)] := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hE' : (List.finRange ((xG a f m s).relabel σV σH).g.nV).filter
      (fun v => ((xG a f m s).relabel σV σH).g.kind v == .eikonalG) = [σV (3 : Fin 5)] := by
    refine eq_singleton_of_mem_iff ((List.nodup_finRange _).filter _) fun y => ?_
    obtain ⟨v, rfl⟩ := σV.surjective y
    have h3 : (xG a f m s).g.kind v = .eikonalG ↔ v = (3 : Fin 5) := by
      change Fin 5 at v
      fin_cases v <;> simp
    refine Iff.trans List.mem_filter (Iff.trans (and_iff_right (List.mem_finRange _)) ?_)
    rw [beq_iff_eq]
    exact ((Iff.of_eq (congrArg (· = VertexKind.eikonalG) (relK (Γ := xG a f m s) v))).trans h3).trans σV.injective.eq_iff.symm
  refine (pdfMatD_base_one K hgp R hi ht H η d _ _).trans
    (Eq.trans ?_ (pdfMatD_base_one K hgp R.unrelabel ho.inner ho.tgt H.unrelabel η d _ _).symm)
  rw [hco, ← hc]
  have key : pdfLineD (Term.base K R) H η ((ha a :: xa a m).map σH) ((hb a :: xb a m).map σH) 1
        [(r', (c, .label, .label))] =
      pdfLineD (Term.base K R.unrelabel) H.unrelabel η (ha a :: xa a m) (hb a :: xb a m) 1
        [((8 : Fin 12), (c, .label, .label))] := by
    unfold pdfLineD
    rw [hE, hE']
    have hv4 : (xG a f m s).g.vtx (md a) = (4 : Fin 5) := by cases a <;> rfl
    have cc := fun x : Fin 12 => chainElemsD_base_two (Γ := xG a f m s) K R H η .metric [(r', (c, .label, .label))]
      [((8 : Fin 12), (c, .label, .label))] x (md a) (by rw [hv4]; exact hV)
    have comb : ∀ (z z' : ℂ) (A A' B B' : List (List (Chain.FTerm (Fin 4 → ℂ)))), z = z' → A = A' → B = B' →
        fsmul ([c].prod * [z].prod) ((A ++ [pdfJunction 1] ++ B).foldr fmul fone) =
          fsmul ([c].prod * [z'].prod) ((A' ++ [pdfJunction 1] ++ B').foldr fmul fone) := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    cases hx : xor a m
    · have e1 : xa a m = [] := by unfold xa; rw [hx]; rfl
      have e2 : xb a m = [md a] := by unfold xb; rw [hx]; rfl
      rw [e1, e2]
      exact comb _ _ _ _ _ _ hW (cc (hb a)).2 (cc (ha a)).1
    · have e1 : xa a m = [md a] := by unfold xa; rw [hx]; rfl
      have e2 : xb a m = [] := by unfold xb; rw [hx]; rfl
      rw [e1, e2]
      exact comb _ _ _ _ _ _ hW (cc (hb a)).1 (cc (ha a)).2
  rw [key]
  rfl

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.u.p1]** The pre-integrand [GE.E26a] of a labelling, term by term. -/
theorem xG_pre_eq (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (ladderParton f a, ξ)) (R : MomentumRouting ((xG a f m s).relabel σV σH))
    (H : HardSplit ((xG a f m s).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp s ((Term.base k R).propMom (σH (es s)) H.loops).plus η *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((xG a f m s).relabel σV σH) => tgtSpinOnly σ),
          colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ H.loops (σV (0 : Fin 5)) *
            pdfMatD (Term.base k R) H η d ((ha a :: xa a m).map σH) ((hb a :: xb a m).map σH) 1
              (spin4 (((xG a f m s).relabel σV σH).g.field (((xG a f m s).relabel σV σH).g.pair (σH (lb a m))))
                (σ (((xG a f m s).relabel σV σH).g.pair (σH (lb a m)))).1)
              (spin4 (((xG a f m s).relabel σV σH).g.field (σH (ha a))) (σ (σH (ha a))).1) := by
  have ht : ((List.finRange ((xG a f m s).relabel σV σH).g.nV).find?
      fun v => ((xG a f m s).relabel σV σH).g.kind v == .target) = some (σV (0 : Fin 5)) :=
    findTarget_relabel (Γ := xG a f m s) (vT := (0 : Fin 5)) fun v => (xG_kinds a f m s v).1
  have h3 : pdfGluonLegTarget (Γ := (xG a f m s).relabel σV σH) (σV (0 : Fin 5)) = false :=
    (pdfGluonLegTarget_relabel (Γ := xG a f m s) (0 : Fin 5)).trans (by cases a <;> cases m <;> rfl)
  have hE := eikLinesD_xG_relabel a f m s (Term.base k R) H η
  have hF : closedFermionLoops (Γ := (xG a f m s).relabel σV σH) = 0 :=
    closedFermionLoops_relabel_zero (fun v g => xG_slots a f m s v _ (.inr (by simp))) (xG_acyclic a f m s)
      (a := a) (by cases a <;> cases m <;> cases s <;> rfl)
  have gen : ∀ L₁ L₂ : List (Fin ((xG a f m s).relabel σV σH).g.nH), pdfChain (Term.base k R) = some (L₁, L₂, 1) →
      L₁.head? = some (σH (ha a)) → L₂.getLast? = some (σH (lb a m)) →
      preIntegrandD (Term.base k R) H η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
        Model.SM.eikonalProp s ((Term.base k R).propMom (σH (es s)) H.loops).plus η *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign ((xG a f m s).relabel σV σH) => tgtSpinOnly σ),
          colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ H.loops (σV (0 : Fin 5)) *
            pdfMatD (Term.base k R) H η d L₁ L₂ 1
              (spin4 (((xG a f m s).relabel σV σH).g.field (((xG a f m s).relabel σV σH).g.pair (σH (lb a m))))
                (σ (((xG a f m s).relabel σV σH).g.pair (σH (lb a m)))).1)
              (spin4 (((xG a f m s).relabel σV σH).g.field (σH (ha a))) (σ (σH (ha a))).1) := by
    intro L₁ L₂ hc hh hl
    unfold preIntegrandD
    rw [ite_eq_left (by rw [show (Term.base k R).kin = k from rfl, hk]; rfl)]
    unfold pdfPreIntegrandD
    rw [hc, ht]
    dsimp only
    rw [hh, hl]
    simp only [Term.factorTerm_base, h3, hE, hF, Bool.false_eq_true, ite_false, pow_zero, mul_one]
    rfl
  exact gen _ _ (pdfChain_xG_relabel a f m s (Term.base k R) hk rfl) rfl (by cases a <;> cases m <;> rfl)

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.u] The pre-integrand of the graphs `mixG` transports** along every labelling, in Feynman gauge. -/
theorem xG_pre_unrelabel (k : Kin nf) {ξ : ℝ} (hk : k.pdf = some (ladderParton f a, ξ)) (hgp : k.gaugeParam = 1)
    (R : MomentumRouting ((xG a f m s).relabel σV σH))
    (H : HardSplit ((xG a f m s).relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (Term.base k R) H η d = preIntegrandD (Term.base k R.unrelabel) H.unrelabel η d := by
  have h0 := xG_pre_eq (a := a) (f := f) (m := m) (s := s) (σV := Equiv.refl _) (σH := Equiv.refl _) k hk R.unrelabel H.unrelabel η d
  refine (xG_pre_eq k hk R H η d).trans (Eq.trans ?_ h0.symm)
  rw [sum_assign_unrelabel]
  have key : ∀ (σ : Assign (xG a f m s)) (h x : Fin 12), x = h →
      spin4 ((xG a f m s).g.field x) (σ x).1 = spin4 ((xG a f m s).g.field h) (σ h).1 := by
    rintro σ h _ rfl
    rfl
  have hM := pdfMatD_xG_relabel (a := a) (f := f) (m := m) (s := s) k hgp R H η d
  have hM0 := pdfMatD_xG_relabel (a := a) (f := f) (m := m) (s := s) (σV := Equiv.refl _) (σH := Equiv.refl _) k hgp R.unrelabel
    H.unrelabel η d
  have hpr : ((xG a f m s).relabel σV σH).g.pair (σH (lb a m)) = σH ((xG a f m s).g.pair (lb a m)) := relabel_pair ..
  have hg : ((Term.base k R).propMom (σH (es s)) H.loops).plus = ((Term.base k R.unrelabel).propMom (es s) H.loops).plus :=
    congrArg LC.plus (propMom_base_unrelabel k R (es s) H.loops)
  have key2 : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (i i' j j' : Fin 4), A = B → i = i' → j = j' → A i j = B i' j' := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  refine congrArg₂ (· * ·) (congrArg (fun x => _ * Model.SM.eikonalProp s x η) hg) (Finset.sum_congr rfl fun σ _ => ?_)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact colorFactorD_xG_relabel a f m s (Term.base k R.unrelabel) (Term.base k R) rfl σ
  · cases a
    · exact targetFactor_unrelabel_two (Γ := xG false f m s) k R σ H.loops (0 : Fin 5) (a := (0 : Fin 12))
        (c := (1 : Fin 12)) (.refl _) (by cases m <;> rfl) (by cases m <;> rfl)
    · exact targetFactor_unrelabel_two (Γ := xG true f m s) k R σ H.loops (0 : Fin 5) (a := (0 : Fin 12))
        (c := (1 : Fin 12)) (.refl _) (by cases m <;> rfl) (by cases m <;> rfl)
  · rw [hpr]
    exact key2 _ _ _ _ _ _ (hM.trans hM0.symm) (key σ _ _ (σH.symm_apply_apply _)) (key σ _ _ (σH.symm_apply_apply _))

end DISFact.WilsonOne
