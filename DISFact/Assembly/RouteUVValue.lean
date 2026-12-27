import DISFact.Assembly.RouteEval

/-!
# [R.15a.3.p2.v78]–[R.15a.3.p2.v79] UV values along a signed loop relabelling

For a graph with one cut line that carries only the outer loop, the UV input [GE.E30a], the UV
subtraction value [R.15a.d1a] and the UV value of a term [R.15a.d1b] are unchanged under a `LoopFlip`
that keeps the orientation of the UV loop.
-/

namespace DISFact

open MeasureTheory

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v78a]** With one cut line `c` that carries only the loop `o` and no eikonal
coordinate, the solve loops [GE.E14g] are `[o]`. -/
theorem solveLoops_eq_of_carries {t : Term Γ} {c : Fin Γ.g.nH} {o : Fin Γ.g.loops}
    (hc : cutReps (Γ := Γ) = [c]) (ho : t.route.loopCoeff c o ≠ 0)
    (hz : ∀ j, j ≠ o → t.route.loopCoeff c j = 0) (he : ∀ j, eikCoord t.route j = false) :
    solveLoops t = [o] := by
  have h := targetLoop_eq_of_oneCut hc ho hz he
  have hl := (solveLoops_nodup_length t).2
  simp only [targetLoop, hc, List.length_singleton, ite_true] at h hl
  match hs : solveLoops t with
  | [] => simp [hs] at h
  | [a] => simpa [hs] using h
  | a :: b :: l => simp [hs] at hl

namespace LoopFlip

variable {R R' : MomentumRouting Γ} (L : LoopFlip R R')

/-- **[R.15a.3.p2.v78b]** The damped loops [R.15a.3.p2.v56g] correspond (no eikonal coordinates). -/
theorem virtB_term {t : Term Γ} (ht : t.route = R) (he : ∀ j, eikCoord R j = false)
    (he' : ∀ j, eikCoord R' j = false) (j : Fin Γ.g.loops) :
    virtB (L.term t) (L.e j) = virtB t j := by
  subst ht
  have h1 : ∀ h, (R'.loopCoeff h (L.e j) != 0) = (t.route.loopCoeff h j != 0) := fun h => by
    rw [L.loop]
    simp [L.s_ne_zero j, bne]
  simp only [virtB, tgtLoop, show (L.term t).route = R' from rfl, h1, he, he']

/-- **[R.15a.3.p2.v78c]** The direction of the UV loop, if its orientation is kept. -/
theorem dirOf_single {u : Fin Γ.g.loops} (hu : L.s u = 1) :
    L.dirOf (Pi.single (L.e u) 1) = Pi.single u 1 := by
  funext j
  by_cases h : j = u
  · subst h; simp [dirOf, hu]
  · simp [dirOf, h]

/-- **[R.15a.3.p2.v78d]** An update of the UV loop's transverse momentum. -/
theorem mom3_update {u : Fin Γ.g.loops} (hu : L.s u = 1) (ℓ : LoopMomenta Γ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    L.mom3 (Function.update ℓ (L.e u) ((ℓ (L.e u)).1, v)) =
      Function.update (L.mom3 ℓ) u ((L.mom3 ℓ u).1, v) := by
  funext j
  by_cases h : j = u
  · subst h; simp [mom3, hu]
  · simp [mom3, h]

/-- **[R.15a.3.p2.v78] The pointwise UV input** [GE.E30b] transports: one cut line `c`, which carries
only the loop `o`; the other loops keep their orientation. -/
theorem uvBarPoint_term {t : Term Γ} (ht : t.route = R) (hkin : t.kin.pdf = none)
    {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c]) {o u : Fin Γ.g.loops}
    (ho : R.loopCoeff c o ≠ 0) (hz : ∀ j, j ≠ o → R.loopCoeff c j = 0)
    (he : ∀ j, eikCoord R j = false) (he' : ∀ j, eikCoord R' j = false)
    (hs : ∀ j, j ≠ o → L.s j = 1) (huo : u ≠ o) (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint (L.term t) (L.e u) ℓ ε lsq v η = uvBarPoint t u (L.mom3 ℓ) ε lsq v η := by
  have h1 : solveLoops t = [o] := by subst ht; exact solveLoops_eq_of_carries hc ho hz he
  have h2 : solveLoops (L.term t) = [o].map L.e := by
    refine solveLoops_eq_of_carries (o := L.e o) hc ?_ ?_ he'
    · rw [show (L.term t).route = R' from rfl, L.loop]
      exact mul_ne_zero (L.s_ne_zero o) ho
    · intro j hj
      obtain ⟨j, rfl⟩ := L.e.surjective j
      rw [show (L.term t).route = R' from rfl, L.loop, hz j fun h => hj (congrArg _ h), mul_zero]
  have hF : (fun x => preIntegrandD (L.term t) ⟨Pi.single (L.e u) 1, x, lsq, true⟩ η
      (4 - 2 * ε)) = fun x => (fun y => preIntegrandD t ⟨Pi.single u 1, y, lsq, true⟩ η
        (4 - 2 * ε)) (L.mom x) := by
    funext x
    rw [L.preIntegrandD_term ht _ hkin]
    simp only [split, L.dirOf_single (hs u huo)]
  rw [uvBarPoint_eq_core, uvBarPoint_eq_core, h1, h2, hF]
  refine congrArg _ ((L.coreValue_term ht _ [o] (virtB t) _ (L.virtB_term ht he he')
    (fun j _ hj => hs j fun h => by simp [h] at hj) _ _ _
    (fun y => preIntegrandD t ⟨Pi.single u 1, y, lsq, true⟩ η (4 - 2 * ε))).trans ?_)
  rw [L.dirOf_single (hs u huo), L.mom3_update (hs u huo)]

/-- **[R.15a.3.p2.v78e] The input of the compensator** [GE.E30a] transports. -/
theorem uvBarInput_term {t : Term Γ} (ht : t.route = R) (hkin : t.kin.pdf = none)
    {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c]) {o u : Fin Γ.g.loops}
    (ho : R.loopCoeff c o ≠ 0) (hz : ∀ j, j ≠ o → R.loopCoeff c j = 0)
    (he : ∀ j, eikCoord R j = false) (he' : ∀ j, eikCoord R' j = false)
    (hs : ∀ j, j ≠ o → L.s j = 1) (huo : u ≠ o) (ℓ : LoopMomenta Γ) :
    uvBarInput (L.term t) (L.e u) ℓ = uvBarInput t u (L.mom3 ℓ) := by
  have h : ∀ (ε : ℂ) (tt η σ : ℝ), uvBarShell (L.term t) (L.e u) ℓ ε tt η σ =
      uvBarShell t u (L.mom3 ℓ) ε tt η σ := fun ε tt η σ => by
    unfold uvBarShell
    simp only [L.uvBarPoint_term ht hkin hc ho hz he he' hs huo]
  funext ε tt
  unfold uvBarInput
  simp only [h]

end LoopFlip

/-- **[R.15a.3.p2.v78f]** A relabelling of loop variables with signs preserves the measure. -/
theorem measurePreserving_signed {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (s : ι → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MeasurePreserving (fun (b : κ → LF.Momentum) (i : ι) =>
      ((s i * (b (e i)).1, s i • (b (e i)).2) : LF.Momentum)) volume volume := by
  have h1 : MeasurePreserving (fun (m : κ → LF.Momentum) (i : ι) => m (e i)) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : κ => LF.Momentum) e).symm
  have h2 : MeasurePreserving (fun (m : ι → LF.Momentum) (i : ι) =>
      ((s i * (m i).1, s i • (m i).2) : LF.Momentum)) volume volume := by
    refine volume_preserving_pi (f := fun i (x : LF.Momentum) =>
      ((s i * x.1, s i • x.2) : LF.Momentum)) fun i => ?_
    rcases hs i with h | h
    · rw [show (fun x : LF.Momentum => ((s i * x.1, s i • x.2) : LF.Momentum)) = id from
        funext fun x => by simp [h]]
      exact MeasurePreserving.id _
    · rw [show (fun x : LF.Momentum => ((s i * x.1, s i • x.2) : LF.Momentum)) =
        Prod.map Neg.neg Neg.neg from funext fun x => by simp [h, Prod.map]]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  exact h2.comp h1

/-- **[R.15a.3.p2.v78g]** The change of variables of [R.15a.3.p2.v78f] for the Bochner integral. -/
theorem integral_signed {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (s : ι → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (F : (ι → LF.Momentum) → ℂ) :
    ∫ b : κ → LF.Momentum, F (fun i => (s i * (b (e i)).1, s i • (b (e i)).2)) = ∫ b, F b := by
  refine (measurePreserving_signed e s hs).integral_comp ?_ F
  refine Continuous.measurableEmbedding (by fun_prop) fun a b h => ?_
  funext k
  have hk := congrFun h (e.symm k)
  simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at hk
  rcases hs (e.symm k) with h' | h' <;> rw [h'] at hk
  · exact Prod.ext (by simpa using hk.1) (by simpa using hk.2)
  · exact Prod.ext (by simpa using hk.1) (by simpa using hk.2)

end GE

/-- **[R.15a.3.p2.v79] One UV subtraction value** [R.15a.d1a] is unchanged under a signed loop
relabelling that keeps the orientation of all loops but the outer one `o`, for every `ε`. -/
theorem uvSubValueD_term {th : QCDTheory} (D : DimReg) {Γ : CutGraph th.nf}
    {R R' : GE.MomentumRouting Γ} (L : GE.LoopFlip R R') {t : GE.Term Γ} (ht : t.route = R)
    (hkin : t.kin.pdf = none) {c : Fin Γ.g.nH} (hc : GE.cutReps (Γ := Γ) = [c])
    {o u : Fin Γ.g.loops} (ho : R.loopCoeff c o ≠ 0) (hz : ∀ j, j ≠ o → R.loopCoeff c j = 0)
    (he : ∀ j, GE.eikCoord R j = false) (he' : ∀ j, GE.eikCoord R' j = false)
    (hs : ∀ j, j ≠ o → L.s j = 1) (huo : u ≠ o) (ε : ℂ) :
    uvSubValueD D (L.term t) (L.e u) ε = uvSubValueD D t u ε := by
  have hp : ∀ (w : GE.Term Γ), w.kin.pdf = none → ∀ k, GE.pinPlus w k = none := fun w hw k => by
    unfold GE.pinPlus; rw [hw]
  unfold uvSubValueD
  rw [GE.pinMeasure_of_none (fun k : {k // k ≠ L.e u} => GE.pinPlus (L.term t) k.1)
      fun k => hp (L.term t) hkin k.1,
    GE.pinMeasure_of_none (fun k : {k // k ≠ u} => GE.pinPlus t k.1) fun k => hp t hkin k.1]
  refine congrArg _ ?_
  let e : {k : Fin Γ.g.loops // k ≠ u} ≃ {k : Fin Γ.g.loops // k ≠ L.e u} :=
    L.e.subtypeEquiv fun j => not_congr L.e.injective.eq_iff.symm
  refine Eq.trans ?_ (GE.integral_signed e (fun j => (L.s j.1 : ℝ))
    (fun j => by rcases L.s_cases j.1 with h | h <;> simp [h]) _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun lp => ?_)
  have hb : L.mom3 (GE.withHard (L.e u) b lp 0) =
      GE.withHard u (fun j => ((L.s j.1 : ℝ) * (b (e j)).1, (L.s j.1 : ℝ) • (b (e j)).2)) lp 0 := by
    funext j
    by_cases h : j = u
    · subst h; simp [GE.LoopFlip.mom3, GE.withHard, hs j huo]
    · simp only [GE.LoopFlip.mom3, GE.withHard, h, L.e.injective.eq_iff, dite_false]
      rfl
  dsimp only
  rw [L.uvBarInput_term ht hkin hc ho hz he he' hs huo, hb]
  rfl

/-- **[R.15a.3.p2.v79a] The UV value of one term** [R.15a.d1b] is unchanged: the premise `hval` of
[R.15a.3.p2.v74]. -/
theorem termUVValueD_term {th : QCDTheory} (D : DimReg) {Γ : CutGraph th.nf}
    {R R' : GE.MomentumRouting Γ} (L : GE.LoopFlip R R') {t : GE.Term Γ} (ht : t.route = R)
    (hkin : t.kin.pdf = none) (hpdf : t.pdfCt = none) (hct : GE.hasCt (Γ := Γ) = false)
    {c : Fin Γ.g.nH} (hc : GE.cutReps (Γ := Γ) = [c])
    {o : Fin Γ.g.loops} (ho : R.loopCoeff c o ≠ 0) (hz : ∀ j, j ≠ o → R.loopCoeff c j = 0)
    (he : ∀ j, GE.eikCoord R j = false) (he' : ∀ j, GE.eikCoord R' j = false)
    (hs : ∀ j, j ≠ o → L.s j = 1) (huv : ∀ u ∈ t.uvSub, u.loop ≠ o)
    (hins : GE.onShellInsertion t = false) (hins' : GE.onShellInsertion (L.term t) = false)
    (ε : ℂ) : termUVValueD D (L.term t) ε = termUVValueD D t ε := by
  have h1 : (t.pdfCt.isSome || t.kin.pdf.isSome || GE.hasCt (Γ := Γ)) = false := by
    rw [hpdf, hkin, hct]; rfl
  rw [termUVValueD_of_generic D (L.term t) h1 hins', termUVValueD_of_generic D t h1 hins]
  refine congrArg₂ (· * ·) rfl ?_
  rw [show (L.term t).uvSub = t.uvSub.map fun u => ⟨L.e u.loop, u.kind⟩ from rfl, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun u hu =>
    uvSubValueD_term D L ht hkin hc ho hz he he' hs (huv u hu) ε)

/-- **[R.15a.3.p2.v79b] Exact `hroute` within one shell centre at one orientation of the UV loop:**
the remainder UV value [R.15a.3.p2.v38] is the same at two routings that differ by a `LoopFlip` with
sign `+1` on every loop but the outer one, for a graph with one cut line. -/
theorem remainderUVValueDAt_eq_of_oriented (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    {R R' : GE.MomentumRouting Γ} (L : GE.LoopFlip R R') (i : StructFn) (x Q μr : ℝ)
    (hct : GE.hasCt (Γ := Γ) = false) {c : Fin Γ.g.nH} (hc : GE.cutReps (Γ := Γ) = [c])
    {o : Fin Γ.g.loops} (ho : R.loopCoeff c o ≠ 0) (hz : ∀ j, j ≠ o → R.loopCoeff c j = 0)
    (he : ∀ j, GE.eikCoord R j = false) (he' : ∀ j, GE.eikCoord R' j = false)
    (hs : ∀ j, j ≠ o → L.s j = 1)
    (huv : GE.uvSubsOf R' = (GE.uvSubsOf R).map fun u => ⟨L.e u.loop, u.kind⟩)
    (huo : ∀ u ∈ GE.uvSubsOf R, u.loop ≠ o)
    (hins : GE.onShellInsertion (GE.Term.base (GE.disKin th ct T i x Q μr) R) = false)
    (hins' : GE.onShellInsertion (GE.Term.base (GE.disKin th ct T i x Q μr) R') = false) :
    remainderUVValueDAt D th ct T Γ i x Q μr R' = remainderUVValueDAt D th ct T Γ i x Q μr R := by
  funext ε
  refine remainderUVValueDAt_eq_of_loopFlip D th ct T Γ L i x Q μr ε huv ?_
    (fun t => t.kin = GE.disKin th ct T i x Q μr ∧ t.pdfCt = none ∧ t.uvSub = GE.uvSubsOf R)
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · intro t ht
    have h1 : targetLoop t = some o := by
      subst ht; exact GE.targetLoop_eq_of_oneCut hc ho hz he
    rw [h1]
    refine GE.targetLoop_eq_of_oneCut (o := L.e o) hc ?_ ?_ he'
    · rw [show (L.term t).route = R' from rfl, L.loop]
      exact mul_ne_zero (L.s_ne_zero o) ho
    · intro j hj
      obtain ⟨j, rfl⟩ := L.e.surjective j
      rw [show (L.term t).route = R' from rfl, L.loop, hz j fun h => hj (congrArg _ h), mul_zero]
  · rintro A t ⟨h1, h2, h3⟩ t' ht'
    obtain ⟨-, -, e2, e3, e4⟩ := approxTerm_support_fields A.A t t' ht'
    exact ⟨e2.trans h1, e4.trans h2, e3.trans h3⟩
  · rintro t ⟨h1, h2, h3⟩ ht
    exact termUVValueD_term D L ht (by rw [h1]; rfl) h2 hct hc ho hz he he' hs
      (by rw [h3]; exact huo) ((GE.onShellInsertion_congr_route (by exact ht)).trans hins)
      ((GE.onShellInsertion_congr_route rfl).trans hins') ε

end DISFact
