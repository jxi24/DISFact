import DISFact.Assembly.WitnessStruckCancel
import DISFact.Assembly.WitnessStruckTargetReal
import DISFact.Regions.Approximator

/-!
# `T_{T}Γ` of the struck-line graph is a `TargetTerm` [P5.V.d2]

`approxTerm {T}` [RG.11.d8] of an exact term is the single term `struckTgt`, and it has the data `TargetTerm` used by the
evaluations of its three cuts.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The term of `T_{T}Γ` ([RG.11.d8] with one quark leg on each side). -/
noncomputable def struckTgt (t : Term Γ) (T : Fin Γ.g.nV) (l r : Fin Γ.g.nH) : Term Γ :=
  addPair (.quark l (Γ.g.pair r)) (kGluonsExcept {T} ∅ (onShellHard (momProj {T} t)))

/-- **[P5.V.d2]** The half-edges at the target. -/
theorem StruckGraph.at_target (S : StruckGraph Γ f T p q x y a b c g l r) {h : Fin Γ.g.nH} (hh : Γ.g.vtx h = T) :
    h = l ∨ h = Γ.g.pair r := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, -⟩ := hn
  have kv : ∀ {k v}, h = k → Γ.g.vtx k = v → T ≠ v → False := by
    rintro k v rfl rfl h3; exact h3 hh.symm
  rcases (S.half_edges h).2 with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact (kv e S.ax nTx).elim
  · exact (kv e S.legs.Vp.vo nTp).elim
  · exact (kv e S.legs.Vq.vo nTq).elim
  · exact (kv e S.legs.Vp.vg nTp).elim
  · exact .inl e
  · exact (kv e S.ry nTy).elim
  · exact (kv e S.legs.Vp.vi nTp).elim
  · exact (kv e S.legs.Vq.vi nTq).elim
  · exact (kv e S.cy nTy).elim
  · exact (kv e S.legs.Vq.vg nTq).elim
  · exact (kv e S.lx nTx).elim
  · exact .inr e

/-- **[P5.V.d2]** The quark attachment [RG.11.d9] of `{T}` left of the cut. -/
theorem StruckGraph.quarkAttach_left (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sy : Γ.side y = false) : quarkAttach Γ {T} true = {l} := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨-, -, nTx, -⟩, -⟩ := hn
  ext h
  simp only [quarkAttach, CutGraph.attachments, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, -⟩
    refine (S.at_target h1).resolve_right fun e => ?_
    rw [e, Γ.g.pair_invol, S.ry, sy] at h3
    cases h3
  · rintro rfl
    refine ⟨⟨S.lT, ?_, ?_⟩, ?_⟩
    · rw [S.lx]; exact Ne.symm nTx
    · rw [S.lx, sx]
    · rw [S.fl]; trivial

/-- **[P5.V.d2]** The quark attachment [RG.11.d9] of `{T}` right of the cut. -/
theorem StruckGraph.quarkAttach_right (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sy : Γ.side y = false) : quarkAttach Γ {T} false = {Γ.g.pair r} := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨-, -, -, nTy⟩, -⟩ := hn
  ext h
  simp only [quarkAttach, CutGraph.attachments, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, -⟩
    refine (S.at_target h1).resolve_left fun e => ?_
    rw [e, S.lx, sx] at h3
    cases h3
  · rintro rfl
    refine ⟨⟨S.rT, ?_, ?_⟩, ?_⟩
    · rw [Γ.g.pair_invol, S.ry]; exact Ne.symm nTy
    · rw [Γ.g.pair_invol, S.ry, sy]
    · rw [S.legs.wf.dual, S.fr]; trivial

/-- **[P5.V.d2]** `approxTerm {T}` of a term without projections is one term. -/
theorem StruckGraph.approxTerm_target (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sy : Γ.side y = false) (t : Term Γ) : approxTerm {T} t = Finsupp.single (struckTgt t T l r) 1 := by
  unfold approxTerm
  dsimp only
  rw [S.quarkAttach_left sx sy, S.quarkAttach_right sx sy, toList_singleton, toList_singleton]
  rfl

/-- **[P5.V.d2]** The only inflow loop [RG.11.d3] of `{T}` is the struck line's. -/
theorem StruckBasis.inflowLoops_target {R : MomentumRouting Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis R a g jg jt)
    (S : StruckGraph Γ f T p q x y a b c g l r) : inflowLoops R {T} = {jt} := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨-, -, nTx, -⟩, -⟩ := hn
  obtain ⟨c1, c2⟩ := S.leg_coeffs R
  have c3 : R.loopCoeff r = R.loopCoeff a := c2.trans (funext (S.coeffs R).2.2.1)
  ext j
  simp only [inflowLoops, hardAttach, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h, ⟨-, h2⟩, h3⟩
    refine (B.two j).resolve_left ?_
    rintro rfl
    have h4 : R.loopCoeff h j = -R.loopCoeff (Γ.g.pair h) j := by rw [R.pair_loop]; simp
    rcases S.at_target h2 with e | e
    · rw [h4, e, c1, B.ag, neg_zero] at h3; exact h3 rfl
    · rw [h4, e, R.pair_loop, c3, Pi.neg_apply, B.ag, neg_zero, neg_zero] at h3; exact h3 rfl
  · rintro rfl
    refine ⟨Γ.g.pair l, ⟨?_, ?_⟩, ?_⟩
    · rw [S.lx]; exact Ne.symm nTx
    · rw [Γ.g.pair_invol]; exact S.lT
    · rw [R.pair_loop, c1, Pi.neg_apply]
      rcases B.at' with h | h <;> rw [h] <;> decide

/-- **[P5.V.d2]** The hard-part substitution [RG.11.d4] of `{T}` projects the struck line's loop. -/
theorem StruckBasis.hardSub_target {R : MomentumRouting Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis R a g jg jt)
    (S : StruckGraph Γ f T p q x y a b c g l r) : hardSub R {T} = tgtSub jt := by
  funext j k
  simp only [hardSub, tgtSub, B.inflowLoops_target S, mem_singleton]

/-- **[P5.V.d2]** Composition with the identity substitution. -/
theorem MomSub.comp_id (σ : MomSub Γ) : σ.comp (MomSub.id Γ) = σ := by
  funext j k
  simp [MomSub.comp, MomSub.id, apply_ite CompScale.plus, apply_ite CompScale.minus, apply_ite CompScale.perp]

/-- **[P5.V.d2]** The hard-cut coordinate [RG.11.d12] on a virtual cut. -/
theorem StruckRoute.targetLoop {t : Term Γ} {e : Fin Γ.g.nH} {j0 s : Fin Γ.g.loops} (R : StruckRoute t e g j0 s) :
    DISFact.targetLoop t = some s := by
  rw [DISFact.targetLoop, ite_eq_left (by rw [R.reps]; rfl), R.solve]
  rfl

/-- **[P5.V.d2]** The hard-cut coordinate [RG.11.d12] on the real cut. -/
theorem StruckBasis.targetLoop_real {t : Term Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true) (sp : Γ.side p = true)
    (sq : Γ.side q = false) (sy : Γ.side y = false) : DISFact.targetLoop t = some jt := by
  have hl : (cutReps (Γ := Γ)).length ≠ 1 := by
    rcases S.cutReps_real sx sp sq sy with h | h <;> rw [h] <;> simp
  have h1 : GE.tgtLoop t jt = true := by
    rw [GE.tgtLoop, List.any_eq_true]
    refine ⟨l, List.mem_finRange _, ?_⟩
    rw [S.lT, S.kT, (S.leg_coeffs t.route).1]
    rcases B.at' with h | h <;> rw [h] <;> simp
  rw [DISFact.targetLoop, ite_eq_right hl]
  cases h : (List.finRange Γ.g.loops).find? fun j => GE.tgtLoop t j with
  | none => exact absurd h1 (List.find?_eq_none.mp h jt (List.mem_finRange _))
  | some j =>
    have h2 : GE.tgtLoop t j = true := List.find?_some (p := fun j => GE.tgtLoop t j) h
    rcases B.two j with e | e
    · rw [e, B.tgtLoop S] at h2; cases h2
    · rw [e]

/-- **[P5.V.d2] `T_{T}Γ` has the data `TargetTerm`.** `hk` is supplied by `StruckRoute.targetLoop` (virtual cuts) and
`StruckBasis.targetLoop_real`; the routing of `momProj {T} t` is that of `t`. -/
theorem StruckGraph.targetTerm (S : StruckGraph Γ f T p q x y a b c g l r) {t : Term Γ} (E : ExactTerm t)
    {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    (hk : DISFact.targetLoop (momProj {T} t) = some jt) :
    TargetTerm (struckTgt t T l r) T a b c g l r jt := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, -⟩ := hn
  have hl : ∀ {h u w}, Γ.g.vtx h = u → Γ.g.vtx (Γ.g.pair h) = w → T ≠ u → T ≠ w →
      (struckTgt t T l r).lsub h = tgtSub jt := by
    rintro h u w rfl rfl h1 h2
    change (if Γ.g.vtx h ∉ ({T} : Finset (Fin Γ.g.nV)) ∧ Γ.g.vtx (Γ.g.pair h) ∉ ({T} : Finset (Fin Γ.g.nV)) then
      (hardSub t.route {T}).comp (t.lsub h) else t.lsub h) = _
    rw [ite_eq_left ⟨by simpa using Ne.symm h1, by simpa using Ne.symm h2⟩, E.lsub, MomSub.comp_id,
      B.hardSub_target S]
  have hv : (struckTgt t T l r).vsub T = MomSub.id Γ := by
    change (if T ∈ ({T} : Finset (Fin Γ.g.nV)) then t.vsub T else (hardSub t.route {T}).comp (t.vsub T)) = _
    rw [ite_eq_left (mem_singleton_self T), E.vsub]
  have hg : ∀ h, (struckTgt t T l r).gnum h = .feynman := by
    intro h
    unfold struckTgt addPair kGluonsExcept
    dsimp only
    rw [ite_eq_right]
    · exact E.gnum h
    · rintro ⟨h1, h2, -⟩
      simp only [hardAttach, mem_filter, mem_univ, true_and, mem_singleton] at h1
      have h3 : Γ.g.field h = (Γ.g.field (Γ.g.pair h)).dual := by rw [← S.legs.wf.dual, Γ.g.pair_invol]
      rcases S.at_target h1.2 with e | e
      · rw [h3, e, S.fl] at h2; cases h2
      · rw [h3, e, S.legs.wf.dual, S.fr] at h2; cases h2
  have hp : (struckTgt t T l r).pairProj = [.quark l (Γ.g.pair r)] := by
    change (if t.pairProj.isEmpty then [_] else t.pairProj) = _
    rw [E.pair]
    rfl
  exact
  { pdf := E.pdf
    pair := hp
    gnum := hg
    gauge := E.gauge
    ins := E.ins
    la := hl S.ax S.legs.Vp.vi nTx nTp
    lb := hl S.legs.Vp.vo S.legs.Vq.vi nTp nTq
    lc := hl S.legs.Vq.vo S.cy nTq nTy
    lg := hl S.legs.Vp.vg S.legs.Vq.vg nTp nTq
    lg' := hl S.legs.Vq.vg (by rw [Γ.g.pair_invol]; exact S.legs.Vp.vg) nTq nTp
    vT := hv
    blob := E.blob
    hard := hk }

end GE

end DISFact
