import DISFact.Assembly.WitnessStruckVirtual
import DISFact.Assembly.OrderOneCutRouting

/-!
# The routing hypotheses of the three struck-line cuts [P5.V.d2] (B99 (A))

`StruckBasis`: the two loop momenta are, up to sign, the gluon's and the struck line's (the quark-lines-first routing
[GE.7b6]: the gluon and one target leg are the chords). From it: the cut lines, one solve loop on the virtual cuts
(`StruckBasis.route_left`, `route_right`), two on the real cut (`solveLoops_struck_real`), and minors `±1`.
-/

namespace DISFact

namespace GE

open Finset

variable {nf : ℕ} {Γ : CutGraph nf} {f : Fin nf} {T p q x y : Fin Γ.g.nV} {a b c g l r : Fin Γ.g.nH}

/-- **[P5.V.d2]** The common constant of the three cuts. -/
noncomputable def struckC (Γ : CutGraph nf) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ((4 * Real.pi) ^ 2 / (12 ^ 4 * 32 ^ 2))

/-- **[P5.V.d2]** The loop momenta are the gluon's (`jg`) and the struck line's (`jt`), up to sign. -/
structure StruckBasis (R : MomentumRouting Γ) (a g : Fin Γ.g.nH) (jg jt : Fin Γ.g.loops) : Prop where
  two : ∀ j, j = jg ∨ j = jt
  ne : jg ≠ jt
  gg : R.loopCoeff g jg = 1 ∨ R.loopCoeff g jg = -1
  gt : R.loopCoeff g jt = 0
  ag : R.loopCoeff a jg = 0
  at' : R.loopCoeff a jt = 1 ∨ R.loopCoeff a jt = -1

/-- **[P5.V.d2]** `StruckBasis` from the coordinate half-edges: one on the gluon, one on a target leg. -/
theorem StruckGraph.basis_of_coord (S : StruckGraph Γ f T p q x y a b c g l r) (R : MomentumRouting Γ)
    {jg jt : Fin Γ.g.loops} (two : ∀ j, j = jg ∨ j = jt) (ne : jg ≠ jt)
    (hg : R.coord jg = g ∨ R.coord jg = Γ.g.pair g)
    (ht : R.coord jt = l ∨ R.coord jt = Γ.g.pair l ∨ R.coord jt = r ∨ R.coord jt = Γ.g.pair r) :
    StruckBasis R a g jg jt := by
  obtain ⟨c1, c2⟩ := S.leg_coeffs R
  have c3 : R.loopCoeff r = R.loopCoeff a := c2.trans (funext (S.coeffs R).2.2.1)
  have sg := R.coord_loop jg
  have st := R.coord_loop jt
  have G : ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ j, R.loopCoeff g j = u * (Pi.single jg 1 : Fin Γ.g.loops → ℤ) j := by
    rcases hg with e | e
    · exact ⟨1, .inl rfl, fun j => by rw [← sg, e, one_mul]⟩
    · exact ⟨-1, .inr rfl, fun j => by rw [← sg, e, R.pair_loop]; simp⟩
  have A : ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ j, R.loopCoeff a j = u * (Pi.single jt 1 : Fin Γ.g.loops → ℤ) j := by
    rcases ht with e | e | e | e
    · exact ⟨1, .inl rfl, fun j => by rw [← st, e, c1, one_mul]⟩
    · exact ⟨-1, .inr rfl, fun j => by rw [← st, e, R.pair_loop, c1]; simp⟩
    · exact ⟨1, .inl rfl, fun j => by rw [← st, e, c3, one_mul]⟩
    · exact ⟨-1, .inr rfl, fun j => by rw [← st, e, R.pair_loop, c3]; simp⟩
  obtain ⟨u, hu, hG⟩ := G
  obtain ⟨v, hv, hA⟩ := A
  refine ⟨two, ne, ?_, ?_, ?_, ?_⟩
  · rw [hG, Pi.single_eq_same, mul_one]; exact hu
  · rw [hG, Pi.single_eq_of_ne ne.symm, mul_zero]
  · rw [hA, Pi.single_eq_of_ne ne, mul_zero]
  · rw [hA, Pi.single_eq_same, mul_one]; exact hv

/-- **[P5.V.d2]** The twelve half-edges, with their fields and vertices. -/
theorem StruckGraph.half_edges (S : StruckGraph Γ f T p q x y a b c g l r) (h : Fin Γ.g.nH) :
    (Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f ∨ Γ.g.field h = .gluon) ∧
    ((h = a ∨ h = b ∨ h = c ∨ h = g ∨ h = l ∨ h = r) ∨
      (h = Γ.g.pair a ∨ h = Γ.g.pair b ∨ h = Γ.g.pair c ∨ h = Γ.g.pair g ∨ h = Γ.g.pair l ∨
        h = Γ.g.pair r)) := by
  have hp : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → h = Γ.g.pair k := by
    rintro k rfl; rw [Γ.g.pair_invol]
  have hd : ∀ {k : Fin Γ.g.nH}, Γ.g.pair h = k → Γ.g.field h = (Γ.g.field k).dual := by
    rintro k rfl; rw [← S.legs.wf.dual, Γ.g.pair_invol]
  rcases S.lines h with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact ⟨.inl (e ▸ S.legs.fa), by simp [e]⟩
  · exact ⟨.inl (e ▸ S.legs.Vp.fo), by simp [e]⟩
  · exact ⟨.inl (e ▸ S.legs.Vq.fo), by simp [e]⟩
  · exact ⟨.inr (.inr (e ▸ S.legs.Vp.fg)), by simp [e]⟩
  · exact ⟨.inl (e ▸ S.fl), by simp [e]⟩
  · exact ⟨.inl (e ▸ S.fr), by simp [e]⟩
  · exact ⟨.inr (.inl (by rw [hd e, S.legs.fa]; rfl)), .inr (.inl (hp e))⟩
  · exact ⟨.inr (.inl (by rw [hd e, S.legs.Vp.fo]; rfl)), .inr (.inr (.inl (hp e)))⟩
  · exact ⟨.inr (.inl (by rw [hd e, S.legs.Vq.fo]; rfl)), .inr (.inr (.inr (.inl (hp e))))⟩
  · exact ⟨.inr (.inr (by rw [hd e, S.legs.Vp.fg]; rfl)), .inr (.inr (.inr (.inr (.inl (hp e)))))⟩
  · exact ⟨.inr (.inl (by rw [hd e, S.fl]; rfl)), .inr (.inr (.inr (.inr (.inr (.inl (hp e))))))⟩
  · exact ⟨.inr (.inl (by rw [hd e, S.fr]; rfl)), .inr (.inr (.inr (.inr (.inr (.inr (hp e))))))⟩

/-- **[P5.V.d2]** No eikonal line. -/
theorem StruckGraph.not_eikonal (S : StruckGraph Γ f T p q x y a b c g l r) (h : Fin Γ.g.nH) :
    Γ.g.field h ≠ .eikonal := by
  rcases (S.half_edges h).1 with e | e | e <;> rw [e] <;> simp

/-- **[P5.V.d2]** No eikonal-cut loop. -/
theorem StruckGraph.eikCoord (S : StruckGraph Γ f T p q x y a b c g l r) (R : MomentumRouting Γ)
    (j : Fin Γ.g.loops) : GE.eikCoord R j = false := by
  simp [GE.eikCoord, S.not_eikonal]

set_option maxHeartbeats 3200000 in
/-- **[P5.V.d2]** The cut test of [GE.E14f] on every half-edge, `x` left and `y` right of the cut. -/
theorem StruckGraph.cutRep_iff (S : StruckGraph Γ f T p q x y a b c g l r)
    (sx : Γ.side x = true) (sy : Γ.side y = false) (hpq : Γ.side q = true → Γ.side p = true)
    (h : Fin Γ.g.nH) :
    (Canon.isCut Γ h && Γ.side (Γ.g.vtx h) && Γ.g.field h != .eikonal) = true ↔
      (h = a ∧ Γ.side p = false) ∨ (h = b ∧ Γ.side p = true ∧ Γ.side q = false) ∨
      (h = g ∧ Γ.side p = true ∧ Γ.side q = false) ∨ (h = c ∧ Γ.side q = true) := by
  have hn := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨nTp, nTq, nTx, nTy⟩, ⟨npq, npx, npy⟩, ⟨nqx, nqy⟩, nxy⟩ := hn
  have nab : a ≠ b := fun e => npx (by rw [← S.legs.Vp.vo, ← e, S.ax])
  have nac : a ≠ c := fun e => nqx (by rw [← S.legs.Vq.vo, ← e, S.ax])
  have nag : a ≠ g := fun e => npx (by rw [← S.legs.Vp.vg, ← e, S.ax])
  have nbc : b ≠ c := fun e => npq (by rw [← S.legs.Vp.vo, e, S.legs.Vq.vo])
  have ncg : c ≠ g := fun e => npq (by rw [← S.legs.Vp.vg, ← e, S.legs.Vq.vo])
  have nbg : b ≠ g := fun e => by
    have h1 := S.legs.Vp.fo
    rw [e, S.legs.Vp.fg] at h1; cases h1
  have fq : ∀ {k k' : Fin Γ.g.nH}, Γ.g.field k = .quark f → Γ.g.field k' = .quark f → Γ.g.pair k ≠ k' := by
    intro k k' h1 h2 e
    have h3 := S.legs.wf.dual k
    rw [e, h1, h2] at h3; cases h3
  have fqg : ∀ {k : Fin Γ.g.nH}, Γ.g.field k = .quark f → Γ.g.pair k ≠ g := by
    intro k h1 e
    have h3 := S.legs.wf.dual k
    rw [e, h1, S.legs.Vp.fg] at h3; cases h3
  have gq : ∀ {k : Fin Γ.g.nH}, Γ.g.field k = .quark f → Γ.g.pair g ≠ k := by
    intro k h1 e
    have h3 := S.legs.wf.dual g
    rw [e, h1, S.legs.Vp.fg] at h3; cases h3
  have ngg : Γ.g.pair g ≠ g := fun e => npq (by rw [← S.legs.Vp.vg, ← e, S.legs.Vq.vg])
  have nl : ∀ {k : Fin Γ.g.nH}, Γ.g.vtx k ≠ T → l ≠ k := fun hk e => hk (by rw [← e, S.lT])
  have vtx := And.intro S.ax S.cy
  have k1 := S.legs.Vp.kind
  have k2 := S.legs.Vq.kind
  have eik := S.not_eikonal h
  have fa := S.legs.fa
  have fb := S.legs.Vp.fo
  have fc := S.legs.Vq.fo
  have nla : l ≠ a := nl (by rw [S.ax]; exact Ne.symm nTx)
  have nlb : l ≠ b := nl (by rw [S.legs.Vp.vo]; exact Ne.symm nTp)
  have nlc : l ≠ c := nl (by rw [S.legs.Vq.vo]; exact Ne.symm nTq)
  have nlg : l ≠ g := nl (by rw [S.legs.Vp.vg]; exact Ne.symm nTp)
  have nr : ∀ {k : Fin Γ.g.nH}, Γ.g.vtx k ≠ y → r ≠ k := fun hk e => hk (by rw [← e, S.ry])
  have nra : r ≠ a := nr (by rw [S.ax]; exact nxy)
  have nrb : r ≠ b := nr (by rw [S.legs.Vp.vo]; exact npy)
  have nrc : r ≠ c := nr (by rw [S.legs.Vq.vo]; exact nqy)
  have nrg : r ≠ g := nr (by rw [S.legs.Vp.vg]; exact npy)
  have pla : Γ.g.pair l ≠ a := fq S.fl fa
  have plb : Γ.g.pair l ≠ b := fq S.fl fb
  have plc : Γ.g.pair l ≠ c := fq S.fl fc
  have plg : Γ.g.pair l ≠ g := fqg S.fl
  have pra : Γ.g.pair r ≠ a := fq S.fr fa
  have prb : Γ.g.pair r ≠ b := fq S.fr fb
  have prc : Γ.g.pair r ≠ c := fq S.fr fc
  have prg : Γ.g.pair r ≠ g := fqg S.fr
  have nba := nab.symm
  have nca := nac.symm
  have nga := nag.symm
  have ncb := nbc.symm
  have ngc := ncg.symm
  have ngb := nbg.symm
  rcases (S.half_edges h).2 with (e | e | e | e | e | e) | (e | e | e | e | e | e) <;> subst e <;>
    cases hsp : Γ.side p <;> cases hsq : Γ.side q <;>
    simp_all [Canon.isCut, Γ.g.pair_invol, S.ax, S.cy, S.legs.Vp.vi, S.legs.Vp.vo, S.legs.Vp.vg,
      S.legs.Vq.vi, S.legs.Vq.vo, S.legs.Vq.vg, S.kx, S.ky, S.kT, S.lT, S.lx, S.ry, S.rT]

/-- **[P5.V.d2]** The cut line with the loop left of the cut. -/
theorem StruckGraph.cutReps_left (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sp : Γ.side p = true) (sq : Γ.side q = true) (sy : Γ.side y = false) :
    cutReps (Γ := Γ) = [c] := by
  have h := S.cutRep_iff sx sy (fun _ => sp)
  refine filter_finRange_eq_singleton _ c ((h c).mpr (by simp [sq])) fun w hw => ?_
  simpa [sp, sq] using (h w).mp hw

/-- **[P5.V.d2]** The cut line with the loop right of the cut. -/
theorem StruckGraph.cutReps_right (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sp : Γ.side p = false) (sq : Γ.side q = false) (sy : Γ.side y = false) :
    cutReps (Γ := Γ) = [a] := by
  have h := S.cutRep_iff sx sy (fun e => by rw [sq] at e; cases e)
  refine filter_finRange_eq_singleton _ a ((h a).mpr (by simp [sp])) fun w hw => ?_
  simpa [sp, sq] using (h w).mp hw

/-- **[P5.V.d2]** The gluon loop does not reach the target. -/
theorem StruckBasis.tgtLoop {t : Term Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    (S : StruckGraph Γ f T p q x y a b c g l r) : GE.tgtLoop t jg = false := by
  obtain ⟨c1, c2⟩ := S.leg_coeffs t.route
  have c3 : t.route.loopCoeff r = t.route.loopCoeff a := c2.trans (funext (S.coeffs t.route).2.2.1)
  rw [GE.tgtLoop, List.any_eq_false]
  intro h _ hh
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hh
  obtain ⟨hk, hc⟩ := hh
  apply hc
  have kv : ∀ {k v}, h = k → Γ.g.vtx k = v → Γ.g.kind v ≠ .target → False := by
    rintro k v rfl rfl h3; exact h3 hk
  have nx : Γ.g.kind x ≠ .target := by rw [S.kx]; simp
  have ny : Γ.g.kind y ≠ .target := by rw [S.ky]; simp
  have np : Γ.g.kind p ≠ .target := by rw [S.legs.Vp.kind]; simp
  have nq : Γ.g.kind q ≠ .target := by rw [S.legs.Vq.kind]; simp
  rcases (S.half_edges h).2 with (e | e | e | e | e | e) | (e | e | e | e | e | e)
  · exact (kv e S.ax nx).elim
  · exact (kv e S.legs.Vp.vo np).elim
  · exact (kv e S.legs.Vq.vo nq).elim
  · exact (kv e S.legs.Vp.vg np).elim
  · rw [e, c1]; exact B.ag
  · exact (kv e S.ry ny).elim
  · exact (kv e S.legs.Vp.vi np).elim
  · exact (kv e S.legs.Vq.vi nq).elim
  · exact (kv e S.cy ny).elim
  · exact (kv e S.legs.Vq.vg nq).elim
  · exact (kv e S.lx nx).elim
  · rw [e, t.route.pair_loop, c3, Pi.neg_apply, B.ag, neg_zero]

/-- **[P5.V.d2]** The routing data of a virtual cut, `e` its cut line. -/
theorem StruckBasis.route {t : Term Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    (S : StruckGraph Γ f T p q x y a b c g l r) {e : Fin Γ.g.nH}
    (he : t.route.loopCoeff e = t.route.loopCoeff a) (hc : cutReps (Γ := Γ) = [e]) :
    StruckRoute t e g jg jt := by
  have h1 : t.route.loopCoeff e jt ≠ 0 := by
    rw [he]; rcases B.at' with h | h <;> rw [h] <;> decide
  obtain ⟨j, hj, hj'⟩ := OrderOne.exists_solveLoops_single t hc (S.eikCoord t.route) ⟨jt, h1⟩
  have hjt : j = jt := by
    rcases B.two j with h | h
    · rw [h, he, B.ag] at hj'; exact absurd rfl hj'
    · exact h
  refine ⟨B.two, B.ne, hc, by rw [hj, hjt], h1, ?_, B.tgtLoop S, S.eikCoord _ _⟩
  rw [he, B.ag, B.gt, mul_zero, sub_zero, ← he]
  refine mul_ne_zero h1 ?_
  rcases B.gg with h | h <;> rw [h] <;> decide

/-- **[P5.V.d2]** The minor of a virtual cut is `±1`. -/
theorem StruckBasis.abs_minor {t : Term Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    {e : Fin Γ.g.nH} (he : t.route.loopCoeff e = t.route.loopCoeff a) :
    |(struckMinor t e g jg jt : ℝ)| = 1 := by
  rw [struckMinor, he, B.ag, B.gt]
  rcases B.gg with h | h <;> rcases B.at' with h' | h' <;> rw [h, h'] <;> norm_num

/-! ### The real cut -/

/-- **[P5.V.d2]** The two cut lines of the real cut. -/
theorem StruckGraph.cutReps_real (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true)
    (sp : Γ.side p = true) (sq : Γ.side q = false) (sy : Γ.side y = false) :
    cutReps (Γ := Γ) = [b, g] ∨ cutReps (Γ := Γ) = [g, b] := by
  have h := S.cutRep_iff sx sy (fun _ => sp)
  have hm : ∀ w, w ∈ cutReps (Γ := Γ) ↔ w = b ∨ w = g := by
    intro w
    rw [cutReps, List.mem_filter, h w]
    simp [sp, sq, List.mem_finRange]
  have hnd : (cutReps (Γ := Γ)).Nodup := (List.nodup_finRange _).filter _
  have nbg : b ≠ g := fun e => by
    have h1 := S.legs.Vp.fo
    rw [e, S.legs.Vp.fg] at h1; cases h1
  have hperm : (cutReps (Γ := Γ)).Perm [b, g] :=
    (List.perm_ext_iff_of_nodup hnd (by simp [nbg])).mpr (by simpa using hm)
  match hl : cutReps (Γ := Γ), hperm, hm with
  | [], hp, _ => exact absurd hp.length_eq (by simp)
  | [_], hp, _ => exact absurd hp.length_eq (by simp)
  | [u, v], hp, hm' =>
    rw [hl] at hnd
    have huv : u ≠ v := by simpa using hnd
    have h1 := (hm' u).mp (by simp)
    have h2 := (hm' v).mp (by simp)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl huv
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl huv
  | _ :: _ :: _ :: _, hp, _ => exact absurd hp.length_eq (by simp)

/-- **[P5.V.d2]** A `2 × 2` cut matrix. -/
theorem cutMat_det_two (t : Term Γ) {u v : Fin Γ.g.nH} {i j : Fin Γ.g.loops}
    (hc : cutReps (Γ := Γ) = [u, v]) (hs : solveLoops t = [i, j]) :
    (cutMat t).det = (t.route.loopCoeff u i : ℝ) * t.route.loopCoeff v j -
      t.route.loopCoeff u j * t.route.loopCoeff v i := by
  have hn : 2 = (cutReps (Γ := Γ)).length := by rw [hc]; rfl
  rw [← Matrix.det_submatrix_equiv_self (finCongr hn) (cutMat t), Matrix.det_fin_two]
  simp [cutMat, hs, hc]

/-- **[P5.V.d2]** On the real cut two solve loops leave no free loop, and the cut matrix has determinant `±1`. -/
theorem StruckBasis.real {t : Term Γ} {jg jt : Fin Γ.g.loops} (B : StruckBasis t.route a g jg jt)
    (S : StruckGraph Γ f T p q x y a b c g l r) (sx : Γ.side x = true) (sp : Γ.side p = true)
    (sq : Γ.side q = false) (sy : Γ.side y = false) (hlen : (solveLoops t).length = 2) :
    IsEmpty (FreeLoop t) ∧ |(cutMat t).det| = 1 := by
  have hnd := (solveLoops_nodup_length t).1
  have hs : solveLoops t = [jg, jt] ∨ solveLoops t = [jt, jg] := by
    match hl : solveLoops t, hlen with
    | [u, v], _ =>
      rw [hl] at hnd
      have huv : u ≠ v := by simpa using hnd
      rcases B.two u with rfl | rfl <;> rcases B.two v with rfl | rfl
      · exact absurd rfl huv
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd rfl huv
  refine ⟨⟨fun ⟨j, hj⟩ => ?_⟩, ?_⟩
  · rcases B.two j with h | h <;> rcases hs with h' | h' <;> simp [cutLoop, h, h'] at hj
  · have hb : ∀ j, (t.route.loopCoeff b j : ℝ) = t.route.loopCoeff a j - t.route.loopCoeff g j := by
      intro j
      rw [(S.coeffs t.route).1 j]; push_cast; ring
    rcases S.cutReps_real sx sp sq sy with hc | hc <;> rcases hs with h' | h' <;>
      rw [cutMat_det_two t hc h', hb, hb, B.ag, B.gt] <;>
      rcases B.gg with h | h <;> rcases B.at' with h'' | h'' <;> rw [h, h''] <;> norm_num

/-- **[P5.V.d2]** The solve loops [GE.E14g] of the real cut are both loops, for every labelling: in the greedy list
[GE.E14g5] the gluon's line is a coordinate, the quark's is not; a candidate [GE.E14g7] has one loop per cut line. -/
theorem StruckBasis.solveLoops_length {t : Term Γ} {jg jt : Fin Γ.g.loops}
    (B : StruckBasis t.route a g jg jt) (S : StruckGraph Γ f T p q x y a b c g l r)
    (sx : Γ.side x = true) (sp : Γ.side p = true) (sq : Γ.side q = false) (sy : Γ.side y = false)
    (hcg : t.route.coord jg = g ∨ t.route.coord jg = Γ.g.pair g)
    (hct : t.route.coord jt ≠ b ∧ t.route.coord jt ≠ Γ.g.pair b) : (solveLoops t).length = 2 := by
  have he := S.eikCoord t.route
  have g1 : t.route.loopCoeff g jg ≠ 0 := by rcases B.gg with h | h <;> rw [h] <;> decide
  have b1 : t.route.loopCoeff b jt ≠ 0 := by
    have h1 := (S.coeffs t.route).1 jt
    rw [B.gt, add_zero] at h1
    rw [← h1]; rcases B.at' with h | h <;> rw [h] <;> decide
  have nbg : b ≠ g := fun e => by
    have h1 := S.legs.Vp.fo
    rw [e, S.legs.Vp.fg] at h1; cases h1
  have nbg' : b ≠ Γ.g.pair g := fun e => by
    have h1 := S.legs.Vp.fo
    rw [e, S.legs.wf.dual, S.legs.Vp.fg] at h1; cases h1
  have nbg'' : Γ.g.pair b ≠ g := fun e => nbg' (by rw [← e, Γ.g.pair_invol])
  have nbg3 : Γ.g.pair b ≠ Γ.g.pair g := fun e => nbg (by
    have := congrArg Γ.g.pair e; rwa [Γ.g.pair_invol, Γ.g.pair_invol] at this)
  have hG : coordLoop t g = some jg := by
    cases h : coordLoop t g with
    | none =>
      rw [coordLoop, List.find?_eq_none] at h
      exact absurd (by simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq, he]
                       exact ⟨⟨g1, rfl⟩, hcg⟩) (h jg (List.mem_finRange _))
    | some j =>
      have h2 := List.find?_some h
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      rcases B.two j with e | e
      · rw [e]
      · rw [e, B.gt] at h2; exact absurd rfl h2.1.1
  have hB : coordLoop t b = none := by
    rw [coordLoop, List.find?_eq_none]
    intro j _ h2
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h2
    rcases B.two j with e | e <;> rw [e] at h2
    · rcases hcg with h3 | h3 <;> rw [h3] at h2 <;> rcases h2.2 with h4 | h4
      exacts [nbg h4.symm, nbg'' h4.symm, nbg' h4.symm, nbg3 h4.symm]
    · rcases h2.2 with h4 | h4
      exacts [hct.1 h4, hct.2 h4]
  have hF : ∀ acc : List (Fin Γ.g.loops), jt ∉ acc →
      (solveStep t [jg] acc b).length = acc.length + 1 := by
    intro acc hacc
    rw [solveStep, hB]
    dsimp only
    cases h : (List.finRange Γ.g.loops).find? (fun j => t.route.loopCoeff b j != 0 &&
        !acc.contains j && !([jg] : List _).contains j && !GE.eikCoord t.route j) with
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (by simp [b1, hacc, he, B.ne.symm]) (h jt (List.mem_finRange _))
    | some j => simp
  rcases solveLoops_cases t with hs | hs
  swap
  · rw [(List.mem_sublistsLen.1 hs).2]
    rcases S.cutReps_real sx sp sq sy with hc | hc <;> rw [hc] <;> rfl
  rw [hs]
  unfold solveLoopsGreedy
  rcases S.cutReps_real sx sp sq sy with hc | hc
  · rw [hc]
    simp only [List.filterMap_cons, hB, hG, List.filterMap_nil, List.foldl_cons, List.foldl_nil]
    have h1 := hF [] (by simp)
    have h2 : jg ∉ solveStep t [jg] [] b := by
      rcases solveStep_cases t [jg] [] b with h3 | ⟨j, -, h3⟩
      · rw [h3]; simp
      · rw [h3]
        intro h4
        have h5' : jg = j := by simpa using h4
        have h5 : j = jg := h5'.symm
        rw [solveStep, hB] at h3
        dsimp only at h3
        split at h3
        · rename_i j' hj'
          have h6 := List.find?_some hj'
          have h7 : j' = j := by simpa using h3
          rw [h7, h5] at h6
          simp at h6
        · simp at h3
    rw [solveStep, hG]
    dsimp only
    rw [ite_eq_right (by simpa using h2), List.length_append, h1]
    rfl
  · rw [hc]
    simp only [List.filterMap_cons, hB, hG, List.filterMap_nil, List.foldl_cons, List.foldl_nil]
    have h1 : solveStep t [jg] [] g = [jg] := by
      rw [solveStep, hG]; simp
    rw [h1, hF [jg] (by simp [B.ne.symm])]
    rfl

end GE

end DISFact
