import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftChainPt

/-!
# `vertexLeftQ a f`: the pointwise step of the chain pair and `hbar` without hypotheses

Route (Q) of R.15a.3.p3: [R.15a.3.p3.h5zz76]–[R.15a.3.p3.h5zz77] over `vertexLeftQ a f`. The
antiquark case (`a = true`, den lines `6`, `4`, line `8` in place of `5`) is proved top-level; the
dispatchers call the unchanged `vertexLeft` proofs at `a = false`.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

open Filter Topology Polynomial

namespace DISFact

variable {th : QCDTheory}

/-- **[R.15a.3.p3.A6.1]** Over `vertexLeftQ a f`: `ltCoeff` of the lines `h ∈ {2, 4, 6}` of
`t₁ ∈ approxTerm {0, 3} b` at `dir = Pi.single u 1` is the loop coefficient of `u` (no substitution
on these lines). -/
theorem vertexLeftQ_ltCoeff_T1 (a : Bool) (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hbl : ∀ h, b.lsub h = GE.MomSub.id _) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (u : Fin (CtGraphs.vertexLeftQ a f).g.loops) (h : Fin (CtGraphs.vertexLeftQ a f).g.nH)
    (hh : h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ a f).g.nH))) :
    GE.ltCoeff t₁ (Pi.single u 1) h = (b.route.loopCoeff h u : ℂ) := by
  have s1 : t₁.lsub h = GE.MomSub.id _ :=
    (vertexLeftQ_approxTerm_lsub_two_four a f b t₁ h₁ h hh).trans (hbl h)
  obtain ⟨r1, -⟩ := approxTerm_support_fields _ b t₁ h₁
  rw [GE.ltCoeff_eq_sum _ _ _ s1, r1]
  simp [Pi.single_apply]

/-- **[R.15a.3.p3.A6.1]** Antiquark graph: `ltCoeff` of the den lines `6`, `4` of the factor term of
`t₁ ∈ approxTerm {0, 3} b` at `dir = Pi.single 1 1` squares to `1` (loop `1` runs through both lines
with coefficient `1`). -/
theorem antiVertexLeft_ltCoeff_sq_T1V (f : Fin th.nf) {b t₁ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route)
    (hbl : ∀ h, b.lsub h = GE.MomSub.id _) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (j : Fin 2) :
    GE.ltCoeff t₁.factorTerm
        (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1)
        (vertexLeftQDenLines true f j) ^ 2 = 1 := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  obtain ⟨l4, l6⟩ := antiVertexLeft_loopCoeff_six_four f b.route hc0 hc1
  have e : GE.ltCoeff t₁.factorTerm = GE.ltCoeff t₁ := rfl
  rw [e]
  fin_cases j
  · change GE.ltCoeff t₁ _ 6 ^ 2 = 1
    rw [vertexLeftQ_ltCoeff_T1 true f hbl h₁ _ 6 (by simp), l6]
    norm_num
  · change GE.ltCoeff t₁ _ 4 ^ 2 = 1
    rw [vertexLeftQ_ltCoeff_T1 true f hbl h₁ _ 4 (by simp), l4]
    norm_num

/-- **[R.15a.3.p3.h5zz76] The pointwise step for the chain pair, antiquark graph:**
`vertexLeft_chain_three_limits_pt` on `vertexLeftQ true f` (den lines `6`, `4`, line `8` in place of
`5`; good point as in `antiVertexLeft_hbar_chain_ae`), for `Re ε < 1`. -/
theorem antiVertexLeft_chain_three_limits_pt (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ true f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ true f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops)} → LF.Momentum) (lp : ℝ)
    (G : ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        (t₁.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠ 0 ∧
        (t₁.factorTerm.propMom 6 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ≠
          (t₁.factorTerm.propMom 4 (vertexLeftQFrameL true f t₁ bb lp tt m)).plus ∧
        ∀ (dir : Fin (CtGraphs.vertexLeftQ true f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD t₁.factorTerm ⟨dir, vertexLeftQFrameL true f t₁ bb lp tt m, lsq, e⟩ 8 ≠ 0) :
    ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  obtain ⟨-, hc0, hc1⟩ := vertexLeftQ_routing_eq true f hR
  obtain ⟨r1, -, -, -⟩ := approxTerm_support_fields {0, 3} b t₁ h₁
  have er : t₂.route = t₁.route := (vertexLeftQ_chain_fields true f hb h₁ h₂).2.2.2.2.1
  have ek : t₂.kin = t₁.kin := (vertexLeftQ_chain_fields true f hb h₁ h₂).2.2.2.1
  have elp : t₂.leadingPower = t₁.leadingPower :=
    (vertexLeftQ_chain_fields true f hb h₁ h₂).2.2.2.2.2.2.1
  have hfk : t₂.factorTerm.kin = t₁.factorTerm.kin := by simp only [GE.Term.factorTerm, ek, elp]
  have hc0₁ : t₁.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [r1]; exact hc0
  have hc1₁ : t₁.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [r1]; exact hc1
  have hc0₂ : t₂.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1 := by rw [er]; exact hc0₁
  have hc1₂ : t₂.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4 := by rw [er]; exact hc1₁
  let _ := GE.vertexLeftQ_freeUnique true f t₁ hc0₁ hc1₁
  let _ := GE.vertexLeftQ_freeUnique true f t₂ hc0₂ hc1₂
  have hF : vertexLeftQFrameL true f t₁ bb lp 0 0 = (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1) 0 (Function.update (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (((GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops)).1, 0)) 0).1 := by
    unfold vertexLeftQFrameL
    rw [neg_zero]
  obtain ⟨g4, g6, g64, g8⟩ := G 0 0
  rw [hF] at g4 g6 g64 g8
  set H := (GE.hardMap t₁ (Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1) 0 (Function.update (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) (((GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops)).1, 0)) 0).1 with hH
  obtain ⟨l4, l6⟩ := antiVertexLeft_loopCoeff_six_four f _ hc0₁ hc1₁
  have m4 : (4 : Fin (CtGraphs.vertexLeftQ true f).g.nH) ∈
      ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)) := by simp
  have m6 : (6 : Fin (CtGraphs.vertexLeftQ true f).g.nH) ∈
      ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)) := by simp
  have fs : ∀ h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)),
      GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1 = (t₁.route.loopCoeff h (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) : ℝ) := by
    intro h hh
    change GE.freeSlope t₁ h (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) = _
    unfold GE.freeSlope
    rw [(vertexLeftQ_approxTerm_lsub_two_four true f b t₁ h₁ h hh).trans (hl h)]
    simp [GE.MomSub.id, apply_ite GE.CompScale.minus]
  have hfs : ∀ h ∈ ({2, 4, 6} : Finset (Fin (CtGraphs.vertexLeftQ true f).g.nH)),
      GE.freeSlope t₂ h (default : GE.FreeLoop t₂).1 = GE.freeSlope t₁ h (default : GE.FreeLoop t₁).1 :=
    fun h hh => vertexLeftQ_chain_freeSlope true f hR hl hb h₁ h₂ h hh
  have p4 := vertexLeftQ_chain_propMom_four true f hR hl hb h₁ h₂
  have p46 := antiVertexLeft_chain_plus_six_four f hR hl hb h₁ h₂ H
  have p57 := vertexLeftQ_chain_five_seven true f hb h₁ h₂ ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1, H, 0, false⟩ H
  simp only [Bool.cond_true] at p57
  have hd8 : ∀ j k, (b.lsub 8 j k).plus = if j = k then 1 else 0 := fun j k => by
    rw [hl 8]; simp only [GE.MomSub.id]; split_ifs <;> rfl
  have h8p : (t₁.factorTerm.propMom 8 H).perp = 0 := by
    simp [antiVertexLeft_propMom_eight f b hc0 hc1 hd8 t₁ h₁ H, GE.Kin.q, GE.photonMom]
  have h7p : (t₁.factorTerm.propMom 7 H).perp = 0 := by
    simp [vertexLeftQ_propMom_seven true f b hc0 hl t₁ h₁ H, GE.Kin.q, GE.photonMom]
  have hc₁ := antiVertexLeft_ltCoeff_sq_T1V f hR hl h₁
  refine vertexLeftQ_three_limits_chain_re_lt_one true f hR hl hvb hinsb hresb hb hpdf h₁ h₂ hgn (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) rfl (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) bb lp 0) H hH
    (fun j => (t₁.factorTerm.propMom (vertexLeftQDenLines true f j) H).plus *
      GE.freeSlope t₁ (vertexLeftQDenLines true f j) (default : GE.FreeLoop t₁).1)
    (fun j => -(GE.sqD t₁.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1, H, 0, false⟩ (vertexLeftQDenLines true f j)).re)
    (fun j => -(GE.sqD t₂.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1, H, 0, false⟩ (vertexLeftQDenLines true f j)).re)
    ?_ ?_ ?_ _ _ (GE.sqD t₁.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1, H, 0, false⟩ 8) (g8 _ _ _)
    (fun ε => vertexLeftN1k (t₁.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₁.factorTerm.propMom 4 H) t₁.factorTerm.kin.projectorP
        (GE.lcNeg (t₁.factorTerm.propMom 6 H)) (GE.lcNeg (t₁.factorTerm.propMom 8 H)) (t₁.factorTerm.propMom 7 H)
        (GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q
          t₁.kin.i))
    (fun ε => vertexLeftN1k (t₂.factorTerm.kin.charge f) (4 - 2 * ε)
        (t₂.factorTerm.propMom 4 H) t₂.factorTerm.kin.projectorP
        (GE.lcNeg (t₂.factorTerm.propMom 6 H)) (GE.lcNeg (t₂.factorTerm.propMom 8 H)) (t₂.factorTerm.propMom 7 H)
        (GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1) 0 0
        (GE.photonSplit (4 - 2 * ε) t₂.factorTerm.kin.projectorP t₂.factorTerm.kin.q t₂.kin.Q
          t₂.kin.i))
    hc₁ (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    (fun _ => rfl) (fun j => by
      rw [vertexLeftQ_chain_ltCoeff true f hR hl hb h₁ h₂ j]
      exact hc₁ j) ?_ (fun _ => rfl) ?_ ?_ ?_
    (fun _ => rfl) (fun ε => ?_) (fun ε => vertexLeftQ_N1k_coeff_one_T1V true f hR hl h₁ _ 0 _ 0 _ _ _ _ _ _ _)
    (fun ε => vertexLeftQ_N1k_coeff_one_chain true f hR hl hb h₁ h₂ _ 0 _ 0 _ _ _ _ _ _ _) h8p h7p
    (by simp only [Bool.cond_true]; rw [p57.2.1]; exact h8p) (by rw [p57.2.2]; exact h7p)
  · change (t₁.factorTerm.propMom 6 H).plus * GE.freeSlope t₁ 6 (default : GE.FreeLoop t₁).1 ≠ 0
    rw [fs 6 m6, l6]
    simpa using g6
  · change (t₁.factorTerm.propMom 4 H).plus * GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1 ≠ 0
    rw [fs 4 m4, l4]
    simpa using g4
  · change (t₁.factorTerm.propMom 6 H).plus * GE.freeSlope t₁ 6 (default : GE.FreeLoop t₁).1 ≠
      (t₁.factorTerm.propMom 4 H).plus * GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1
    rw [fs 6 m6, fs 4 m4, l6, l4]
    simpa using g64
  · intro j
    fin_cases j
    · change (t₁.factorTerm.propMom 6 H).plus * GE.freeSlope t₁ 6 (default : GE.FreeLoop t₁).1 =
        (t₂.factorTerm.propMom 6 H).plus * GE.freeSlope t₂ 6 (default : GE.FreeLoop t₂).1
      rw [p46.2, hfs 6 m6]
    · change (t₁.factorTerm.propMom 4 H).plus * GE.freeSlope t₁ 4 (default : GE.FreeLoop t₁).1 =
        (t₂.factorTerm.propMom 4 H).plus * GE.freeSlope t₂ 4 (default : GE.FreeLoop t₂).1
      rw [p46.1, hfs 4 m4]
  · simp only [vertexLeftQ_chain_color_target true f hb h₁ h₂]
  · rw [p4 H]
  · change GE.sqD t₁.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1, H, 0, false⟩ 8 = GE.sqD t₂.factorTerm ⟨Pi.single (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ true f).g.loops) 1, H, 0, false⟩ 8
    rw [p57.1]
  · simp only [vertexLeftN1k, GE.lcNeg, hfk, ek, p4 H, p57.2.1, p57.2.2, hfs 4 m4, p46.2]

/-- **[R.15a.3.p3.h5zz76]** `vertexLeft_chain_three_limits_pt` over `vertexLeftQ a f` (good point
`vertexLeftQPlusGood` and `sqD (cond a 8 5) ≠ 0`, as in `vertexLeftQ_hbar_chain_ae`): dispatcher, `a = false`
is `vertexLeft_chain_three_limits_pt`, `a = true` is `antiVertexLeft_chain_three_limits_pt`. -/
theorem vertexLeftQ_chain_three_limits_pt (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support)
    (bb : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops)} → LF.Momentum) (lp : ℝ)
    (G : ∀ (tt : ℝ) (m : GE.FreeLoop t₁ → ℝ),
        vertexLeftQPlusGood a f t₁.factorTerm (vertexLeftQFrameL a f t₁ bb lp tt m) ∧
        ∀ (dir : Fin (CtGraphs.vertexLeftQ a f).g.loops → ℤ) (lsq : ℝ) (e : Bool),
          GE.sqD t₁.factorTerm ⟨dir, vertexLeftQFrameL a f t₁ bb lp tt m, lsq, e⟩ (cond a 8 5) ≠ 0) :
    ∃ L A : ℂ → ℂ,
        (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
        (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s - L ε))
          atTop (𝓝 (A ε))) ∧
        ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s -
          GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) := by
  cases a
  · refine vertexLeft_chain_three_limits_pt f hR hl hvb hinsb hresb hb hpdf hgn h₁ h₂ bb lp fun tt m => ?_
    obtain ⟨⟨g4, g2, g24⟩, g5⟩ := G tt m
    exact ⟨g4, g2, g24, g5⟩
  · refine antiVertexLeft_chain_three_limits_pt f hR hl hvb hinsb hresb hb hpdf hgn h₁ h₂ bb lp fun tt m => ?_
    obtain ⟨⟨g4, g6, g64⟩, g8⟩ := G tt m
    exact ⟨g4, g6, g64, g8⟩

/-- **[R.15a.3.p3.h5zz77] `hbar` for the chain pair over `vertexLeftQ a f`** (UV loop `1`, no
good-point hypothesis, `Re ε < 1`): [R.15a.3.p3.h5zz71] `vertexLeftQ_hbar_chain_ae` ∘
[R.15a.3.p3.h5zz76] `vertexLeftQ_chain_three_limits_pt`. -/
theorem vertexLeftQ_hbar_chain (a : Bool) (f : Fin th.nf) {b t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0} t₁).support) :
    ∀ᵐ bb ∂(GE.pinMeasure fun k : {k // k ≠ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops)} => GE.pinPlus t₁ k.1), ∀ᵐ lp : ℝ,
      ∃ L A : ℂ → ℂ,
          (∀ ε : ℂ, ε.re < 1 → Tendsto (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε) atTop (𝓝 (L ε))) ∧
          (∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s - L ε))
            atTop (𝓝 (A ε))) ∧
          ∀ ε : ℂ, ε.re < 1 → Tendsto (fun s : ℝ => (s : ℂ) * (GE.uvBarInputPlus t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s -
            GE.uvBarInputPlus t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) (GE.withHard (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) bb lp 0) ε s)) atTop (𝓝 0) :=
  vertexLeftQ_hbar_chain_ae a f hR hl hb h₁ h₂ fun bb lp G =>
    vertexLeftQ_chain_three_limits_pt a f hR hl hvb hinsb hresb hb hpdf hgn h₁ h₂ bb lp G

/-- **[R.15a.3.p3.h5zz77]** `vertexLeft_chain_uvSubValueD_T1_loop` over `vertexLeftQ a f`: for
`t₀, t₁ ∈ T_{0,3} b` and `t₂ ∈ T_{0} t₀`, `uvSubValuePlusD D t₁ 1 = uvSubValuePlusD D t₂ 1` for `Re ε < 1`. -/
theorem vertexLeftQ_chain_uvSubValueD_T1_loop (D : DimReg) (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) ε = uvSubValuePlusD D t₂ (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) ε := by
  obtain rfl : t₀ = t₁ := by
    have e₁ := (vertexLeftQ_approxTerm a f b).2
    have h₀' := h₀
    have h₁' := h₁
    rw [e₁, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h₀' h₁'
    rw [h₀', h₁']
  exact vertexLeftQ_chain_uvSubValuePlusD_T1 D a f h₀ h₀ h₂ _
    (vertexLeftQ_hbar_chain a f hR hl hvb hinsb hresb hb hpdf hgn h₀ h₂) ε hε

/-- **[R.15a.3.p3.h5zz52]** `vertexLeft_uvSubsOf_loop` over `vertexLeftQ a f`: every entry of
`uvSubsOf R` has loop `1`. -/
theorem vertexLeftQ_uvSubsOf_loop (a : Bool) (f : Fin th.nf) {R : GE.MomentumRouting (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some R) {e : GE.UVSub (CtGraphs.vertexLeftQ a f)}
    (he : e ∈ GE.uvSubsOf R) : e.loop = (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) := by
  obtain ⟨-, hc0, -⟩ := vertexLeftQ_routing_eq a f hR
  by_contra hne
  have hlt : e.loop.val < 2 := by simpa [FGraph.loops] using e.loop.isLt
  have h0 : e.loop = ⟨0, by simp [FGraph.loops]⟩ := by
    rw [Fin.ext_iff] at hne ⊢
    simp only at hne ⊢
    omega
  have hcoef : R.loopCoeff 1 e.loop ≠ 0 := by
    rw [h0, ← hc0, R.coord_loop]
    simp
  have ht := GE.uvSubsOf_loop_ne_target (GE.vertexLeftQ_isDIS a f).1.wf R he hcoef
  cases a <;> simp (config := {decide := true}) at ht

/-- **[R.15a.3.p3.h5zz77]** `vertexLeft_chain_uvSubValueD_T1_uvSubs` over `vertexLeftQ a f`: the
h5zz61 pair at every UV subtraction `e ∈ uvSubsOf` of the routing. -/
theorem vertexLeftQ_chain_uvSubValueD_T1_uvSubs (D : DimReg) (a : Bool) (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeftQ a f)}
    (hR : GE.routing (CtGraphs.vertexLeftQ a f) = some b.route) (hl : ∀ h, b.lsub h = GE.MomSub.id _)
    (hvb : ∀ v, b.vsub v = GE.MomSub.id _) (hinsb : ∀ h, b.ins h = 1) (hresb : ∀ e, b.res e = none)
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (hgn : b.gnum 4 ≠ .kGluon)
    (h₀ : t₀ ∈ (approxTerm {0, 3} b).support) (h₁ : t₁ ∈ (approxTerm {0, 3} b).support)
    (h₂ : t₂ ∈ (approxTerm {0} t₀).support) {e : GE.UVSub (CtGraphs.vertexLeftQ a f)}
    (he : e ∈ GE.uvSubsOf b.route) (ε : ℂ) (hε : ε.re < 1) :
    uvSubValuePlusD D t₁ e.loop ε = uvSubValuePlusD D t₂ e.loop ε := by
  rw [vertexLeftQ_uvSubsOf_loop a f hR he]
  exact vertexLeftQ_chain_uvSubValueD_T1_loop D a f hR hl hvb hinsb hresb hb hpdf hgn h₀ h₁ h₂ ε hε

end DISFact
