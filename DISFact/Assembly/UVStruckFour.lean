import DISFact.Assembly.UVStruckForm

/-!
# [R.15a.3.p3.s54]–[R.15a.3.p3.s59] The UV pole of the four virtual cuts of the struck line (B95)

`StruckInput` [R.15a.3.p3.s27] with `c = −16 π³ Q_f²` and `B`, `B₀` the integrands of the Born handbag and of its `T₀`
term [R.15a.3.p3.s52], for `seG f left a` (loop on either side of the cut, both flows), and the value from it.
-/

namespace DISFact

open CtGraphs GE MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s54]** The label sum of the four graphs ([R.15a.3.p3.s48], [R.15a.3.p3.s49]). -/
theorem seG_sum_amp (f : Fin th.nf) (left a : Bool) (t t' : Term (seG f left a)) (hb : t.blobMap = none)
    (L : FullLoop (seG f left a)) (m : LC) (h0 : t.vertexMom (0 : Fin 12) L = m) (h1 : t.vertexMom (1 : Fin 12) L = lcNeg m)
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (seG f left a) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        N (spin4 ((seG f left a).g.field (cond a 1 0 : Fin 12)) (σ (cond a 1 0 : Fin 12)).1)
          (spin4 ((seG f left a).g.field (cond a 0 1 : Fin 12)) (σ (cond a 0 1 : Fin 12)).1) =
      FR.CF * ampFun a t.kin f m N := by
  cases a
  · exact sA_sum_amp f left t t' hb L m h0 h1 N
  · exact sQ_sum_amp f left t t' hb L m h0 h1 N

/-- **[R.15a.3.p3.s55]** The pre-integrand of the residue term on the four graphs, labels summed. -/
theorem seG_pre_exact {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) (hp : t.pairProj = []) (hpdf : t.kin.pdf = none)
    (hft : t.factorTerm = t) (hins : ∀ h, t.ins h = 1) (hres : t.res = seRules f left a) (hg : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none) (hl : ∀ h h' : Fin 12, t.lsub h = t.lsub h')
    (H : HardSplit (seG f left a)) (η : ℝ) (m : LC) (hx : H.extra = true) (hl0 : H.lsq = 0)
    (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η 4 = seDen t H η * struckFun a t.kin f m (DiracModel4.γ (cvec (t.propMom (6 : Fin 12) H.loops))) := by
  have key := (seG_struckChain f left a).pre_none hp hpdf (seG_gluonTermsD t.factorTerm H η hg hξ).choose_spec
    (seG_chain_four t.factorTerm H hx hl0 η hins hres (hl 8 4) (hl 9 6))
  rw [seG_sum_amp f left a t t.factorTerm hb H.loops m m0 m1, ampFun_smul, hft] at key
  rw [key, struckFun_apply, struckBornK]
  ring

/-- **[R.15a.3.p3.s55]** The same for the region term. -/
theorem seG_pre_hard {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) (hp : t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12)])
    (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1) (hres : t.res = seRules f left a) (hg : ∀ h, t.gnum h = .feynman)
    (hξ : t.kin.gaugeParam = 1) (hb : t.blobMap = none) (h8 : t.lsub (8 : Fin 12) = t.lsub (4 : Fin 12))
    (h9 : t.lsub (9 : Fin 12) = t.lsub (6 : Fin 12)) (H : HardSplit (seG f left a)) (η : ℝ) (m : LC) (hx : H.extra = true)
    (hl0 : H.lsq = 0) (m0 : t.vertexMom (0 : Fin 12) H.loops = m) (m1 : t.vertexMom (1 : Fin 12) H.loops = lcNeg m) :
    preIntegrandD t H η 4 = seDen t.factorTerm H η *
      struckFunHard a t.kin t.factorTerm.kin f m (DiracModel4.γ (cvec (t.factorTerm.propMom (6 : Fin 12) H.loops))) := by
  have key := (seG_struckChain f left a).pre_target hp hpdf (seG_gluonTermsD t.factorTerm H η hg hξ).choose_spec
    (seG_chain_four t.factorTerm H hx hl0 η hins hres h8 h9)
    (fun pm => by
      cases pm
      exacts [(seG_chain_metric f left a t.factorTerm H hx η 4 _ hins hres).2,
        (seG_chain_momenta f left a t.factorTerm H hx η 4 _ hins hres).2])
    (by cases left <;> cases a <;> simp (config := {decide := true}) [quarkLineMat, hins, hres, seRules, struckRules])
  rw [seG_sum_amp f left a t t.factorTerm hb H.loops m m0 m1, ampFun_smul] at key
  rw [key, struckFunHard_apply, projTr_eq_trace, struckBornK]
  ring

/-- **[R.15a.3.p3.s55]** The lines and target legs of the four graphs in the form of [R.15a.3.p3.s39], [R.15a.3.p3.s53]; the cut
line is `7` or `2`. -/
theorem seG_lines {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) {o u : Fin (seG f left a).g.loops}
    (B : StruckBasis t.route (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o) (hq : t.route.qCoeff (7 : Fin 12) = 1) :
    StruckLines t.route (cond left 7 2 : Fin 12) (4 : Fin 12) (6 : Fin 12) u o ∧
      StruckTgt t.route (cond left 7 2 : Fin 12) (0 : Fin 12) (1 : Fin 12) ∧ OneCut t (cond left 7 2 : Fin 12) o u := by
  obtain ⟨gg, gt, cu, co⟩ := seG_basis B
  obtain ⟨c, q⟩ := seG_coeffs t.route
  have e : ∀ j, t.route.loopCoeff (cond left 7 2 : Fin 12) j = t.route.loopCoeff (7 : Fin 12) j := fun j => by
    cases left
    exacts [(c j).2.1, rfl]
  have eq : t.route.qCoeff (cond left 7 2 : Fin 12) = t.route.qCoeff (7 : Fin 12) := by
    cases left
    exacts [q.2.1, rfl]
  refine ⟨⟨B.two, B.ne, gg, gt, fun j => (e j).trans (c j).1, eq.trans q.1⟩,
    ⟨fun j => (c j).2.2.1.trans (e j).symm, fun j => (c j).2.2.2.1.trans (congrArg Neg.neg (e j).symm), eq.trans hq,
      by omega, by omega⟩, ?_⟩
  exact
  { reps := seG_cutReps f left a
    ne := B.ne.symm
    all := fun j => (B.two j).symm
    co := by rw [e]; exact co
    cu := (e u).trans cu
    eik := (seG_struckGraph f left a).eikCoord t.route
    tgt := B.tgtLoop (seG_struckGraph f left a) }

/-- **[R.15a.3.p3.s55]** The residue term [GE.14r] of any term on the four graphs. -/
theorem seG_struckSE {f : Fin th.nf} {left a : Bool} (t : Term (seG f left a)) {o u : Fin (seG f left a).g.loops}
    (B : StruckBasis t.route (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o) :
    struckSE t = some (t.withRes (seRules f left a)) := by
  obtain ⟨h1, -, h3, h4⟩ := (seG_struckGraph f left a).coeffs t.route
  refine struckSE_struck (seG_struckGraph f left a) t rfl (by cases left <;> cases a <;> simp)
    (by cases left <;> cases a <;> rfl) (by cases left <;> cases a <;> rfl) (by cases left <;> cases a <;> rfl) h4.symm
    (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s55] The input [R.15a.3.p3.s27] on the four graphs in Born form**, for the term [GE.19] and `T_{0}` of it:
`c = −16 π³ Q_f²`, for any routing with the gluon as chord and photon coefficient `1` on the cut line. -/
theorem seG_input (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (left a : Bool)
    (i : StructFn) (x Q μr : ℝ) {R : MomentumRouting (seG f left a)} {o u : Fin (seG f left a).g.loops}
    (B : StruckBasis R (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o) (hq : R.qCoeff (7 : Fin 12) = 1)
    (lu : List (UVSub (seG f left a))) {b : Term (seG f left a)}
    (hb : b = { Term.base (disKin th ct T i x Q μr) R with uvSub := lu }) :
    StruckInput b (pairRegionTerm (Γ := seG f left a) (.quark (0 : Fin 12) (1 : Fin 12)) {(0 : Fin 5)} b) u
      (-(16 * (Real.pi : ℂ) ^ 3 * ((disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree a (disKin th ct T i x Q μr) f (R.loopCoeff (cond left 7 2 : Fin 12) o) (z ⟨o, B.ne.symm⟩))
      (fun z => struckTreeHard a T (factorKin (disKin th ct T i x Q μr)) f (R.loopCoeff (cond left 7 2 : Fin 12) o)
        (z ⟨o, B.ne.symm⟩)) := by
  have hR : b.route = R := by rw [hb]; rfl
  have hk : b.kin = disKin th ct T i x Q μr := by rw [hb]; rfl
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hg : ∀ h, b.gnum h = .feynman := by rw [hb]; exact fun _ => rfl
  have hv : ∀ v, b.vsub v = MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hl : ∀ h, b.lsub h = MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have hbm : b.blobMap = none := by rw [hb]; rfl
  have hft : b.factorTerm = b := by rw [hb]; rfl
  have hξ' : b.kin.gaugeParam = 1 := by rw [hk]; exact hξ
  have hpdf : b.kin.pdf = none := by rw [hk]; rfl
  have hT : b.kin.T = T := by rw [hk]; rfl
  have hL : (seG f left a).g.loops = 2 := by simp [FGraph.loops]
  clear hb
  subst hR
  rw [← hk]
  have hne : o ≠ u := B.ne.symm
  set ρ := seRules f left a with hρ
  set b₀ := pairRegionTerm (Γ := seG f left a) (.quark (0 : Fin 12) (1 : Fin 12)) {(0 : Fin 5)} b with hb₀
  obtain ⟨S, E, C⟩ := seG_lines b B hq
  have hL0 : ∀ h : Fin 12, (seG f left a).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (seG f left a).g.vtx ((seG f left a).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) → b₀.lsub h = tgtSub o := fun h hh => by
    change (if (seG f left a).g.vtx h ∉ ({(0 : Fin 5)} : Finset (Fin 5)) ∧
      (seG f left a).g.vtx ((seG f left a).g.pair h) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) then
      (hardSub b.route {(0 : Fin 5)}).comp (b.lsub h) else b.lsub h) = _
    rw [if_pos hh, hl, MomSub.comp_id]
    exact B.hardSub_target (seG_struckGraph f left a)
  have v0 : b₀.vsub (0 : Fin 5) = MomSub.id _ := by
    change (if (0 : Fin 5) ∈ ({(0 : Fin 5)} : Finset (Fin 5)) then b.vsub (0 : Fin 5) else
      (hardSub b.route {(0 : Fin 5)}).comp (b.vsub (0 : Fin 5))) = _
    rw [if_pos (Finset.mem_singleton_self _), hv]
  have hp₀ : b₀.pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] := by
    change (if b.pairProj.isEmpty then [PairProj.quark (0 : Fin 12) (1 : Fin 12)] else b.pairProj) = _
    rw [hp]; rfl
  have hg₀ : ∀ h, b₀.gnum h = .feynman := fun h => by
    simp only [hb₀, pairRegionTerm, onShellHard, addPair, kGluonsExcept, momProj]
    split_ifs with hh
    · exfalso
      obtain ⟨h1, h2, -⟩ := hh
      revert h1 h2
      simp only [hardAttach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      clear * -
      cases a <;> fin_cases h <;> simp [FieldKind.dual]
    · exact hg h
  have hlin := seG_lines (b₀.withRes ρ) B hq
  refine ⟨⟨_, seG_struckSE b B, ae_of_all _ fun z => ?_⟩, ⟨_, seG_struckSE b₀ B, ae_of_all _ fun z => ?_⟩⟩
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_exact_form left a (t := b.withRes ρ) (f := f) S (seG_lines (b.withRes ρ) B hq).2.2 E hL
      (hv _) (hv _) hh (hl _) (hl _) (hl _)
      (seG_pre_exact (b.withRes ρ) hp hpdf (by change b.factorTerm.withRes ρ = _; rw [hft]) hins rfl hg hξ' hbm
        fun h h' => (hl h).trans (hl h').symm) (withHard u z 0 0) 0
    rw [withHard_other hne] at h
    exact h
  · refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have h := struck_target_form left a (t := b₀.withRes ρ) (f := f) hlin.1 hlin.2.2 hlin.2.1 hL v0 v0
      (C.region_hardPlus (.quark (0 : Fin 12) (1 : Fin 12)) {(0 : Fin 5)}) (hL0 _ (by cases left <;> simp)) (hL0 4 (by simp))
      (hL0 6 (by simp)) (K := factorKin b.kin) rfl
      (seG_pre_hard (b₀.withRes ρ) hp₀ hpdf hins rfl hg₀ hξ' hbm ((hL0 8 (by simp)).trans (hL0 4 (by simp)).symm)
        ((hL0 9 (by simp)).trans (hL0 6 (by simp)).symm)) (withHard u z 0 0) 0
    rw [withHard_other hne, show (b₀.withRes ρ).kin.T = T from hT] at h
    exact h

/-- **[R.15a.3.p3.s59]** The value from an input in Born form, for any graph and flow `a`. -/
theorem StruckInput.value_born {Γ : CutGraph th.nf} {ct : CounterTerms th.nf} {T : TargetSubgraph th.nf} {f : Fin th.nf}
    {i : StructFn} {x Q μr : ℝ} (a : Bool) {b b₀ : Term Γ} {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (two : ∀ j, j = u ∨ j = o) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : StruckInput b b₀ u (-(16 * (Real.pi : ℂ) ^ 3 * ((disKin th ct T i x Q μr).charge f : ℂ) ^ 2))
      (fun z => struckTree a (disKin th ct T i x Q μr) f s (z ⟨o, hne⟩))
      (fun z => struckTreeHard a T (factorKin (disKin th ct T i x Q μr)) f s (z ⟨o, hne⟩)))
    (hg : Γ.g.gPower = 2) (hhas : hasCt (Γ := Γ) = false) (hb : b.kin = disKin th ct T i x Q μr) (hk : b₀.kin = b.kin)
    (hξ : th.gaugeParam = 1) (hμ : 0 < μr) {k : UVKind} (hu : b.uvSub = [⟨u, k⟩]) (hu₀ : b₀.uvSub = [⟨u, k⟩]) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε - struckUVValueD radialDimReg b₀ ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T a f i x Q μr) := by
  have hv := treeValue_of_forms ct T a f i x Q μr rfl (⟨o, hne⟩ : {k // k ≠ u})
    (fun j => Subtype.ext ((two j.1).resolve_left j.2)) hs rfl
    (B := fun z => struckTree a (disKin th ct T i x Q μr) f s (z ⟨o, hne⟩))
    (B₀ := fun z => struckTreeHard a T (factorKin (disKin th ct T i x Q μr)) f s (z ⟨o, hne⟩))
    (fun _ => rfl) (fun _ => rfl)
  filter_upwards [h.value hg hhas hk (by rw [hb]; exact hξ) (by rw [hb]; rfl) (by rw [hb]; exact hμ) hu hu₀] with ε hε
  rw [hε, ← hv]
  ring

/-- **[R.15a.3.p3.s59] The pole on the four graphs**, `ξ = 1`: minus one half of the vertex residue of the flow. -/
theorem seG_value (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (left a : Bool)
    (i : StructFn) (x Q : ℝ) {μr : ℝ} (hμ : 0 < μr) {R : MomentumRouting (seG f left a)} {o u : Fin (seG f left a).g.loops}
    (B : StruckBasis R (cond a 2 11 : Fin 12) (cond a 6 9 : Fin 12) u o) (hq : R.qCoeff (7 : Fin 12) = 1) (k : UVKind) :
    let b : Term (seG f left a) := { Term.base (disKin th ct T i x Q μr) R with uvSub := [⟨u, k⟩] }
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg b ε -
        struckUVValueD radialDimReg (pairRegionTerm (Γ := seG f left a) (.quark (0 : Fin 12) (1 : Fin 12)) {(0 : Fin 5)} b) ε =
      CatEarsResidue.poleFactor ε / ε * (-(1 / 2) * vtxResidue ct T a f i x Q μr) := by
  intro b
  have hs : (R.loopCoeff (cond left 7 2 : Fin 12) o : ℝ) = 1 ∨ (R.loopCoeff (cond left 7 2 : Fin 12) o : ℝ) = -1 := by
    rcases (seG_lines b B hq).2.2.co with h | h
    · exact .inl (by rw [show R.loopCoeff (cond left 7 2 : Fin 12) o = 1 from h, Int.cast_one])
    · exact .inr (by rw [show R.loopCoeff (cond left 7 2 : Fin 12) o = -1 from h, Int.cast_neg, Int.cast_one])
  exact (seG_input hξ ct T f left a i x Q μr B hq [⟨u, k⟩] rfl).value_born a B.ne.symm B.two hs rfl
    (seG_noCt f left a) rfl rfl hξ hμ rfl rfl

end DISFact
